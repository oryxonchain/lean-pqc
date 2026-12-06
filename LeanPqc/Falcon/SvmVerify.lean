/-
  LeanPqc.Falcon.SvmVerify
  Stack-based Falcon-512 signature verification for lean-svm on-chain use.

  All operations use lean-svm stack primitives. No Array, no List, no heap.
  Polynomials stored as 512 x u16 on stack (1024 bytes each).

  Pipeline:
    1. hashToPoint: SHAKE-256 (via KeccakSvm) with rejection sampling
    2. s1h = s1 * h (mod q, mod x^512+1) via schoolbook
    3. s0 = c - s1h (mod q)
    4. norm = ||s0||^2 + ||s1||^2 <= beta^2

  Stack budget:
    keccak state: 200B, C buf: 40B, B buf: 200B
    polynomials (h, s1, c, s1h): 4 x 1024B = 4096B
    accumulator for mul: 2048B (512 x u32)
    total: ~6.5KB (well under Solana's 64KB limit)
-/
import LeanSVM
import LeanPqc.Hash.KeccakSvm

open LeanSVM
open LeanPqc.Hash.KeccakSvm

namespace LeanPqc.Falcon.SvmVerify

/-- Falcon-512 degree. -/
def n : Nat := 512
/-- Falcon-512 modulus. -/
def q : UInt64 := 12289
/-- Squared norm bound. -/
def betaSq : UInt64 := 34034726
/-- SHAKE-256 rate in bytes. -/
def rate : Nat := 136
/-- Rejection bound for hashToPoint: 5*q = 61445. -/
def rejectBound : UInt64 := 61445

/-! ### Polynomial helpers (stack-based, u16 coefficients) -/

/-- Load u16 coefficient at index i from a poly buffer. -/
@[inline] def ldCoeff (poly : Ptr) (i : Nat) : SolanaM UInt16 := do
  let lo ← loadU8 poly (i * 2).toUInt64
  let hi ← loadU8 poly (i * 2 + 1).toUInt64
  SolanaM.pure (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

/-- Store u16 coefficient at index i in a poly buffer. -/
@[inline] def svCoeff (poly : Ptr) (i : Nat) (v : UInt16) : SolanaM Unit := do
  storeU8 poly (i * 2).toUInt64 (v &&& 0xFF).toUInt8
  storeU8 poly (i * 2 + 1).toUInt64 ((v >>> 8) &&& 0xFF).toUInt8

/-- Load u32 from accumulator at index i. -/
@[inline] def ldAcc (acc : Ptr) (i : Nat) : SolanaM UInt32 := do
  loadU32 acc (i * 4).toUInt64

/-- Store u32 to accumulator at index i. -/
@[inline] def svAcc (acc : Ptr) (i : Nat) (v : UInt32) : SolanaM Unit := do
  storeU32 acc (i * 4).toUInt64 v

/-! ### SHAKE-256 absorb for hashToPoint -/

/-- Absorb salt (40 bytes) + msg into SHAKE-256 state, with padding.
    Reads salt from saltPtr and msg from msgPtr/msgLen.
    Applies SHAKE-256 domain separator (0x1F) and final pad (0x80).
    For hashToPoint, total input is salt(40) + msg(variable).
    We handle the case where total input < rate (single block). -/
def absorbSaltMsg (st cBuf bBuf saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Unit := do
  -- Zero the state
  memset st 0 200
  -- XOR salt bytes (40 bytes) into state
  let rec xorSalt (i : Nat) : SolanaM Unit :=
    if i >= 40 then SolanaM.pure ()
    else do
      let byte ← loadU8 saltPtr i.toUInt64
      xorByteIntoState st i byte
      xorSalt (i + 1)
  xorSalt 0
  -- XOR message bytes into state starting at offset 40
  let rec xorMsg (i : Nat) : SolanaM Unit :=
    if i >= msgLen.toNat then SolanaM.pure ()
    else do
      let totalOff := 40 + i
      if totalOff >= rate then SolanaM.pure ()  -- would need multi-block; handle below
      else do
        let byte ← loadU8 msgPtr i.toUInt64
        xorByteIntoState st totalOff byte
        xorMsg (i + 1)
  xorMsg 0
  -- Total absorbed bytes
  let totalLen := 40 + msgLen.toNat
  -- If total < rate, pad in this block and permute once
  if totalLen < rate then do
    xorByteIntoState st totalLen 0x1F  -- SHAKE domain separator
    xorByteIntoState st (rate - 1) 0x80  -- final pad
    keccakF1600 st cBuf bBuf
  else do
    -- Multi-block: first block is exactly rate bytes, permute, then pad remainder
    -- For typical Falcon messages this won't happen (salt=40 + short msg < 136)
    keccakF1600 st cBuf bBuf
    -- Absorb remaining msg bytes in next block
    let remaining := totalLen - rate
    let rec xorRemaining (i : Nat) : SolanaM Unit :=
      if i >= remaining then SolanaM.pure ()
      else do
        let byte ← loadU8 msgPtr (rate - 40 + i).toUInt64
        xorByteIntoState st i byte
        xorRemaining (i + 1)
    xorRemaining 0
    xorByteIntoState st remaining 0x1F
    xorByteIntoState st (rate - 1) 0x80
    keccakF1600 st cBuf bBuf

/-- Read a big-endian u16 from keccak state at byte offset. -/
@[inline] def readU16BEFromState (st : Ptr) (byteOff : Nat) : SolanaM UInt16 := do
  let laneIdx := byteOff / 8
  let byteInLane := byteOff % 8
  -- Read the lane
  let lane ← ld st laneIdx
  -- Extract the two bytes
  let hi := ((lane >>> (byteInLane * 8).toUInt64) &&& 0xFF).toUInt16
  let loOff := byteOff + 1
  let laneIdx2 := loOff / 8
  let byteInLane2 := loOff % 8
  let lane2 ← ld st laneIdx2
  let lo := ((lane2 >>> (byteInLane2 * 8).toUInt64) &&& 0xFF).toUInt16
  SolanaM.pure (lo ||| (hi <<< 8))

/-- hashToPoint: rejection-sample 512 coefficients from SHAKE-256 XOF.
    Writes result to outPoly (1024 bytes, 512 x u16).
    Squeezes more blocks as needed. -/
def hashToPoint (st cBuf bBuf outPoly saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Unit := do
  absorbSaltMsg st cBuf bBuf saltPtr msgPtr msgLen
  -- Now squeeze and rejection-sample 512 coefficients
  let rec sample (pos : Nat) (count : Nat) (fuel : Nat) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()  -- safety limit
    | fuel' + 1 =>
      if count >= n then SolanaM.pure ()
      else if pos + 1 >= rate then do
        -- Need more bytes: squeeze another block
        keccakF1600 st cBuf bBuf
        sample 0 count fuel'
      else do
        let t ← readU16BEFromState st pos
        if t.toUInt64 < rejectBound then do
          let coeff := (t.toNat % q.toNat).toUInt16
          svCoeff outPoly count coeff
          sample (pos + 2) (count + 1) fuel'
        else
          sample (pos + 2) count fuel'
  sample 0 0 8192  -- fuel=8192: more than enough for ~6% rejection rate

/-! ### Polynomial multiplication mod (q, x^512+1) -/

/-- Schoolbook polynomial multiplication mod (q, x^512 + 1).
    result[k] = sum_{i+j=k} a[i]*b[j] - sum_{i+j=k+512} a[i]*b[j]  (mod q)
    Uses a u32 accumulator buffer (2048 bytes = 512 x u32) to avoid overflow.
    Then reduces each coefficient mod q. -/
def polyMul (a b result acc : Ptr) : SolanaM Unit := do
  -- Zero accumulator (512 x u32)
  memset acc 0 2048
  -- Schoolbook multiply
  let rec outerLoop (i : Nat) : SolanaM Unit :=
    if i >= n then SolanaM.pure ()
    else do
      let ai ← ldCoeff a i
      let rec innerLoop (j : Nat) : SolanaM Unit :=
        if j >= n then SolanaM.pure ()
        else do
          let bj ← ldCoeff b j
          let prod := ai.toUInt32 * bj.toUInt32
          let k := i + j
          if k < n then do
            -- Positive term: acc[k] += a[i]*b[j]
            let cur ← ldAcc acc k
            svAcc acc k (cur + prod)
          else do
            -- Negative term (mod x^512+1): acc[k-512] -= a[i]*b[j]
            let cur ← ldAcc acc (k - n)
            svAcc acc (k - n) (cur - prod)
          innerLoop (j + 1)
      innerLoop 0
      outerLoop (i + 1)
  outerLoop 0
  -- Reduce each accumulator entry mod q and store as u16
  let rec reduce (k : Nat) : SolanaM Unit :=
    if k >= n then SolanaM.pure ()
    else do
      let v ← ldAcc acc k
      -- v is an i32 (could be negative from subtraction). Reduce mod q.
      let vi : Int := v.toInt32.toInt
      let r := vi % (q.toNat : Int)
      let rPos := if r < 0 then r + q.toNat else r
      svCoeff result k rPos.toNat.toUInt16
      reduce (k + 1)
  reduce 0

/-! ### Polynomial subtraction mod q -/

def polySub (a b result : Ptr) : SolanaM Unit := do
  let rec go (i : Nat) : SolanaM Unit :=
    if i >= n then SolanaM.pure ()
    else do
      let ai ← ldCoeff a i
      let bi ← ldCoeff b i
      let diff := (ai.toNat + q.toNat - bi.toNat) % q.toNat
      svCoeff result i diff.toUInt16
      go (i + 1)
  go 0

/-! ### Squared norm -/

def polySqNorm (p : Ptr) : SolanaM UInt64 := do
  let rec go (i : Nat) (acc : UInt64) : SolanaM UInt64 :=
    if i >= n then SolanaM.pure acc
    else do
      let v ← ldCoeff p i
      -- Center around 0: if v > q/2 then v - q
      let centered : Int :=
        if v.toNat > q.toNat / 2 then (v.toNat : Int) - q.toNat
        else v.toNat
      let sq := (centered * centered).toNat.toUInt64
      go (i + 1) (acc + sq)
  go 0 0

/-! ### Full Falcon-512 on-chain verification -/

/-- Verify a Falcon-512 signature on-chain.
    hPoly: pointer to decoded public key h (512 x u16, 1024 bytes)
    s1Poly: pointer to decoded signature s1 (512 x u16, 1024 bytes)
    saltPtr: pointer to 40-byte salt
    msgPtr: pointer to message bytes
    msgLen: message length
    Returns true if the signature is valid. -/
def falconVerify (hPoly s1Poly saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  -- Stack layout: reuse buffers across phases to stay under 4KB.
  --
  -- Phase 1 (hashToPoint): uses st(200) + cBuf(40) + bBuf(200) + cPoly(1024) = 1464B
  -- Phase 2 (polyMul):     reuses st+cBuf+bBuf area (440B) as part of mulAcc(2048B)
  --                        needs mulAcc(2048) + s1hPoly(1024) = 3072B
  -- Phase 3 (sub+norm):    reuses mulAcc area as s0Poly(1024)
  --
  -- Total concurrent max: cPoly(1024) + s1hPoly(1024) + mulAcc(2048) = 4096B
  -- Plus the keccak buffers overlap with mulAcc, so actual peak = ~4KB.
  --
  -- We allocate a single large buffer and partition it.
  -- buf[0..1024)     = cPoly (hashToPoint result, persists through phase 3)
  -- buf[1024..2048)  = s1hPoly (phase 2-3)
  -- buf[2048..2248)  = keccak st (phase 1, then reused)
  -- buf[2248..2288)  = keccak cBuf (phase 1, then reused)
  -- buf[2288..2488)  = keccak bBuf (phase 1, then reused)
  -- buf[2048..4096)  = mulAcc (phase 2, overlaps keccak buffers)
  let buf ← stackAlloc 4096
  let cPoly := buf
  let s1hPoly := buf + 1024
  let st := buf + 2048
  let cBuf := buf + 2248
  let bBuf := buf + 2288
  -- Zero keccak area
  memset st 0 200
  memset cBuf 0 40
  memset bBuf 0 200
  memset cPoly 0 1024
  -- Step 1: c = hashToPoint(salt || msg)
  hashToPoint st cBuf bBuf cPoly saltPtr msgPtr msgLen
  -- Step 2: s1h = s1 * h (mod q, mod x^512+1)
  -- Reuse keccak area as mulAcc (2048 bytes starting at buf+2048)
  let mulAcc := buf + 2048
  memset s1hPoly 0 1024
  polyMul s1Poly hPoly s1hPoly mulAcc
  -- Step 3: s0 = c - s1h (mod q)
  -- Reuse mulAcc area for s0Poly (only need 1024 of the 2048)
  let s0Poly := mulAcc
  polySub cPoly s1hPoly s0Poly
  -- Step 4: norm = ||s0||^2 + ||s1||^2
  let norm0 ← polySqNorm s0Poly
  let norm1 ← polySqNorm s1Poly
  let totalNorm := norm0 + norm1
  -- Step 5: check norm <= beta^2
  SolanaM.pure (totalNorm <= betaSq)

end LeanPqc.Falcon.SvmVerify
