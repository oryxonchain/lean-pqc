/-
  LeanPqc.Falcon.SvmVerify
  Stack-based Falcon-512 on-chain verification for lean-svm.

  Pipeline:
    1. checkCoeffsLtQ(s1Coeff): reject non-canonical s1 coefficients (>= q)
    2. hashToPointSvm: multi-block SHAKE-256 rejection sampling -> c (fail-closed)
    3. sqNorm(s1Coeff): compute ||s1||^2 directly from coefficient form
    4. fwdNTT(s1) -> s1_ntt (CT butterfly, branch-subtract mod q)
    5. s1h_ntt = s1_ntt * h_ntt_scaled (pointwise; prepared PK pre-folds N_inv)
    6. invNTT_unscaled(s1h_ntt) -> s1h (GS butterfly, no separate 1/N loop)
    7. subSqNorm(c, s1h): fused s0 = c - s1h and ||s0||^2 accumulation
    8. check ||s0||^2 + ||s1||^2 <= beta^2
-/
import LeanSVM
import LeanPqc.Hash.KeccakSvm
import LeanPqc.Falcon.NttRoots

open LeanSVM
open LeanPqc.Hash.KeccakSvm
open LeanPqc.Falcon.NttRoots

namespace LeanPqc.Falcon.SvmVerify

def qVal : UInt64 := 12289
def betaSq : UInt64 := 34034726
def rejectBound : UInt64 := 61445
def nInvVal : UInt64 := 12265
def maxMsgLen : UInt64 := 1024

/-! ### Coefficient access & modular helpers -/

@[inline] def ldC (p : Ptr) (i : UInt64) : SolanaM UInt64 := do
  let v ← loadU16 p (i * 2)
  SolanaM.pure v.toUInt64

@[inline] def svC (p : Ptr) (i : UInt64) (v : UInt64) : SolanaM Unit := do
  storeU16 p (i * 2) v.toUInt16

@[inline] def addModQ (a b : UInt64) : UInt64 :=
  let s := a + b
  if s >= qVal then s - qVal else s

@[inline] def subModQ (a b : UInt64) : UInt64 :=
  if a >= b then a - b else a + qVal - b

/-- Verify all 512 u16 LE coefficients at `p` are strictly less than q = 12289.
    Prevents signature/public-key malleability from non-canonical encodings. -/
def checkCoeffsLtQ (p : Ptr) : Nat → SolanaM Bool
  | 0 => SolanaM.pure true
  | n + 1 => do
    let i := (511 - n).toUInt64
    let v ← ldC p i
    if v >= qVal then SolanaM.pure false
    else checkCoeffsLtQ p n

/-! ### Multi-block SHAKE-256 absorb (FIPS 202) -/

/-- Absorb 40-byte salt into zeroed Keccak state using 5 u64 lane writes,
    then absorb arbitrary `msgLen` (<= maxMsgLen) message bytes across
    136-byte rate blocks, apply FIPS 202 0x1F..0x80 padding, and permute. -/
def absorbShake256 (st cBuf bBuf saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  if msgLen > maxMsgLen then
    SolanaM.pure false
  else do
    memset st 0 200
    -- Salt is 40 bytes = 5 full little-endian u64 lanes (offsets 0..39)
    let w0 ← loadU64 saltPtr 0;  storeU64 st 0  w0
    let w1 ← loadU64 saltPtr 8;  storeU64 st 8  w1
    let w2 ← loadU64 saltPtr 16; storeU64 st 16 w2
    let w3 ← loadU64 saltPtr 24; storeU64 st 24 w3
    let w4 ← loadU64 saltPtr 32; storeU64 st 32 w4
    let rec absorbMsg (fuel : Nat) (i pos : UInt64) : SolanaM UInt64 :=
      match fuel with
      | 0 => SolanaM.pure pos
      | f + 1 =>
        if i >= msgLen then SolanaM.pure pos
        else do
          let byte ← loadU8 msgPtr i
          let laneIdx := pos / 8
          let byteInLane := pos % 8
          let lane ← loadU64 st (laneIdx * 8)
          let mask := byte.toUInt64 <<< (byteInLane * 8)
          storeU64 st (laneIdx * 8) (lane ^^^ mask)
          let nextPos := pos + 1
          if nextPos == 136 then do
            keccakF1600 st cBuf bBuf
            absorbMsg f (i + 1) 0
          else
            absorbMsg f (i + 1) nextPos
    let finalPos ← absorbMsg 1024 0 40
    -- FIPS 202 SHAKE-256 padding: 0x1F at finalPos, 0x80 at byte 135
    -- (collapses to 0x1F XOR 0x80 = 0x9F when finalPos == 135)
    let padLane := finalPos / 8
    let padByte := finalPos % 8
    let lane1 ← loadU64 st (padLane * 8)
    storeU64 st (padLane * 8) (lane1 ^^^ ((0x1F : UInt64) <<< (padByte * 8)))
    let lane2 ← loadU64 st 128  -- lane 16 = bytes 128..135
    storeU64 st 128 (lane2 ^^^ ((0x80 : UInt64) <<< 56))
    keccakF1600 st cBuf bBuf
    SolanaM.pure true

/-- Read a big-endian uint16 from Keccak state at even byte offset `byteOff`.
    Uses native loadU16 + byte swap instead of two u64 loads. -/
@[inline] def readU16BE (st : Ptr) (byteOff : UInt64) : SolanaM UInt64 := do
  let v ← loadU16 st byteOff
  let vu := v.toUInt64
  SolanaM.pure (((vu &&& 0xFF) <<< 8) ||| (vu >>> 8))

/-- Sample 512 coefficients in Z_q via SHAKE-256 rejection sampling (bound = 5*q).
    Fail-closed: returns false if message exceeds maxMsgLen or sampling fuel runs out. -/
def hashToPointSvm (st cBuf bBuf outPoly saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  let absOk ← absorbShake256 st cBuf bBuf saltPtr msgPtr msgLen
  if !absOk then SolanaM.pure false
  else
    let rec sample (fuel : Nat) (pos count : UInt64) : SolanaM Bool :=
      match fuel with
      | 0 => SolanaM.pure (count >= 512)
      | f + 1 =>
        if count >= 512 then SolanaM.pure true
        else if pos + 1 >= 136 then do
          keccakF1600 st cBuf bBuf
          sample f 0 count
        else do
          let t ← readU16BE st pos
          if t < rejectBound then do
            let coeff := t % qVal
            svC outPoly count coeff
            sample f (pos + 2) (count + 1)
          else
            sample f (pos + 2) count
    sample 8192 0 0

/-! ### CT/GS butterfly NTT -/

/-- Forward NTT: CT butterfly, len=256 down to len=1.
    Requires input coefficients in [0, q-1]. -/
def nttForwardSvm (poly : Ptr) : SolanaM Unit := do
  let rec level (fuel : Nat) (len k : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if len == 0 then SolanaM.pure ()
      else do
        let rec outer (fuel2 : Nat) (start ki : UInt64) : SolanaM Unit :=
          match fuel2 with
          | 0 => SolanaM.pure ()
          | g + 1 => do
            if start >= 512 then SolanaM.pure ()
            else do
              let z := zeta ki
              let rec inner (fuel3 : Nat) (j : UInt64) : SolanaM Unit :=
                match fuel3 with
                | 0 => SolanaM.pure ()
                | h + 1 => do
                  if j >= start + len then SolanaM.pure ()
                  else do
                    let a ← ldC poly j
                    let b ← ldC poly (j + len)
                    let t := (b * z) % qVal
                    svC poly j (addModQ a t)
                    svC poly (j + len) (subModQ a t)
                    inner h (j + 1)
              inner 512 start
              outer g (start + len * 2) (ki + 1)
        outer 512 0 k
        level f (len / 2) (k * 2)
  level 10 256 1

/-- Unscaled inverse NTT: GS butterfly, len=1 up to len=256.
    Computes N * invNTT(poly) mod q. Used when N_inv is pre-folded into prepared PK. -/
def nttInverseUnscaledSvm (poly : Ptr) : SolanaM Unit := do
  let rec level (fuel : Nat) (len : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 =>
      if len > 256 then SolanaM.pure ()
      else do
        let kBase := 512 / (len * 2)
        let rec outer (fuel2 : Nat) (start groupIdx : UInt64) : SolanaM Unit :=
          match fuel2 with
          | 0 => SolanaM.pure ()
          | g + 1 =>
            if start >= 512 then SolanaM.pure ()
            else do
              let z := invZeta (kBase + groupIdx)
              let rec inner (fuel3 : Nat) (j : UInt64) : SolanaM Unit :=
                match fuel3 with
                | 0 => SolanaM.pure ()
                | h + 1 =>
                  if j >= start + len then SolanaM.pure ()
                  else do
                    let u ← ldC poly j
                    let v ← ldC poly (j + len)
                    svC poly j (addModQ u v)
                    svC poly (j + len) ((subModQ u v * z) % qVal)
                    inner h (j + 1)
              inner 512 start
              outer g (start + len * 2) (groupIdx + 1)
        outer 512 0 0
        level f (len * 2)
  level 10 1

/-- Full inverse NTT: GS butterfly + 1/N scaling. -/
def nttInverseSvm (poly : Ptr) : SolanaM Unit := do
  nttInverseUnscaledSvm poly
  let rec scale (fuel : Nat) (i : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 =>
      if i >= 512 then SolanaM.pure ()
      else do
        let v ← ldC poly i
        svC poly i ((v * nInvVal) % qVal)
        scale f (i + 1)
  scale 512 0

def pointwiseMul (a b result : Ptr) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | n + 1 => do
    let i := (511 - n).toUInt64
    let ai ← ldC a i
    let bi ← ldC b i
    svC result i ((ai * bi) % qVal)
    pointwiseMul a b result n

def polySub (a b result : Ptr) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | n + 1 => do
    let i := (511 - n).toUInt64
    let ai ← ldC a i
    let bi ← ldC b i
    svC result i (subModQ ai bi)
    polySub a b result n

def sqNorm (p : Ptr) (acc : UInt64) : Nat → SolanaM UInt64
  | 0 => SolanaM.pure acc
  | n + 1 => do
    let i := (511 - n).toUInt64
    let v ← ldC p i
    let centered := if v > qVal / 2 then v - qVal else v
    sqNorm p (acc + centered * centered) n

/-- Fused s0 = c - s1h (mod q) and squared L2 norm accumulation.
    Eliminates a 512-coefficient stack write/read round-trip. -/
def subSqNorm (cPtr s1hPtr : Ptr) (acc : UInt64) : Nat → SolanaM UInt64
  | 0 => SolanaM.pure acc
  | n + 1 => do
    let i := (511 - n).toUInt64
    let ci ← ldC cPtr i
    let bi ← ldC s1hPtr i
    let v := subModQ ci bi
    let centered := if v > qVal / 2 then v - qVal else v
    subSqNorm cPtr s1hPtr (acc + centered * centered) n

/-- Verify a Falcon-512 signature on-chain.
    hNttScaled: prepared public key in NTT form with N_inv pre-folded
                (NTT(h) * N_inv mod q, 512 x u16 LE, each < q)
    s1Coeff: signature s1 in coefficient form (512 x u16 LE, each < q)
    saltPtr: 40-byte salt, msgPtr: message, msgLen: message byte length (<= 1024) -/
def falconVerifyCoeff (hNttScaled s1Coeff saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  -- 1. Reject non-canonical s1 coefficients (>= q)
  let s1Ok ← checkCoeffsLtQ s1Coeff 512
  if !s1Ok then SolanaM.pure false
  else do
    let st ← stackAlloc 200
    let cBuf ← stackAlloc 40
    let bBuf ← stackAlloc 200
    let cPoly ← stackAlloc 1024
    let workPoly ← stackAlloc 1024
    -- 2. hashToPoint -> c (multi-block SHAKE-256, fail-closed)
    let htpOk ← hashToPointSvm st cBuf bBuf cPoly saltPtr msgPtr msgLen
    if !htpOk then SolanaM.pure false
    else do
      -- 3. ||s1||^2 directly from coefficient form
      let n1 ← sqNorm s1Coeff 0 512
      if n1 > betaSq then SolanaM.pure false
      else do
        -- 4. Copy s1 to work buffer and forward NTT
        memcpy workPoly s1Coeff 1024
        nttForwardSvm workPoly
        -- 5. s1h_ntt = s1_ntt * (h_ntt * N_inv)
        pointwiseMul workPoly hNttScaled workPoly 512
        -- 6. unscaled invNTT -> s1h in coefficient domain (N_inv already applied)
        nttInverseUnscaledSvm workPoly
        -- 7. Fused s0 = c - s1h and ||s0||^2
        let n0 ← subSqNorm cPoly workPoly 0 512
        -- 8. Check total squared norm <= betaSq
        SolanaM.pure (n0 <= betaSq && n0 + n1 <= betaSq)

end LeanPqc.Falcon.SvmVerify
