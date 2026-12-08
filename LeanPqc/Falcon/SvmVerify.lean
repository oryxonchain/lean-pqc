/-
  LeanPqc.Falcon.SvmVerify
  Stack-based Falcon-512 on-chain verification for lean-svm.

  All operations use lean-svm stack primitives. No Array, no List, no heap.
  Nat used ONLY as countdown fuel. All arithmetic is UInt64/UInt16/UInt8.

  Pipeline:
    1. hashToPoint: SHAKE-256 (via KeccakSvm) with rejection sampling
    2. s1h = s1_ntt * h_ntt (mod q) -- pointwise in NTT domain
    3. s0 = c - s1h (mod q)
    4. norm = ||s0||^2 + ||s1||^2 <= beta^2
-/
import LeanSVM
import LeanPqc.Hash.KeccakSvm

open LeanSVM
open LeanPqc.Hash.KeccakSvm

namespace LeanPqc.Falcon.SvmVerify

def qVal : UInt64 := 12289
def betaSq : UInt64 := 34034726
def rejectBound : UInt64 := 61445
-- PSI and PSI_INV for negacyclic NTT
def psiVal : UInt64 := 10302
def psiInvVal : UInt64 := 8974
-- N_INV = modular inverse of 512 mod q = 12265
def nInvVal : UInt64 := 12265

/-! ### Coefficient access (u16 in byte buffer) -/

@[inline] def ldC (p : Ptr) (i : UInt64) : SolanaM UInt64 := do
  let lo ← loadU8 p (i * 2)
  let hi ← loadU8 p (i * 2 + 1)
  SolanaM.pure (lo.toUInt64 ||| (hi.toUInt64 <<< 8))

@[inline] def svC (p : Ptr) (i : UInt64) (v : UInt64) : SolanaM Unit := do
  storeU8 p (i * 2) (v &&& 0xFF).toUInt8
  storeU8 p (i * 2 + 1) ((v >>> 8) &&& 0xFF).toUInt8

/-! ### SHAKE-256 absorb (all-UInt, no .toNat) -/

/-- XOR bytes from src into keccak state, up to `count` bytes. -/
def xorBytesInto (st src : Ptr) (stOff : UInt64) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | n + 1 => do
    let i := (n).toUInt64
    -- Only XOR if within rate
    if stOff + i < 136 then do
      let byte ← loadU8 src i
      let laneIdx := (stOff + i) / 8
      let byteInLane := (stOff + i) % 8
      let lane ← loadU64 st (laneIdx * 8)
      let mask := byte.toUInt64 <<< (byteInLane * 8)
      storeU64 st (laneIdx * 8) (lane ^^^ mask)
    xorBytesInto st src stOff n

/-- Absorb salt (40 bytes) + msg into SHAKE-256 state with padding.
    Assumes total input (40 + msgLen) < 136 (single block).
    For Falcon, salt=40 and msg is typically short (< 96 bytes). -/
def absorbSingleBlock (st cBuf bBuf saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Unit := do
  memset st 0 200
  -- XOR salt (40 bytes) at state offset 0
  xorBytesInto st saltPtr 0 40
  -- XOR msg at state offset 40
  -- msgLen must be < 96 for single block (40 + msgLen < 136)
  -- Use Nat countdown bounded by 96 (max msg for single block)
  let rec xorMsgLoop (remaining : Nat) : SolanaM Unit :=
    match remaining with
    | 0 => SolanaM.pure ()
    | r + 1 => do
      let i := r.toUInt64
      if i < msgLen then do
        let byte ← loadU8 msgPtr i
        let off := 40 + i
        let laneIdx := off / 8
        let byteInLane := off % 8
        let lane ← loadU64 st (laneIdx * 8)
        let mask := byte.toUInt64 <<< (byteInLane * 8)
        storeU64 st (laneIdx * 8) (lane ^^^ mask)
      xorMsgLoop r
  xorMsgLoop 96
  -- SHAKE-256 padding
  let padPos := 40 + msgLen
  let padLane := padPos / 8
  let padByte := padPos % 8
  let lane1 ← loadU64 st (padLane * 8)
  storeU64 st (padLane * 8) (lane1 ^^^ ((0x1F : UInt64) <<< (padByte * 8)))
  -- Last byte of rate block (byte 135)
  let lastLane := 135 / 8  -- lane 16
  let lastByte := 135 % 8  -- byte 7
  let lane2 ← loadU64 st (lastLane * 8)
  storeU64 st (lastLane * 8) (lane2 ^^^ ((0x80 : UInt64) <<< (lastByte * 8)))
  -- Permute
  keccakF1600 st cBuf bBuf

/-- Read big-endian u16 from keccak state. -/
@[inline] def readU16BE (st : Ptr) (byteOff : UInt64) : SolanaM UInt64 := do
  let lane1 := byteOff / 8
  let pos1 := byteOff % 8
  let l1 ← loadU64 st (lane1 * 8)
  let hi := (l1 >>> (pos1 * 8)) &&& 0xFF
  let lane2 := (byteOff + 1) / 8
  let pos2 := (byteOff + 1) % 8
  let l2 ← loadU64 st (lane2 * 8)
  let lo := (l2 >>> (pos2 * 8)) &&& 0xFF
  SolanaM.pure (lo ||| (hi <<< 8))

/-- hashToPoint: rejection-sample 512 coefficients from SHAKE-256 XOF.
    Uses Nat countdown for fuel only. All arithmetic is UInt64. -/
def hashToPointSvm (st cBuf bBuf outPoly saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Unit := do
  absorbSingleBlock st cBuf bBuf saltPtr msgPtr msgLen
  -- Squeeze and rejection-sample
  let rec sample (fuel : Nat) (pos count : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 =>
      if count >= 512 then SolanaM.pure ()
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

/-! ### NTT forward transform (no extra stack buffer) -/

/-- Psi-twist: multiply poly[i] by psi^i mod q, in-place.
    Uses running accumulator instead of precomputed table. -/
def psiTwistInPlace (poly : Ptr) : Nat → UInt64 → SolanaM Unit
  | 0, _ => SolanaM.pure ()
  | n + 1, acc => do
    let i := (511 - n).toUInt64
    let a ← ldC poly i
    svC poly i ((a * acc) % qVal)
    psiTwistInPlace poly n ((acc * psiVal) % qVal)

/-! ### NTT forward and inverse transforms -/

/-- Compute psi^e mod q via repeated squaring. -/
def psiPow (e : UInt64) : SolanaM UInt64 :=
  let rec go (fuel : Nat) (base e acc : UInt64) : SolanaM UInt64 :=
    match fuel with
    | 0 => SolanaM.pure acc
    | f + 1 =>
      if e == 0 then SolanaM.pure acc
      else do
        let acc' := if e % 2 == 1 then (acc * base) % qVal else acc
        go f ((base * base) % qVal) (e / 2) acc'
  go 20 psiVal e 1

/-- Compute psi_inv^e mod q via repeated squaring. -/
def psiInvPow (e : UInt64) : SolanaM UInt64 :=
  let rec go (fuel : Nat) (base e acc : UInt64) : SolanaM UInt64 :=
    match fuel with
    | 0 => SolanaM.pure acc
    | f + 1 =>
      if e == 0 then SolanaM.pure acc
      else do
        let acc' := if e % 2 == 1 then (acc * base) % qVal else acc
        go f ((base * base) % qVal) (e / 2) acc'
  go 20 psiInvVal e 1

/-- NTT forward butterfly: Cooley-Tukey DIT matching JS nttForward.
    9 layers: m = 2, 4, 8, ..., 512 (halfM = 1, 2, 4, ..., 256).
    Twiddle = psi^(k * omegaStep) where omegaStep = 1024/m.
    When wIdx >= 512, negate (psi^512 = -1 mod q). -/
def nttForwardButterfly (poly : Ptr) : SolanaM Unit := do
  -- 9 layers: m doubles from 2 to 512
  let rec stage (fuel : Nat) (halfM : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if halfM > 256 then SolanaM.pure ()
      else do
        let m := halfM * 2
        let omegaStep := 1024 / m
        let rec groups (fuel2 : Nat) (j : UInt64) : SolanaM Unit :=
          match fuel2 with
          | 0 => SolanaM.pure ()
          | g + 1 => do
            if j >= 512 then SolanaM.pure ()
            else do
              let rec butterflies (fuel3 : Nat) (k : UInt64) : SolanaM Unit :=
                match fuel3 with
                | 0 => SolanaM.pure ()
                | h + 1 => do
                  if k >= halfM then SolanaM.pure ()
                  else do
                    let wIdx := (k * omegaStep) % 1024
                    let w ← if wIdx < 512 then psiPow wIdx
                             else do let p ← psiPow (wIdx - 512); SolanaM.pure (qVal - p)
                    let u ← ldC poly (j + k)
                    let v ← ldC poly (j + k + halfM)
                    let vw := (v * w) % qVal
                    svC poly (j + k) ((u + vw) % qVal)
                    svC poly (j + k + halfM) ((u + qVal - vw) % qVal)
                    butterflies h (k + 1)
              butterflies 512 0
              groups g (j + m)
        groups 512 0
        stage f (halfM * 2)
  stage 10 1

/-- Full NTT forward: psi-twist then CT DIT butterfly. -/
def nttForwardSvm (poly : Ptr) : SolanaM Unit := do
  psiTwistInPlace poly 512 1
  nttForwardButterfly poly

/-- NTT inverse butterfly: Gentleman-Sande DIF matching JS nttInverse.
    9 layers: m = 512, 256, ..., 2.
    Twiddle = psi_inv^(k * omegaStep) where omegaStep = 1024/m.
    When wIdx >= 512, negate. -/
def nttInvButterfly (poly : Ptr) : SolanaM Unit := do
  let rec stage (fuel : Nat) (m : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if m < 2 then SolanaM.pure ()
      else do
        let halfM := m / 2
        let omegaStep := 1024 / m
        let rec groups (fuel2 : Nat) (j : UInt64) : SolanaM Unit :=
          match fuel2 with
          | 0 => SolanaM.pure ()
          | g + 1 => do
            if j >= 512 then SolanaM.pure ()
            else do
              let rec butterflies (fuel3 : Nat) (k : UInt64) : SolanaM Unit :=
                match fuel3 with
                | 0 => SolanaM.pure ()
                | h + 1 => do
                  if k >= halfM then SolanaM.pure ()
                  else do
                    let wIdx := (k * omegaStep) % 1024
                    let w ← if wIdx < 512 then psiInvPow wIdx
                             else do let p ← psiInvPow (wIdx - 512); SolanaM.pure (qVal - p)
                    let u ← ldC poly (j + k)
                    let v ← ldC poly (j + k + halfM)
                    svC poly (j + k) ((u + v) % qVal)
                    svC poly (j + k + halfM) (((u + qVal - v) * w) % qVal)
                    butterflies h (k + 1)
              butterflies 512 0
              groups g (j + m)
        groups 512 0
        stage f halfM
  stage 10 512

/-- Scale by N_INV and undo psi twist: multiply poly[i] by N_INV * psi_inv^i. -/
def scaleAndInvTwist (poly : Ptr) : Nat → UInt64 → SolanaM Unit
  | 0, _ => SolanaM.pure ()
  | n + 1, acc => do
    let i := (511 - n).toUInt64
    let a ← ldC poly i
    svC poly i ((a * ((nInvVal * acc) % qVal)) % qVal)
    scaleAndInvTwist poly n ((acc * psiInvVal) % qVal)

/-- Full inverse NTT: GS DIF butterfly, then scale + inv-twist. -/
def nttInverseSvm (poly : Ptr) : SolanaM Unit := do
  nttInvButterfly poly
  scaleAndInvTwist poly 512 1

def pointwiseMul (a b result : Ptr) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | n + 1 => do
    let i := (511 - n).toUInt64
    let ai ← ldC a i
    let bi ← ldC b i
    svC result i ((ai * bi) % qVal)
    pointwiseMul a b result n

/-- Subtract mod q. -/
def polySub (a b result : Ptr) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | n + 1 => do
    let i := (511 - n).toUInt64
    let ai ← ldC a i
    let bi ← ldC b i
    svC result i ((ai + qVal - bi) % qVal)
    polySub a b result n

/-- Squared norm with centering. -/
def sqNorm (p : Ptr) (acc : UInt64) : Nat → SolanaM UInt64
  | 0 => SolanaM.pure acc
  | n + 1 => do
    let i := (511 - n).toUInt64
    let v ← ldC p i
    let centered := if v > qVal / 2 then v - qVal else v
    sqNorm p (acc + centered * centered) n

/-! ### Full on-chain Falcon-512 verification -/

/-! ### Schoolbook negacyclic multiply -/

/-- Schoolbook multiply: result[k] += a[i] * b[j] mod q mod (x^n+1).
    For i+j < n: result[i+j] += a[i]*b[j]
    For i+j >= n: result[i+j-n] -= a[i]*b[j] (negacyclic wrap) -/
def schoolbookMul (a b result : Ptr) : SolanaM Unit := do
  -- Zero the result buffer first
  memset result 0 1024
  -- Outer loop over a[i]
  let rec outerLoop (fuelI : Nat) : SolanaM Unit :=
    match fuelI with
    | 0 => SolanaM.pure ()
    | fi + 1 => do
      let i := (511 - fi).toUInt64
      let ai ← ldC a i
      if ai != 0 then do
        -- Inner loop over b[j]
        let rec innerLoop (fuelJ : Nat) : SolanaM Unit :=
          match fuelJ with
          | 0 => SolanaM.pure ()
          | fj + 1 => do
            let j := (511 - fj).toUInt64
            let bj ← ldC b j
            if bj != 0 then do
              let prod := (ai * bj) % qVal
              let idx := i + j
              if idx < 512 then do
                let cur ← ldC result idx
                svC result idx ((cur + prod) % qVal)
              else do
                let wrapIdx := idx - 512
                let cur ← ldC result wrapIdx
                svC result wrapIdx ((cur + qVal - prod) % qVal)
            innerLoop fj
        innerLoop 512
      outerLoop fi
  outerLoop 512

/-- Verify a Falcon-512 signature on-chain using schoolbook multiply.
    h: public key polynomial (512 x u16, 1024 bytes, coefficient domain)
    s1: signature polynomial (512 x u16, 1024 bytes, coefficient domain)
    saltPtr: 40-byte salt
    msgPtr: message bytes
    msgLen: message length (must be < 96 for single-block SHAKE-256) -/
def falconVerifyNtt (h s1 saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  -- Allocate buffers
  let st ← stackAlloc 200
  let cBuf ← stackAlloc 40
  let bBuf ← stackAlloc 200
  let cPoly ← stackAlloc 1024    -- hashToPoint output (coefficient domain)
  let s1hPoly ← stackAlloc 1024  -- s1*h product (coefficient domain)
  memset cPoly 0 1024
  -- hashToPoint (produces coefficients in coefficient domain)
  hashToPointSvm st cBuf bBuf cPoly saltPtr msgPtr msgLen
  -- s1h = s1 * h (schoolbook negacyclic multiply, coefficient domain)
  schoolbookMul s1 h s1hPoly
  -- s0 = c - s1h (both in coefficient domain)
  polySub cPoly s1hPoly cPoly 512
  -- Norm check: ||s0||^2 + ||s1||^2 <= beta^2
  let n0 ← sqNorm cPoly 0 512
  let n1 ← sqNorm s1 0 512
  SolanaM.pure (n0 + n1 <= betaSq)

end LeanPqc.Falcon.SvmVerify
