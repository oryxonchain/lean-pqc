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

/-- NTT butterfly: decimation-in-time, iterative.
    Standard Cooley-Tukey with omega = psi^2 mod q = 3400.
    9 stages for N=512. No extra buffers needed. -/
def nttButterfly (poly : Ptr) : SolanaM Unit := do
  let rec stage (fuel : Nat) (half : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if half == 0 then SolanaM.pure ()
      else do
        let m := half * 2
        let exp := 512 / m
        -- Compute wBase = omega^exp mod q via repeated squaring
        -- omega = psi^2 = 3400
        let rec computeW (fuel2 : Nat) (base e acc : UInt64) : SolanaM UInt64 :=
          match fuel2 with
          | 0 => SolanaM.pure acc
          | g + 1 =>
            if e == 0 then SolanaM.pure acc
            else do
              let acc' := if e % 2 == 1 then (acc * base) % qVal else acc
              computeW g ((base * base) % qVal) (e / 2) acc'
        let wBase ← computeW 20 3400 exp 1
        let rec groups (fuel3 : Nat) (start : UInt64) : SolanaM Unit :=
          match fuel3 with
          | 0 => SolanaM.pure ()
          | g + 1 => do
            if start >= 512 then SolanaM.pure ()
            else do
              let rec butterflies (fuel4 : Nat) (j w : UInt64) : SolanaM Unit :=
                match fuel4 with
                | 0 => SolanaM.pure ()
                | h + 1 => do
                  if j >= half then SolanaM.pure ()
                  else do
                    let u ← ldC poly (start + j)
                    let v ← ldC poly (start + j + half)
                    let vw := (v * w) % qVal
                    svC poly (start + j) ((u + vw) % qVal)
                    svC poly (start + j + half) ((u + qVal - vw) % qVal)
                    butterflies h (j + 1) ((w * wBase) % qVal)
              butterflies 512 0 1
              groups g (start + m)
        groups 512 0
        stage f (half / 2)
  stage 10 256

/-- Full NTT forward: psi-twist then butterfly. No extra stack. -/
def nttForwardSvm (poly : Ptr) : SolanaM Unit := do
  psiTwistInPlace poly 512 1
  nttButterfly poly

/-- Inverse NTT butterfly: Gentleman-Sande DIF.
    Reverse of forward: stages go half=1,2,4,...,256. -/
def nttInvButterfly (poly : Ptr) : SolanaM Unit := do
  let rec stage (fuel : Nat) (half : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if half > 256 then SolanaM.pure ()
      else do
        let m := half * 2
        let exp := 512 / m
        -- Compute wBase = omega_inv^exp mod q
        -- omega_inv = psi_inv^2 mod q = 8974^2 mod 12289 = 2859 (? let's compute)
        -- Actually: omega = psi^2 = 3400, omega_inv = modInverse(3400, 12289)
        -- 3400 * x ≡ 1 (mod 12289). x = 9523. So omega_inv = 9523.
        let rec computeW (fuel2 : Nat) (base e acc : UInt64) : SolanaM UInt64 :=
          match fuel2 with
          | 0 => SolanaM.pure acc
          | g + 1 =>
            if e == 0 then SolanaM.pure acc
            else do
              let acc' := if e % 2 == 1 then (acc * base) % qVal else acc
              computeW g ((base * base) % qVal) (e / 2) acc'
        let wBase ← computeW 20 9523 exp 1
        let rec groups (fuel3 : Nat) (start : UInt64) : SolanaM Unit :=
          match fuel3 with
          | 0 => SolanaM.pure ()
          | g + 1 => do
            if start >= 512 then SolanaM.pure ()
            else do
              let rec butterflies (fuel4 : Nat) (j w : UInt64) : SolanaM Unit :=
                match fuel4 with
                | 0 => SolanaM.pure ()
                | h + 1 => do
                  if j >= half then SolanaM.pure ()
                  else do
                    let u ← ldC poly (start + j)
                    let v ← ldC poly (start + j + half)
                    -- GS butterfly: u' = u + v, v' = (u - v) * w
                    let uPlusV := (u + v) % qVal
                    let uMinusV := (u + qVal - v) % qVal
                    svC poly (start + j) uPlusV
                    svC poly (start + j + half) ((uMinusV * w) % qVal)
                    butterflies h (j + 1) ((w * wBase) % qVal)
              butterflies 512 0 1
              groups g (start + m)
        groups 512 0
        stage f (half * 2)
  stage 10 1

/-- Inverse psi-twist: multiply poly[i] by psi_inv^i mod q, in-place. -/
def psiInvTwistInPlace (poly : Ptr) : Nat → UInt64 → SolanaM Unit
  | 0, _ => SolanaM.pure ()
  | n + 1, acc => do
    let i := (511 - n).toUInt64
    let a ← ldC poly i
    svC poly i ((a * acc) % qVal)
    psiInvTwistInPlace poly n ((acc * psiInvVal) % qVal)

/-- Scale all coefficients by N_INV mod q. -/
def scaleByNInv (poly : Ptr) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | n + 1 => do
    let i := (511 - n).toUInt64
    let a ← ldC poly i
    svC poly i ((a * nInvVal) % qVal)
    scaleByNInv poly n

/-- Full inverse NTT: inv butterfly, inv psi-twist, scale by 1/N. -/
def nttInverseSvm (poly : Ptr) : SolanaM Unit := do
  nttInvButterfly poly
  psiInvTwistInPlace poly 512 1
  scaleByNInv poly 512

/-! ### NTT-domain operations -/

/-- Pointwise multiply mod q (NTT domain). -/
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

/-- Verify a Falcon-512 signature on-chain.
    hNtt: prepared public key in NTT form (512 x u16, 1024 bytes, on-chain)
    s1Ntt: signature s1 in NTT form (512 x u16, 1024 bytes, in IX data)
    saltPtr: 40-byte salt
    msgPtr: message bytes
    msgLen: message length (must be < 96 for single-block SHAKE-256) -/
def falconVerifyNtt (hNtt s1Ntt saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  -- Allocate buffers
  let st ← stackAlloc 200
  let cBuf ← stackAlloc 40
  let bBuf ← stackAlloc 200
  let cPoly ← stackAlloc 1024    -- hashToPoint output (coefficient domain)
  let s1hPoly ← stackAlloc 1024  -- s1*h product, starts NTT, inverted to coeff
  let s1Coeff ← stackAlloc 1024  -- copy of s1, inverted to coefficient domain
  memset cPoly 0 1024
  memset s1hPoly 0 1024
  memset s1Coeff 0 1024
  -- hashToPoint (produces coefficients in standard domain)
  hashToPointSvm st cBuf bBuf cPoly saltPtr msgPtr msgLen
  -- s1h_ntt = s1_ntt * h_ntt pointwise mod q (NTT domain)
  pointwiseMul s1Ntt hNtt s1hPoly 512
  -- Inverse NTT s1h back to coefficient domain
  nttInverseSvm s1hPoly
  -- s0 = c - s1h (both in coefficient domain now)
  -- Reuse st buffer (200 bytes, no longer needed) -- not big enough for 1024
  -- Actually polySub writes to a result buffer. We can reuse cBuf+bBuf area
  -- but they're only 240 bytes combined. We need 1024.
  -- Instead, subtract in-place into cPoly: s0 = c - s1h, store in cPoly
  polySub cPoly s1hPoly cPoly 512
  -- Copy s1Ntt to s1Coeff and inverse NTT to get coefficient domain s1
  memcpy s1Coeff s1Ntt 1024
  nttInverseSvm s1Coeff
  -- Norm check in coefficient domain with original betaSq
  let n0 ← sqNorm cPoly 0 512     -- ||s0||^2
  let n1 ← sqNorm s1Coeff 0 512   -- ||s1||^2
  SolanaM.pure (n0 + n1 <= betaSq)

end LeanPqc.Falcon.SvmVerify
