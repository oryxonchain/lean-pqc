/-
  LeanPqc.Falcon.SvmVerify
  Stack-based Falcon-512 on-chain verification for lean-svm.

  Pipeline:
    1. hashToPoint: SHAKE-256 rejection sampling -> c (coefficient domain)
    2. fwdNTT(s1) -> s1_ntt (from coefficient-form s1 input)
    3. s1h_ntt = s1_ntt * h_ntt (pointwise, NTT domain)
    4. invNTT(s1h_ntt) -> s1h (coefficient domain)
    5. s0 = c - s1h
    6. norm = ||s0||^2 + ||s1||^2 <= beta^2
    (s1 norm computed directly from coefficient-form input, no second invNTT)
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

/-! ### Coefficient access (u16 in byte buffer) -/

@[inline] def ldC (p : Ptr) (i : UInt64) : SolanaM UInt64 := do
  let lo ← loadU8 p (i * 2)
  let hi ← loadU8 p (i * 2 + 1)
  SolanaM.pure (lo.toUInt64 ||| (hi.toUInt64 <<< 8))

@[inline] def svC (p : Ptr) (i : UInt64) (v : UInt64) : SolanaM Unit := do
  storeU8 p (i * 2) (v &&& 0xFF).toUInt8
  storeU8 p (i * 2 + 1) ((v >>> 8) &&& 0xFF).toUInt8

/-! ### SHAKE-256 absorb -/

def xorBytesInto (st src : Ptr) (stOff : UInt64) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | n + 1 => do
    let i := (n).toUInt64
    if stOff + i < 136 then do
      let byte ← loadU8 src i
      let laneIdx := (stOff + i) / 8
      let byteInLane := (stOff + i) % 8
      let lane ← loadU64 st (laneIdx * 8)
      let mask := byte.toUInt64 <<< (byteInLane * 8)
      storeU64 st (laneIdx * 8) (lane ^^^ mask)
    xorBytesInto st src stOff n

def absorbSingleBlock (st cBuf bBuf saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Unit := do
  memset st 0 200
  xorBytesInto st saltPtr 0 40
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
  let padPos := 40 + msgLen
  let padLane := padPos / 8
  let padByte := padPos % 8
  let lane1 ← loadU64 st (padLane * 8)
  storeU64 st (padLane * 8) (lane1 ^^^ ((0x1F : UInt64) <<< (padByte * 8)))
  let lastLane := 135 / 8
  let lastByte := 135 % 8
  let lane2 ← loadU64 st (lastLane * 8)
  storeU64 st (lastLane * 8) (lane2 ^^^ ((0x80 : UInt64) <<< (lastByte * 8)))
  keccakF1600 st cBuf bBuf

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

def hashToPointSvm (st cBuf bBuf outPoly saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Unit := do
  absorbSingleBlock st cBuf bBuf saltPtr msgPtr msgLen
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

/-! ### CT/GS butterfly NTT with if/else lookup tables -/

/-- Forward NTT: CT butterfly, len=256 down to len=1. -/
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
                    svC poly j ((a + t) % qVal)
                    svC poly (j + len) ((a + qVal - t) % qVal)
                    inner h (j + 1)
              inner 512 start
              outer g (start + len * 2) (ki + 1)
        outer 512 0 k
        level f (len / 2) (k * 2)
  level 10 256 1

/-- Inverse NTT: GS butterfly, len=1 up to len=256, then 1/N scale. -/
def nttInverseSvm (poly : Ptr) : SolanaM Unit := do
  let rec level (fuel : Nat) (len : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if len > 256 then SolanaM.pure ()
      else do
        let kBase := 512 / (len * 2)
        let rec outer (fuel2 : Nat) (start groupIdx : UInt64) : SolanaM Unit :=
          match fuel2 with
          | 0 => SolanaM.pure ()
          | g + 1 => do
            if start >= 512 then SolanaM.pure ()
            else do
              let z := invZeta (kBase + groupIdx)
              let rec inner (fuel3 : Nat) (j : UInt64) : SolanaM Unit :=
                match fuel3 with
                | 0 => SolanaM.pure ()
                | h + 1 => do
                  if j >= start + len then SolanaM.pure ()
                  else do
                    let u ← ldC poly j
                    let v ← ldC poly (j + len)
                    svC poly j ((u + v) % qVal)
                    svC poly (j + len) (((u + qVal - v) * z) % qVal)
                    inner h (j + 1)
              inner 512 start
              outer g (start + len * 2) (groupIdx + 1)
        outer 512 0 0
        level f (len * 2)
  level 10 1
  let rec scale (fuel : Nat) (i : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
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
    svC result i ((ai + qVal - bi) % qVal)
    polySub a b result n

def sqNorm (p : Ptr) (acc : UInt64) : Nat → SolanaM UInt64
  | 0 => SolanaM.pure acc
  | n + 1 => do
    let i := (511 - n).toUInt64
    let v ← ldC p i
    let centered := if v > qVal / 2 then v - qVal else v
    sqNorm p (acc + centered * centered) n

/-- Verify a Falcon-512 signature on-chain.
    hNtt: prepared public key in NTT form (512 x u16, 1024 bytes, on-chain)
    s1Coeff: signature s1 in COEFFICIENT form (512 x u16, 1024 bytes, in IX data)
    saltPtr: 40-byte salt, msgPtr: message, msgLen: length (<96)

    Optimized pipeline (one NTT instead of two):
    1. hashToPoint -> c (coefficient domain)
    2. ||s1||^2 from s1Coeff directly (no NTT needed)
    3. fwdNTT(s1) in-place
    4. s1h_ntt = s1_ntt * h_ntt (pointwise)
    5. invNTT(s1h) -> coefficient domain
    6. s0 = c - s1h
    7. ||s0||^2
    8. check ||s0||^2 + ||s1||^2 <= betaSq -/
def falconVerifyCoeff (hNtt s1Coeff saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  let st ← stackAlloc 200
  let cBuf ← stackAlloc 40
  let bBuf ← stackAlloc 200
  let cPoly ← stackAlloc 1024
  let workPoly ← stackAlloc 1024
  memset cPoly 0 1024
  -- 1. hashToPoint -> c
  hashToPointSvm st cBuf bBuf cPoly saltPtr msgPtr msgLen
  -- 2. ||s1||^2 from coefficient form (no NTT!)
  let n1 ← sqNorm s1Coeff 0 512
  -- 3. Copy s1 to work buffer and forward NTT
  memcpy workPoly s1Coeff 1024
  nttForwardSvm workPoly
  -- 4. s1h_ntt = s1_ntt * h_ntt (pointwise, in-place)
  pointwiseMul workPoly hNtt workPoly 512
  -- 5. invNTT(s1h) -> coefficient domain
  nttInverseSvm workPoly
  -- 6. s0 = c - s1h
  polySub cPoly workPoly cPoly 512
  -- 7. ||s0||^2
  let n0 ← sqNorm cPoly 0 512
  -- 8. check
  SolanaM.pure (n0 + n1 <= betaSq)

end LeanPqc.Falcon.SvmVerify
