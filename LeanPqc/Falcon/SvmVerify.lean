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
import LeanPqc.Falcon.NttRoots

open LeanSVM
open LeanPqc.Hash.KeccakSvm
open LeanPqc.Falcon.NttRoots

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

/-! ### Falcon 3-phase iterative NTT -/

/-- Deinterleave one group: even/odd split in-place using tmp buffer.
    Operates on poly[offset .. offset+len-1]. -/
def deinterleaveGroup (poly tmp : Ptr) (offset len : UInt64) : SolanaM Unit := do
  let half := len / 2
  memcpy tmp (poly + offset * 2) (len * 2)
  let rec loop (fuel : Nat) (i : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if i >= half then SolanaM.pure ()
      else do
        let e ← ldC tmp (i * 2)
        let o ← ldC tmp (i * 2 + 1)
        svC poly (offset + i) e
        svC poly (offset + half + i) o
        loop f (i + 1)
  loop 512 0

/-- Phase 1: Top-down deinterleave. Level k: 2^k groups of size 512/2^k.
    9 levels for N=512 (but we stop at len=2 since base case handles that). -/
def nttDeinterleavePhase (poly tmp : Ptr) : SolanaM Unit := do
  -- Level 0: 1 group of 512
  deinterleaveGroup poly tmp 0 512
  -- Level 1: 2 groups of 256
  let rec level (fuel : Nat) (numGroups groupSize : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if groupSize < 4 then SolanaM.pure ()  -- stop before pairs
      else do
        let rec groups (gfuel : Nat) (g : UInt64) : SolanaM Unit :=
          match gfuel with
          | 0 => SolanaM.pure ()
          | gf + 1 => do
            if g >= numGroups then SolanaM.pure ()
            else do
              deinterleaveGroup poly tmp (g * groupSize) groupSize
              groups gf (g + 1)
        groups 512 0
        level f (numGroups * 2) (groupSize / 2)
  level 8 2 256

/-- Phase 2: Base case butterflies. 256 pairs with sqr1=1479. -/
def nttBaseCasePhase (poly : Ptr) : SolanaM Unit := do
  let rec loop (fuel : Nat) (j : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if j >= 512 then SolanaM.pure ()
      else do
        let a ← ldC poly j
        let b ← ldC poly (j + 1)
        let bw := (b * 1479) % qVal
        svC poly j ((a + bw) % qVal)
        svC poly (j + 1) ((a + qVal - bw) % qVal)
        loop f (j + 2)
  loop 256 0

/-- Merge one group of size `len` using forward roots. -/
def mergeGroup (poly : Ptr) (offset len : UInt64) (tmp : Ptr) : SolanaM Unit := do
  let half := len / 2
  -- Read even/odd halves, apply twiddles, write interleaved
  memcpy tmp (poly + offset * 2) (len * 2)
  let rec loop (fuel : Nat) (i : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if i >= half then SolanaM.pure ()
      else do
        let w := getFwdRoot len i
        let e ← ldC tmp i
        let o ← ldC tmp (half + i)
        let ow := (o * w) % qVal
        svC poly (offset + i * 2) ((e + ow) % qVal)
        svC poly (offset + i * 2 + 1) ((e + qVal - ow) % qVal)
        loop f (i + 1)
  loop 512 0

/-- Phase 3: Bottom-up merge. Level k: 2^(8-k) groups of size 2^(k+2).
    8 levels: group sizes 4, 8, 16, ..., 512. -/
def nttMergePhase (poly tmp : Ptr) : SolanaM Unit := do
  let rec level (fuel : Nat) (numGroups groupSize : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if groupSize > 512 then SolanaM.pure ()
      else do
        let rec groups (gfuel : Nat) (g : UInt64) : SolanaM Unit :=
          match gfuel with
          | 0 => SolanaM.pure ()
          | gf + 1 => do
            if g >= numGroups then SolanaM.pure ()
            else do
              mergeGroup poly (g * groupSize) groupSize tmp
              groups gf (g + 1)
        groups 512 0
        level f (numGroups / 2) (groupSize * 2)
  level 9 128 4

/-- Full forward NTT: deinterleave, base case, merge. -/
def nttForwardSvm (poly tmp : Ptr) : SolanaM Unit := do
  nttDeinterleavePhase poly tmp
  nttBaseCasePhase poly
  nttMergePhase poly tmp

/-- Split one group in NTT domain using inverse roots. -/
def splitGroup (poly : Ptr) (offset len : UInt64) (tmp : Ptr) : SolanaM Unit := do
  let half := len / 2
  memcpy tmp (poly + offset * 2) (len * 2)
  let rec loop (fuel : Nat) (i : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if i >= half then SolanaM.pure ()
      else do
        let w := getInvRoot len i
        let a ← ldC tmp (i * 2)
        let b ← ldC tmp (i * 2 + 1)
        svC poly (offset + i) ((6145 * ((a + b) % qVal)) % qVal)
        svC poly (offset + half + i) ((6145 * (((a + qVal - b) % qVal) * w) % qVal) % qVal)
        loop f (i + 1)
  loop 512 0

/-- Inverse NTT phase 1: Top-down split (reverse of merge). -/
def inttSplitPhase (poly tmp : Ptr) : SolanaM Unit := do
  -- Split from large to small: 512, 256, ..., 4
  let rec level (fuel : Nat) (numGroups groupSize : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if groupSize < 4 then SolanaM.pure ()
      else do
        let rec groups (gfuel : Nat) (g : UInt64) : SolanaM Unit :=
          match gfuel with
          | 0 => SolanaM.pure ()
          | gf + 1 => do
            if g >= numGroups then SolanaM.pure ()
            else do
              splitGroup poly (g * groupSize) groupSize tmp
              groups gf (g + 1)
        groups 512 0
        level f (numGroups * 2) (groupSize / 2)
  level 9 1 512

/-- Inverse NTT phase 2: Base case inverse butterflies with inv(sqr1)=10810. -/
def inttBaseCasePhase (poly : Ptr) : SolanaM Unit := do
  let rec loop (fuel : Nat) (j : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if j >= 512 then SolanaM.pure ()
      else do
        let a ← ldC poly j
        let b ← ldC poly (j + 1)
        svC poly j ((6145 * ((a + b) % qVal)) % qVal)
        svC poly (j + 1) ((6145 * (((a + qVal - b) % qVal) * 10810) % qVal) % qVal)
        loop f (j + 2)
  loop 256 0

/-- Interleave one group: reverse of deinterleave. -/
def interleaveGroup (poly tmp : Ptr) (offset len : UInt64) : SolanaM Unit := do
  let half := len / 2
  memcpy tmp (poly + offset * 2) (len * 2)
  let rec loop (fuel : Nat) (i : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if i >= half then SolanaM.pure ()
      else do
        let e ← ldC tmp i
        let o ← ldC tmp (half + i)
        svC poly (offset + i * 2) e
        svC poly (offset + i * 2 + 1) o
        loop f (i + 1)
  loop 512 0

/-- Inverse NTT phase 3: Bottom-up interleave. -/
def inttInterleavePhase (poly tmp : Ptr) : SolanaM Unit := do
  let rec level (fuel : Nat) (numGroups groupSize : UInt64) : SolanaM Unit :=
    match fuel with
    | 0 => SolanaM.pure ()
    | f + 1 => do
      if groupSize > 512 then SolanaM.pure ()
      else do
        let rec groups (gfuel : Nat) (g : UInt64) : SolanaM Unit :=
          match gfuel with
          | 0 => SolanaM.pure ()
          | gf + 1 => do
            if g >= numGroups then SolanaM.pure ()
            else do
              interleaveGroup poly tmp (g * groupSize) groupSize
              groups gf (g + 1)
        groups 512 0
        level f (numGroups / 2) (groupSize * 2)
  level 8 128 4

/-- Full inverse NTT: split, base case, interleave. -/
def nttInverseSvm (poly tmp : Ptr) : SolanaM Unit := do
  inttSplitPhase poly tmp
  inttBaseCasePhase poly
  inttInterleavePhase poly tmp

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

/-- Verify a Falcon-512 signature on-chain.
    hNtt: prepared public key in NTT form (512 x u16, 1024 bytes, on-chain)
    s1Ntt: signature s1 in NTT form (512 x u16, 1024 bytes, in IX data)
    saltPtr: 40-byte salt, msgPtr: message, msgLen: msg length (<96) -/
def falconVerifyNtt (hNtt s1Ntt saltPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  let st ← stackAlloc 200
  let cBuf ← stackAlloc 40
  let bBuf ← stackAlloc 200
  let cPoly ← stackAlloc 1024
  let s1hPoly ← stackAlloc 1024
  let nttTmp ← stackAlloc 1024
  memset cPoly 0 1024
  memset s1hPoly 0 1024
  -- hashToPoint -> c (coefficient domain)
  hashToPointSvm st cBuf bBuf cPoly saltPtr msgPtr msgLen
  -- Forward NTT c
  nttForwardSvm cPoly nttTmp
  -- s1h_ntt = s1_ntt * h_ntt (pointwise, NTT domain)
  pointwiseMul s1Ntt hNtt s1hPoly 512
  -- Inverse NTT s1h -> coefficient domain
  nttInverseSvm s1hPoly nttTmp
  -- Inverse NTT c back to coefficient domain (we NTT'd it in place)
  nttInverseSvm cPoly nttTmp
  -- s0 = c - s1h (coefficient domain)
  polySub cPoly s1hPoly cPoly 512
  -- ||s0||^2
  let n0 ← sqNorm cPoly 0 512
  -- Need ||s1||^2 in coefficient domain. Copy s1Ntt, inverse NTT.
  memcpy cPoly s1Ntt 1024
  nttInverseSvm cPoly nttTmp
  let n1 ← sqNorm cPoly 0 512
  SolanaM.pure (n0 + n1 <= betaSq)

end LeanPqc.Falcon.SvmVerify
