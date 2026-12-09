/-
  LeanPqc.Falcon.SvmVerify
  Stack-based Falcon-512 on-chain verification for lean-svm.

  Optimized sBPF v3 pipeline:
    1. Fused s1 pass (64 x 4 = 256 pairs):
       checkCoeffsLtQ(s1Coeff) + ||s1||^2 + forward NTT level len=256 (z=10810) -> workPoly.
       Eliminates separate checkCoeffsLtQ, sqNorm, sol_memcpy_, and NTT level 0.
    2. hashToPointSvm144: word-aligned 144-byte SHAKE-256 absorb (zero byte loop,
       zero sol_memset_ syscall) + register-clean rejection sampling -> cPoly (fail-closed).
    3. Forward NTT levels len=128..1:
       - Compile-time constant twiddles for len=128, 64
       - 4x-packed UInt64 twiddle lookups (zetaPack4) across 4-group batches for len=32..1
       - Unrolled x4 pointer-stepped CT butterflies using 1-CU sBPF mod64
       - Zero-inner-loop specialized passes for len=2 and len=1
    4. Unrolled x4 pointer-stepped pointwiseMul: workPoly *= hNttScaled (pre-folded N_inv)
    5. Unscaled inverse NTT levels len=1..128 (zero-inner-loop len=1,2 + invZetaPack4 + x4 GS)
    6. Fused final inverse NTT level len=256 (z=1479) + s0 = c - s1h + ||s0||^2 accumulation
    7. Final norm check: n0 <= betaSq && n0 + n1 <= betaSq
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
def badNormSentinel : UInt64 := 0xFFFFFFFFFFFFFFFF

/-! ### Termination helper for UInt64 countdown loops -/

private theorem u64_sub_one_lt {x : UInt64} (h : (x == 0) = false) : (x - 1).toNat < x.toNat := by
  have hx : x.toNat ≠ 0 := by
    intro h0
    have : x = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp [this] at h
  have hle : (1 : UInt64) ≤ x := by
    change 1 ≤ x.toNat
    omega
  rw [UInt64.toNat_sub_of_le _ _ hle]
  change x.toNat - 1 < x.toNat
  omega

/-! ### Inline single-butterfly & centered-square primitives -/

@[inline] def centerSq (v : UInt64) : UInt64 :=
  let c := if v > 6144 then v - qVal else v
  c * c

/-- Single CT forward butterfly at byte offset `off` from `pA` and `pB` with twiddle `z`.
    Uses 1-CU sBPF `mod64` so VRange proves `< 12289 <= 65535` (no extra `& 0xFFFF`). -/
@[inline] def fwdBflyAt (pA pB : Ptr) (off z : UInt64) : SolanaM Unit := do
  let a ← loadU16 pA off
  let b ← loadU16 pB off
  let au := a.toUInt64
  let t := (b.toUInt64 * z) % qVal
  storeU16 pA off ((au + t) % qVal).toUInt16
  storeU16 pB off ((au + qVal - t) % qVal).toUInt16

/-- Single GS inverse butterfly at byte offset `off` from `pA` and `pB` with twiddle `z`. -/
@[inline] def invBflyAt (pA pB : Ptr) (off z : UInt64) : SolanaM Unit := do
  let u ← loadU16 pA off
  let v ← loadU16 pB off
  let uu := u.toUInt64
  let vu := v.toUInt64
  storeU16 pA off ((uu + vu) % qVal).toUInt16
  storeU16 pB off (((uu + qVal - vu) * z) % qVal).toUInt16

/-! ### Canonical coefficient check (unrolled x4, pointer-stepped) -/

def checkCoeffsLtQ4 (p : Ptr) (rem4 : UInt64) : SolanaM Bool :=
  if h : rem4 == 0 then SolanaM.pure true
  else do
    let v0 ← loadU16 p 0
    let v1 ← loadU16 p 2
    let v2 ← loadU16 p 4
    let v3 ← loadU16 p 6
    if v0.toUInt64 >= qVal || v1.toUInt64 >= qVal || v2.toUInt64 >= qVal || v3.toUInt64 >= qVal then
      SolanaM.pure false
    else
      checkCoeffsLtQ4 (p + 8) (rem4 - 1)
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Verify all 512 u16 LE coefficients at `p` are strictly less than q = 12289. -/
@[inline] def checkCoeffsLtQ (p : Ptr) (_n : Nat := 512) : SolanaM Bool :=
  checkCoeffsLtQ4 p 128

/-! ### Word-aligned SHAKE-256 (144-byte domain-separated message) & rejection sampling -/

@[inline] private def xorLane (st : Ptr) (stOff : UInt64) (src : Ptr) (srcOff : UInt64) : SolanaM Unit := do
  let cur ← loadU64 st stOff
  let w ← loadU64 src srcOff
  storeU64 st stOff (cur ^^^ w)

/-- Absorb 40-byte salt + 144-byte message into Keccak state using aligned u64 lane writes.
    Block 0 (136 B): salt[0..39] (lanes 0..4) || msg[0..95] (lanes 5..16), capacity lanes 17..24 = 0.
    Block 1 (48 B):  msg[96..143] (lanes 0..5), FIPS 202 SHAKE padding 0x1F at byte 48 (lane 6)
                     and 0x80 at byte 135 (lane 16 MSB). -/
def absorbShake256_144 (st cBuf bBuf saltPtr msgPtr : Ptr) : SolanaM Unit := do
  -- Block 0: salt (5 lanes) + first 96 bytes of msg (12 lanes) + zero capacity (8 lanes)
  let w0  ← loadU64 saltPtr 0;  storeU64 st 0   w0
  let w1  ← loadU64 saltPtr 8;  storeU64 st 8   w1
  let w2  ← loadU64 saltPtr 16; storeU64 st 16  w2
  let w3  ← loadU64 saltPtr 24; storeU64 st 24  w3
  let w4  ← loadU64 saltPtr 32; storeU64 st 32  w4
  let m0  ← loadU64 msgPtr 0;   storeU64 st 40  m0
  let m1  ← loadU64 msgPtr 8;   storeU64 st 48  m1
  let m2  ← loadU64 msgPtr 16;  storeU64 st 56  m2
  let m3  ← loadU64 msgPtr 24;  storeU64 st 64  m3
  let m4  ← loadU64 msgPtr 32;  storeU64 st 72  m4
  let m5  ← loadU64 msgPtr 40;  storeU64 st 80  m5
  let m6  ← loadU64 msgPtr 48;  storeU64 st 88  m6
  let m7  ← loadU64 msgPtr 56;  storeU64 st 96  m7
  let m8  ← loadU64 msgPtr 64;  storeU64 st 104 m8
  let m9  ← loadU64 msgPtr 72;  storeU64 st 112 m9
  let m10 ← loadU64 msgPtr 80;  storeU64 st 120 m10
  let m11 ← loadU64 msgPtr 88;  storeU64 st 128 m11
  storeU64 st 136 0; storeU64 st 144 0; storeU64 st 152 0; storeU64 st 160 0
  storeU64 st 168 0; storeU64 st 176 0; storeU64 st 184 0; storeU64 st 192 0
  keccakF1600 st cBuf bBuf
  -- Block 1: remaining 48 bytes of msg (6 lanes) + FIPS 202 0x1F..0x80 padding
  xorLane st 0  msgPtr 96
  xorLane st 8  msgPtr 104
  xorLane st 16 msgPtr 112
  xorLane st 24 msgPtr 120
  xorLane st 32 msgPtr 128
  xorLane st 40 msgPtr 136
  let l6 ← loadU64 st 48
  storeU64 st 48 (l6 ^^^ 0x1F)
  let l16 ← loadU64 st 128
  storeU64 st 128 (l16 ^^^ 0x8000000000000000)
  keccakF1600 st cBuf bBuf

/-- Sample up to `rem` big-endian u16 values from one 136-byte SHAKE-256 rate block into `outPtr..outEnd`.
    4 register arguments -> zero stack spills. -/
def sampleRateBlock (srcPtr outPtr outEnd : Ptr) (rem : UInt64) : SolanaM Ptr :=
  if h : rem == 0 then SolanaM.pure outPtr
  else if outPtr >= outEnd then SolanaM.pure outPtr
  else do
    let v ← loadU16 srcPtr 0
    let vu := v.toUInt64
    let t := ((vu &&& 0xFF) <<< 8) ||| (vu >>> 8)
    if t < rejectBound then do
      storeU16 outPtr 0 (t % qVal).toUInt16
      sampleRateBlock (srcPtr + 2) (outPtr + 2) outEnd (rem - 1)
    else
      sampleRateBlock (srcPtr + 2) outPtr outEnd (rem - 1)
termination_by rem.toNat
decreasing_by all_goals exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Squeeze rate blocks until all 512 coefficients are sampled (fail-closed if `remBlocks` exhausted). -/
def sampleBlocks (st cBuf bBuf outPtr outEnd : Ptr) (remBlocks : UInt64) : SolanaM Bool :=
  if h : remBlocks == 0 then SolanaM.pure (outPtr >= outEnd)
  else do
    let nextOut ← sampleRateBlock st outPtr outEnd 68
    if nextOut >= outEnd then SolanaM.pure true
    else do
      keccakF1600 st cBuf bBuf
      sampleBlocks st cBuf bBuf nextOut outEnd (remBlocks - 1)
termination_by remBlocks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- SHAKE-256 hash-to-point for a fixed 144-byte message (FalconRegistry domain-separated message). -/
def hashToPointSvm144 (st cBuf bBuf outPoly saltPtr msgPtr : Ptr) : SolanaM Bool := do
  absorbShake256_144 st cBuf bBuf saltPtr msgPtr
  sampleBlocks st cBuf bBuf outPoly (outPoly + 1024) 64

/-! ### Unrolled x4 NTT kernels (pointer-stepped, 4-group packed twiddle lookups) -/

/-- Unrolled x4 forward CT butterfly inner loop (`rem4 = len / 4`). 4 reg args -> 0 spills. -/
def fwdButterflies4 (pA pB : Ptr) (z rem4 : UInt64) : SolanaM Unit :=
  if h : rem4 == 0 then SolanaM.pure ()
  else do
    fwdBflyAt pA pB 0 z
    fwdBflyAt pA pB 2 z
    fwdBflyAt pA pB 4 z
    fwdBflyAt pA pB 6 z
    fwdButterflies4 (pA + 8) (pB + 8) z (rem4 - 1)
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- 4-group batched outer loop for forward NTT levels len = 32, 16, 8, 4.
    Fetches 4 consecutive twiddle factors per `zetaPack4` call. -/
def fwdOuterPack4 (p : Ptr) (halfBytes packIdx remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let pack := zetaPack4 packIdx
    let rem4 := halfBytes >>> 3
    let step := halfBytes <<< 1
    fwdButterflies4 p (p + halfBytes) (pack &&& 0xFFFF) rem4
    let p1 := p + step
    fwdButterflies4 p1 (p1 + halfBytes) ((pack >>> 16) &&& 0xFFFF) rem4
    let p2 := p1 + step
    fwdButterflies4 p2 (p2 + halfBytes) ((pack >>> 32) &&& 0xFFFF) rem4
    let p3 := p2 + step
    fwdButterflies4 p3 (p3 + halfBytes) (pack >>> 48) rem4
    fwdOuterPack4 (p3 + step) halfBytes (packIdx + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Specialized zero-inner-loop forward NTT level len = 2 (32 packed calls x 4 groups x 2 butterflies). -/
def fwdLevel2Pack4 (p : Ptr) (packIdx remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let pack := zetaPack4 packIdx
    let z0 := pack &&& 0xFFFF
    fwdBflyAt p (p + 4) 0 z0
    fwdBflyAt p (p + 4) 2 z0
    let z1 := (pack >>> 16) &&& 0xFFFF
    fwdBflyAt p (p + 4) 8 z1
    fwdBflyAt p (p + 4) 10 z1
    let z2 := (pack >>> 32) &&& 0xFFFF
    fwdBflyAt p (p + 4) 16 z2
    fwdBflyAt p (p + 4) 18 z2
    let z3 := pack >>> 48
    fwdBflyAt p (p + 4) 24 z3
    fwdBflyAt p (p + 4) 26 z3
    fwdLevel2Pack4 (p + 32) (packIdx + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Specialized zero-inner-loop forward NTT level len = 1 (64 packed calls x 4 butterflies). -/
def fwdLevel1Pack4 (p : Ptr) (packIdx remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let pack := zetaPack4 packIdx
    fwdBflyAt p (p + 2) 0  (pack &&& 0xFFFF)
    fwdBflyAt p (p + 2) 4  ((pack >>> 16) &&& 0xFFFF)
    fwdBflyAt p (p + 2) 8  ((pack >>> 32) &&& 0xFFFF)
    fwdBflyAt p (p + 2) 12 (pack >>> 48)
    fwdLevel1Pack4 (p + 16) (packIdx + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Fused Pass 1: validate s1 coefficients < q, accumulate ||s1||^2, and apply forward NTT level len=256
    (z = ZETAS[1] = 10810) directly from `s1Ptr` into `workPtr` (eliminates checkCoeffsLtQ + sqNorm + memcpy).
    Returns `badNormSentinel` (> betaSq) immediately if any coefficient >= q. -/
@[inline] private def fusedS1Pair (s1Ptr workPtr : Ptr) (off acc : UInt64) : SolanaM UInt64 := do
  let a ← loadU16 s1Ptr off
  let b ← loadU16 s1Ptr (off + 512)
  let au := a.toUInt64
  let bu := b.toUInt64
  if au >= qVal || bu >= qVal then SolanaM.pure badNormSentinel
  else do
    let t := (bu * 10810) % qVal
    storeU16 workPtr off ((au + t) % qVal).toUInt16
    storeU16 workPtr (off + 512) ((au + qVal - t) % qVal).toUInt16
    SolanaM.pure (acc + centerSq au + centerSq bu)

def fusedS1CheckNormFwd256 (s1Ptr workPtr : Ptr) (rem4 acc : UInt64) : SolanaM UInt64 :=
  if h : rem4 == 0 then SolanaM.pure acc
  else do
    let acc1 ← fusedS1Pair s1Ptr workPtr 0 acc
    if acc1 == badNormSentinel then SolanaM.pure badNormSentinel
    else do
      let acc2 ← fusedS1Pair s1Ptr workPtr 2 acc1
      if acc2 == badNormSentinel then SolanaM.pure badNormSentinel
      else do
        let acc3 ← fusedS1Pair s1Ptr workPtr 4 acc2
        if acc3 == badNormSentinel then SolanaM.pure badNormSentinel
        else do
          let acc4 ← fusedS1Pair s1Ptr workPtr 6 acc3
          if acc4 == badNormSentinel then SolanaM.pure badNormSentinel
          else
            fusedS1CheckNormFwd256 (s1Ptr + 8) (workPtr + 8) (rem4 - 1) acc4
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Remaining forward NTT levels len = 128 down to len = 1 (after fused level 256). -/
def nttForwardFrom128 (poly : Ptr) : SolanaM Unit := do
  -- len = 128: k = 2, 3 (compile-time constants)
  fwdButterflies4 poly         (poly + 256) 7143 32
  fwdButterflies4 (poly + 512) (poly + 768) 4043 32
  -- len = 64: k = 4..7 (compile-time constants)
  fwdButterflies4 poly         (poly + 128) 10984 16
  fwdButterflies4 (poly + 256) (poly + 384) 722   16
  fwdButterflies4 (poly + 512) (poly + 640) 5736  16
  fwdButterflies4 (poly + 768) (poly + 896) 8155  16
  -- len = 32, 16, 8, 4: 4-group packed twiddles
  fwdOuterPack4 poly 64 2  2
  fwdOuterPack4 poly 32 4  4
  fwdOuterPack4 poly 16 8  8
  fwdOuterPack4 poly 8  16 16
  -- len = 2 and len = 1: specialized zero-inner-loop packed kernels
  fwdLevel2Pack4 poly 32 32
  fwdLevel1Pack4 poly 64 64

/-- Full forward NTT (len = 256..1) in-place on `poly`. -/
def nttForwardSvm (poly : Ptr) : SolanaM Unit := do
  fwdButterflies4 poly (poly + 512) 10810 64
  nttForwardFrom128 poly

/-! ### Unrolled x4 pointwise multiply & inverse NTT kernels -/

@[inline] private def pwMulAt (a b : Ptr) (off : UInt64) : SolanaM Unit := do
  let ai ← loadU16 a off
  let bi ← loadU16 b off
  storeU16 a off ((ai.toUInt64 * bi.toUInt64) % qVal).toUInt16

/-- In-place pointwise multiplication `a[i] = (a[i] * b[i]) % q`, unrolled x4 (128 iters). -/
def pointwiseMulInPlace4 (a b : Ptr) (rem4 : UInt64) : SolanaM Unit :=
  if h : rem4 == 0 then SolanaM.pure ()
  else do
    pwMulAt a b 0
    pwMulAt a b 2
    pwMulAt a b 4
    pwMulAt a b 6
    pointwiseMulInPlace4 (a + 8) (b + 8) (rem4 - 1)
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Unrolled x4 inverse GS butterfly inner loop (`rem4 = len / 4`). 4 reg args -> 0 spills. -/
def invButterflies4 (pA pB : Ptr) (z rem4 : UInt64) : SolanaM Unit :=
  if h : rem4 == 0 then SolanaM.pure ()
  else do
    invBflyAt pA pB 0 z
    invBflyAt pA pB 2 z
    invBflyAt pA pB 4 z
    invBflyAt pA pB 6 z
    invButterflies4 (pA + 8) (pB + 8) z (rem4 - 1)
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Specialized zero-inner-loop inverse NTT level len = 1 (64 packed calls x 4 butterflies). -/
def invLevel1Pack4 (p : Ptr) (packIdx remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let pack := invZetaPack4 packIdx
    invBflyAt p (p + 2) 0  (pack &&& 0xFFFF)
    invBflyAt p (p + 2) 4  ((pack >>> 16) &&& 0xFFFF)
    invBflyAt p (p + 2) 8  ((pack >>> 32) &&& 0xFFFF)
    invBflyAt p (p + 2) 12 (pack >>> 48)
    invLevel1Pack4 (p + 16) (packIdx + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Specialized zero-inner-loop inverse NTT level len = 2 (32 packed calls x 4 groups x 2 butterflies). -/
def invLevel2Pack4 (p : Ptr) (packIdx remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let pack := invZetaPack4 packIdx
    let z0 := pack &&& 0xFFFF
    invBflyAt p (p + 4) 0 z0
    invBflyAt p (p + 4) 2 z0
    let z1 := (pack >>> 16) &&& 0xFFFF
    invBflyAt p (p + 4) 8 z1
    invBflyAt p (p + 4) 10 z1
    let z2 := (pack >>> 32) &&& 0xFFFF
    invBflyAt p (p + 4) 16 z2
    invBflyAt p (p + 4) 18 z2
    let z3 := pack >>> 48
    invBflyAt p (p + 4) 24 z3
    invBflyAt p (p + 4) 26 z3
    invLevel2Pack4 (p + 32) (packIdx + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- 4-group batched outer loop for inverse NTT levels len = 4, 8, 16, 32. -/
def invOuterPack4 (p : Ptr) (halfBytes packIdx remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let pack := invZetaPack4 packIdx
    let rem4 := halfBytes >>> 3
    let step := halfBytes <<< 1
    invButterflies4 p (p + halfBytes) (pack &&& 0xFFFF) rem4
    let p1 := p + step
    invButterflies4 p1 (p1 + halfBytes) ((pack >>> 16) &&& 0xFFFF) rem4
    let p2 := p1 + step
    invButterflies4 p2 (p2 + halfBytes) ((pack >>> 32) &&& 0xFFFF) rem4
    let p3 := p2 + step
    invButterflies4 p3 (p3 + halfBytes) (pack >>> 48) rem4
    invOuterPack4 (p3 + step) halfBytes (packIdx + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Unscaled inverse NTT levels len = 1 up to len = 128 (level 256 fused into subSqNorm). -/
def nttInverseTo128 (poly : Ptr) : SolanaM Unit := do
  -- len = 1 and len = 2: specialized zero-inner-loop packed kernels
  invLevel1Pack4 poly 64 64
  invLevel2Pack4 poly 32 32
  -- len = 4, 8, 16, 32: 4-group packed twiddles
  invOuterPack4 poly 8  16 16
  invOuterPack4 poly 16 8  8
  invOuterPack4 poly 32 4  4
  invOuterPack4 poly 64 2  2
  -- len = 64: k = 4..7 (compile-time constants)
  invButterflies4 poly         (poly + 128) 4134  16
  invButterflies4 (poly + 256) (poly + 384) 6553  16
  invButterflies4 (poly + 512) (poly + 640) 11567 16
  invButterflies4 (poly + 768) (poly + 896) 1305  16
  -- len = 128: k = 2, 3 (compile-time constants)
  invButterflies4 poly         (poly + 256) 8246 32
  invButterflies4 (poly + 512) (poly + 768) 5146 32

/-- Fused final inverse NTT level len = 256 (z = INV_ZETAS[1] = 1479) + s0 = c - s1h + ||s0||^2.
    Eliminates 512 stack stores + 512 stack loads. -/
@[inline] private def fusedInv256Pair (cPtr workPtr : Ptr) (off acc : UInt64) : SolanaM UInt64 := do
  let u ← loadU16 workPtr off
  let v ← loadU16 workPtr (off + 512)
  let c0 ← loadU16 cPtr off
  let c1 ← loadU16 cPtr (off + 512)
  let uu := u.toUInt64
  let vu := v.toUInt64
  let s1h0 := (uu + vu) % qVal
  let s1h1 := ((uu + qVal - vu) * 1479) % qVal
  let s0_0 := (c0.toUInt64 + qVal - s1h0) % qVal
  let s0_1 := (c1.toUInt64 + qVal - s1h1) % qVal
  SolanaM.pure (acc + centerSq s0_0 + centerSq s0_1)

def fusedInv256SubSqNorm (cPtr workPtr : Ptr) (rem4 acc : UInt64) : SolanaM UInt64 :=
  if h : rem4 == 0 then SolanaM.pure acc
  else do
    let acc1 ← fusedInv256Pair cPtr workPtr 0 acc
    let acc2 ← fusedInv256Pair cPtr workPtr 2 acc1
    let acc3 ← fusedInv256Pair cPtr workPtr 4 acc2
    let acc4 ← fusedInv256Pair cPtr workPtr 6 acc3
    fusedInv256SubSqNorm (cPtr + 8) (workPtr + 8) (rem4 - 1) acc4
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-! ### Top-level Falcon-512 verifier (144-byte domain-separated message) -/

/-- Verify a Falcon-512 signature on-chain over a 144-byte message.
    hNttScaled: prepared public key NTT(h) * N_inv mod q (512 x u16 LE, each < q)
    s1Coeff: signature s1 in coefficient form (512 x u16 LE, each < q)
    saltPtr: 40-byte salt, msgPtr: 144-byte message -/
def falconVerifyCoeff144 (hNttScaled s1Coeff saltPtr msgPtr : Ptr) : SolanaM Bool := do
  let workPoly ← stackAlloc 1024
  -- 1. Fused: reject non-canonical s1 (>= q), compute ||s1||^2, and apply forward NTT level 256
  let n1 ← fusedS1CheckNormFwd256 s1Coeff workPoly 64 0
  if n1 > betaSq then SolanaM.pure false
  else do
    let st ← stackAlloc 200
    let cBuf ← stackAlloc 40
    let bBuf ← stackAlloc 200
    let cPoly ← stackAlloc 1024
    -- 2. hashToPoint -> cPoly (word-aligned 144-byte SHAKE-256, fail-closed)
    let htpOk ← hashToPointSvm144 st cBuf bBuf cPoly saltPtr msgPtr
    if !htpOk then SolanaM.pure false
    else do
      -- 3. Remaining forward NTT levels len = 128..1
      nttForwardFrom128 workPoly
      -- 4. s1h_ntt = s1_ntt * (h_ntt * N_inv)
      pointwiseMulInPlace4 workPoly hNttScaled 128
      -- 5. Unscaled inverse NTT levels len = 1..128
      nttInverseTo128 workPoly
      -- 6. Fused inverse NTT level 256 + s0 = c - s1h + ||s0||^2
      let n0 ← fusedInv256SubSqNorm cPoly workPoly 64 0
      -- 7. Check total squared norm <= betaSq
      SolanaM.pure (n0 <= betaSq && n0 + n1 <= betaSq)

/-! ### On-chain FIPS 206 Golomb-Rice Decompression (Falcon-512, k = 7, MSB-first) -/

/-- Verify all remaining unread bytes in `[srcPtr, srcPtr + remBytes)` are zero. -/
def checkZeroTrailingBytes (srcPtr : Ptr) (remBytes : UInt64) : SolanaM Bool :=
  if h : remBytes == 0 then SolanaM.pure true
  else do
    let b ← loadU8 srcPtr 0
    if b != 0 then SolanaM.pure false
    else checkZeroTrailingBytes (srcPtr + 1) (remBytes - 1)
termination_by remBytes.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Read unary high bits (count of 0 bits terminated by a 1 bit) from a byte-buffered MSB bitstream.
    Returns `(high, nextSrcPtr, nextRemBytes, nextAcc, nextAccLen)` packed into state buffer `bsPtr`:
      bsPtr[0]  = srcPtr
      bsPtr[8]  = remBytes
      bsPtr[16] = acc
      bsPtr[24] = accLen
    Returns `badNormSentinel` if truncated or if `high > 47` (`48 * 128 = 6144 > max valid |s1[i]|`). -/
def readUnaryHigh (bsPtr : Ptr) (high remFuel : UInt64) : SolanaM UInt64 :=
  if h : remFuel == 0 then SolanaM.pure badNormSentinel
  else do
    let accLen ← loadU64 bsPtr 24
    if accLen == 0 then do
      let remBytes ← loadU64 bsPtr 8
      if remBytes == 0 then SolanaM.pure badNormSentinel
      else do
        let srcPtr ← loadU64 bsPtr 0
        let b ← loadU8 srcPtr 0
        storeU64 bsPtr 0 (srcPtr + 1)
        storeU64 bsPtr 8 (remBytes - 1)
        let acc := b.toUInt64
        let newLen : UInt64 := 7
        storeU64 bsPtr 16 acc
        storeU64 bsPtr 24 newLen
        if ((acc >>> newLen) &&& 1) == 1 then
          SolanaM.pure high
        else
          readUnaryHigh bsPtr (high + 1) (remFuel - 1)
    else do
      let acc ← loadU64 bsPtr 16
      let newLen := accLen - 1
      storeU64 bsPtr 24 newLen
      if ((acc >>> newLen) &&& 1) == 1 then
        SolanaM.pure high
      else
        readUnaryHigh bsPtr (high + 1) (remFuel - 1)
termination_by remFuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Decompress 512 Golomb-Rice (k=7, MSB-first) Falcon-512 coefficients directly into `outPtr`
    (reusing `workPoly`) while accumulating `||s1||^2`.
    Enforces:
      - No truncated input
      - No `-0` (sign=1, abs=0 rejected for unique canonical encoding)
      - `absVal <= 6144` (canonical mod q = 12289, strictly within half-modulus)
      - Strict zero trailing bits in current byte and all remaining trailing bytes.
    Returns `||s1||^2` or `badNormSentinel` on any decoding violation. -/
def decompressS1Loop (bsPtr outPtr : Ptr) (remCoeffs normAcc : UInt64) : SolanaM UInt64 :=
  if h : remCoeffs == 0 then do
    -- Verify remaining low bits in `acc` are all zero
    let accLen ← loadU64 bsPtr 24
    let acc ← loadU64 bsPtr 16
    let remMask : UInt64 := if accLen == 0 then 0 else (1 <<< accLen) - 1
    if (acc &&& remMask) != 0 then
      SolanaM.pure badNormSentinel
    else do
      let srcPtr ← loadU64 bsPtr 0
      let remBytes ← loadU64 bsPtr 8
      let tailOk ← checkZeroTrailingBytes srcPtr remBytes
      if tailOk then SolanaM.pure normAcc
      else SolanaM.pure badNormSentinel
  else do
    -- Ensure at least 8 bits in accumulator for 1 sign bit + 7 low bits
    let accLen0 ← loadU64 bsPtr 24
    let mutOk ← if accLen0 < 8 then do
      let remBytes ← loadU64 bsPtr 8
      if remBytes == 0 then SolanaM.pure false
      else do
        let srcPtr ← loadU64 bsPtr 0
        let acc0 ← loadU64 bsPtr 16
        let b ← loadU8 srcPtr 0
        storeU64 bsPtr 0 (srcPtr + 1)
        storeU64 bsPtr 8 (remBytes - 1)
        storeU64 bsPtr 16 ((acc0 <<< 8) ||| b.toUInt64)
        storeU64 bsPtr 24 (accLen0 + 8)
        SolanaM.pure true
    else SolanaM.pure true
    if !mutOk then SolanaM.pure badNormSentinel
    else do
      let acc1 ← loadU64 bsPtr 16
      let accLen1 ← loadU64 bsPtr 24
      let newLen := accLen1 - 8
      storeU64 bsPtr 24 newLen
      let byte8 := (acc1 >>> newLen) &&& 0xFF
      let sign := byte8 >>> 7
      let low := byte8 &&& 0x7F
      -- High part: unary zeros terminated by 1; bound fuel at 49 so high <= 48
      let high ← readUnaryHigh bsPtr 0 49
      if high == badNormSentinel then SolanaM.pure badNormSentinel
      else do
        let absVal := (high <<< 7) ||| low
        if absVal > 6144 || (sign == 1 && absVal == 0) then
          SolanaM.pure badNormSentinel
        else do
          let coeffModQ := if sign == 1 then qVal - absVal else absVal
          storeU16 outPtr 0 coeffModQ.toUInt16
          decompressS1Loop bsPtr (outPtr + 2) (remCoeffs - 1) (normAcc + absVal * absVal)
termination_by remCoeffs.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Verify a FIPS 206 Golomb-Rice compressed Falcon-512 signature on-chain over a 144-byte message.
    hNttScaled: prepared public key NTT(h) * N_inv mod q (512 x u16 LE, each < q)
    saltPtr: 40-byte salt
    compPtr: compressed s1 bitstream (after 0x39 header + 40-byte salt)
    compLen: byte length of compressed s1 bitstream
    msgPtr: 144-byte domain-separated message -/
def falconVerifyCompressed144 (hNttScaled saltPtr compPtr compLen msgPtr : Ptr) : SolanaM Bool := do
  if compLen == 0 || compLen > 1024 then SolanaM.pure false
  else do
    let workPoly ← stackAlloc 1024
    let bsPtr ← stackAlloc 32
    storeU64 bsPtr 0 compPtr
    storeU64 bsPtr 8 compLen
    storeU64 bsPtr 16 0
    storeU64 bsPtr 24 0
    -- 1. Decompress FIPS 206 Golomb-Rice s1 directly into workPoly + compute ||s1||^2
    let n1 ← decompressS1Loop bsPtr workPoly 512 0
    if n1 > betaSq then SolanaM.pure false
    else do
      -- 2. Full forward NTT in-place on workPoly
      nttForwardSvm workPoly
      let st ← stackAlloc 200
      let cBuf ← stackAlloc 40
      let bBuf ← stackAlloc 200
      let cPoly ← stackAlloc 1024
      -- 3. hashToPoint -> cPoly (word-aligned 144-byte SHAKE-256, fail-closed)
      let htpOk ← hashToPointSvm144 st cBuf bBuf cPoly saltPtr msgPtr
      if !htpOk then SolanaM.pure false
      else do
        -- 4. s1h_ntt = s1_ntt * (h_ntt * N_inv)
        pointwiseMulInPlace4 workPoly hNttScaled 128
        -- 5. Unscaled inverse NTT levels len = 1..128
        nttInverseTo128 workPoly
        -- 6. Fused inverse NTT level 256 + s0 = c - s1h + ||s0||^2
        let n0 ← fusedInv256SubSqNorm cPoly workPoly 64 0
        -- 7. Check total squared norm <= betaSq
        SolanaM.pure (n0 <= betaSq && n0 + n1 <= betaSq)

end LeanPqc.Falcon.SvmVerify
