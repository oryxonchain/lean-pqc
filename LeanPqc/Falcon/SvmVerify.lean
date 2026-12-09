/-
  LeanPqc.Falcon.SvmVerify
  Stack-based Falcon-512 on-chain verification for lean-svm (pure Lean 4 -> certified sBPF v3).

  Optimized sBPF v3 pipeline:
    1. Input path:
       - Uncompressed (0x01): Fused s1 pass (checkCoeffsLtQ + ||s1||^2 + fwdNTT len=256)
       - Compressed (0x02): 64-bit MSB-aligned bit-buffer FIPS 206 Golomb-Rice decoder
         (6-byte loadU64 refill + O(1) clz64Fast unary decode + strict -0 / zero-padding checks)
         + fwdNTT len=256
    2. hashToPointSvm144: word-aligned 144-byte SHAKE-256 absorb + 64-bit SWAR 4x-u16
       rejection sampling (17 loadU64s/block, fail-closed) -> cPoly
    3. Merged Radix-4 Forward NTT with lazy reduction:
       - Fused len=128+64 (compile-time constants), len=32+16, len=8+4
    4. 5-Layer Fused NTT Core (`fusedNttCore4`):
       - Single 64-bit loadU64/storeU64 pass executing fwd len=2 + fwd len=1 + pointwiseMul(h)
         + inv len=1 + inv len=2 completely in registers with lazy reduction
    5. Merged Radix-4 Unscaled Inverse NTT with lazy reduction:
       - Fused len=4+8, len=16+32, len=64+128 (compile-time constants)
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
def q2Val : UInt64 := 24578
def betaSq : UInt64 := 34034726
def rejectBound : UInt64 := 61445
def nInvVal : UInt64 := 12265
def maxMsgLen : UInt64 := 1024
def badNormSentinel : UInt64 := 0xFFFFFFFFFFFFFFFF

/-! ### Termination helpers for UInt64 countdown loops -/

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

private theorem u64_sub_eight_lt {x : UInt64} (h : x ≥ 8) : (x - 8).toNat < x.toNat := by
  have hx : 8 ≤ x.toNat := h
  rw [UInt64.toNat_sub_of_le _ _ h]
  change x.toNat - 8 < x.toNat
  omega

private theorem pack_dec_lt {pack nextAvail : UInt64} (h : ((pack >>> 8) == 0) = false)
    (hAvail : nextAvail < 256) :
    (((((pack >>> 8) - 1) <<< 8) ||| nextAvail) >>> 8).toNat < (pack >>> 8).toNat := by
  have hRemPos : (pack >>> 8).toNat ≠ 0 := by
    intro h0
    have : pack >>> 8 = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp [this] at h
  have hRemLt : (pack >>> 8).toNat < 2^56 := by
    rw [UInt64.toNat_shiftRight]
    have hlt := pack.toNat_lt
    have : (8 : UInt64).toNat % 64 = 8 := by decide
    rw [this]
    omega
  have hSubLt : ((pack >>> 8) - 1).toNat < (pack >>> 8).toNat := u64_sub_one_lt h
  have hSub56 : ((pack >>> 8) - 1).toNat < 2^56 := by omega
  have hAvailNat : nextAvail.toNat < 256 := hAvail
  have hEq : (((((pack >>> 8) - 1) <<< 8) ||| nextAvail) >>> 8).toNat = ((pack >>> 8) - 1).toNat := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft]
    have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
    rw [h8]
    have hMul : ((pack >>> 8) - 1).toNat * 256 < 2^64 := by omega
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa using hMul)]
    rw [Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have h1 : ((pack >>> 8) - 1).toNat * 2 ^ 8 / 2 ^ 8 = ((pack >>> 8) - 1).toNat :=
      Nat.mul_div_cancel _ (by decide)
    have h2 : nextAvail.toNat / 2 ^ 8 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, Nat.or_zero]
  omega

/-! ### Inline single-butterfly, radix-4, & centered-square primitives -/

@[inline] def centerSq (v : UInt64) : UInt64 :=
  let c := if v > 6144 then v - qVal else v
  c * c

/-- Single CT forward butterfly at byte offset `off` from `pA` and `pB` with twiddle `z`. -/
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

/-- Fused 2-layer Radix-4 CT forward butterfly with compile-time stride `qStep`.
    Immediate offsets `[p + off + k*qStep]` eliminate 4 pointer registers -> zero spills! -/
@[inline] def fwdRadix4At (p : Ptr) (qStep off zPack : UInt64) : SolanaM Unit := do
  let off1 := off + qStep
  let off2 := off + qStep * 2
  let off3 := off + qStep * 3
  let a0 := (← loadU16 p off).toUInt64
  let a2 := (← loadU16 p off2).toUInt64
  let t2 := (a2 * (zPack &&& 0xFFFF)) % qVal
  let u0 := a0 + t2
  let u2 := a0 + qVal - t2
  let a1 := (← loadU16 p off1).toUInt64
  let a3 := (← loadU16 p off3).toUInt64
  let t3 := (a3 * (zPack &&& 0xFFFF)) % qVal
  let s1 := ((a1 + t3) * ((zPack >>> 16) &&& 0xFFFF)) % qVal
  storeU16 p off  ((u0 + s1) % qVal).toUInt16
  storeU16 p off1 ((u0 + qVal - s1) % qVal).toUInt16
  let s3 := ((a1 + qVal - t3) * (zPack >>> 32)) % qVal
  storeU16 p off2 ((u2 + s3) % qVal).toUInt16
  storeU16 p off3 ((u2 + qVal - s3) % qVal).toUInt16

/-- Fused 2-layer Radix-4 GS inverse butterfly with compile-time stride `qStep`.
    Immediate offsets `[p + off + k*qStep]` eliminate 4 pointer registers -> zero spills! -/
@[inline] def invRadix4At (p : Ptr) (qStep off zPack : UInt64) : SolanaM Unit := do
  let off1 := off + qStep
  let off2 := off + qStep * 2
  let off3 := off + qStep * 3
  let a0 := (← loadU16 p off).toUInt64
  let a1 := (← loadU16 p off1).toUInt64
  let u0 := a0 + a1
  let u1 := ((a0 + qVal - a1) * (zPack &&& 0xFFFF)) % qVal
  let a2 := (← loadU16 p off2).toUInt64
  let a3 := (← loadU16 p off3).toUInt64
  let u2 := a2 + a3
  let u3 := ((a2 + qVal - a3) * ((zPack >>> 16) &&& 0xFFFF)) % qVal
  let zb := zPack >>> 32
  storeU16 p off  ((u0 + u2) % qVal).toUInt16
  storeU16 p off2 (((u0 + q2Val - u2) * zb) % qVal).toUInt16
  storeU16 p off1 ((u1 + u3) % qVal).toUInt16
  storeU16 p off3 (((u1 + qVal - u3) * zb) % qVal).toUInt16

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

/-! ### Word-aligned SHAKE-256 (144-byte domain-separated message) & 64-bit SWAR sampling -/

@[inline] private def xorLane (st : Ptr) (stOff : UInt64) (src : Ptr) (srcOff : UInt64) : SolanaM Unit := do
  let cur ← loadU64 st stOff
  let w ← loadU64 src srcOff
  storeU64 st stOff (cur ^^^ w)

/-- Absorb 40-byte salt + 144-byte message into Keccak state using aligned u64 lane writes. -/
def absorbShake256_144 (st cBuf bBuf saltPtr msgPtr : Ptr) : SolanaM Unit := do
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

@[inline] private def pushSample (outPtr outEnd t : UInt64) : SolanaM Ptr := do
  if outPtr < outEnd && t < rejectBound then do
    storeU16 outPtr 0 (t % qVal).toUInt16
    SolanaM.pure (outPtr + 2)
  else
    SolanaM.pure outPtr

/-- Sample up to 4 big-endian u16 values per u64 lane (17 lanes = 136 B rate block).
    SWAR 16-bit pair byte-swap processes 4 candidates per single loadU64. -/
def sampleRateBlock64 (srcPtr outPtr outEnd : Ptr) (remLanes : UInt64) : SolanaM Ptr :=
  if h : remLanes == 0 then SolanaM.pure outPtr
  else if outPtr >= outEnd then SolanaM.pure outPtr
  else do
    let w ← loadU64 srcPtr 0
    let sw := ((w &&& 0x00FF00FF00FF00FF) <<< 8) ||| ((w >>> 8) &&& 0x00FF00FF00FF00FF)
    let p1 ← pushSample outPtr outEnd (sw &&& 0xFFFF)
    let p2 ← pushSample p1 outEnd ((sw >>> 16) &&& 0xFFFF)
    let p3 ← pushSample p2 outEnd ((sw >>> 32) &&& 0xFFFF)
    let p4 ← pushSample p3 outEnd (sw >>> 48)
    sampleRateBlock64 (srcPtr + 8) p4 outEnd (remLanes - 1)
termination_by remLanes.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Squeeze rate blocks until all 512 coefficients are sampled (fail-closed if `remBlocks` exhausted). -/
def sampleBlocks (st cBuf bBuf outPtr outEnd : Ptr) (remBlocks : UInt64) : SolanaM Bool :=
  if h : remBlocks == 0 then SolanaM.pure (outPtr >= outEnd)
  else do
    let nextOut ← sampleRateBlock64 st outPtr outEnd 17
    if nextOut >= outEnd then SolanaM.pure true
    else do
      keccakF1600 st cBuf bBuf
      sampleBlocks st cBuf bBuf nextOut outEnd (remBlocks - 1)
termination_by remBlocks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- SHAKE-256 hash-to-point for a fixed 144-byte message (strict FIPS 206). -/
def hashToPointSvm144 (st cBuf bBuf outPoly saltPtr msgPtr : Ptr) : SolanaM Bool := do
  absorbShake256_144 st cBuf bBuf saltPtr msgPtr
  sampleBlocks st cBuf bBuf outPoly (outPoly + 1024) 64

/-- Counter-mode Keccak-256 expansion via Solana native `sol_keccak256` syscall.
    Each block hashes `seed(32) || ctr(u16 LE)` (34 bytes) -> 32 bytes = 16 big-endian u16s. -/
def sampleKeccakCtrBlocks (vecs seedCtr outBlk outPtr outEnd : Ptr) (ctr remBlocks : UInt64) : SolanaM Bool :=
  if h : remBlocks == 0 then SolanaM.pure (outPtr >= outEnd)
  else do
    storeU16 seedCtr 32 ctr.toUInt16
    let _ ← keccak256 vecs 1 outBlk
    let nextOut ← sampleRateBlock64 outBlk outPtr outEnd 4
    if nextOut >= outEnd then SolanaM.pure true
    else sampleKeccakCtrBlocks vecs seedCtr outBlk nextOut outEnd (ctr + 1) (remBlocks - 1)
termination_by remBlocks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Solana-native `SolFalcon` hash-to-point using `sol_keccak256` in counter mode:
    `seed = Keccak256(salt(40) || msg(144))`, then `blk[ctr] = Keccak256(seed || ctr_u16_le)`.
    Exact same 128-bit Falcon-512 lattice & rejection-sampling distribution (`< 61445`, `% 12289`),
    cutting hash-to-point from ~87k CU (emulated SHAKE-256) down to ~11k CU. -/
def hashToPointKeccakCtr144 (outPoly saltPtr msgPtr : Ptr) : SolanaM Bool := do
  let vecs ← stackAlloc 32
  let seedCtr ← stackAlloc 40
  let outBlk ← stackAlloc 32
  -- Slice 0: salt (40 B), Slice 1: msg (144 B)
  storeU64 vecs 0  saltPtr
  storeU64 vecs 8  40
  storeU64 vecs 16 msgPtr
  storeU64 vecs 24 144
  let _ ← keccak256 vecs 2 seedCtr
  -- Reuse slice 0 for 34-byte counter block: seed(32) || ctr(2 LE)
  storeU64 vecs 0 seedCtr
  storeU64 vecs 8 34
  sampleKeccakCtrBlocks vecs seedCtr outBlk outPoly (outPoly + 1024) 0 64

/-! ### Merged Radix-4 NTT & 5-Layer Fused NTT Core -/

/-- Zero-spill Radix-4 forward loops with compile-time immediate strides (128, 32, 8).
    Only 3 live args (`p`, `zPack`, `rem`) -> 6 free registers for arithmetic. -/
def fwdRadix4Loop128 (p : Ptr) (zPack rem : UInt64) : SolanaM Unit :=
  if h : rem == 0 then SolanaM.pure ()
  else do
    fwdRadix4At p 128 0 zPack
    fwdRadix4Loop128 (p + 2) zPack (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

def fwdRadix4Loop32 (p : Ptr) (zPack rem : UInt64) : SolanaM Unit :=
  if h : rem == 0 then SolanaM.pure ()
  else do
    fwdRadix4At p 32 0 zPack
    fwdRadix4Loop32 (p + 2) zPack (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

def fwdRadix4Group8 (p : Ptr) (zPack : UInt64) : SolanaM Unit := do
  fwdRadix4At p 8 0 zPack
  fwdRadix4At p 8 2 zPack
  fwdRadix4At p 8 4 zPack
  fwdRadix4At p 8 6 zPack

/-- 4-group batched outer loop for merged Radix-4 forward level len=32+16. -/
def fwdRadix4Outer32 (p : Ptr) (packA remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let mask16 : UInt64 := 0xFFFF
    let mask32 : UInt64 := 0xFFFFFFFF
    let zA  := zetaPack4 packA
    let zB0 := zetaPack4 (packA <<< 1)
    fwdRadix4Loop32 p         ((zA &&& mask16) ||| ((zB0 &&& mask32) <<< 16)) 16
    fwdRadix4Loop32 (p + 128) (((zA >>> 16) &&& mask16) ||| ((zB0 >>> 32) <<< 16)) 16
    let zB1 := zetaPack4 ((packA <<< 1) + 1)
    fwdRadix4Loop32 (p + 256) (((zA >>> 32) &&& mask16) ||| ((zB1 &&& mask32) <<< 16)) 16
    fwdRadix4Loop32 (p + 384) ((zA >>> 48) ||| ((zB1 >>> 32) <<< 16)) 16
    fwdRadix4Outer32 (p + 512) (packA + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- 4-group batched outer loop for merged Radix-4 forward level len=8+4. -/
def fwdRadix4Outer8 (p : Ptr) (packA remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let mask16 : UInt64 := 0xFFFF
    let mask32 : UInt64 := 0xFFFFFFFF
    let zA  := zetaPack4 packA
    let zB0 := zetaPack4 (packA <<< 1)
    fwdRadix4Group8 p        ((zA &&& mask16) ||| ((zB0 &&& mask32) <<< 16))
    fwdRadix4Group8 (p + 32) (((zA >>> 16) &&& mask16) ||| ((zB0 >>> 32) <<< 16))
    let zB1 := zetaPack4 ((packA <<< 1) + 1)
    fwdRadix4Group8 (p + 64) (((zA >>> 32) &&& mask16) ||| ((zB1 &&& mask32) <<< 16))
    fwdRadix4Group8 (p + 96) ((zA >>> 48) ||| ((zB1 >>> 32) <<< 16))
    fwdRadix4Outer8 (p + 128) (packA + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Zero-spill Radix-4 inverse loops with compile-time immediate strides (128, 32, 8). -/
def invRadix4Loop128 (p : Ptr) (zPack rem : UInt64) : SolanaM Unit :=
  if h : rem == 0 then SolanaM.pure ()
  else do
    invRadix4At p 128 0 zPack
    invRadix4Loop128 (p + 2) zPack (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

def invRadix4Loop32 (p : Ptr) (zPack rem : UInt64) : SolanaM Unit :=
  if h : rem == 0 then SolanaM.pure ()
  else do
    invRadix4At p 32 0 zPack
    invRadix4Loop32 (p + 2) zPack (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

def invRadix4Group8 (p : Ptr) (zPack : UInt64) : SolanaM Unit := do
  invRadix4At p 8 0 zPack
  invRadix4At p 8 2 zPack
  invRadix4At p 8 4 zPack
  invRadix4At p 8 6 zPack

/-- 4-group batched outer loop for merged Radix-4 inverse level len=4+8. -/
def invRadix4Outer8 (p : Ptr) (packB remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let mask16 : UInt64 := 0xFFFF
    let mask32 : UInt64 := 0xFFFFFFFF
    let zB  := invZetaPack4 packB
    let zA0 := invZetaPack4 (packB <<< 1)
    invRadix4Group8 p        ((zA0 &&& mask32) ||| ((zB &&& mask16) <<< 32))
    invRadix4Group8 (p + 32) ((zA0 >>> 32) ||| (((zB >>> 16) &&& mask16) <<< 32))
    let zA1 := invZetaPack4 ((packB <<< 1) + 1)
    invRadix4Group8 (p + 64) ((zA1 &&& mask32) ||| (((zB >>> 32) &&& mask16) <<< 32))
    invRadix4Group8 (p + 96) ((zA1 >>> 32) ||| ((zB >>> 48) <<< 32))
    invRadix4Outer8 (p + 128) (packB + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- 4-group batched outer loop for merged Radix-4 inverse level len=16+32. -/
def invRadix4Outer32 (p : Ptr) (packB remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let mask16 : UInt64 := 0xFFFF
    let mask32 : UInt64 := 0xFFFFFFFF
    let zB  := invZetaPack4 packB
    let zA0 := invZetaPack4 (packB <<< 1)
    invRadix4Loop32 p         ((zA0 &&& mask32) ||| ((zB &&& mask16) <<< 32)) 16
    invRadix4Loop32 (p + 128) ((zA0 >>> 32) ||| (((zB >>> 16) &&& mask16) <<< 32)) 16
    let zA1 := invZetaPack4 ((packB <<< 1) + 1)
    invRadix4Loop32 (p + 256) ((zA1 &&& mask32) ||| (((zB >>> 32) &&& mask16) <<< 32)) 16
    invRadix4Loop32 (p + 384) ((zA1 >>> 32) ||| ((zB >>> 48) <<< 32)) 16
    invRadix4Outer32 (p + 512) (packB + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Outlined 5-Layer Fused NTT Core on one 4-coefficient block (8 bytes):
    Executes fwd len=2 + fwd len=1 + pointwiseMul(h) + inv len=1 + inv len=2
    using 2 loadU64 + 1 storeU64 and keeping `w` packed to minimize live registers.
    4 reg args (`wPtr`, `hPtr`, `zfPack`, `ziPack`) -> 0 stack args. -/
def fusedCoreBlock (wPtr hPtr : Ptr) (zfPack ziPack : UInt64) : SolanaM Unit := do
  let w ← loadU64 wPtr 0
  let zf2 := zfPack &&& 0xFFFF
  let t2 := (((w >>> 32) &&& 0xFFFF) * zf2) % qVal
  let a0 := w &&& 0xFFFF
  let u0 := a0 + t2
  let u2 := a0 + qVal - t2
  let t3 := ((w >>> 48) * zf2) % qVal
  let a1 := (w >>> 16) &&& 0xFFFF
  let u1 := a1 + t3
  let u3 := a1 + qVal - t3
  -- Pair (0, 1): fwd len=1 + pointwiseMul + inv len=1
  let h ← loadU64 hPtr 0
  let s1 := (u1 * ((zfPack >>> 16) &&& 0xFFFF)) % qVal
  let m0 := ((u0 + s1) * (h &&& 0xFFFF)) % qVal
  let m1 := ((u0 + qVal - s1) * ((h >>> 16) &&& 0xFFFF)) % qVal
  let v0 := m0 + m1
  let v1 := ((m0 + qVal - m1) * (ziPack &&& 0xFFFF)) % qVal
  -- Pair (2, 3): fwd len=1 + pointwiseMul + inv len=1
  let s3 := (u3 * (zfPack >>> 32)) % qVal
  let m2 := ((u2 + s3) * ((h >>> 32) &&& 0xFFFF)) % qVal
  let m3 := ((u2 + qVal - s3) * (h >>> 48)) % qVal
  let v2 := m2 + m3
  let v3 := ((m2 + qVal - m3) * ((ziPack >>> 16) &&& 0xFFFF)) % qVal
  -- Inverse len=2 + 64-bit packed store
  let zi2 := ziPack >>> 32
  let o0 := (v0 + v2) % qVal
  let o2 := ((v0 + q2Val - v2) * zi2) % qVal
  let o1 := (v1 + v3) % qVal
  let o3 := ((v1 + qVal - v3) * zi2) % qVal
  storeU64 wPtr 0 (o0 ||| (o1 <<< 16) ||| (o2 <<< 32) ||| (o3 <<< 48))

/-- 32-iteration loop over all 128 4-element blocks executing the 5-layer fused NTT core.
    Fetches half-batch twiddles just-in-time to avoid spilling across calls. -/
def fusedNttCore4 (wPtr hPtr : Ptr) (packIdx remPacks : UInt64) : SolanaM Unit :=
  if h : remPacks == 0 then SolanaM.pure ()
  else do
    let mask16 : UInt64 := 0xFFFF
    let mask32 : UInt64 := 0xFFFFFFFF
    let zf2 := zetaPack4 packIdx
    let zi2 := invZetaPack4 packIdx
    let zf1_0 := zetaPack4 (packIdx <<< 1)
    let zi1_0 := invZetaPack4 (packIdx <<< 1)
    fusedCoreBlock wPtr hPtr
      ((zf2 &&& mask16) ||| ((zf1_0 &&& mask32) <<< 16))
      ((zi1_0 &&& mask32) ||| ((zi2 &&& mask16) <<< 32))
    fusedCoreBlock (wPtr + 8) (hPtr + 8)
      (((zf2 >>> 16) &&& mask16) ||| ((zf1_0 >>> 32) <<< 16))
      ((zi1_0 >>> 32) ||| (((zi2 >>> 16) &&& mask16) <<< 32))
    let zf1_1 := zetaPack4 ((packIdx <<< 1) + 1)
    let zi1_1 := invZetaPack4 ((packIdx <<< 1) + 1)
    fusedCoreBlock (wPtr + 16) (hPtr + 16)
      (((zf2 >>> 32) &&& mask16) ||| ((zf1_1 &&& mask32) <<< 16))
      ((zi1_1 &&& mask32) ||| (((zi2 >>> 32) &&& mask16) <<< 32))
    fusedCoreBlock (wPtr + 24) (hPtr + 24)
      ((zf2 >>> 48) ||| ((zf1_1 >>> 32) <<< 16))
      ((zi1_1 >>> 32) ||| ((zi2 >>> 48) <<< 32))
    fusedNttCore4 (wPtr + 32) (hPtr + 32) (packIdx + 1) (remPacks - 1)
termination_by remPacks.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Full NTT middle pipeline after forward level 256:
    7 total array passes (replaces 17 separate passes in v0.8.0). -/
def nttFrom128ToInv128 (workPoly hNttScaled : Ptr) : SolanaM Unit := do
  -- Forward len=128+64 (compile-time packed constants: za | zb0<<16 | zb1<<32)
  fwdRadix4Loop128 workPoly         0x02D22AE81BE7 64
  fwdRadix4Loop128 (workPoly + 512) 0x1FDB16680FCB 64
  -- Forward len=32+16 and len=8+4
  fwdRadix4Outer32 workPoly 2 2
  fwdRadix4Outer8  workPoly 8 8
  -- 5-layer fused core: fwd len=2 + fwd len=1 + pointwiseMul(h) + inv len=1 + inv len=2
  fusedNttCore4 workPoly hNttScaled 32 32
  -- Inverse len=4+8 and len=16+32
  invRadix4Outer8  workPoly 8 8
  invRadix4Outer32 workPoly 2 2
  -- Inverse len=64+128 (compile-time packed constants: za0 | za1<<16 | zb<<32)
  invRadix4Loop128 workPoly         0x203619991026 64
  invRadix4Loop128 (workPoly + 512) 0x141A05192D2F 64

/-! ### 64-bit vectorized boundary passes (Pass 1: s1 check+norm+fwd256, Pass 6: lazy inv256+sub+norm) -/

@[inline] private def fusedS1Lane (au bu : UInt64) : UInt64 × UInt64 × UInt64 :=
  let t := (bu * 10810) % qVal
  (((au + t) % qVal), ((au + qVal - t) % qVal), centerSq au + centerSq bu)

set_option linter.unusedVariables false in
/-- 64-bit vectorized Pass 1: loads 4 low + 4 high s1 u16s in 2 loadU64s, rejects any >= q,
    accumulates ||s1||^2, runs fwd NTT len=256 (z=10810), and writes back in 2 storeU64s. -/
def fusedS1CheckNormFwd256 (s1Ptr workPtr : Ptr) (rem4 acc : UInt64) : SolanaM UInt64 :=
  if h : rem4 == 0 then SolanaM.pure acc
  else do
    let wLo ← loadU64 s1Ptr 0
    let wHi ← loadU64 s1Ptr 512
    let a0 := wLo &&& 0xFFFF; let b0 := wHi &&& 0xFFFF
    let a1 := (wLo >>> 16) &&& 0xFFFF; let b1 := (wHi >>> 16) &&& 0xFFFF
    let a2 := (wLo >>> 32) &&& 0xFFFF; let b2 := (wHi >>> 32) &&& 0xFFFF
    let a3 := wLo >>> 48; let b3 := wHi >>> 48
    if a0 >= qVal || b0 >= qVal || a1 >= qVal || b1 >= qVal ||
       a2 >= qVal || b2 >= qVal || a3 >= qVal || b3 >= qVal then
      SolanaM.pure badNormSentinel
    else do
      let (lo0, hi0, n0) := fusedS1Lane a0 b0
      let (lo1, hi1, n1) := fusedS1Lane a1 b1
      let (lo2, hi2, n2) := fusedS1Lane a2 b2
      let (lo3, hi3, n3) := fusedS1Lane a3 b3
      storeU64 workPtr 0   (lo0 ||| (lo1 <<< 16) ||| (lo2 <<< 32) ||| (lo3 <<< 48))
      storeU64 workPtr 512 (hi0 ||| (hi1 <<< 16) ||| (hi2 <<< 32) ||| (hi3 <<< 48))
      fusedS1CheckNormFwd256 (s1Ptr + 8) (workPtr + 8) (rem4 - 1) (acc + n0 + n1 + n2 + n3)
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

@[inline] private def fusedInv256Lane (uu vu c0 c1 : UInt64) : UInt64 :=
  -- Lazy: uu + vu <= 2q-2 < q2Val -> c0 + q2Val - (uu + vu) >= 2 (skips intermediate % qVal)
  let s0_0 := (c0 + q2Val - (uu + vu)) % qVal
  let s1h1 := ((uu + qVal - vu) * 1479) % qVal
  let s0_1 := (c1 + qVal - s1h1) % qVal
  centerSq s0_0 + centerSq s0_1

set_option linter.unusedVariables false in
/-- 64-bit vectorized final pass: 4 loadU64s (replaces 16 loadU16s) + kernel-proved lazy inv256 + ||s0||^2. -/
def fusedInv256SubSqNorm (cPtr workPtr : Ptr) (rem4 acc : UInt64) : SolanaM UInt64 :=
  if h : rem4 == 0 then SolanaM.pure acc
  else do
    let wLo ← loadU64 workPtr 0
    let wHi ← loadU64 workPtr 512
    let cLo ← loadU64 cPtr 0
    let cHi ← loadU64 cPtr 512
    let n0 := fusedInv256Lane (wLo &&& 0xFFFF) (wHi &&& 0xFFFF) (cLo &&& 0xFFFF) (cHi &&& 0xFFFF)
    let n1 := fusedInv256Lane ((wLo >>> 16) &&& 0xFFFF) ((wHi >>> 16) &&& 0xFFFF) ((cLo >>> 16) &&& 0xFFFF) ((cHi >>> 16) &&& 0xFFFF)
    let n2 := fusedInv256Lane ((wLo >>> 32) &&& 0xFFFF) ((wHi >>> 32) &&& 0xFFFF) ((cLo >>> 32) &&& 0xFFFF) ((cHi >>> 32) &&& 0xFFFF)
    let n3 := fusedInv256Lane (wLo >>> 48) (wHi >>> 48) (cLo >>> 48) (cHi >>> 48)
    fusedInv256SubSqNorm (cPtr + 8) (workPtr + 8) (rem4 - 1) (acc + n0 + n1 + n2 + n3)
termination_by rem4.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-! ### Top-level uncompressed verifiers (0x01 FIPS 206 SHAKE-256 & 0x03 SolFalcon Keccak-CTR) -/

/-- Verify an uncompressed strict FIPS 206 Falcon-512 signature over a 144-byte message. -/
def falconVerifyCoeff144 (hNttScaled s1Coeff saltPtr msgPtr : Ptr) : SolanaM Bool := do
  let workPoly ← stackAlloc 1024
  let n1 ← fusedS1CheckNormFwd256 s1Coeff workPoly 64 0
  if n1 > betaSq then SolanaM.pure false
  else do
    let st ← stackAlloc 200
    let cBuf ← stackAlloc 40
    let bBuf ← stackAlloc 200
    let cPoly ← stackAlloc 1024
    let htpOk ← hashToPointSvm144 st cBuf bBuf cPoly saltPtr msgPtr
    if !htpOk then SolanaM.pure false
    else do
      nttFrom128ToInv128 workPoly hNttScaled
      let n0 ← fusedInv256SubSqNorm cPoly workPoly 64 0
      SolanaM.pure (n0 <= betaSq && n0 + n1 <= betaSq)

/-- Verify an uncompressed Solana-native `SolFalcon` signature (`sol_keccak256` CTR XOF) over a 144-byte message. -/
def falconVerifySolCoeff144 (hNttScaled s1Coeff saltPtr msgPtr : Ptr) : SolanaM Bool := do
  let workPoly ← stackAlloc 1024
  let n1 ← fusedS1CheckNormFwd256 s1Coeff workPoly 64 0
  if n1 > betaSq then SolanaM.pure false
  else do
    let cPoly ← stackAlloc 1024
    let htpOk ← hashToPointKeccakCtr144 cPoly saltPtr msgPtr
    if !htpOk then SolanaM.pure false
    else do
      nttFrom128ToInv128 workPoly hNttScaled
      let n0 ← fusedInv256SubSqNorm cPoly workPoly 64 0
      SolanaM.pure (n0 <= betaSq && n0 + n1 <= betaSq)

/-! ### Fast 64-bit Bit-Buffer FIPS 206 Golomb-Rice Decompression (Falcon-512, k = 7, MSB-first) -/

@[inline] def bswap64 (x : UInt64) : UInt64 :=
  let x := ((x &&& 0x00FF00FF00FF00FF) <<< 8) ||| ((x >>> 8) &&& 0x00FF00FF00FF00FF)
  let x := ((x &&& 0x0000FFFF0000FFFF) <<< 16) ||| ((x >>> 16) &&& 0x0000FFFF0000FFFF)
  (x <<< 32) ||| (x >>> 32)

/-- O(1) leading-zero count for non-zero `x : UInt64`.
    Fast-paths `high = 0, 1, 2, 3` (which cover ~98% of Falcon-512 Gaussian coefficients). -/
@[inline] def clz64Fast (x : UInt64) : UInt64 :=
  if x >= 0x8000000000000000 then 0
  else if x >= 0x4000000000000000 then 1
  else if x >= 0x2000000000000000 then 2
  else if x >= 0x1000000000000000 then 3
  else
    let (x1, n1) := if (x  &&& 0xFFFFFFFF00000000) == 0 then (x  <<< 32, (32 : UInt64)) else (x,  (0 : UInt64))
    let (x2, n2) := if (x1 &&& 0xFFFF000000000000) == 0 then (x1 <<< 16, n1 + 16) else (x1, n1)
    let (x3, n3) := if (x2 &&& 0xFF00000000000000) == 0 then (x2 <<< 8,  n2 + 8)  else (x2, n2)
    let (x4, n4) := if (x3 &&& 0xF000000000000000) == 0 then (x3 <<< 4,  n3 + 4)  else (x3, n3)
    let (x5, n5) := if (x4 &&& 0xC000000000000000) == 0 then (x4 <<< 2,  n4 + 2)  else (x4, n4)
    if (x5 &&& 0x8000000000000000) == 0 then n5 + 1 else n5

/-- Verify all remaining unread bytes in `[srcPtr, srcPtr + remBytes)` are zero (8-byte fast path). -/
def checkZeroTrailingBytes (srcPtr : Ptr) (remBytes : UInt64) : SolanaM Bool :=
  if h8 : remBytes >= 8 then do
    let w ← loadU64 srcPtr 0
    if w != 0 then SolanaM.pure false
    else checkZeroTrailingBytes (srcPtr + 8) (remBytes - 8)
  else if h0 : remBytes == 0 then SolanaM.pure true
  else do
    let b ← loadU8 srcPtr 0
    if b != 0 then SolanaM.pure false
    else checkZeroTrailingBytes (srcPtr + 1) (remBytes - 1)
termination_by remBytes.toNat
decreasing_by
  · exact u64_sub_eight_lt h8
  · exact u64_sub_one_lt (Bool.eq_false_iff.mpr h0)

/-- Slow-path tail refill when `< 8` bytes remain in the compressed stream.
    Writes updated `(buf, avail)` into `bsPtr[16..24]`. -/
def refillTailBytes (bsPtr : Ptr) (buf avail remBytes : UInt64) : SolanaM Unit :=
  if h : remBytes == 0 then do
    storeU64 bsPtr 8 0
    storeU64 bsPtr 16 buf
    storeU64 bsPtr 24 avail
  else if avail > 56 then do
    storeU64 bsPtr 8 remBytes
    storeU64 bsPtr 16 buf
    storeU64 bsPtr 24 avail
  else do
    let srcPtr ← loadU64 bsPtr 0
    let b ← loadU8 srcPtr 0
    storeU64 bsPtr 0 (srcPtr + 1)
    let buf' := buf ||| (b.toUInt64 <<< (56 - avail))
    refillTailBytes bsPtr buf' (avail + 8) (remBytes - 1)
termination_by remBytes.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Slow-path unary continuation when all remaining buffered bits were 0 (rare: `high >= 40`).
    Reads bytes until a non-zero byte terminates the unary run, storing leftover `(buf, avail)`
    in `bsPtr[16..24]`. Returns `totalHigh` or `badNormSentinel`. -/
def finishLongUnary (bsPtr : Ptr) (highSoFar remFuel : UInt64) : SolanaM UInt64 :=
  if h : remFuel == 0 then SolanaM.pure badNormSentinel
  else if highSoFar > 48 then SolanaM.pure badNormSentinel
  else do
    let remBytes ← loadU64 bsPtr 8
    if remBytes == 0 then SolanaM.pure badNormSentinel
    else do
      let srcPtr ← loadU64 bsPtr 0
      let b ← loadU8 srcPtr 0
      storeU64 bsPtr 0 (srcPtr + 1)
      storeU64 bsPtr 8 (remBytes - 1)
      if b == 0 then
        finishLongUnary bsPtr (highSoFar + 8) (remFuel - 1)
      else do
        let k := clz64Fast (b.toUInt64 <<< 56)
        let totalHigh := highSoFar + k
        let remBits := 7 - k
        let remBuf : UInt64 := if remBits == 0 then 0 else b.toUInt64 <<< (57 + k)
        storeU64 bsPtr 16 remBuf
        storeU64 bsPtr 24 remBits
        SolanaM.pure totalHigh
termination_by remFuel.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

set_option linter.unusedVariables false in
/-- Phase 1 of fused Golomb-Rice decode + forward NTT level 256:
    Decompress first 256 coefficients into `outPtr[0..511]`, accumulating `||s1||^2`.
    Saves midpoint `(buf, avail)` into `bsPtr[16..24]` on completion. -/
def decompressS1First256 (bsPtr outPtr : Ptr) (buf pack normAcc : UInt64) : SolanaM UInt64 :=
  if hDone : (pack >>> 8) == 0 then do
    storeU64 bsPtr 16 buf
    storeU64 bsPtr 24 (pack &&& 0xFF)
    SolanaM.pure normAcc
  else do
    let avail0 := pack &&& 0xFF
    let (buf1, avail1) ←
      if avail0 <= 16 then do
        let remBytes ← loadU64 bsPtr 8
        if remBytes >= 8 then do
          let srcPtr ← loadU64 bsPtr 0
          let w ← loadU64 srcPtr 0
          storeU64 bsPtr 0 (srcPtr + 6)
          storeU64 bsPtr 8 (remBytes - 6)
          let be6 := (bswap64 w) &&& 0xFFFFFFFFFFFF0000
          SolanaM.pure (buf ||| (be6 >>> avail0), avail0 + 48)
        else if remBytes > 0 then do
          refillTailBytes bsPtr buf avail0 remBytes
          let b' ← loadU64 bsPtr 16
          let a' ← loadU64 bsPtr 24
          SolanaM.pure (b', a')
        else
          SolanaM.pure (buf, avail0)
      else
        SolanaM.pure (buf, avail0)
    if avail1 < 9 then SolanaM.pure badNormSentinel
    else do
      let sign := buf1 >>> 63
      let low  := (buf1 >>> 56) &&& 0x7F
      let rest := buf1 <<< 8
      let remAvail := avail1 - 8
      if rest != 0 then do
        let high := clz64Fast rest
        let absVal := (high <<< 7) ||| low
        if absVal > 6144 || (sign == 1 && absVal == 0) then
          SolanaM.pure badNormSentinel
        else do
          let consumed := high + 1
          let nextBuf := rest <<< consumed
          let nextAvail := remAvail - consumed
          let coeffModQ := if sign == 1 then qVal - absVal else absVal
          storeU16 outPtr 0 coeffModQ.toUInt16
          let remNext := (pack >>> 8) - 1
          if hA : nextAvail < 256 then
            decompressS1First256 bsPtr (outPtr + 2) nextBuf ((remNext <<< 8) ||| nextAvail) (normAcc + absVal * absVal)
          else
            SolanaM.pure badNormSentinel
      else do
        let high ← finishLongUnary bsPtr remAvail 8
        if high == badNormSentinel then SolanaM.pure badNormSentinel
        else do
          let absVal := (high <<< 7) ||| low
          if absVal > 6144 || (sign == 1 && absVal == 0) then
            SolanaM.pure badNormSentinel
          else do
            let nextBuf ← loadU64 bsPtr 16
            let nextAvail ← loadU64 bsPtr 24
            let coeffModQ := if sign == 1 then qVal - absVal else absVal
            storeU16 outPtr 0 coeffModQ.toUInt16
            let remNext := (pack >>> 8) - 1
            if hA : nextAvail < 256 then
              decompressS1First256 bsPtr (outPtr + 2) nextBuf ((remNext <<< 8) ||| nextAvail) (normAcc + absVal * absVal)
            else
              SolanaM.pure badNormSentinel
termination_by (pack >>> 8).toNat
decreasing_by
  · exact pack_dec_lt (Bool.eq_false_iff.mpr hDone) hA
  · exact pack_dec_lt (Bool.eq_false_iff.mpr hDone) hA

set_option linter.unusedVariables false in
/-- Phase 2 of fused Golomb-Rice decode + forward NTT level 256:
    Decompresses `s1[i + 256]` and immediately applies forward NTT level 256 (`z = 10810`)
    against `loPtr[0] = s1[i]`, writing both outputs and eliminating the standalone fwd256 pass.
    Enforces strict zero trailing bits (`buf == 0`) and zero trailing bytes on completion. -/
def decompressS1Second256Fwd (bsPtr loPtr : Ptr) (buf pack normAcc : UInt64) : SolanaM UInt64 :=
  if hDone : (pack >>> 8) == 0 then do
    if buf != 0 then SolanaM.pure badNormSentinel
    else do
      let srcPtr ← loadU64 bsPtr 0
      let remBytes ← loadU64 bsPtr 8
      let tailOk ← checkZeroTrailingBytes srcPtr remBytes
      if tailOk then SolanaM.pure normAcc
      else SolanaM.pure badNormSentinel
  else do
    let avail0 := pack &&& 0xFF
    let (buf1, avail1) ←
      if avail0 <= 16 then do
        let remBytes ← loadU64 bsPtr 8
        if remBytes >= 8 then do
          let srcPtr ← loadU64 bsPtr 0
          let w ← loadU64 srcPtr 0
          storeU64 bsPtr 0 (srcPtr + 6)
          storeU64 bsPtr 8 (remBytes - 6)
          let be6 := (bswap64 w) &&& 0xFFFFFFFFFFFF0000
          SolanaM.pure (buf ||| (be6 >>> avail0), avail0 + 48)
        else if remBytes > 0 then do
          refillTailBytes bsPtr buf avail0 remBytes
          let b' ← loadU64 bsPtr 16
          let a' ← loadU64 bsPtr 24
          SolanaM.pure (b', a')
        else
          SolanaM.pure (buf, avail0)
      else
        SolanaM.pure (buf, avail0)
    if avail1 < 9 then SolanaM.pure badNormSentinel
    else do
      let sign := buf1 >>> 63
      let low  := (buf1 >>> 56) &&& 0x7F
      let rest := buf1 <<< 8
      let remAvail := avail1 - 8
      if rest != 0 then do
        let high := clz64Fast rest
        let absVal := (high <<< 7) ||| low
        if absVal > 6144 || (sign == 1 && absVal == 0) then
          SolanaM.pure badNormSentinel
        else do
          let consumed := high + 1
          let nextBuf := rest <<< consumed
          let nextAvail := remAvail - consumed
          let bu := if sign == 1 then qVal - absVal else absVal
          let au := (← loadU16 loPtr 0).toUInt64
          let t := (bu * 10810) % qVal
          storeU16 loPtr 0   ((au + t) % qVal).toUInt16
          storeU16 loPtr 512 ((au + qVal - t) % qVal).toUInt16
          let remNext := (pack >>> 8) - 1
          if hA : nextAvail < 256 then
            decompressS1Second256Fwd bsPtr (loPtr + 2) nextBuf ((remNext <<< 8) ||| nextAvail) (normAcc + absVal * absVal)
          else
            SolanaM.pure badNormSentinel
      else do
        let high ← finishLongUnary bsPtr remAvail 8
        if high == badNormSentinel then SolanaM.pure badNormSentinel
        else do
          let absVal := (high <<< 7) ||| low
          if absVal > 6144 || (sign == 1 && absVal == 0) then
            SolanaM.pure badNormSentinel
          else do
            let nextBuf ← loadU64 bsPtr 16
            let nextAvail ← loadU64 bsPtr 24
            let bu := if sign == 1 then qVal - absVal else absVal
            let au := (← loadU16 loPtr 0).toUInt64
            let t := (bu * 10810) % qVal
            storeU16 loPtr 0   ((au + t) % qVal).toUInt16
            storeU16 loPtr 512 ((au + qVal - t) % qVal).toUInt16
            let remNext := (pack >>> 8) - 1
            if hA : nextAvail < 256 then
              decompressS1Second256Fwd bsPtr (loPtr + 2) nextBuf ((remNext <<< 8) ||| nextAvail) (normAcc + absVal * absVal)
            else
              SolanaM.pure badNormSentinel
termination_by (pack >>> 8).toNat
decreasing_by
  · exact pack_dec_lt (Bool.eq_false_iff.mpr hDone) hA
  · exact pack_dec_lt (Bool.eq_false_iff.mpr hDone) hA

/-- Fused Golomb-Rice decompress + forward NTT level 256 + `||s1||^2` into `workPoly`. -/
def decompressS1AndFwd256 (compPtr compLen workPoly : Ptr) : SolanaM UInt64 := do
  let bsPtr ← stackAlloc 32
  storeU64 bsPtr 0 compPtr
  storeU64 bsPtr 8 compLen
  storeU64 bsPtr 16 0
  storeU64 bsPtr 24 0
  let nHalf ← decompressS1First256 bsPtr workPoly 0 0x10000 0
  if nHalf > betaSq then SolanaM.pure badNormSentinel
  else do
    let midBuf ← loadU64 bsPtr 16
    let midAvail ← loadU64 bsPtr 24
    decompressS1Second256Fwd bsPtr workPoly midBuf (0x10000 ||| midAvail) nHalf

/-- Verify a strict FIPS 206 Golomb-Rice compressed Falcon-512 signature over a 144-byte message. -/
def falconVerifyCompressed144 (hNttScaled saltPtr compPtr compLen msgPtr : Ptr) : SolanaM Bool := do
  if compLen == 0 || compLen > 1024 then SolanaM.pure false
  else do
    let workPoly ← stackAlloc 1024
    let n1 ← decompressS1AndFwd256 compPtr compLen workPoly
    if n1 > betaSq then SolanaM.pure false
    else do
      let st ← stackAlloc 200
      let cBuf ← stackAlloc 40
      let bBuf ← stackAlloc 200
      let cPoly ← stackAlloc 1024
      let htpOk ← hashToPointSvm144 st cBuf bBuf cPoly saltPtr msgPtr
      if !htpOk then SolanaM.pure false
      else do
        nttFrom128ToInv128 workPoly hNttScaled
        let n0 ← fusedInv256SubSqNorm cPoly workPoly 64 0
        SolanaM.pure (n0 <= betaSq && n0 + n1 <= betaSq)

/-- Verify a Solana-native `SolFalcon` compressed signature (`sol_keccak256` CTR XOF + FIPS 206 Golomb-Rice). -/
def falconVerifySolCompressed144 (hNttScaled saltPtr compPtr compLen msgPtr : Ptr) : SolanaM Bool := do
  if compLen == 0 || compLen > 1024 then SolanaM.pure false
  else do
    let workPoly ← stackAlloc 1024
    let n1 ← decompressS1AndFwd256 compPtr compLen workPoly
    if n1 > betaSq then SolanaM.pure false
    else do
      let cPoly ← stackAlloc 1024
      let htpOk ← hashToPointKeccakCtr144 cPoly saltPtr msgPtr
      if !htpOk then SolanaM.pure false
      else do
        nttFrom128ToInv128 workPoly hNttScaled
        let n0 ← fusedInv256SubSqNorm cPoly workPoly 64 0
        SolanaM.pure (n0 <= betaSq && n0 + n1 <= betaSq)

end LeanPqc.Falcon.SvmVerify
