/-
  LeanPqc.Falcon.Proofs
  Formal verification of Falcon-512 algebraic & SvmVerify invariants.

  Proved (pure Lean 4 kernel, zero sorry, zero native_decide):
    - Parameter invariants (q ≡ 1 mod 2n, polynomial dimensions)
    - SvmVerify centered squared norm equivalence against exact mathematical centered norm
    - SvmVerify CT forward & GS inverse butterfly modular range (< q = 12289)
    - SvmVerify lazy Radix-4 forward & inverse butterfly exact UInt64 equivalence to
      two sequential canonical radix-2 NTT layers (zero overflow, zero underflow)
    - SvmVerify 5-layer fused core lazy multiplication equivalence mod q = 12289
    - SvmVerify FIPS 206 Golomb-Rice decoded coefficient canonical range (< q = 12289)
      and rejection of -0

  NOT proved:
    - Completeness of signing (requires discrete Gaussian sampler)
    - Unforgeability (requires NTRU/SIS hardness assumption)
    - Full whole-function imperative-to-functional equivalence across KeccakSvm + 9-level NTT
-/

import LeanPqc.Falcon.Types
import LeanPqc.Falcon.Poly
import LeanPqc.Falcon.Verify
import LeanPqc.Falcon.SvmVerify

namespace LeanPqc.Falcon

/-- q ≡ 1 (mod 1024), required for NTT over Z_q[x]/(x^n+1). -/
theorem q_mod_2n : q % (2 * n) = 1 := by decide

/-- Zero polynomial has n coefficients. -/
theorem poly_zero_size : Poly.zero.coeffs.size = n := by
  simp [Poly.zero, Array.size_replicate]

/-- Addition preserves polynomial dimension. -/
theorem poly_add_size (a b : Poly) :
    (Poly.add a b).coeffs.size = n := by
  simp [Poly.add, Array.size_map, Array.size_range]

/-- Subtraction preserves polynomial dimension. -/
theorem poly_sub_size (a b : Poly) :
    (Poly.sub a b).coeffs.size = n := by
  simp [Poly.sub, Array.size_map, Array.size_range]

/-- Negation preserves polynomial size. -/
theorem poly_neg_size (a : Poly) :
    (Poly.neg a).coeffs.size = a.coeffs.size := by
  simp [Poly.neg, Array.size_map]

/-- SvmVerify `centerSq v` equals the exact mathematical squared centered representative
    of `v ∈ [0, 12288]` in `[-6144, 6144]`. -/
theorem svmVerify_centerSq_eq_math (v : UInt64) (hv : v.toNat < 12289) :
    (SvmVerify.centerSq v).toNat =
      (if v.toNat > 6144 then 12289 - v.toNat else v.toNat) *
      (if v.toNat > 6144 then 12289 - v.toNat else v.toNat) := by
  unfold SvmVerify.centerSq SvmVerify.qVal
  dsimp only
  by_cases h : v > (6144 : UInt64)
  · have hNat : v.toNat > 6144 := h
    have hNegSq : (v - (12289 : UInt64)) * (v - (12289 : UInt64)) =
        ((12289 : UInt64) - v) * ((12289 : UInt64) - v) := by
      apply UInt64.eq_of_toBitVec_eq
      simp only [UInt64.toBitVec_mul, UInt64.toBitVec_sub]
      have hsub : v.toBitVec - (12289 : UInt64).toBitVec = -((12289 : UInt64).toBitVec - v.toBitVec) := by
        rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]
      rw [hsub, BitVec.neg_mul, BitVec.mul_neg, BitVec.neg_neg]
    have hLe : v ≤ (12289 : UInt64) := by
      change v.toNat ≤ 12289
      omega
    have hDiff : ((12289 : UInt64) - v).toNat = 12289 - v.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hLe]
      rfl
    have hRange : 12289 - v.toNat ≤ 6144 := by omega
    have hSq : (12289 - v.toNat) * (12289 - v.toNat) < 2^64 := by
      have : (12289 - v.toNat) * (12289 - v.toNat) ≤ 6144 * 6144 := Nat.mul_le_mul hRange hRange
      omega
    simp only [h, hNat, ↓reduceIte, hNegSq, UInt64.toNat_mul, hDiff, Nat.mod_eq_of_lt hSq]
  · have hNat : ¬(v.toNat > 6144) := h
    have hLe : v.toNat ≤ 6144 := by omega
    have hSq : v.toNat * v.toNat < 2^64 := by
      have : v.toNat * v.toNat ≤ 6144 * 6144 := Nat.mul_le_mul hLe hLe
      omega
    simp only [h, hNat, ↓reduceIte, UInt64.toNat_mul, Nat.mod_eq_of_lt hSq]

/-- SvmVerify CT forward butterfly outputs stay strictly canonical (< q = 12289). -/
theorem svmVerify_fwdBfly_canonical (au bu z : UInt64) :
    let t := (bu * z) % SvmVerify.qVal
    ((au + t) % SvmVerify.qVal).toNat < 12289 ∧
    ((au + SvmVerify.qVal - t) % SvmVerify.qVal).toNat < 12289 := by
  dsimp only [SvmVerify.qVal]
  constructor <;> {
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  }

/-- SvmVerify GS inverse butterfly outputs stay strictly canonical (< q = 12289). -/
theorem svmVerify_invBfly_canonical (uu vu z : UInt64) :
    ((uu + vu) % SvmVerify.qVal).toNat < 12289 ∧
    (((uu + SvmVerify.qVal - vu) * z) % SvmVerify.qVal).toNat < 12289 := by
  dsimp only [SvmVerify.qVal]
  constructor <;> {
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  }

/-- FIPS 206 Golomb-Rice decoded coefficient is always strictly canonical (< 12289)
    whenever `absVal <= 6144` and `-0` is rejected (`!(sign == 1 && absVal == 0)`). -/
theorem svmVerify_golombRice_canonical (sign absVal : UInt64)
    (hBound : absVal.toNat ≤ 6144)
    (hNoNegZero : (!(sign == 1 && absVal == 0)) = true) :
    (if sign == 1 then SvmVerify.qVal - absVal else absVal).toNat < 12289 := by
  dsimp only [SvmVerify.qVal]
  by_cases hs : (sign == 1) = true
  · simp only [hs, ↓reduceIte]
    have hPos : absVal.toNat > 0 := by
      cases Nat.eq_zero_or_pos absVal.toNat with
      | inl h0 =>
        have hEq0 : absVal = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))
        simp [hs, hEq0] at hNoNegZero
      | inr hp => exact hp
    have hLe : absVal ≤ (12289 : UInt64) := by
      change absVal.toNat ≤ 12289
      omega
    rw [UInt64.toNat_sub_of_le _ _ hLe]
    change 12289 - absVal.toNat < 12289
    omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem u64_mul_mod_left (x y : UInt64)
    (hx : x.toNat < 4 * 12289) (hy : y.toNat < 12289) :
    (x * y) % SvmVerify.qVal = ((x % SvmVerify.qVal) * y) % SvmVerify.qVal := by
  dsimp only [SvmVerify.qVal]
  have hq : (12289 : UInt64).toNat = 12289 := rfl
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((x * y) % (12289 : UInt64)).toNat = (((x % (12289 : UInt64)) * y) % (12289 : UInt64)).toNat
  have h1 : x.toNat * y.toNat < 2^64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hy); omega
  have hxm : (x % (12289 : UInt64)).toNat < 12289 := by
    rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have h2 : (x % (12289 : UInt64)).toNat * y.toNat < 2^64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hxm) (Nat.le_of_lt hy); omega
  rw [UInt64.toNat_mod, UInt64.toNat_mul, Nat.mod_eq_of_lt h1,
      UInt64.toNat_mod, UInt64.toNat_mul, Nat.mod_eq_of_lt h2,
      UInt64.toNat_mod, hq]
  exact (Nat.mod_mul_mod x.toNat y.toNat 12289).symm

private theorem u64_add_mod_left (x y : UInt64)
    (hx : x.toNat < 4 * 12289) (hy : y.toNat < 4 * 12289) :
    (x + y) % SvmVerify.qVal = ((x % SvmVerify.qVal) + y) % SvmVerify.qVal := by
  dsimp only [SvmVerify.qVal]
  have hq : (12289 : UInt64).toNat = 12289 := rfl
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((x + y) % (12289 : UInt64)).toNat = (((x % (12289 : UInt64)) + y) % (12289 : UInt64)).toNat
  have hxm : (x % (12289 : UInt64)).toNat < 12289 := by
    rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have h1 : x.toNat + y.toNat < 2^64 := by omega
  have h2 : (x % (12289 : UInt64)).toNat + y.toNat < 2^64 := by omega
  rw [UInt64.toNat_mod, UInt64.toNat_add, Nat.mod_eq_of_lt h1,
      UInt64.toNat_mod, UInt64.toNat_add, Nat.mod_eq_of_lt h2,
      UInt64.toNat_mod, hq]
  exact (Nat.mod_add_mod x.toNat 12289 y.toNat).symm

private theorem u64_add_q_sub_mod_left (x y : UInt64)
    (hx : x.toNat < 4 * 12289) (hy : y.toNat < 12289) :
    (x + SvmVerify.qVal - y) % SvmVerify.qVal = ((x % SvmVerify.qVal) + SvmVerify.qVal - y) % SvmVerify.qVal := by
  dsimp only [SvmVerify.qVal]
  have hq : (12289 : UInt64).toNat = 12289 := rfl
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((x + (12289 : UInt64) - y) % (12289 : UInt64)).toNat =
         (((x % (12289 : UInt64)) + (12289 : UInt64) - y) % (12289 : UInt64)).toNat
  have hxm : (x % (12289 : UInt64)).toNat < 12289 := by
    rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have hL : (x + (12289 : UInt64)).toNat = x.toNat + 12289 := by rw [UInt64.toNat_add, hq]; omega
  have hR : (x % (12289 : UInt64) + (12289 : UInt64)).toNat = (x % (12289 : UInt64)).toNat + 12289 := by
    rw [UInt64.toNat_add, hq]; omega
  have hleL : y ≤ x + (12289 : UInt64) := by change y.toNat ≤ (x + (12289 : UInt64)).toNat; omega
  have hleR : y ≤ x % (12289 : UInt64) + (12289 : UInt64) := by
    change y.toNat ≤ (x % (12289 : UInt64) + (12289 : UInt64)).toNat; omega
  rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hleL, hL,
      UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hleR, hR,
      UInt64.toNat_mod, hq]
  have e1 : x.toNat + 12289 - y.toNat = x.toNat + (12289 - y.toNat) := by omega
  have e2 : x.toNat % 12289 + 12289 - y.toNat = x.toNat % 12289 + (12289 - y.toNat) := by omega
  rw [e1, e2]
  exact (Nat.mod_add_mod x.toNat 12289 (12289 - y.toNat)).symm

/-- Exact UInt64 equivalence of the lazy Radix-4 forward CT butterfly (`fwdRadix4At`)
    to two sequential canonical radix-2 CT butterfly layers for all canonical inputs `< 12289`.
    Guarantees zero UInt64 overflow and zero underflow across all 4 outputs. -/
theorem svmVerify_fwdRadix4_lazy_equiv
    (a0 a1 a2 a3 za zb0 zb1 : UInt64)
    (ha0 : a0.toNat < 12289) (ha1 : a1.toNat < 12289)
    (hzb0 : zb0.toNat < 12289) (hzb1 : zb1.toNat < 12289) :
    let q := SvmVerify.qVal
    let t2 := (a2 * za) % q
    let t3 := (a3 * za) % q
    let u0 := a0 + t2
    let u2 := a0 + q - t2
    let s1 := ((a1 + t3) * zb0) % q
    let s3 := ((a1 + q - t3) * zb1) % q
    let r0 := (u0 + s1) % q
    let r1 := (u0 + q - s1) % q
    let r2 := (u2 + s3) % q
    let r3 := (u2 + q - s3) % q
    let u0c := (a0 + t2) % q
    let u2c := (a0 + q - t2) % q
    let u1c := (a1 + t3) % q
    let u3c := (a1 + q - t3) % q
    let s1c := (u1c * zb0) % q
    let s3c := (u3c * zb1) % q
    r0 = (u0c + s1c) % q ∧
    r1 = (u0c + q - s1c) % q ∧
    r2 = (u2c + s3c) % q ∧
    r3 = (u2c + q - s3c) % q := by
  have hq : SvmVerify.qVal.toNat = 12289 := rfl
  have ht2 : ((a2 * za) % SvmVerify.qVal).toNat < 12289 := by rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have ht3 : ((a3 * za) % SvmVerify.qVal).toNat < 12289 := by rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have hu0 : (a0 + (a2 * za) % SvmVerify.qVal).toNat < 4 * 12289 := by rw [UInt64.toNat_add]; omega
  have hu1 : (a1 + (a3 * za) % SvmVerify.qVal).toNat < 4 * 12289 := by rw [UInt64.toNat_add]; omega
  have ha0q : (a0 + SvmVerify.qVal).toNat = a0.toNat + 12289 := by rw [UInt64.toNat_add, hq]; omega
  have ha1q : (a1 + SvmVerify.qVal).toNat = a1.toNat + 12289 := by rw [UInt64.toNat_add, hq]; omega
  have hle2 : (a2 * za) % SvmVerify.qVal ≤ a0 + SvmVerify.qVal := by
    change ((a2 * za) % SvmVerify.qVal).toNat ≤ (a0 + SvmVerify.qVal).toNat; omega
  have hle3 : (a3 * za) % SvmVerify.qVal ≤ a1 + SvmVerify.qVal := by
    change ((a3 * za) % SvmVerify.qVal).toNat ≤ (a1 + SvmVerify.qVal).toNat; omega
  have hu2 : (a0 + SvmVerify.qVal - (a2 * za) % SvmVerify.qVal).toNat < 4 * 12289 := by
    rw [UInt64.toNat_sub_of_le _ _ hle2, ha0q]; omega
  have hu3 : (a1 + SvmVerify.qVal - (a3 * za) % SvmVerify.qVal).toNat < 4 * 12289 := by
    rw [UInt64.toNat_sub_of_le _ _ hle3, ha1q]; omega
  have hs1Eq := u64_mul_mod_left (a1 + (a3 * za) % SvmVerify.qVal) zb0 hu1 hzb0
  have hs3Eq := u64_mul_mod_left (a1 + SvmVerify.qVal - (a3 * za) % SvmVerify.qVal) zb1 hu3 hzb1
  have hs1 : (((a1 + (a3 * za) % SvmVerify.qVal) * zb0) % SvmVerify.qVal).toNat < 12289 := by
    rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have hs3 : (((a1 + SvmVerify.qVal - (a3 * za) % SvmVerify.qVal) * zb1) % SvmVerify.qVal).toNat < 12289 := by
    rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  dsimp only
  rw [← hs1Eq, ← hs3Eq]
  exact ⟨
    u64_add_mod_left _ _ hu0 (by omega),
    u64_add_q_sub_mod_left _ _ hu0 hs1,
    u64_add_mod_left _ _ hu2 (by omega),
    u64_add_q_sub_mod_left _ _ hu2 hs3
  ⟩

/-- Exact UInt64 equivalence of the lazy Radix-4 inverse GS butterfly (`invRadix4At`)
    to two sequential canonical radix-2 GS butterfly layers for all canonical inputs `< 12289`.
    Proves the `u0 + 2*q - u2` lazy subtraction never underflows and agrees mod q. -/
theorem svmVerify_invRadix4_lazy_equiv
    (a0 a1 a2 a3 zb : UInt64)
    (ha0 : a0.toNat < 12289) (ha1 : a1.toNat < 12289)
    (ha2 : a2.toNat < 12289) (ha3 : a3.toNat < 12289)
    (hzb : zb.toNat < 12289) :
    let q := SvmVerify.qVal
    let q2 := SvmVerify.q2Val
    let u0 := a0 + a1
    let u2 := a2 + a3
    let u0c := (a0 + a1) % q
    let u2c := (a2 + a3) % q
    (u0 + u2) % q = (u0c + u2c) % q ∧
    ((u0 + q2 - u2) * zb) % q = ((u0c + q - u2c) * zb) % q := by
  have hq : SvmVerify.qVal.toNat = 12289 := rfl
  have hq2 : SvmVerify.q2Val.toNat = 24578 := rfl
  have hu0 : (a0 + a1).toNat = a0.toNat + a1.toNat := by rw [UInt64.toNat_add]; omega
  have hu2 : (a2 + a3).toNat = a2.toNat + a3.toNat := by rw [UInt64.toNat_add]; omega
  have hu0c : ((a0 + a1) % SvmVerify.qVal).toNat < 12289 := by rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have hu2c : ((a2 + a3) % SvmVerify.qVal).toNat < 12289 := by rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  dsimp only
  constructor
  · have h1 := u64_add_mod_left (a0 + a1) (a2 + a3) (by omega) (by omega)
    have h2 := u64_add_mod_left (a2 + a3) ((a0 + a1) % SvmVerify.qVal) (by omega) (by omega)
    rw [h1, UInt64.add_comm ((a0 + a1) % SvmVerify.qVal) (a2 + a3), h2, UInt64.add_comm]
  · have hL1 : (a0 + a1 + SvmVerify.q2Val).toNat = (a0 + a1).toNat + 24578 := by rw [UInt64.toNat_add, hq2]; omega
    have hR1 : ((a0 + a1) % SvmVerify.qVal + SvmVerify.qVal).toNat = ((a0 + a1) % SvmVerify.qVal).toNat + 12289 := by
      rw [UInt64.toNat_add, hq]; omega
    have hleL : a2 + a3 ≤ a0 + a1 + SvmVerify.q2Val := by
      change (a2 + a3).toNat ≤ (a0 + a1 + SvmVerify.q2Val).toNat; omega
    have hleR : (a2 + a3) % SvmVerify.qVal ≤ (a0 + a1) % SvmVerify.qVal + SvmVerify.qVal := by
      change ((a2 + a3) % SvmVerify.qVal).toNat ≤ ((a0 + a1) % SvmVerify.qVal + SvmVerify.qVal).toNat; omega
    have hsubL : (a0 + a1 + SvmVerify.q2Val - (a2 + a3)).toNat = (a0 + a1).toNat + 24578 - (a2 + a3).toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hleL, hL1]
    have hsubR : ((a0 + a1) % SvmVerify.qVal + SvmVerify.qVal - (a2 + a3) % SvmVerify.qVal).toNat =
                 ((a0 + a1) % SvmVerify.qVal).toNat + 12289 - ((a2 + a3) % SvmVerify.qVal).toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hleR, hR1]
    have hDiffEq : (a0 + a1 + SvmVerify.q2Val - (a2 + a3)) % SvmVerify.qVal =
                   ((a0 + a1) % SvmVerify.qVal + SvmVerify.qVal - (a2 + a3) % SvmVerify.qVal) % SvmVerify.qVal := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((a0 + a1 + SvmVerify.q2Val - (a2 + a3)) % SvmVerify.qVal).toNat =
             (((a0 + a1) % SvmVerify.qVal + SvmVerify.qVal - (a2 + a3) % SvmVerify.qVal) % SvmVerify.qVal).toNat
      rw [UInt64.toNat_mod, hsubL, UInt64.toNat_mod, hsubR, UInt64.toNat_mod, UInt64.toNat_mod, hq]
      omega
    rw [u64_mul_mod_left (a0 + a1 + SvmVerify.q2Val - (a2 + a3)) zb (by omega) hzb,
        hDiffEq,
        ← u64_mul_mod_left ((a0 + a1) % SvmVerify.qVal + SvmVerify.qVal - (a2 + a3) % SvmVerify.qVal) zb (by omega) hzb]

/-- Exact UInt64 equivalence of the lazy pointwise multiplication in `fusedCoreBlock`:
    multiplying an unreduced `f < 3*q` by `h < q` mod `q` matches reducing `f % q` first. -/
theorem svmVerify_fusedCore_mul_equiv (f h : UInt64)
    (hf : f.toNat < 3 * 12289) (hh : h.toNat < 12289) :
    (f * h) % SvmVerify.qVal = ((f % SvmVerify.qVal) * h) % SvmVerify.qVal :=
  u64_mul_mod_left f h (by omega) hh

/-- Exact UInt64 equivalence of the lazy subtraction in `fusedInv256Lane`:
    skipping `% q` on `uu + vu` and computing `(c0 + 2*q - (uu + vu)) % q`
    never underflows and equals `(c0 + q - (uu + vu) % q) % q`. -/
theorem svmVerify_fusedInv256_lazy_equiv (c0 uu vu : UInt64)
    (hc0 : c0.toNat < 12289) (huu : uu.toNat < 12289) (hvu : vu.toNat < 12289) :
    (c0 + SvmVerify.q2Val - (uu + vu)) % SvmVerify.qVal =
    (c0 + SvmVerify.qVal - (uu + vu) % SvmVerify.qVal) % SvmVerify.qVal := by
  have hq : SvmVerify.qVal.toNat = 12289 := rfl
  have hq2 : SvmVerify.q2Val.toNat = 24578 := rfl
  have huv : (uu + vu).toNat = uu.toNat + vu.toNat := by rw [UInt64.toNat_add]; omega
  have huvm : ((uu + vu) % SvmVerify.qVal).toNat < 12289 := by
    rw [UInt64.toNat_mod, hq]; exact Nat.mod_lt _ (by decide)
  have hL : (c0 + SvmVerify.q2Val).toNat = c0.toNat + 24578 := by rw [UInt64.toNat_add, hq2]; omega
  have hR : (c0 + SvmVerify.qVal).toNat = c0.toNat + 12289 := by rw [UInt64.toNat_add, hq]; omega
  have hleL : uu + vu ≤ c0 + SvmVerify.q2Val := by change (uu + vu).toNat ≤ (c0 + SvmVerify.q2Val).toNat; omega
  have hleR : (uu + vu) % SvmVerify.qVal ≤ c0 + SvmVerify.qVal := by
    change ((uu + vu) % SvmVerify.qVal).toNat ≤ (c0 + SvmVerify.qVal).toNat; omega
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((c0 + SvmVerify.q2Val - (uu + vu)) % SvmVerify.qVal).toNat =
         ((c0 + SvmVerify.qVal - (uu + vu) % SvmVerify.qVal) % SvmVerify.qVal).toNat
  rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hleL, hL,
      UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hleR, hR,
      UInt64.toNat_mod, hq]
  omega

end LeanPqc.Falcon
