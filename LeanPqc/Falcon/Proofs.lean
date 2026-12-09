/-
  LeanPqc.Falcon.Proofs
  Formal verification of Falcon-512 algebraic & SvmVerify invariants.

  Proved (pure Lean 4 kernel, zero sorry, zero native_decide):
    - Parameter invariants (q ≡ 1 mod 2n, polynomial dimensions)
    - SvmVerify centered squared norm equivalence against exact mathematical centered norm
    - SvmVerify CT forward & GS inverse butterfly modular range (< q = 12289)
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

end LeanPqc.Falcon
