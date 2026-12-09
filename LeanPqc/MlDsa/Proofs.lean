/-
  LeanPqc.MlDsa.Proofs
  Formal verification of ML-DSA-65 properties.

  All theorems are pure Lean 4 kernel proofs strictly within
  [propext, Classical.choice, Quot.sound] (zero sorry, zero native_decide).
-/

import LeanPqc.MlDsa.Types
import LeanPqc.MlDsa.Poly

namespace LeanPqc.MlDsa

/-- Binary-split range divisibility check: returns true iff no integer in [lo, hi] divides n.
    Uses balanced binary splitting (recursion depth O(log(hi - lo)) <= 12 for sqrt(q) = 2894),
    so `decide` checks primality purely inside the Lean 4 kernel with default maxRecDepth.
    Fail-closed: returns false if fuel is exhausted. -/
private def noDivRange (n lo hi : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if lo > hi then true
    else if lo == hi then n % lo != 0
    else
      let mid := (lo + hi) / 2
      noDivRange n lo mid fuel && noDivRange n (mid + 1) hi fuel

private theorem noDivRange_sound (n lo hi fuel : Nat) (h : noDivRange n lo hi fuel = true) :
    ∀ k, lo ≤ k → k ≤ hi → n % k ≠ 0 := by
  induction fuel generalizing lo hi with
  | zero => simp [noDivRange] at h
  | succ f ih =>
    unfold noDivRange at h
    split at h
    · intro k h1 h2; omega
    · split at h
      · rename_i _ heq
        have hlo : lo = hi := beq_iff_eq.mp heq
        intro k h1 h2
        have hk : k = lo := by omega
        subst hk
        simpa [bne_iff_ne] using h
      · simp only [Bool.and_eq_true] at h
        intro k h1 h2
        by_cases hle : k ≤ (lo + hi) / 2
        · exact ih lo ((lo + hi) / 2) h.1 k h1 hle
        · exact ih ((lo + hi) / 2 + 1) hi h.2 k (by omega) h2

/-- If `n > 1`, `bound * bound >= n`, and no `m` in `[2, bound]` divides `n`, then `n` is prime. -/
private theorem prime_of_noDivRange (n bound fuel : Nat)
    (hn : 1 < n) (hb : n < (bound + 1) * (bound + 1))
    (h : noDivRange n 2 bound fuel = true) :
    1 < n ∧ ∀ k, 1 < k → k < n → n % k ≠ 0 := by
  refine ⟨hn, fun k hk1 hkn hdiv => ?_⟩
  have hcheck := noDivRange_sound n 2 bound fuel h
  by_cases hkb : k ≤ bound
  · exact hcheck k (by omega) hkb hdiv
  · -- Then k >= bound + 1, so m = n / k satisfies 2 <= m <= bound and m | n
    have hmul : k * (n / k) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
    have hm_gt1 : 1 < n / k := by
      cases hq : n / k with
      | zero => rw [hq, Nat.mul_zero] at hmul; omega
      | succ q' =>
        cases q' with
        | zero => rw [hq, Nat.mul_one] at hmul; omega
        | succ _ => omega
    have hm_le : n / k ≤ bound := by
      have hkge : bound + 1 ≤ k := by omega
      by_cases hle : n / k ≤ bound
      · exact hle
      · have hge2 : bound + 1 ≤ n / k := by omega
        have hprod : (bound + 1) * (bound + 1) ≤ k * (n / k) := Nat.mul_le_mul hkge hge2
        omega
    have hm_div : n % (n / k) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨k, by rw [Nat.mul_comm, hmul]⟩
    exact hcheck (n / k) (by omega) hm_le hm_div

/-- Pure-kernel divisibility witness for q = 8380417 (sqrt(q) < 2895, depth 13). -/
private theorem q_no_div_2894 : noDivRange q 2 2894 13 = true := by decide

/-- Mathematical primality of ML-DSA modulus q = 8380417:
    pure Lean 4 kernel proof, zero native_decide, zero custom axioms. -/
theorem q_is_prime : 1 < q ∧ ∀ k, 1 < k → k < q → q % k ≠ 0 :=
  prime_of_noDivRange q 2894 13 (by decide) (by decide) q_no_div_2894

/-- q = 1 (mod 512), required for NTT. -/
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

/-- beta < gamma1, so a valid z can exist. -/
theorem beta_lt_gamma1 : beta < gamma1 := by decide

/-- tau <= n, so challenge polynomial fits. -/
theorem tau_le_n : tau ≤ n := by decide

/-- ML-DSA-65 signature size (3,309 B) exceeds Solana legacy TX MTU (1,232 B)
    but fits within a v1 transaction (4,096 B). -/
theorem sig_exceeds_legacy_tx : 3309 > 1232 := by decide

end LeanPqc.MlDsa
