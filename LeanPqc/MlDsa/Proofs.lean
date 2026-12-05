/-
  LeanPqc.MlDsa.Proofs
  Formal verification of ML-DSA-65 properties.

  Proved: polynomial dimension invariants, parameter constraints.
  NOT proved: completeness, unforgeability (needs MLWE hardness assumption).
-/

import LeanPqc.MlDsa.Types
import LeanPqc.MlDsa.Poly

namespace LeanPqc.MlDsa

/-- q is prime (by computation). -/
theorem q_is_prime : Nat.Prime q := by decide

/-- q ≡ 1 (mod 512), required for NTT. -/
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

/-- β < γ₁, so a valid z can exist. -/
theorem beta_lt_gamma1 : beta < gamma1 := by decide

/-- τ ≤ n, so challenge polynomial fits. -/
theorem tau_le_n : tau ≤ n := by decide

/-- Signature fits in a single Solana transaction.
    3,309 bytes < 1,232 bytes MTU... actually, Solana transactions
    have a 1,232-byte limit. ML-DSA-65 signatures are 3,309 bytes.
    This requires either multiple transactions or a lookup table.
    We prove the signature exceeds the single-TX limit as documentation. -/
theorem sig_exceeds_single_tx : 3309 > 1232 := by decide

end LeanPqc.MlDsa
