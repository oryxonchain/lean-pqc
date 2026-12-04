/-
  LeanPqc.Falcon.Proofs
  Formal verification of Falcon-512 properties.

  Proved: polynomial dimension invariants, modular arithmetic.
  NOT proved: completeness (needs signing algorithm with Gaussian sampling),
              unforgeability (needs SIS hardness assumption).
  NOT tested: no Falcon test vector yet, verification is unvalidated.
-/

import LeanPqc.Falcon.Types
import LeanPqc.Falcon.Poly
import LeanPqc.Falcon.Verify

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

end LeanPqc.Falcon
