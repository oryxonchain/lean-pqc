/-
  LeanPqc.MlDsa.Poly
  Polynomial and vector arithmetic for ML-DSA-65 verification.

  Operations in Z_q[x]/(x^n + 1) where q = 8380417, n = 256.
  NTT-domain multiplication would be used in production; this uses
  schoolbook for clarity and correctness proofs.
-/

import LeanPqc.MlDsa.Types

namespace LeanPqc.MlDsa

/-- Zero polynomial. -/
def Poly.zero : Poly :=
  { coeffs := Array.replicate n (0 : Int) }

/-- Add two polynomials mod q. -/
def Poly.add (a b : Poly) : Poly :=
  let coeffs := Array.range n |>.map fun i =>
    modQ ((a.coeffs.getD i 0) + (b.coeffs.getD i 0))
  { coeffs := coeffs }

/-- Subtract two polynomials mod q. -/
def Poly.sub (a b : Poly) : Poly :=
  let coeffs := Array.range n |>.map fun i =>
    modQ ((a.coeffs.getD i 0) - (b.coeffs.getD i 0))
  { coeffs := coeffs }

/-- Negate a polynomial mod q. -/
def Poly.neg (a : Poly) : Poly :=
  let coeffs := a.coeffs.map fun c => modQ (-c)
  { coeffs := coeffs }

/-- Multiply two polynomials mod (x^n + 1) mod q.
    Schoolbook with negacyclic reduction. -/
def Poly.mul (a b : Poly) : Poly :=
  let init := Array.replicate n (0 : Int)
  let result := List.range n |>.foldl (fun acc i =>
    List.range n |>.foldl (fun acc2 j =>
      let ai := a.coeffs.getD i 0
      let bj := b.coeffs.getD j 0
      let prod := ai * bj
      let idx := i + j
      if idx < n then
        let old := acc2.getD idx 0
        acc2.setIfInBounds idx (modQ (old + prod))
      else
        let wrapIdx := idx - n
        let old := acc2.getD wrapIdx 0
        acc2.setIfInBounds wrapIdx (modQ (old - prod))
    ) acc
  ) init
  { coeffs := result }

/-- Infinity norm of a polynomial (centered representation).
    Coefficients are in [0, q-1]; those > q/2 are interpreted as negative. -/
def Poly.infNorm (a : Poly) : Nat :=
  a.coeffs.foldl (fun acc c =>
    let cv := c.toNat
    let centered := if cv > q / 2 then q - cv else cv
    max acc centered
  ) 0

/-- Zero vector. -/
def PolyVec.zero (len : Nat) : PolyVec :=
  { polys := Array.replicate len Poly.zero }

/-- Add two vectors. -/
def PolyVec.add (a b : PolyVec) : PolyVec :=
  let polys := Array.range a.polys.size |>.map fun i =>
    Poly.add (a.polys.getD i Poly.zero) (b.polys.getD i Poly.zero)
  { polys := polys }

/-- Dot product of two vectors (inner product). -/
def PolyVec.dot (a b : PolyVec) : Poly :=
  let n := min a.polys.size b.polys.size
  List.range n |>.foldl (fun acc i =>
    Poly.add acc (Poly.mul (a.polys.getD i Poly.zero) (b.polys.getD i Poly.zero))
  ) Poly.zero

/-- Max infinity norm across all polynomials in a vector. -/
def PolyVec.infNorm (v : PolyVec) : Nat :=
  v.polys.foldl (fun acc p => max acc (Poly.infNorm p)) 0

end LeanPqc.MlDsa
