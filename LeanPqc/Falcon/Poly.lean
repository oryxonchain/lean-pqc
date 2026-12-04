/-
  LeanPqc.Falcon.Poly
  Polynomial arithmetic in Z_q[x]/(x^n + 1) for Falcon-512 verification.

  All operations reduce modulo q = 12289 and modulo x^512 + 1.
  Multiplication mod (x^n + 1) uses schoolbook for clarity;
  NTT would be used in a production on-chain implementation.
-/

import LeanPqc.Falcon.Types

namespace LeanPqc.Falcon

/-- Zero polynomial. -/
def Poly.zero : Poly :=
  { coeffs := Array.replicate n (0 : UInt16) }

/-- Add two polynomials mod q. -/
def Poly.add (a b : Poly) : Poly :=
  let coeffs := Array.range n |>.map fun i =>
    let ai := (a.coeffs.getD i 0).toNat
    let bi := (b.coeffs.getD i 0).toNat
    natModQ (ai + bi)
  { coeffs := coeffs }

/-- Subtract two polynomials mod q: a - b. -/
def Poly.sub (a b : Poly) : Poly :=
  let coeffs := Array.range n |>.map fun i =>
    let ai := (a.coeffs.getD i 0).toNat
    let bi := (b.coeffs.getD i 0).toNat
    -- Add q before subtracting to avoid underflow
    natModQ (ai + q - bi)
  { coeffs := coeffs }

/-- Negate a polynomial mod q. -/
def Poly.neg (a : Poly) : Poly :=
  let coeffs := a.coeffs.map fun c =>
    if c == 0 then 0 else natModQ (q - c.toNat)
  { coeffs := coeffs }

/-- Multiply two polynomials mod (x^n + 1) mod q.
    Schoolbook multiplication with reduction:
    x^n ≡ -1 (mod x^n + 1), so for i+j >= n,
    the coefficient wraps around with a sign flip. -/
def Poly.mul (a b : Poly) : Poly :=
  let init := Array.replicate n (0 : Nat)
  let result := List.range n |>.foldl (fun acc i =>
    List.range n |>.foldl (fun acc2 j =>
      let ai := (a.coeffs.getD i 0).toNat
      let bj := (b.coeffs.getD j 0).toNat
      let prod := ai * bj
      let idx := i + j
      if idx < n then
        -- Normal: add to coefficient
        let old := acc2.getD idx 0
        acc2.setIfInBounds idx ((old + prod) % q)
      else
        -- Wrap: x^n = -1, so subtract
        let wrapIdx := idx - n
        let old := acc2.getD wrapIdx 0
        acc2.setIfInBounds wrapIdx ((old + q - (prod % q)) % q)
    ) acc
  ) init
  { coeffs := result.map (fun x => x.toUInt16) }

/-- Compute the squared L2 norm of a polynomial (treating coeffs as signed).
    Coefficients are centered: if c > q/2, interpret as c - q. -/
def Poly.sqNorm (a : Poly) : Nat :=
  a.coeffs.foldl (fun acc c =>
    let cv := c.toNat
    let signed := if cv > q / 2 then (q : Int) - cv else cv
    acc + (signed * signed).toNat
  ) 0

end LeanPqc.Falcon
