/-
  LeanPqc.MlDsa.Rounding
  Rounding and decomposition functions for ML-DSA-65 (FIPS 204).

  These implement the HighBits/LowBits decomposition that is central
  to the Fiat-Shamir with Aborts paradigm used by Dilithium/ML-DSA.

  Reference: FIPS 204 Algorithms 35-38 and pq-crystals/dilithium rounding.c

  For ML-DSA-65: GAMMA2 = (q-1)/32 = 261888, ALPHA = 2*GAMMA2 = 523776.
-/

import LeanPqc.MlDsa.Types
import LeanPqc.MlDsa.Poly

namespace LeanPqc.MlDsa

/-- ALPHA = 2 * gamma2. The decomposition granularity. -/
def alpha : Nat := 2 * gamma2  -- 523776

/-- Number of distinct high-bits values: (q-1)/ALPHA = 16 for gamma2=(q-1)/32. -/
def highBitsModulus : Nat := 16

/-- Power2Round: decompose a into (a1, a0) where a = a1 * 2^d + a0
    with -2^(d-1) < a0 <= 2^(d-1).
    FIPS 204 Algorithm 35. -/
def power2Round (a : Int) : Int × Int :=
  let aPos := ((a % q + q) % q).toNat  -- ensure positive representative
  let a1 := (aPos + (1 <<< (d - 1)) - 1) / (1 <<< d)
  let a0 : Int := aPos - a1 * (1 <<< d)
  (a1, a0)

/-- Decompose: split a into high bits a1 and low bits a0 such that
    a mod+ q = a1 * ALPHA + a0 with -ALPHA/2 < a0 <= ALPHA/2,
    except when a1 = (q-1)/ALPHA, set a1 = 0 and a0 = a - q.
    FIPS 204 Algorithm 36.

    For gamma2 = (q-1)/32:
      a1 = ((a + 127) >> 7) * 1025 + (1 << 21)) >> 22) & 15
      a0 = a - a1 * 2 * gamma2
      if a0 > (q-1)/2 then a0 -= q -/
def decompose (a : Int) : Int × Int :=
  let aPos := ((a % q + q) % q).toNat
  -- Step 1: approximate division by ALPHA using bit tricks from reference
  let r := (aPos + 127) / 128  -- equivalent to (a + 127) >> 7
  let a1Nat := ((r * 1025 + (1 <<< 21)) / (1 <<< 22)) % highBitsModulus
  -- Step 2: compute low bits
  let a0 : Int := aPos - a1Nat * alpha
  -- Step 3: special case reduction
  let a0' : Int := if a0 > (q - 1) / 2 then a0 - q else a0
  (a1Nat, a0')

/-- HighBits: extract the high bits of a. -/
def highBits (a : Int) : Int :=
  let (a1, _) := decompose a
  a1

/-- LowBits: extract the low bits of a. -/
def lowBits (a : Int) : Int :=
  let (_, a0) := decompose a
  a0

/-- MakeHint: compute hint bit indicating whether the low bits of the
    input element overflow into the high bits.
    Returns 1 if overflow, 0 otherwise.
    FIPS 204 Algorithm 37. -/
def makeHint (a0 a1 : Int) : Int :=
  let g2 : Int := gamma2
  if a0 > g2 || a0 < -g2 || (a0 == -g2 && a1 != 0) then 1
  else 0

/-- UseHint: correct high bits according to hint.
    If hint = 0, return HighBits(a).
    If hint = 1, adjust by +1 or -1 depending on sign of LowBits(a).
    FIPS 204 Algorithm 38.

    For gamma2 = (q-1)/32: result is in [0, 15], wraps mod 16. -/
def useHint (a : Int) (hint : Int) : Int :=
  let (a1, a0) := decompose a
  if hint == 0 then a1
  else
    -- gamma2 = (q-1)/32 case
    if a0 > 0 then (a1 + 1) % highBitsModulus
    else (a1 - 1 + highBitsModulus) % highBitsModulus

/-- Apply UseHint element-wise to a polynomial, using hint polynomial. -/
def useHintPoly (r : Poly) (hint : Poly) : Poly :=
  let coeffs := Array.range n |>.map fun i =>
    let ri := r.coeffs.getD i 0
    let hi := hint.coeffs.getD i 0
    useHint ri hi
  { coeffs := coeffs }

/-- Apply UseHint element-wise to a polynomial vector. -/
def useHintVec (r : PolyVec) (hint : PolyVec) : PolyVec :=
  let polys := Array.range r.polys.size |>.map fun i =>
    useHintPoly (r.polys.getD i Poly.zero) (hint.polys.getD i Poly.zero)
  { polys := polys }

/-- HighBits on a polynomial. -/
def highBitsPoly (r : Poly) : Poly :=
  { coeffs := r.coeffs.map highBits }

/-- HighBits on a polynomial vector. -/
def highBitsVec (r : PolyVec) : PolyVec :=
  { polys := r.polys.map highBitsPoly }

end LeanPqc.MlDsa
