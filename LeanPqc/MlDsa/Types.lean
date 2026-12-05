/-
  LeanPqc.MlDsa.Types
  Core data types for ML-DSA-65 (NIST FIPS 204) signature verification.

  ML-DSA (formerly CRYSTALS-Dilithium) is a lattice-based digital signature
  scheme standardized by NIST in FIPS 204 (August 2024). Based on the hardness
  of the Module Learning With Errors (MLWE) problem.

  Parameters (ML-DSA-65, security level 3):
    - Ring dimension: n = 256
    - Modulus: q = 8380417 (prime)
    - Matrix dimensions: k = 6, l = 5
    - Public key: 1,952 bytes
    - Signature: 3,309 bytes
    - Security: 192-bit classical, 128-bit quantum (NIST Level 3)

  Verification algorithm:
    1. Decode public key to (ρ, t1) where ρ seeds the matrix A
    2. Decode signature to (c_tilde, z, h)
    3. Expand A from ρ using SHAKE-128
    4. Compute w'_1 = UseHint(h, A·z - c·t1·2^d)
    5. Recompute c_tilde' = H(μ || w'_1)
    6. Check c_tilde == c_tilde' and ||z||_∞ < γ_1 - β
-/

namespace LeanPqc.MlDsa

/-- Ring dimension. -/
def n : Nat := 256

/-- Modulus. Prime, q ≡ 1 (mod 2n). -/
def q : Nat := 8380417

/-- Matrix rows (security level 3). -/
def k : Nat := 6

/-- Matrix columns (security level 3). -/
def l : Nat := 5

/-- Dropped bits from t (power of 2^d). -/
def d : Nat := 13

/-- Coefficient range for z: γ₁ = 2^19. -/
def gamma1 : Nat := 524288

/-- Low-bits range: γ₂ = (q-1)/32. -/
def gamma2 : Nat := 261888

/-- Number of ±1 coefficients in challenge c: τ = 49. -/
def tau : Nat := 49

/-- Max hint weight: ω = 55. -/
def omega : Nat := 55

/-- Norm bound: β = τ · η where η = 4. -/
def beta : Nat := 196

/-- A polynomial in Z_q[x]/(x^n + 1). -/
structure Poly where
  coeffs : Array Int
  deriving Repr, BEq

/-- A vector of polynomials. -/
structure PolyVec where
  polys : Array Poly
  deriving Repr, BEq

/-- ML-DSA-65 public key: seed ρ (32 bytes) + compressed t1. -/
structure PublicKey where
  rho : Array UInt8        -- 32 bytes, seeds matrix A
  t1  : PolyVec            -- k polynomials, upper bits of t
  deriving Repr

/-- ML-DSA-65 signature: challenge hash + response z + hint h. -/
structure Signature where
  cTilde : Array UInt8     -- 32 bytes, challenge seed
  z      : PolyVec         -- l polynomials, response vector
  h      : PolyVec         -- k polynomials, hint (sparse, ≤ ω nonzero)
  deriving Repr

/-- Reduce modulo q to [0, q-1]. -/
@[inline] def modQ (x : Int) : Int :=
  let r := x % (q : Int)
  if r < 0 then r + q else r

end LeanPqc.MlDsa
