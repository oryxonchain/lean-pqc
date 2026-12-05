/-
  LeanPqc.Falcon.Types
  Core data types for Falcon-512 signature verification.

  Falcon is a lattice-based signature scheme selected by NIST (FIPS 206 draft).
  Based on NTRU lattices with the GPV framework.

  Parameters (Falcon-512):
    - Degree: n = 512
    - Modulus: q = 12289 (prime, q ≡ 1 mod 2n)
    - Public key: 897 bytes
    - Signature: ~666 bytes (variable, compressed)
    - Security: 128-bit classical, 103-bit quantum (NIST Level I)

  Verification algorithm:
    1. Hash message to polynomial c = HashToPoint(msg, nonce)
    2. Decode compressed signature to get polynomial s2
    3. Compute s1 = c - s2 * h (mod q) where h is the public key
    4. Check that ||(s1, s2)|| ≤ β (the norm bound)

  We implement verification only. Signing requires the secret key
  (NTRU trapdoor) and Gaussian sampling, which stays off-chain.
-/

namespace LeanPqc.Falcon

/-- Falcon-512 degree. -/
def n : Nat := 512

/-- Falcon-512 modulus. Must be prime, q ≡ 1 (mod 2n). -/
def q : Nat := 12289

/-- Squared norm bound for Falcon-512 verification.
    β² = 34034726 (from the Falcon specification). -/
def betaSq : Nat := 34034726

/-- A polynomial in Z_q[x]/(x^n + 1), represented as coefficients.
    Each coefficient is in [0, q-1]. -/
structure Poly where
  coeffs : Array UInt16
  deriving Repr, BEq

/-- A Falcon-512 public key: polynomial h in Z_q[x]/(x^n + 1). -/
structure PublicKey where
  h : Poly
  deriving Repr

/-- A Falcon-512 signature: salt (40 bytes) + short polynomial s1.
    The reference implementation calls this s1; s0 is recomputed during
    verification as s0 = HashToPoint(salt||msg) - s1*h. -/
structure Signature where
  salt : Array UInt8       -- 40 bytes
  s1   : Poly              -- decoded from compressed format
  deriving Repr

/-- Reduce a signed integer modulo q to [0, q-1]. -/
@[inline] def modQ (x : Int) : UInt16 :=
  let r := x % (q : Int)
  if r < 0 then (r + q).toNat.toUInt16 else r.toNat.toUInt16

/-- Reduce a Nat modulo q. -/
@[inline] def natModQ (x : Nat) : UInt16 :=
  (x % q).toUInt16

end LeanPqc.Falcon
