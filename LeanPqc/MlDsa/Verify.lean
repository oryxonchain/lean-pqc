/-
  LeanPqc.MlDsa.Verify
  ML-DSA-65 (FIPS 204) signature verification.

  Verification algorithm (FIPS 204 Algorithm 3):
    1. Decode pk to (ρ, t1)
    2. Decode sig to (c_tilde, z, h)
    3. Check ||z||_∞ < γ₁ - β
    4. Expand matrix A from ρ via SHAKE-128
    5. Compute c from c_tilde via SampleInBall
    6. Compute w'_approx = A·z - c·t1·2^d
    7. Apply UseHint to get w'_1
    8. Recompute c_tilde' = H(tr || w'_1)
    9. Check c_tilde == c_tilde' and hint weight ≤ ω

  Status: Type definitions and verification skeleton. Matrix expansion
  (ExpandA via SHAKE-128) and SampleInBall are not yet implemented.
  Contributions welcome.
-/

import LeanPqc.MlDsa.Types
import LeanPqc.MlDsa.Poly

namespace LeanPqc.MlDsa

/-- Check that all coefficients of z are in (-γ₁+β, γ₁-β).
    This is the first check in verification and can reject early. -/
def checkZNorm (z : PolyVec) : Bool :=
  z.infNorm < gamma1 - beta

/-- Check that the hint h has at most ω nonzero coefficients total.
    Each hint polynomial should be binary (0 or 1). -/
def checkHintWeight (h : PolyVec) : Bool :=
  let total := h.polys.foldl (fun acc p =>
    acc + p.coeffs.foldl (fun c x => c + if x != 0 then 1 else 0) 0
  ) 0
  total ≤ omega

/-- Verify an ML-DSA-65 signature.
    Returns false with reason until ExpandA and SampleInBall are implemented.

    The verification skeleton checks what it can:
    1. z norm bound
    2. hint weight bound
    The full verification (steps 4-9) requires SHAKE-128 matrix expansion
    which is not yet implemented. -/
def verify (_pk : PublicKey) (sig : Signature) (_msg : Array UInt8) : Bool :=
  -- Step 1: check z norm bound (can reject early, no matrix needed)
  if !checkZNorm sig.z then false
  -- Step 2: check hint weight
  else if !checkHintWeight sig.h then false
  -- Steps 3-6: full verification requires ExpandA (SHAKE-128) and SampleInBall
  -- TODO: implement SHAKE-128 XOF for matrix expansion
  -- TODO: implement SampleInBall for challenge polynomial
  -- TODO: compute w'_approx = A·z - c·t1·2^d
  -- TODO: apply UseHint, recompute c_tilde
  else false  -- explicitly return false until full verification is implemented

end LeanPqc.MlDsa
