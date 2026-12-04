/-
  LeanPqc.Falcon.Verify
  Falcon-512 signature verification.

  Verification algorithm:
    1. c = HashToPoint(nonce || msg)  -- hash message to polynomial
    2. s1 = c - s2 * h (mod q)       -- recover s1 from signature + public key
    3. Check ||(s1, s2)||² ≤ β²      -- norm bound check

  This is verification only. Signing stays off-chain.
-/

import LeanPqc.Falcon.Types
import LeanPqc.Falcon.Poly
import LeanPqc.Hash.Keccak256

namespace LeanPqc.Falcon

open LeanPqc.Hash

/-- Hash a message to a polynomial in Z_q[x]/(x^n+1).
    Uses SHAKE-256 in the real spec; we use iterated Keccak-256
    as a placeholder that produces the right structure.
    A production implementation would use the SHAKE-256 XOF. -/
def hashToPoint (nonce : Array UInt8) (msg : Array UInt8) : Poly :=
  -- Hash nonce || msg, then expand to n coefficients mod q
  let seed := keccak256 (nonce ++ msg)
  let coeffs := Array.range n |>.map fun i =>
    -- Expand: hash(seed || i) to get uniform bytes, reduce mod q
    let ib0 : UInt8 := (i % 256).toUInt8
    let ib1 : UInt8 := (i / 256).toUInt8
    let h := keccak256 (seed ++ #[ib0, ib1])
    let v := (h.getD 0 0).toNat * 256 + (h.getD 1 0).toNat
    natModQ v
  { coeffs := coeffs }

/-- Verify a Falcon-512 signature.
    Returns true if the signature is valid for the given message and public key.

    Steps:
    1. Compute c = HashToPoint(nonce || msg)
    2. Compute s1 = c - s2 * h (mod q, mod x^n+1)
    3. Check ||(s1, s2)||² ≤ β² -/
def verify (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  -- Step 1: hash message to polynomial
  let c := hashToPoint sig.nonce msg
  -- Step 2: compute s1 = c - s2 * h
  let s2h := Poly.mul sig.s2 pk.h
  let s1 := Poly.sub c s2h
  -- Step 3: norm bound check
  let normSq := Poly.sqNorm s1 + Poly.sqNorm sig.s2
  normSq ≤ betaSq

end LeanPqc.Falcon
