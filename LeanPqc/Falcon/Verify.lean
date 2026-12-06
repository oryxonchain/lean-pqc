/-
  LeanPqc.Falcon.Verify
  Falcon-512 signature verification.

  Per the Falcon specification and reference implementation:
    1. c = HashToPoint(salt || msg) using SHAKE-256 with rejection sampling
    2. s0 = c - s1 * h (mod q, mod x^n+1)
    3. Check ||(s0, s1)||^2 <= beta^2

  The signature encodes s1 (not s2). s0 is computed during verification.
  Naming follows the reference implementation (tprest/falcon.py).
-/

import LeanPqc.Falcon.Types
import LeanPqc.Falcon.Poly
import LeanPqc.Hash.Shake256

namespace LeanPqc.Falcon

open LeanPqc.Hash

/-- Hash (salt || message) to a polynomial in Z_q[x]/(x^n+1) via SHAKE-256
    with rejection sampling, per Falcon reference implementation.

    Draws 2 bytes at a time from SHAKE-256 output, interprets as big-endian
    uint16. Accepts values < 5*q = 61445 and reduces mod q. This matches
    the reference (tprest/falcon.py hash_to_point) which uses a rejection
    bound of 5*q to minimize bias while keeping rejection rate ~6%.

    XOF output: we generate 2*n*5 = 5120 bytes upfront, providing comfortable
    headroom for worst-case rejection rates (~6% per sample). -/
def hashToPoint (salt : Array UInt8) (msg : Array UInt8) : Poly :=
  let xofOutput := shake256 (salt ++ msg) 5120
  let coeffs := sampleCoeffs xofOutput 0 #[]
  { coeffs := coeffs }
where
  /-- Sample n coefficients via rejection: read 2 bytes BE, reject if >= 5*q. -/
  sampleCoeffs (xof : Array UInt8) (pos : Nat) (acc : Array UInt16) : Array UInt16 :=
    if acc.size >= n then
      acc.extract 0 n
    else if pos + 1 >= xof.size then
      acc ++ Array.replicate (n - acc.size) 0
    else
      -- Falcon reference: big-endian uint16, t = (byte[0] << 8) | byte[1]
      let hi := (xof.getD pos 0).toUInt16
      let lo := (xof.getD (pos + 1) 0).toUInt16
      let t := lo ||| (hi <<< 8)
      -- Accept if t < 5*q = 61445, then reduce mod q
      if t.toNat < 5 * q then
        sampleCoeffs xof (pos + 2) (acc.push (natModQ t.toNat))
      else
        sampleCoeffs xof (pos + 2) acc
  termination_by xof.size - pos + (n - acc.size)

/-- Verify a Falcon-512 signature.
    1. Compute c = HashToPoint(salt || msg) via SHAKE-256
    2. Compute s0 = c - s1 * h (mod q, mod x^n+1)
    3. Check ||(s0, s1)||^2 <= beta^2

    The signature contains s1 (the short polynomial). s0 is recomputed
    from s1, the public key h, and the hash of the message. -/
def verify (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  let c := hashToPoint sig.salt msg
  let s1h := Poly.mul sig.s1 pk.h
  let s0 := Poly.sub c s1h
  let normSq := Poly.sqNorm s0 + Poly.sqNorm sig.s1
  normSq ≤ betaSq

end LeanPqc.Falcon
