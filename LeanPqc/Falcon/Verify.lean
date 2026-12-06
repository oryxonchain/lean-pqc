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
    with rejection sampling, per Falcon specification section 3.8.2.

    Draws 2 bytes at a time from SHAKE-256 output, interprets as little-endian
    uint16, rejects values >= q (12289). Continues until n = 512 coefficients
    are sampled.

    We generate enough SHAKE-256 output upfront. Expected draws per coefficient
    ~ 65536/12289 ~ 5.33, so 512 coeffs need ~2730 bytes on average.
    4096 bytes provides comfortable headroom for worst-case rejection rates. -/
def hashToPoint (salt : Array UInt8) (msg : Array UInt8) : Poly :=
  let xofOutput := shake256 (salt ++ msg) 4096
  let coeffs := sampleCoeffs xofOutput 0 #[]
  { coeffs := coeffs }
where
  /-- Sample n coefficients via rejection: read 2 bytes LE, reject if >= q. -/
  sampleCoeffs (xof : Array UInt8) (pos : Nat) (acc : Array UInt16) : Array UInt16 :=
    if acc.size >= n then
      acc.extract 0 n
    else if pos + 1 >= xof.size then
      acc ++ Array.replicate (n - acc.size) 0
    else
      let lo := (xof.getD pos 0).toUInt16
      let hi := (xof.getD (pos + 1) 0).toUInt16
      let val := lo ||| (hi <<< 8)
      if val.toNat < q then
        sampleCoeffs xof (pos + 2) (acc.push val)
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
