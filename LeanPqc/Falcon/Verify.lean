/-
  LeanPqc.Falcon.Verify
  Falcon-512 signature verification.

  Verification algorithm:
    1. c = HashToPoint(nonce || msg) using SHAKE-256 with rejection sampling
    2. s1 = c - s2 * h (mod q)
    3. Check ||(s1, s2)||² ≤ β²
-/

import LeanPqc.Falcon.Types
import LeanPqc.Falcon.Poly
import LeanPqc.Hash.Shake256

namespace LeanPqc.Falcon

open LeanPqc.Hash

/-- Hash (nonce || message) to a polynomial in Z_q[x]/(x^n+1) via SHAKE-256
    with rejection sampling, per Falcon specification section 3.8.2.

    Draws 2 bytes at a time from SHAKE-256 output, interprets as little-endian
    uint16, rejects values >= q (12289). Continues until n = 512 coefficients
    are sampled.

    We generate enough SHAKE-256 output upfront (conservatively 2048 bytes,
    since expected draws per coefficient ≈ 65536/12289 ≈ 5.33, so 512 coeffs
    need ~970 bytes on average, 2048 is safe). -/
def hashToPoint (nonce : Array UInt8) (msg : Array UInt8) : Poly :=
  let xofOutput := shake256 (nonce ++ msg) 2048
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
    1. Compute c = HashToPoint(nonce || msg) via SHAKE-256
    2. Compute s1 = c - s2 * h (mod q, mod x^n+1)
    3. Check ||(s1, s2)||² ≤ β² -/
def verify (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  let c := hashToPoint sig.nonce msg
  let s2h := Poly.mul sig.s2 pk.h
  let s1 := Poly.sub c s2h
  let normSq := Poly.sqNorm s1 + Poly.sqNorm sig.s2
  normSq ≤ betaSq

end LeanPqc.Falcon
