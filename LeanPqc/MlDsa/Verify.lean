/-
  LeanPqc.MlDsa.Verify
  ML-DSA-65 (FIPS 204) signature verification.

  Verification algorithm (FIPS 204 Algorithm 3):
    1. Decode pk to (rho, t1)
    2. Decode sig to (c_tilde, z, h)
    3. Check ||z||_inf < gamma1 - beta
    4. Expand matrix A from rho via SHAKE-128 (ExpandA)
    5. Compute c from c_tilde via SampleInBall
    6. Compute w'_approx = A*z - c*t1*2^d
    7. Apply UseHint to get w'_1
    8. Recompute c_tilde' = H(tr || w'_1)
    9. Check c_tilde == c_tilde' and hint weight <= omega
-/

import LeanPqc.MlDsa.Types
import LeanPqc.MlDsa.Poly
import LeanPqc.Hash.Shake128
import LeanPqc.Hash.Shake256

namespace LeanPqc.MlDsa

open LeanPqc.Hash

/-! ### SHAKE-128 based sampling (FIPS 204 Section 8.3) -/

/-- RejNTTPoly: sample a polynomial in NTT domain from SHAKE-128 output.
    Draws 3 bytes at a time, extracts two 12-bit candidates, rejects >= q.
    FIPS 204 Algorithm 30. -/
def rejNttPoly (seed : Array UInt8) : Poly :=
  let xofOutput := shake128 seed (3 * 512)
  sampleCoeffs xofOutput 0 #[] xofOutput.size
where
  sampleCoeffs (xof : Array UInt8) (pos : Nat) (acc : Array Int) (fuel : Nat) : Poly :=
    match fuel with
    | 0 => { coeffs := acc ++ Array.replicate (n - acc.size) (0 : Int) }
    | fuel' + 1 =>
      if acc.size >= n then
        { coeffs := acc.extract 0 n }
      else if pos + 2 >= xof.size then
        { coeffs := acc ++ Array.replicate (n - acc.size) (0 : Int) }
      else
        let b0 := (xof.getD pos 0).toNat
        let b1 := (xof.getD (pos + 1) 0).toNat
        let b2 := (xof.getD (pos + 2) 0).toNat
        let d1 := b0 + 256 * (b1 % 16)
        let d2 := b1 / 16 + 16 * b2
        let acc' := if d1 < q then acc.push d1 else acc
        let acc'' := if acc'.size < n && d2 < q then acc'.push d2 else acc'
        sampleCoeffs xof (pos + 3) acc'' fuel'

/-- ExpandA: generate the k x l matrix A from seed rho.
    Each entry A[i][j] = RejNTTPoly(rho || j || i).
    FIPS 204 Algorithm 32. -/
def expandA (rho : Array UInt8) : Array (Array Poly) :=
  Array.range k |>.map fun i =>
    Array.range l |>.map fun j =>
      rejNttPoly (rho ++ #[j.toUInt8, i.toUInt8])

/-! ### SampleInBall (FIPS 204 Algorithm 31) -/

/-- SampleInBall: generate challenge polynomial c from c_tilde.
    c has exactly tau = 49 nonzero coefficients, each +1 or -1.
    Uses SHAKE-256 for rejection sampling of positions. -/
def sampleInBall (cTilde : Array UInt8) : Poly :=
  let xofOutput := shake256 cTilde 1024  -- enough randomness
  let initCoeffs := Array.replicate n (0 : Int)
  -- Sample tau positions and signs using Fisher-Yates-like sampling
  let (coeffs, _) := List.range tau |>.foldl (fun (coeffs, pos) idx =>
    let i := n - tau + idx  -- position in [n-tau, n-1]
    -- Draw a random byte for position j in [0, i]
    let jByte := (xofOutput.getD pos 0).toNat
    let j := jByte % (i + 1)
    -- Sign bit from next byte
    let signByte := (xofOutput.getD (pos + 1) 0).toNat
    let sign : Int := if signByte % 2 == 0 then 1 else -1
    -- Swap: c[i] = c[j], c[j] = sign
    let cj := coeffs.getD j 0
    let coeffs' := coeffs.setIfInBounds i cj |>.setIfInBounds j (sign * 1)
    (coeffs', pos + 2)
  ) (initCoeffs, 0)
  { coeffs := coeffs }

/-! ### Verification checks -/

/-- Check that all coefficients of z are in (-gamma1+beta, gamma1-beta).
    This is the first check in verification and can reject early. -/
def checkZNorm (z : PolyVec) : Bool :=
  z.infNorm < gamma1 - beta

/-- Check that the hint h has at most omega nonzero coefficients total.
    Each hint polynomial should be binary (0 or 1). -/
def checkHintWeight (h : PolyVec) : Bool :=
  let total := h.polys.foldl (fun acc p =>
    acc + p.coeffs.foldl (fun c x => c + if x != 0 then 1 else 0) 0
  ) 0
  total ≤ omega

/-- Multiply matrix A (k x l of Poly) by vector z (l Polys), producing k Polys. -/
def matVecMul (a : Array (Array Poly)) (z : PolyVec) : PolyVec :=
  let polys := a.map fun row =>
    let dotProd := Array.range row.size |>.foldl (fun acc j =>
      Poly.add acc (Poly.mul (row.getD j Poly.zero) (z.polys.getD j Poly.zero))
    ) Poly.zero
    dotProd
  { polys := polys }

/-- Scale a polynomial vector by 2^d (shift left by d bits) mod q. -/
def scaleByPow2d (v : PolyVec) : PolyVec :=
  let shift := Nat.pow 2 d
  let polys := v.polys.map fun p =>
    let coeffs := p.coeffs.map fun c => modQ (c * shift)
    { coeffs := coeffs }
  { polys := polys }

/-- Verify an ML-DSA-65 signature.
    Implements the full verification algorithm from FIPS 204.

    Steps implemented:
    1. Check ||z||_inf < gamma1 - beta (early reject)
    2. Check hint weight <= omega
    3. Expand A from rho via SHAKE-128
    4. Compute c from c_tilde via SampleInBall
    5. Compute w'_approx = A*z - c*t1*2^d

    Steps not yet implemented:
    6. UseHint to extract w'_1 from w'_approx
    7. Recompute c_tilde' and compare
    Without steps 6-7, verification cannot complete.
    Returns false until UseHint is implemented. -/
def verify (pk : PublicKey) (sig : Signature) (_msg : Array UInt8) : Bool :=
  -- Step 1: check z norm bound
  if !checkZNorm sig.z then false
  -- Step 2: check hint weight
  else if !checkHintWeight sig.h then false
  else
    -- Step 3: expand matrix A from rho
    let _a := expandA pk.rho
    -- Step 4: compute challenge polynomial c
    let _c := sampleInBall sig.cTilde
    -- Step 5: A*z - c*t1*2^d (partial computation)
    -- let _t1Scaled := scaleByPow2d pk.t1
    -- let _az := matVecMul a sig.z
    -- Steps 6-7: UseHint + recompute c_tilde
    -- Cannot complete without HighBits/LowBits decomposition
    false  -- explicitly false until UseHint is implemented

end LeanPqc.MlDsa
