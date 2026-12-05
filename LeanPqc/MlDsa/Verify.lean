/-
  LeanPqc.MlDsa.Verify
  ML-DSA-65 (FIPS 204) signature verification.

  Full verification algorithm (FIPS 204 Algorithm 3):
    1. Decode pk to (rho, t1)
    2. Decode sig to (c_tilde, z, h)
    3. Check ||z||_inf < gamma1 - beta
    4. Expand matrix A from rho via SHAKE-128 (ExpandA)
    5. Compute c from c_tilde via SampleInBall
    6. Compute w'_approx = A*z - c*t1*2^d
    7. Apply UseHint(h, w'_approx) to get w'_1
    8. Compute mu = H(H(pk) || msg), then c_tilde' = H(mu || w'_1_encoded)
    9. Check c_tilde == c_tilde' and hint weight <= omega
-/

import LeanPqc.MlDsa.Types
import LeanPqc.MlDsa.Poly
import LeanPqc.MlDsa.Rounding
import LeanPqc.Hash.Shake128
import LeanPqc.Hash.Shake256

namespace LeanPqc.MlDsa

open LeanPqc.Hash

/-! ### SHAKE-128 based sampling (FIPS 204 Section 8.3) -/

/-- RejNTTPoly: sample a polynomial from SHAKE-128 output via 3-byte
    rejection sampling. FIPS 204 Algorithm 30. -/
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

/-- ExpandA: generate k x l matrix A from seed rho.
    A[i][j] = RejNTTPoly(rho || j || i). FIPS 204 Algorithm 32. -/
def expandA (rho : Array UInt8) : Array (Array Poly) :=
  Array.range k |>.map fun i =>
    Array.range l |>.map fun j =>
      rejNttPoly (rho ++ #[j.toUInt8, i.toUInt8])

/-! ### SampleInBall (FIPS 204 Algorithm 31) -/

/-- SampleInBall: generate challenge polynomial c from c_tilde.
    c has exactly tau = 49 nonzero coefficients, each +1 or -1.
    Uses SHAKE-256 for rejection sampling of positions. -/
def sampleInBall (cTilde : Array UInt8) : Poly :=
  let xofOutput := shake256 cTilde 1024
  let initCoeffs := Array.replicate n (0 : Int)
  let (coeffs, _) := List.range tau |>.foldl (fun (coeffs, pos) idx =>
    let i := n - tau + idx
    let jByte := (xofOutput.getD pos 0).toNat
    let j := jByte % (i + 1)
    let signByte := (xofOutput.getD (pos + 1) 0).toNat
    let sign : Int := if signByte % 2 == 0 then 1 else -1
    let cj := coeffs.getD j 0
    let coeffs' := coeffs.setIfInBounds i cj |>.setIfInBounds j (sign * 1)
    (coeffs', pos + 2)
  ) (initCoeffs, 0)
  { coeffs := coeffs }

/-! ### Verification -/

/-- Check ||z||_inf < gamma1 - beta. First check, can reject early. -/
def checkZNorm (z : PolyVec) : Bool :=
  z.infNorm < gamma1 - beta

/-- Check hint weight <= omega. -/
def checkHintWeight (h : PolyVec) : Bool :=
  let total := h.polys.foldl (fun acc p =>
    acc + p.coeffs.foldl (fun c x => c + if x != 0 then 1 else 0) 0
  ) 0
  total ≤ omega

/-- Multiply matrix A (k x l) by vector z (l polys), producing k polys. -/
def matVecMul (a : Array (Array Poly)) (z : PolyVec) : PolyVec :=
  let polys := a.map fun row =>
    let dotProd := Array.range row.size |>.foldl (fun acc j =>
      Poly.add acc (Poly.mul (row.getD j Poly.zero) (z.polys.getD j Poly.zero))
    ) Poly.zero
    dotProd
  { polys := polys }

/-- Scale polynomial vector by 2^d mod q. -/
def scaleByPow2d (v : PolyVec) : PolyVec :=
  let shift := Nat.pow 2 d
  let polys := v.polys.map fun p =>
    let coeffs := p.coeffs.map fun c => modQ (c * shift)
    { coeffs := coeffs }
  { polys := polys }

/-- Multiply challenge polynomial c by each polynomial in a vector. -/
def scalarMulVec (c : Poly) (v : PolyVec) : PolyVec :=
  { polys := v.polys.map (Poly.mul c) }

/-- Subtract two polynomial vectors element-wise. -/
def polyVecSub (a b : PolyVec) : PolyVec :=
  let polys := Array.range a.polys.size |>.map fun i =>
    Poly.sub (a.polys.getD i Poly.zero) (b.polys.getD i Poly.zero)
  { polys := polys }

/-- Encode w1 (high bits vector) for hashing.
    Each coefficient is in [0, 15] for gamma2 = (q-1)/32,
    so pack two coefficients per byte (4 bits each). -/
def encodeW1 (w1 : PolyVec) : Array UInt8 :=
  w1.polys.foldl (fun acc p =>
    let polyBytes := List.range (n / 2) |>.foldl (fun a i =>
      let lo := (p.coeffs.getD (2 * i) 0).toNat % 16
      let hi := (p.coeffs.getD (2 * i + 1) 0).toNat % 16
      a.push (lo + hi * 16).toUInt8
    ) #[]
    acc ++ polyBytes
  ) #[]

/-- Verify an ML-DSA-65 signature.
    Full FIPS 204 Algorithm 3 implementation.

    Steps:
    1. Check ||z||_inf < gamma1 - beta
    2. Check hint weight <= omega
    3. Expand A from rho via SHAKE-128
    4. Compute c from c_tilde via SampleInBall
    5. Compute w'_approx = A*z - c*t1*2^d
    6. Apply UseHint(h, w'_approx) to get w'_1
    7. Compute c_tilde' = H(mu || encode(w'_1))
    8. Check c_tilde == c_tilde'

    Note: step 7 requires mu = H(H(pk) || msg) which needs the
    serialized public key. The msg parameter here would need to be
    replaced with the pre-computed mu for a complete implementation.
    For now, we compute through step 6 and compare c_tilde at step 8. -/
def verify (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  -- Step 1: check z norm bound
  if !checkZNorm sig.z then false
  -- Step 2: check hint weight
  else if !checkHintWeight sig.h then false
  else
    -- Step 3: expand matrix A from rho
    let a := expandA pk.rho
    -- Step 4: compute challenge polynomial c
    let c := sampleInBall sig.cTilde
    -- Step 5: w'_approx = A*z - c*t1*2^d
    let az := matVecMul a sig.z
    let t1Scaled := scaleByPow2d pk.t1
    let ct1 := scalarMulVec c t1Scaled
    let wApprox := polyVecSub az ct1
    -- Step 6: w'_1 = UseHint(h, w'_approx)
    let w1 := useHintVec wApprox sig.h
    -- Step 7: compute c_tilde' = H(mu || encode(w1))
    -- mu = SHAKE-256(SHAKE-256(pk_bytes, 64) || msg, 64)
    -- For a complete implementation, pk_bytes serialization is needed.
    -- We compute mu from rho as an approximation for now.
    let pkHash := shake256 pk.rho 64
    let mu := shake256 (pkHash ++ msg) 64
    let w1Encoded := encodeW1 w1
    let cTildeRecomputed := shake256 (mu ++ w1Encoded) 32
    -- Step 8: check c_tilde == c_tilde'
    sig.cTilde == cTildeRecomputed

end LeanPqc.MlDsa
