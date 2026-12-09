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
    rejection sampling. FIPS 204 Algorithm 14 (CoeffFromThreeBytes) +
    Algorithm 30 (RejNTTPoly).
    Each 3-byte group yields one 23-bit candidate: z = b0 + 2^8*b1 + 2^16*(b2 & 127).
    Accept if z < q. -/
def rejNttPoly (seed : Array UInt8) : Poly :=
  let xofOutput := shake128 seed (3 * 1024)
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
        -- FIPS 204 CoeffFromThreeBytes: 23-bit candidate
        let z := b0 + (b1 <<< 8) + ((b2 &&& 0x7F) <<< 16)
        let acc' := if z < q then acc.push z else acc
        sampleCoeffs xof (pos + 3) acc' fuel'

/-- ExpandA: generate k x l matrix A from seed rho.
    A[i][j] = RejNTTPoly(rho || j || i). FIPS 204 Algorithm 32. -/
def expandA (rho : Array UInt8) : Array (Array Poly) :=
  Array.range k |>.map fun i =>
    Array.range l |>.map fun j =>
      rejNttPoly (rho ++ #[j.toUInt8, i.toUInt8])

/-! ### SampleInBall (FIPS 204 Algorithm 31) -/

/-- Rejection sampling: draw bytes from xof starting at pos,
    reject values >= bound, return (accepted value, new pos).
    Uses fuel to prove termination. -/
private def rejLoop (xof : Array UInt8) (pos bound fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, pos)  -- fallback: should never happen with enough XOF output
  | fuel' + 1 =>
    let sample := (xof.getD pos 0).toNat
    if sample < bound then (sample, pos + 1)
    else rejLoop xof (pos + 1) bound fuel'

/-- SampleInBall: generate challenge polynomial c from c_tilde.
    c has exactly tau = 49 nonzero coefficients, each +1 or -1.
    FIPS 204 Algorithm 31: first 8 bytes of SHAKE-256 output provide
    sign bits, then rejection sampling for positions.
    For each index i from n-tau to n-1:
      draw bytes from XOF, reject values >= i+1, use accepted value as j.
      Swap coefficients at positions i and j, set c[j] = ±1 based on sign bit. -/
def sampleInBall (cTilde : Array UInt8) : Poly :=
  -- Generate enough XOF output: 8 sign bytes + rejection samples
  -- Worst case: tau positions, each needing multiple draws. 1024 is generous.
  let xofOutput := shake256 cTilde 1024
  let initCoeffs := Array.replicate n (0 : Int)
  -- First 8 bytes encode sign bits (tau = 49, need 49 sign bits = 7 bytes,
  -- but FIPS 204 uses 8 bytes = 64 bits for lambda/4 = 48..64 range)
  let signBits := xofOutput.extract 0 8
  let (coeffs, _) := List.range tau |>.foldl (fun (coeffs, pos) idx =>
    let i := n - tau + idx
    -- Rejection sampling: find j in [0, i] uniformly
    let (j, pos') := rejLoop xofOutput pos (i + 1) (xofOutput.size - pos)
    -- Sign from the pre-extracted sign bits
    let signByteIdx := idx / 8
    let signBitIdx := idx % 8
    let signByte := (signBits.getD signByteIdx 0).toNat
    let sign : Int := if (signByte >>> signBitIdx) &&& 1 == 0 then 1 else -1
    -- Fisher-Yates swap: c[i] = c[j], c[j] = ±1
    let cj := coeffs.getD j 0
    let coeffs' := coeffs.setIfInBounds i cj |>.setIfInBounds j sign
    (coeffs', pos')
  ) (initCoeffs, 8)  -- start sampling after 8 sign bytes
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

/-- Serialize a public key back to bytes for hashing.
    PK = rho (32 bytes) || t1_packed (1920 bytes).
    t1 coefficients are unsigned 10-bit values packed little-endian. -/
def serializePK (pk : PublicKey) : Array UInt8 :=
  let t1Bytes := pk.t1.polys.foldl (fun acc p =>
    -- Pack n=256 coefficients at 10 bits each = 320 bytes per poly
    let polyBytes := List.range (n / 4) |>.foldl (fun a group =>
      -- Pack 4 coefficients into 5 bytes (4 * 10 = 40 bits)
      let c0 := (p.coeffs.getD (group * 4) 0).toNat % 1024
      let c1 := (p.coeffs.getD (group * 4 + 1) 0).toNat % 1024
      let c2 := (p.coeffs.getD (group * 4 + 2) 0).toNat % 1024
      let c3 := (p.coeffs.getD (group * 4 + 3) 0).toNat % 1024
      let b0 := (c0 &&& 0xFF).toUInt8
      let b1 := (((c0 >>> 8) ||| (c1 <<< 2)) &&& 0xFF).toUInt8
      let b2 := (((c1 >>> 6) ||| (c2 <<< 4)) &&& 0xFF).toUInt8
      let b3 := (((c2 >>> 4) ||| (c3 <<< 6)) &&& 0xFF).toUInt8
      let b4 := ((c3 >>> 2) &&& 0xFF).toUInt8
      a ++ #[b0, b1, b2, b3, b4]
    ) #[]
    acc ++ polyBytes
  ) #[]
  pk.rho ++ t1Bytes

/-- Verify an ML-DSA-65 signature. Full FIPS 204 Algorithm 3 implementation. -/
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
    -- Step 7: compute c_tilde' = SHAKE-256(mu || encode(w1), 48) for ML-DSA-65 (lambda/4 = 48)
    -- FIPS 204 Algorithm 3 (pure ML-DSA, empty context):
    --   tr = SHAKE-256(pk_bytes, 64)
    --   M' = 0x00 || 0x00 || msg  (domain sep = 0, ctx len = 0)
    --   mu = SHAKE-256(tr || M', 64)
    let pkBytes := serializePK pk
    let pkHash := shake256 pkBytes 64
    let msgPrime := #[0x00, 0x00] ++ msg
    let mu := shake256 (pkHash ++ msgPrime) 64
    let w1Encoded := encodeW1 w1
    let cTildeRecomputed := shake256 (mu ++ w1Encoded) 48
    -- Step 8: check c_tilde == c_tilde'
    sig.cTilde == cTildeRecomputed

end LeanPqc.MlDsa
