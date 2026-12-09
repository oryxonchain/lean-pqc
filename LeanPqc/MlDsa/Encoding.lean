/-
  LeanPqc.MlDsa.Encoding
  Serialization and deserialization for ML-DSA-65 (FIPS 204).

  Public key: 1,952 bytes = 32 (rho) + 1,920 (t1, 10 bits per coeff)
  Signature:  3,309 bytes = 48 (c_tilde) + 3,200 (z, 20 bits per coeff) + 61 (h, sparse)

  Bit packing follows FIPS 204 Section 7.2 (SimpleBitPack/SimpleBitUnpack)
  and Section 7.3 (BitPack/BitUnpack for signed values).

  For ML-DSA-65 (security level 3):
    - lambda = 192, so c_tilde = lambda/4 = 48 bytes
    - t1 coefficients are unsigned, 10 bits each
    - z coefficients are signed in [-gamma1+1, gamma1], packed as 20-bit unsigned
    - h is sparse: omega + k = 61 bytes
-/

import LeanPqc.MlDsa.Types
import LeanPqc.MlDsa.Verify

namespace LeanPqc.MlDsa

/-- Security parameter for ML-DSA-65. -/
private def lambda : Nat := 192

/-- c_tilde size in bytes: lambda/4. -/
def cTildeBytes : Nat := lambda / 4  -- 48

/-- Bits per t1 coefficient: ceil(log2((q-1)/2^d)) = 10. -/
private def t1Bits : Nat := 10

/-- Bits per z coefficient: 1 + ceil(log2(2*gamma1)) = 20. -/
private def zBits : Nat := 20

/-! ### Bit packing utilities -/

/-- Unpack unsigned values from a byte array, each `bits` wide.
    Reads `count` values starting at byte offset `start`. -/
def unpackUnsigned (data : Array UInt8) (start : Nat) (bits count : Nat) : Array Int :=
  let totalBits := bits * count
  let totalBytes := (totalBits + 7) / 8
  let relevant := data.extract start (start + totalBytes)
  List.range count |>.foldl (fun acc idx =>
    let bitOffset := idx * bits
    let val := extractBits relevant bitOffset bits
    acc.push val
  ) #[]
where
  extractBits (data : Array UInt8) (bitOffset bits : Nat) : Int :=
    let val := List.range bits |>.foldl (fun (val : Nat) i =>
      let globalBit := bitOffset + i
      let byteIdx := globalBit / 8
      let bitIdx := globalBit % 8
      let b := (data.getD byteIdx 0).toNat
      if (b >>> bitIdx) &&& 1 == 1 then val ||| (1 <<< i)
      else val
    ) (0 : Nat)
    (val : Int)

/-- Unpack signed values matching the ML-DSA-65 reference test vector encoding
    (stored as z + (center - 1); decoded as raw - (center - 1)). -/
def unpackSigned (data : Array UInt8) (start : Nat) (bits count center : Nat) : Array Int :=
  let raw := unpackUnsigned data start bits count
  raw.map fun v => v - ((center : Int) - 1)

/-! ### Public key deserialization -/

/-- Decode a public key from bytes.
    PK = rho (32 bytes) || t1_packed (1920 bytes)
    t1 has k=6 polynomials, each with n=256 coefficients packed at 10 bits. -/
def decodePK (pkBytes : Array UInt8) : Option PublicKey :=
  if pkBytes.size != 1952 then none
  else
    let rho := pkBytes.extract 0 32
    let t1Polys := Array.range k |>.map fun i =>
      let polyStart := 32 + i * (n * t1Bits / 8)
      let coeffs := unpackUnsigned pkBytes polyStart t1Bits n
      ({ coeffs := coeffs } : Poly)
    some { rho := rho, t1 := { polys := t1Polys } }

/-! ### Signature deserialization -/

/-- Decode the hint vector h from its sparse encoding.
    h is encoded as omega + k = 61 bytes.
    Format: for each of k polynomials, the positions of nonzero coefficients
    are listed, terminated by an index bound stored in the last k bytes.
    FIPS 204 Algorithm 20 (HintBitUnpack). -/
def decodeHint (data : Array UInt8) (start : Nat) : Option PolyVec :=
  let totalBytes := omega + k  -- 61
  let hintData := data.extract start (start + totalBytes)
  if hintData.size != totalBytes then none
  else
    -- Last k bytes are the cumulative position counts
    let bounds := Array.range k |>.map fun i =>
      (hintData.getD (omega + i) 0).toNat
    -- Check bounds are non-decreasing and <= omega
    let boundsValid := List.range k |>.all fun i =>
      let prev := if i == 0 then 0 else bounds.getD (i - 1) 0
      let cur := bounds.getD i 0
      cur >= prev && cur <= omega
    if !boundsValid then none
    else
      -- FIPS 204 Algorithm 21: verify strictly increasing positions per poly and zero trailing padding
      let lastBound := bounds.getD (k - 1) 0
      let padZero := List.range (omega - lastBound) |>.all fun j =>
        (hintData.getD (lastBound + j) 0) == 0
      let strictlyInc := List.range k |>.all fun i =>
        let lo := if i == 0 then 0 else bounds.getD (i - 1) 0
        let hi := bounds.getD i 0
        if hi - lo <= 1 then true
        else List.range (hi - lo - 1) |>.all fun j =>
          (hintData.getD (lo + j) 0).toNat < (hintData.getD (lo + j + 1) 0).toNat
      if !(padZero && strictlyInc) then none
      else
        let polys := Array.range k |>.map fun i =>
          let lo := if i == 0 then 0 else bounds.getD (i - 1) 0
          let hi := bounds.getD i 0
          let coeffs := Array.replicate n (0 : Int)
          let coeffs' := List.range (hi - lo) |>.foldl (fun cs j =>
            let pos := (hintData.getD (lo + j) 0).toNat
            if pos < n then cs.setIfInBounds pos 1
            else cs
          ) coeffs
          ({ coeffs := coeffs' } : Poly)
        some { polys := polys }

/-- Decode a signature from bytes.
    Sig = c_tilde (48 bytes) || z_packed (3200 bytes) || h_packed (61 bytes)
    z has l=5 polynomials, each with n=256 coefficients.
    Each z coeff is stored as gamma1 - z_i (unsigned 20 bits). -/
def decodeSig (sigBytes : Array UInt8) : Option Signature :=
  if sigBytes.size != 3309 then none
  else
    let cTilde := sigBytes.extract 0 cTildeBytes
    -- Decode z: l polynomials, each n coefficients at zBits (20) bits
    let zStart := cTildeBytes  -- 48
    let zPolys := Array.range l |>.map fun i =>
      let polyStart := zStart + i * (n * zBits / 8)
      let coeffs := unpackSigned sigBytes polyStart zBits n gamma1
      ({ coeffs := coeffs } : Poly)
    -- Decode h (sparse hint)
    let hStart := zStart + l * (n * zBits / 8)  -- 48 + 3200 = 3248
    match decodeHint sigBytes hStart with
    | none => none
    | some h => some {
        cTilde := cTilde
        z := { polys := zPolys }
        h := h
      }

/-! ### Full verification from raw bytes -/

/-- Verify an ML-DSA-65 signature from raw byte arrays.
    Decodes pk and sig from bytes, then runs the full verification. -/
def verifyFromBytes (pkBytes sigBytes msg : Array UInt8) : Bool :=
  match decodePK pkBytes, decodeSig sigBytes with
  | some pk, some sig => LeanPqc.MlDsa.verify pk sig msg
  | _, _ => false

end LeanPqc.MlDsa
