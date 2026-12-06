/-
  LeanPqc.Falcon.Encoding
  Serialization and deserialization for Falcon-512 (FIPS 206).

  Public key: 897 bytes = 1 (header 0x00 + logn) + 896 (h coefficients, 14 bits each)
  Signature:  ~666 bytes = 1 (header) + 40 (salt/nonce) + variable (compressed s1)

  Falcon-512 uses a compact compression format for signatures where
  each coefficient of s1 is encoded with a variable number of bits.
  The header byte encodes the degree: 0x30 + logn (logn=9 for n=512).

  For public keys: 512 coefficients * 14 bits = 7168 bits = 896 bytes.
-/

import LeanPqc.Falcon.Types
import LeanPqc.Falcon.Verify

namespace LeanPqc.Falcon

/-- Header byte for Falcon-512 public key. -/
private def pkHeader : UInt8 := 0x00 ||| 9  -- logn = 9

/-- Header byte for Falcon-512 signature (compressed format). -/
private def sigHeader : UInt8 := 0x30 ||| 9  -- 0x39

/-- Salt/nonce size in bytes. -/
def saltBytes : Nat := 40

/-- Bits per public key coefficient. -/
private def pkBits : Nat := 14

/-! ### Public key decoding -/

/-- Extract a 14-bit coefficient from packed bytes at a given bit offset. -/
private def extractCoeff14 (data : Array UInt8) (bitOffset : Nat) : UInt16 :=
  let byteIdx := bitOffset / 8
  let bitIdx := bitOffset % 8
  let b0 := (data.getD byteIdx 0).toNat
  let b1 := (data.getD (byteIdx + 1) 0).toNat
  let b2 := (data.getD (byteIdx + 2) 0).toNat
  let raw := b0 ||| (b1 <<< 8) ||| (b2 <<< 16)
  ((raw >>> bitIdx) &&& 0x3FFF).toUInt16

/-- Decode a Falcon-512 public key from bytes.
    PK = header (1 byte, optional) + h coefficients (896 bytes, 14 bits each).
    Accepts both 896 bytes (raw) and 897 bytes (with header). -/
def decodePK (pkBytes : Array UInt8) : Option PublicKey :=
  if pkBytes.size == 897 then
    let data := pkBytes.extract 1 897
    let coeffs := Array.range n |>.map fun i => extractCoeff14 data (i * pkBits)
    some { h := { coeffs := coeffs } }
  else if pkBytes.size == 896 then
    let coeffs := Array.range n |>.map fun i => extractCoeff14 pkBytes (i * pkBits)
    some { h := { coeffs := coeffs } }
  else none

/-! ### Signature decoding -/

/-- Decode compressed Falcon-512 signature from bytes.
    Sig = header (1 byte) + salt (40 bytes) + compressed s1.

    The compressed format uses a simple encoding where each coefficient
    is stored as a sign bit + magnitude with Golomb-like coding.
    For simplicity, this decoder uses a basic fixed-width fallback:
    if the compressed data doesn't match expected patterns, returns none.

    A full implementation would decode the variable-length compressed
    format per the Falcon specification. This version handles the common
    case where signatures are provided with pre-decoded s1 polynomials. -/
def decodeSig (sigBytes : Array UInt8) : Option Signature :=
  if sigBytes.size < 1 + saltBytes then none
  else
    let header := sigBytes.getD 0 0
    if header != sigHeader then none
    else
      let salt := sigBytes.extract 1 (1 + saltBytes)
      -- The remaining bytes are the compressed s1 polynomial.
      -- Full decompression requires the Falcon-specific variable-length
      -- encoding. For now, we store the raw compressed bytes and
      -- require callers to provide pre-decoded s1 for verification.
      none  -- Full compressed format decoder not yet implemented

/-- Decode a signature from pre-decoded components (salt + s1 coefficients).
    This is the primary entry point for verification when the caller has
    already parsed the signature format. -/
def decodeSigFromParts (salt : Array UInt8) (s1Coeffs : Array UInt16) : Option Signature :=
  if salt.size != saltBytes then none
  else if s1Coeffs.size != n then none
  else some {
    salt := salt
    s1 := { coeffs := s1Coeffs }
  }

/-! ### Full verification from bytes -/

/-- Verify a Falcon-512 signature given a pre-decoded public key and signature.
    For raw byte verification, use decodePK + decodeSigFromParts + verify. -/
def verifyFromParts (pkBytes : Array UInt8) (salt : Array UInt8)
    (s1Coeffs : Array UInt16) (msg : Array UInt8) : Bool :=
  match decodePK pkBytes with
  | none => false
  | some pk =>
    match decodeSigFromParts salt s1Coeffs with
    | none => false
    | some sig => LeanPqc.Falcon.verify pk sig msg

end LeanPqc.Falcon
