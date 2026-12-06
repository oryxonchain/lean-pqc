/-
  LeanPqc.Falcon.Encoding
  Serialization and deserialization for Falcon-512 (FIPS 206).

  Public key: 897 bytes = 1 (header 0x00 + logn) + 896 (h coefficients, 14 bits each)
  Signature:  up to 666 bytes = 1 (header 0x39) + 40 (salt/nonce) + compressed s2
              (Golomb-Rice encoded, zero-padded)

  Falcon-512 uses Golomb-Rice coding with parameter k=8 for signature
  compression. Each coefficient of s2 is encoded as:
    sign (1 bit) + abs>>8 in unary (variable 0s then 1) + abs&0xFF (8 bits)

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

/-- Golomb-Rice parameter for Falcon-512 compressed signatures. -/
private def riceBits : Nat := 8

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

/-! ### Bitstream reader for signature decompression -/

/-- Read a single bit from a byte array at a given bit position. -/
private def readBit (data : Array UInt8) (bitPos : Nat) : Bool :=
  let byteIdx := bitPos / 8
  let bitIdx := bitPos % 8
  let byte := data.getD byteIdx 0
  ((byte >>> bitIdx.toUInt8) &&& 1) == 1

/-- Read `count` bits from a byte array starting at `bitPos`, little-endian. -/
private def readBits (data : Array UInt8) (bitPos count : Nat) : Nat :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    if i >= count then acc
    else
      let bit := if readBit data (bitPos + i) then 1 else 0
      go (i + 1) (acc ||| (bit <<< i))
  go 0 0

/-! ### Compressed signature decoding (Golomb-Rice, k=8) -/

/-- Decode one Golomb-Rice encoded coefficient from compressed data.
    Format per coefficient:
      sign: 1 bit (0 = positive/zero, 1 = negative)
      high: unary code (count 0-bits until a 1-bit)
      low: 8 bits (riceBits)
    Returns (coefficient as Int, new bit position) or none on overflow. -/
private def decodeOneCoeff (data : Array UInt8) (bitPos : Nat) (maxBit : Nat)
    : Option (Int × Nat) :=
  if bitPos >= maxBit then none
  else
    -- Read sign bit
    let sign := readBit data bitPos
    let pos := bitPos + 1
    -- Read unary: count 0s until 1
    let rec countZeros (p : Nat) (count : Nat) (fuel : Nat) : Option (Nat × Nat) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if p >= maxBit then none
        else if readBit data p then some (count, p + 1)
        else countZeros (p + 1) (count + 1) fuel'
    match countZeros pos 0 1024 with  -- fuel=1024: max unary length
    | none => none
    | some (high, pos') =>
      if pos' + riceBits > maxBit then none
      else
        let low := readBits data pos' riceBits
        let absVal := (high <<< riceBits) ||| low
        let coeff : Int := if sign then -(absVal : Int) else (absVal : Int)
        some (coeff, pos' + riceBits)

/-- Decode all 512 compressed coefficients from signature data.
    Returns the s2 polynomial coefficients reduced mod q. -/
private def decodeCompressedCoeffs (data : Array UInt8) (startBit : Nat) (maxBit : Nat)
    : Option (Array UInt16) :=
  let rec go (remaining : Nat) (bitPos : Nat) (acc : Array UInt16) : Option (Array UInt16) :=
    match remaining with
    | 0 => some acc
    | r + 1 =>
      match decodeOneCoeff data bitPos maxBit with
      | none => none
      | some (coeff, newPos) =>
        let reduced := modQ coeff
        go r newPos (acc.push reduced)
  go n startBit #[]

/-- Decode a compressed Falcon-512 signature from wire format.
    Sig = header (1 byte, 0x39) + salt (40 bytes) + compressed s2.
    The compressed portion uses Golomb-Rice coding with parameter k=8.
    Remaining bytes after the compressed data must be zero (padding). -/
def decodeSig (sigBytes : Array UInt8) : Option Signature :=
  if sigBytes.size < 1 + saltBytes then none
  else
    let header := sigBytes.getD 0 0
    if header != sigHeader then none
    else
      let salt := sigBytes.extract 1 (1 + saltBytes)
      let compressedData := sigBytes.extract (1 + saltBytes) sigBytes.size
      let maxBit := compressedData.size * 8
      match decodeCompressedCoeffs compressedData 0 maxBit with
      | none => none
      | some coeffs =>
        if coeffs.size != n then none
        else some {
          salt := salt
          s1 := { coeffs := coeffs }  -- s2 in Falcon spec, s1 in our naming
        }

/-- Decode a signature from pre-decoded components (salt + s1 coefficients).
    Use this when the caller has already parsed the compressed format. -/
def decodeSigFromParts (salt : Array UInt8) (s1Coeffs : Array UInt16) : Option Signature :=
  if salt.size != saltBytes then none
  else if s1Coeffs.size != n then none
  else some {
    salt := salt
    s1 := { coeffs := s1Coeffs }
  }

/-! ### Full verification from bytes -/

/-- Verify a Falcon-512 signature from raw wire-format bytes.
    Decodes both PK (14-bit packed) and sig (Golomb-Rice compressed),
    then runs full verification (hashToPoint + poly mul + norm check). -/
def verifyFromBytes (pkBytes sigBytes msg : Array UInt8) : Bool :=
  match decodePK pkBytes, decodeSig sigBytes with
  | some pk, some sig => LeanPqc.Falcon.verify pk sig msg
  | _, _ => false

/-- Verify a Falcon-512 signature given a pre-decoded public key and signature.
    For raw byte verification, prefer verifyFromBytes. -/
def verifyFromParts (pkBytes : Array UInt8) (salt : Array UInt8)
    (s1Coeffs : Array UInt16) (msg : Array UInt8) : Bool :=
  match decodePK pkBytes with
  | none => false
  | some pk =>
    match decodeSigFromParts salt s1Coeffs with
    | none => false
    | some sig => LeanPqc.Falcon.verify pk sig msg

end LeanPqc.Falcon
