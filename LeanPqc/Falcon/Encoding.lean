/-
  LeanPqc.Falcon.Encoding
  Serialization and deserialization for Falcon-512 (FIPS 206 / tprest/falcon.py).

  Public key: 897 bytes = 1 (header 0x09) + 896 (h coefficients, 14 bits each, big-endian)
  Signature:  compressed format = 1 (header 0x39) + 40 (salt/nonce) + compressed s1
              (MSB-first Golomb-Rice with k=7 low bits, zero-padded).

  Per Falcon-512 reference (encoding.py):
    For each coefficient:
      1. sign: 1 bit (1 = negative, 0 = positive/zero)
      2. low:  7 bits, MSB-first (abs(c) & 0x7F)
      3. high: unary (abs(c) >> 7 zero bits followed by a 1 bit)
    Invalid if:
      - sign == 1 and abs == 0 (-0 is forbidden for unique encoding)
      - trailing padding bits after the 512th coefficient are non-zero
-/

import LeanPqc.Falcon.Types
import LeanPqc.Falcon.Verify

namespace LeanPqc.Falcon

/-- Header byte for Falcon-512 public key (0x00 | log2(512)). -/
private def pkHeader : UInt8 := 0x09

/-- Header byte for Falcon-512 compressed signature (0x30 | log2(512)). -/
private def sigHeader : UInt8 := 0x39

/-- Salt/nonce size in bytes. -/
def saltBytes : Nat := 40

/-- Bits per public key coefficient. -/
private def pkBits : Nat := 14

/-- Golomb-Rice low-bit width for Falcon-512 compressed signatures (k=7). -/
private def riceBits : Nat := 7

/-! ### MSB-first bitstream reader -/

/-- Read a single bit from a byte array at `bitPos`, MSB-first within each byte. -/
private def readBitMSB (data : Array UInt8) (bitPos : Nat) : Bool :=
  let byteIdx := bitPos / 8
  let bitIdx := 7 - (bitPos % 8)
  let byte := data.getD byteIdx 0
  ((byte >>> bitIdx.toUInt8) &&& 1) == 1

/-- Read `count` bits from a byte array starting at `bitPos`, MSB-first. -/
private def readBitsMSB (data : Array UInt8) (bitPos count : Nat) : Nat :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    if i >= count then acc
    else
      let bit := if readBitMSB data (bitPos + i) then 1 else 0
      go (i + 1) ((acc <<< 1) ||| bit)
  go 0 0

/-! ### Public key decoding -/

/-- Extract a 14-bit big-endian coefficient starting at `bitOffset`. -/
private def extractCoeff14BE (data : Array UInt8) (bitOffset : Nat) : Nat :=
  readBitsMSB data bitOffset pkBits

/-- Decode a Falcon-512 public key from bytes.
    Accepts 897 bytes (header 0x09 + 896 bytes) or 896 bytes (raw packed h).
    Rejects any coefficient >= q = 12289. -/
def decodePK (pkBytes : Array UInt8) : Option PublicKey :=
  let data? : Option (Array UInt8) :=
    if pkBytes.size == 897 then
      if pkBytes.getD 0 0 == pkHeader then some (pkBytes.extract 1 897) else none
    else if pkBytes.size == 896 then
      some pkBytes
    else none
  match data? with
  | none => none
  | some data =>
    let rec go (remaining : Nat) (idx : Nat) (acc : Array UInt16) : Option (Array UInt16) :=
      match remaining with
      | 0 => some acc
      | r + 1 =>
        let v := extractCoeff14BE data (idx * pkBits)
        if v >= q then none
        else go r (idx + 1) (acc.push v.toUInt16)
    match go n 0 #[] with
    | none => none
    | some coeffs => some { h := { coeffs := coeffs } }

/-! ### Compressed signature decoding (Falcon-512 Golomb-Rice, k=7, MSB-first) -/

/-- Decode one Falcon-512 Golomb-Rice coefficient:
    sign (1 bit) -> low (7 bits MSB-first) -> unary high (0s then 1).
    Rejects -0 for canonical encoding. -/
private def decodeOneCoeff (data : Array UInt8) (bitPos : Nat) (maxBit : Nat)
    : Option (Int × Nat) :=
  if bitPos + 1 + riceBits >= maxBit then none
  else
    let sign := readBitMSB data bitPos
    let low := readBitsMSB data (bitPos + 1) riceBits
    let unaryStart := bitPos + 1 + riceBits
    let rec countZeros (p : Nat) (count : Nat) (fuel : Nat) : Option (Nat × Nat) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if p >= maxBit then none
        else if readBitMSB data p then some (count, p + 1)
        else countZeros (p + 1) (count + 1) fuel'
    match countZeros unaryStart 0 1024 with
    | none => none
    | some (high, nextPos) =>
      let absVal := (high <<< riceBits) ||| low
      -- Enforce unique encoding of 0: reject -0
      if sign && absVal == 0 then none
      else
        let coeff : Int := if sign then -(absVal : Int) else (absVal : Int)
        some (coeff, nextPos)

/-- Check that all remaining padding bits in [bitPos, maxBit) are zero. -/
private def checkZeroPadding (data : Array UInt8) (bitPos maxBit : Nat) : Bool :=
  let rec go (p : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => p >= maxBit
    | f + 1 =>
      if p >= maxBit then true
      else if readBitMSB data p then false
      else go (p + 1) f
  go bitPos (maxBit - bitPos)

/-- Decode all 512 compressed coefficients and verify zero trailing padding. -/
private def decodeCompressedCoeffs (data : Array UInt8) (startBit : Nat) (maxBit : Nat)
    : Option (Array UInt16) :=
  let rec go (remaining : Nat) (bitPos : Nat) (acc : Array UInt16) : Option (Array UInt16) :=
    match remaining with
    | 0 =>
      if checkZeroPadding data bitPos maxBit then some acc else none
    | r + 1 =>
      match decodeOneCoeff data bitPos maxBit with
      | none => none
      | some (coeff, newPos) =>
        go r newPos (acc.push (modQ coeff))
  go n startBit #[]

/-- Decode a compressed Falcon-512 signature from FIPS 206 wire format.
    Sig = header (0x39) + salt (40 bytes) + Golomb-Rice compressed s1 (k=7, MSB-first). -/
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
          s1 := { coeffs := coeffs }
        }

/-- Decode a signature from pre-decoded components (salt + s1 coefficients). -/
def decodeSigFromParts (salt : Array UInt8) (s1Coeffs : Array UInt16) : Option Signature :=
  if salt.size != saltBytes then none
  else if s1Coeffs.size != n then none
  else if !(s1Coeffs.all (·.toNat < q)) then none
  else some {
    salt := salt
    s1 := { coeffs := s1Coeffs }
  }

/-! ### Full verification from bytes -/

/-- Verify a Falcon-512 signature from raw wire-format bytes. -/
def verifyFromBytes (pkBytes sigBytes msg : Array UInt8) : Bool :=
  match decodePK pkBytes, decodeSig sigBytes with
  | some pk, some sig => LeanPqc.Falcon.verify pk sig msg
  | _, _ => false

/-- Verify a Falcon-512 signature given a raw public key and pre-decoded signature parts. -/
def verifyFromParts (pkBytes : Array UInt8) (salt : Array UInt8)
    (s1Coeffs : Array UInt16) (msg : Array UInt8) : Bool :=
  match decodePK pkBytes with
  | none => false
  | some pk =>
    match decodeSigFromParts salt s1Coeffs with
    | none => false
    | some sig => LeanPqc.Falcon.verify pk sig msg

end LeanPqc.Falcon
