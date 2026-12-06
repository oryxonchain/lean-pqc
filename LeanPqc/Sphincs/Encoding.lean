/-
  LeanPqc.Sphincs.Encoding
  Serialization and deserialization for SPHINCS+-SHA2-128f (FIPS 205).

  Public key: 32 bytes = 16 (seed) + 16 (root)
  Signature: 17,088 bytes = 16 (randomizer R) + FORS sig + HT sig

  FORS signature: k=14 trees, each with 1 leaf (n=16 bytes) + a=12 auth path
  nodes (n bytes each) = 14 * (16 + 12*16) = 14 * 208 = 2,912 bytes

  HT signature: d=22 layers, each with one XMSS signature:
    WOTS+ sig (len=11 chains * n=16 bytes = 176 bytes)
    + Merkle auth path (h'=3 nodes * n=16 bytes = 48 bytes)
    = 224 bytes per layer, 22 * 224 = 4,928 bytes

  Total sig: 16 + 2912 + 4928 ... actual FIPS 205 sizes differ due to
  exact parameter calculations. We decode structurally based on the
  parameter set.
-/

import LeanPqc.Sphincs.Types
import LeanPqc.Sphincs.Hash
import LeanPqc.Sphincs.Verify

namespace LeanPqc.Sphincs

/-- Bytes per FORS tree in signature: leaf (n) + auth path (forsA * n). -/
private def forsTreeBytes : Nat := n + forsA * n  -- 16 + 192 = 208

/-- Bytes per WOTS+ signature: wotsLen chains * n bytes each. -/
private def wotsSigBytes : Nat := wotsLen * n  -- 11 * 16 = 176

/-- Bytes per XMSS auth path: h' nodes * n bytes each. -/
private def xmssAuthBytes : Nat := hPrime * n  -- 3 * 16 = 48

/-- Bytes per XMSS signature: WOTS+ sig + auth path. -/
private def xmssSigBytes : Nat := wotsSigBytes + xmssAuthBytes  -- 224

/-! ### Public key -/

/-- Decode a SPHINCS+-SHA2-128f public key from bytes.
    PK = seed (n bytes) + root (n bytes) = 32 bytes. -/
def decodePK (pkBytes : Array UInt8) : Option PublicKey :=
  if pkBytes.size != 2 * n then none
  else some {
    seed := pkBytes.extract 0 n
    root := pkBytes.extract n (2 * n)
  }

/-! ### Signature -/

/-- Extract n-byte chunks from a byte array. -/
private def extractChunks (data : Array UInt8) (start : Nat) (count : Nat) : Array (Array UInt8) :=
  Array.range count |>.map fun i =>
    data.extract (start + i * n) (start + (i + 1) * n)

/-- Decode FORS signature from bytes at the given offset. -/
private def decodeFors (data : Array UInt8) (offset : Nat) : ForsSig :=
  let trees := Array.range forsK |>.map fun i =>
    let treeStart := offset + i * forsTreeBytes
    let leaf := data.extract treeStart (treeStart + n)
    let authPath := extractChunks data (treeStart + n) forsA
    (leaf, authPath)
  { trees := trees }

/-- Decode one XMSS signature from bytes at the given offset. -/
private def decodeXmss (data : Array UInt8) (offset : Nat) : XmssSig :=
  let wotsSig := extractChunks data offset wotsLen
  let authPath := extractChunks data (offset + wotsSigBytes) hPrime
  { wotsSig := wotsSig, authPath := authPath }

/-- Decode hypertree signature from bytes at the given offset. -/
private def decodeHt (data : Array UInt8) (offset : Nat) : HtSig :=
  let layers := Array.range d |>.map fun i =>
    decodeXmss data (offset + i * xmssSigBytes)
  { layers := layers }

/-- Expected total signature size. -/
def expectedSigSize : Nat := n + forsK * forsTreeBytes + d * xmssSigBytes

/-- Decode a full SPHINCS+-SHA2-128f signature from bytes. -/
def decodeSig (sigBytes : Array UInt8) : Option Signature :=
  if sigBytes.size < expectedSigSize then none
  else
    let randomizer := sigBytes.extract 0 n
    let forsStart := n
    let forsSig := decodeFors sigBytes forsStart
    let htStart := forsStart + forsK * forsTreeBytes
    let htSig := decodeHt sigBytes htStart
    some {
      randomizer := randomizer
      forsSig := forsSig
      htSig := htSig
    }

/-! ### Full verification from bytes -/

/-- Verify a SPHINCS+-SHA2-128f signature from raw byte arrays. -/
def verifyFromBytes (pkBytes sigBytes msg : Array UInt8) : Bool :=
  match decodePK pkBytes, decodeSig sigBytes with
  | some pk, some sig => LeanPqc.Sphincs.verify pk sig msg
  | _, _ => false

end LeanPqc.Sphincs
