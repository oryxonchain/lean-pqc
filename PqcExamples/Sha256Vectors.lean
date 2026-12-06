/-
  PqcExamples.Sha256Vectors
  SHA-256 (FIPS 180-4) test vectors.
  All verified against NIST CSRC examples and Python hashlib.
-/

import LeanPqc.Hash.Sha256
open LeanPqc.Hash

private def toHex (bs : Array UInt8) : String :=
  bs.foldl (fun s b =>
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    let hexChar := fun n => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    s.push (hexChar hi) |>.push (hexChar lo)
  ) ""

private def check (label : String) (input : Array UInt8) (expected : String) : IO Unit := do
  let result := sha256 input
  let hex := toHex result
  if hex == expected then
    IO.println s!"PASS: SHA-256({label})"
  else
    IO.println s!"FAIL: SHA-256({label})"
    IO.println s!"  got:      {hex}"
    IO.println s!"  expected: {expected}"

-- 1. Empty string (NIST)
#eval check "''"
  #[]
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

-- 2. "abc" (NIST CSRC example)
#eval check "'abc'"
  #[0x61, 0x62, 0x63]
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

-- 3. "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" (NIST 448-bit)
#eval check "448-bit NIST"
  #[0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65, 0x63, 0x64, 0x65, 0x66,
    0x64, 0x65, 0x66, 0x67, 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69,
    0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b, 0x69, 0x6a, 0x6b, 0x6c,
    0x6a, 0x6b, 0x6c, 0x6d, 0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f,
    0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71]
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

-- 4. Single zero byte
#eval check "0x00"
  #[0x00]
  "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d"

-- 5. "The quick brown fox jumps over the lazy dog"
#eval check "pangram"
  #[0x54, 0x68, 0x65, 0x20, 0x71, 0x75, 0x69, 0x63, 0x6b, 0x20, 0x62, 0x72,
    0x6f, 0x77, 0x6e, 0x20, 0x66, 0x6f, 0x78, 0x20, 0x6a, 0x75, 0x6d, 0x70,
    0x73, 0x20, 0x6f, 0x76, 0x65, 0x72, 0x20, 0x74, 0x68, 0x65, 0x20, 0x6c,
    0x61, 0x7a, 0x79, 0x20, 0x64, 0x6f, 0x67]
  "d7a8fbb307d7809469ca9abcb0082e4f8d5651e46d3cdb762d02d0bf37c9e592"

-- 6. "The quick brown fox jumps over the lazy dog." (with dot)
#eval check "pangram with dot"
  #[0x54, 0x68, 0x65, 0x20, 0x71, 0x75, 0x69, 0x63, 0x6b, 0x20, 0x62, 0x72,
    0x6f, 0x77, 0x6e, 0x20, 0x66, 0x6f, 0x78, 0x20, 0x6a, 0x75, 0x6d, 0x70,
    0x73, 0x20, 0x6f, 0x76, 0x65, 0x72, 0x20, 0x74, 0x68, 0x65, 0x20, 0x6c,
    0x61, 0x7a, 0x79, 0x20, 0x64, 0x6f, 0x67, 0x2e]
  "ef537f25c895bfa782526529a9b63d97aa631564d5d789c2b765448c8635fb6c"

-- 7. 55 bytes (exactly fills one block before padding)
#eval check "55 zero bytes"
  (Array.replicate 55 (0 : UInt8))
  "02779466cdec163811d078815c633f21901413081449002f24aa3e80f0b88ef7"

-- 8. 56 bytes (forces two-block padding)
#eval check "56 zero bytes"
  (Array.replicate 56 (0 : UInt8))
  "d4817aa5497628e7c77e6b606107042bbba3130888c5f47a375e6179be789fbb"

-- 9. 64 zero bytes (exactly one block of data)
#eval check "64 zero bytes"
  (Array.replicate 64 (0 : UInt8))
  "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b"
