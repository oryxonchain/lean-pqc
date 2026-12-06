/-
  PqcExamples.Shake256Vectors
  Known-answer tests for SHAKE-256 against NIST vectors.
-/

import LeanPqc.Hash.Shake256

open LeanPqc.Hash

-- SHAKE-256("", 32) = 46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f
#eval do
  let result := shake256 #[] 32
  let expected : Array UInt8 := #[0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
                                   0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
                                   0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
                                   0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f]
  if result == expected then
    IO.println "PASS: SHAKE-256('', 32) matches NIST vector"
  else
    IO.println s!"FAIL: SHAKE-256('', 32) got wrong output"

-- SHAKE-256("abc", 32) = 483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739
#eval do
  let result := shake256 #[0x61, 0x62, 0x63] 32
  let expected : Array UInt8 := #[0x48, 0x33, 0x66, 0x60, 0x13, 0x60, 0xa8, 0x77,
                                   0x1c, 0x68, 0x63, 0x08, 0x0c, 0xc4, 0x11, 0x4d,
                                   0x8d, 0xb4, 0x45, 0x30, 0xf8, 0xf1, 0xe1, 0xee,
                                   0x4f, 0x94, 0xea, 0x37, 0xe7, 0x8b, 0x57, 0x39]
  if result == expected then
    IO.println "PASS: SHAKE-256('abc', 32) matches NIST vector"
  else
    IO.println s!"FAIL: SHAKE-256('abc', 32) got wrong output"

-- SHAKE-256(falcon_salt || falcon_msg, 40) cross-check against Python pycryptodome
#eval do
  let salt : Array UInt8 := #[157, 63, 208, 183, 68, 14, 241, 48, 224, 66, 229, 118, 85, 102, 136, 107, 150, 7, 217, 253, 163, 238, 89, 151, 142, 145, 212, 102, 8, 250, 24, 149, 133, 230, 138, 174, 148, 160, 218, 199]
  let msg : Array UInt8 := #[108, 101, 97, 110, 45, 112, 113, 99, 32, 116, 101, 115, 116, 32, 118, 101, 99, 116, 111, 114]
  let result := shake256 (salt ++ msg) 40
  let expected : Array UInt8 := #[89, 27, 198, 182, 74, 245, 175, 36, 182, 223, 36, 205, 48, 205, 227, 109, 104, 32, 251, 105, 50, 109, 36, 206, 13, 135, 99, 45, 207, 84, 203, 64, 93, 4, 207, 5, 137, 221, 73, 129]
  if result == expected then
    IO.println "PASS: SHAKE-256(falcon_salt||msg, 40) matches Python reference"
  else
    IO.println "FAIL: SHAKE-256(falcon_salt||msg, 40) mismatch"
    IO.println s!"Got:      {result.toList}"
    IO.println s!"Expected: {expected.toList}"
