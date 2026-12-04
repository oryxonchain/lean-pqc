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
