/-
  PqcExamples.KeccakVectors
  Known-answer tests for Keccak-256 against standard test vectors.
  These run at #eval time during build, verifying our implementation
  produces correct output for known inputs.
-/

import LeanPqc.Hash.Keccak256

open LeanPqc.Hash

-- Keccak-256("") = c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
#eval do
  let result := keccak256 #[]
  let expected : Array UInt8 := #[0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
                                   0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
                                   0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b,
                                   0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70]
  if result == expected then
    IO.println "PASS: Keccak-256('') matches known vector"
  else
    IO.println s!"FAIL: Keccak-256('') got wrong output"

-- Keccak-256("abc") = 4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45
#eval do
  let result := keccak256 #[0x61, 0x62, 0x63]
  let expected : Array UInt8 := #[0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f,
                                   0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8, 0xd6, 0x67,
                                   0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36,
                                   0xec, 0x44, 0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45]
  if result == expected then
    IO.println "PASS: Keccak-256('abc') matches known vector"
  else
    IO.println s!"FAIL: Keccak-256('abc') got wrong output"
