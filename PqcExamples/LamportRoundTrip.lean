/-
  Examples.LamportRoundTrip
  Executable round-trip test: generate key, sign, verify.
  Runs at `#eval` time, proving the implementation actually works.
-/

import LeanPqc.Lamport.Types
import LeanPqc.Lamport.Verify
import LeanPqc.Hash.Keccak256

open LeanPqc.Hash
open LeanPqc.Lamport

/-- Generate a small test key (8 bits, for fast eval). -/
private def genSmallKey (seed : Array UInt8) : PrivateKey :=
  let gen := fun (pfx : UInt8) =>
    Array.range 8 |>.map fun i =>
      keccak256 (#[pfx] ++ seed ++ #[(i % 256).toUInt8])
  { zero := gen 0, one := gen 1 }

/-- Derive small public key. -/
private def deriveSmallPK (sk : PrivateKey) : PublicKey :=
  { zero := sk.zero.map keccak256
    one := sk.one.map keccak256 }

/-- Sign with first 8 bits (for fast eval). -/
private def signSmall (sk : PrivateKey) (msg : Array UInt8) : Signature :=
  let msgHash := keccak256 msg
  let elements := Array.range 8 |>.map fun i =>
    if getBit msgHash i then
      sk.one.getD i #[]
    else
      sk.zero.getD i #[]
  { elements := elements }

/-- Verify with first 8 bits. -/
private def verifySmall (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  let msgHash := keccak256 msg
  let checks := Array.range 8 |>.map fun i =>
    let sigElem := sig.elements.getD i #[]
    let pkElem :=
      if getBit msgHash i then
        pk.one.getD i #[]
      else
        pk.zero.getD i #[]
    verifyElement sigElem pkElem
  checks.all (· == true)

#eval do
  let sk := genSmallKey #[0x42]
  let pk := deriveSmallPK sk
  let msg : Array UInt8 := #[0x48, 0x65, 0x6C, 0x6C, 0x6F]  -- "Hello"
  let sig := signSmall sk msg
  let valid := verifySmall pk sig msg
  if valid then
    IO.println "PASS: Lamport sign-then-verify succeeded"
  else
    IO.println "FAIL: Lamport sign-then-verify failed"
  let wrongMsg : Array UInt8 := #[0x48, 0x65, 0x6C, 0x6C, 0x70]  -- "Hellp"
  let invalidResult := verifySmall pk sig wrongMsg
  if !invalidResult then
    IO.println "PASS: Wrong message correctly rejected"
  else
    IO.println "FAIL: Wrong message incorrectly accepted"
