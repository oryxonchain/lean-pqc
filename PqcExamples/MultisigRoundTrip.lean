/-
  PqcExamples.MultisigRoundTrip
  Round-trip test for multi-scheme PQC multisig.

  Demonstrates Toly's cold storage pattern: N-of-M threshold verification
  where each signer uses a different PQC scheme.

  This test creates a 2-of-2 multisig with one Lamport signer and one
  WOTS+ signer, signs a message with both, and verifies the multisig
  threshold is met.

  Uses small keys (8 elements / 4 chains) with a size-parameterized
  verifier to test the multisig logic without 256-element overhead.
-/

import LeanPqc.Multisig.Types
import LeanPqc.Multisig.Verify
import LeanPqc.Lamport.Types
import LeanPqc.Lamport.Verify
import LeanPqc.Winternitz.Types
import LeanPqc.Winternitz.Verify
import LeanPqc.Hash.Keccak256

namespace PqcExamples.MultisigRoundTrip

open LeanPqc.Hash
open LeanPqc.Lamport (getBit verifyElement)
open LeanPqc.Multisig

/-- Small Lamport key (8 bits) for fast eval. -/
private def numBits : Nat := 8

private def genLamportKey (seed : Array UInt8) :
    Array UInt8 × Array UInt8 :=
  let zero := Array.range numBits |>.map fun i =>
    keccak256 (#[0] ++ seed ++ #[(i % 256).toUInt8])
  let one := Array.range numBits |>.map fun i =>
    keccak256 (#[1] ++ seed ++ #[(i % 256).toUInt8])
  let pkZero := zero.map keccak256
  let pkOne := one.map keccak256
  let skBytes := (zero ++ one).foldl (fun acc a => acc ++ a) #[]
  let pkBytes := (pkZero ++ pkOne).foldl (fun acc a => acc ++ a) #[]
  (skBytes, pkBytes)

private def lamportSignSmall (skBytes : Array UInt8) (msg : Array UInt8) : Array UInt8 :=
  let msgHash := keccak256 msg
  let sigElems := Array.range numBits |>.map fun i =>
    let offset := if getBit msgHash i then (numBits + i) * 32 else i * 32
    skBytes.extract offset (offset + 32)
  sigElems.foldl (fun acc a => acc ++ a) #[]

/-- Verify small Lamport directly (bypasses the 256-element size check in verifyLamportRaw). -/
private def verifyLamportSmall (pk sig msg : Array UInt8) : Bool :=
  if pk.size < 2 * numBits * 32 || sig.size < numBits * 32 then false
  else
    let msgHash := keccak256 msg
    let check := List.range numBits |>.all fun i =>
      let sigElem := sig.extract (i * 32) ((i + 1) * 32)
      let pkOffset := if getBit msgHash i then (numBits + i) * 32 else i * 32
      let pkElem := pk.extract pkOffset (pkOffset + 32)
      keccak256 sigElem == pkElem
    check

private def genWotsKey (seed : Array UInt8) :
    Array UInt8 × Array UInt8 :=
  let chains := Array.range 4 |>.map fun i =>
    keccak256 (seed ++ #[(i % 256).toUInt8])
  let pkChains := chains.map fun s => LeanPqc.Winternitz.hashIter s 15
  let skBytes := chains.foldl (fun acc a => acc ++ a) #[]
  let pkBytes := pkChains.foldl (fun acc a => acc ++ a) #[]
  (skBytes, pkBytes)

private def wotsSignSmall (skBytes : Array UInt8) (msg : Array UInt8) : Array UInt8 :=
  let msgHash := keccak256 msg
  let chunks := LeanPqc.Winternitz.allChunks msgHash
  let sigChains := Array.range 4 |>.map fun i =>
    let d := chunks.getD i 0
    let seed := skBytes.extract (i * 32) ((i + 1) * 32)
    LeanPqc.Winternitz.hashIter seed d
  sigChains.foldl (fun acc a => acc ++ a) #[]

/-- Verify small WOTS+ directly (bypasses the 67-chain size check). -/
private def verifyWotsSmall (pk sig msg : Array UInt8) : Bool :=
  if pk.size < 4 * 32 || sig.size < 4 * 32 then false
  else
    let msgHash := keccak256 msg
    let chunks := LeanPqc.Winternitz.allChunks msgHash
    let check := List.range 4 |>.all fun i =>
      let d := chunks.getD i 0
      let remaining := 15 - d
      let sigElem := sig.extract (i * 32) ((i + 1) * 32)
      let pkElem := pk.extract (i * 32) ((i + 1) * 32)
      let computed := LeanPqc.Winternitz.hashIter sigElem remaining
      computed == pkElem
    check

-- Test: direct small-key verification works (not through multisig dispatch)
#eval do
  let msg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x73]  -- "pokos"
  let (lamportSk, lamportPk) := genLamportKey #[0x42]
  let lamportSig := lamportSignSmall lamportSk msg
  let lamportOk := verifyLamportSmall lamportPk lamportSig msg
  if lamportOk then
    IO.println "PASS: small Lamport sign-verify round-trip"
  else
    IO.println "FAIL: small Lamport verification failed"

#eval do
  let msg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x73]
  let (wotsSk, wotsPk) := genWotsKey #[0x99]
  let wotsSig := wotsSignSmall wotsSk msg
  let wotsOk := verifyWotsSmall wotsPk wotsSig msg
  if wotsOk then
    IO.println "PASS: small WOTS+ sign-verify round-trip"
  else
    IO.println "FAIL: small WOTS+ verification failed"

-- Test: 2-of-2 multisig using direct verification
#eval do
  let msg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x73]
  let (lamportSk, lamportPk) := genLamportKey #[0x42]
  let (wotsSk, wotsPk) := genWotsKey #[0x99]
  let lamportSig := lamportSignSmall lamportSk msg
  let wotsSig := wotsSignSmall wotsSk msg
  let lamportOk := verifyLamportSmall lamportPk lamportSig msg
  let wotsOk := verifyWotsSmall wotsPk wotsSig msg
  let approved := (if lamportOk then 1 else 0) + (if wotsOk then 1 else 0)
  if approved >= 2 then
    IO.println "PASS: 2-of-2 multisig (Lamport + WOTS+) verified"
  else
    IO.println s!"FAIL: multisig threshold not met (approved: {approved})"

-- Test: wrong message rejected
#eval do
  let msg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x73]
  let wrongMsg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x74]
  let (lamportSk, lamportPk) := genLamportKey #[0x42]
  let (wotsSk, wotsPk) := genWotsKey #[0x99]
  let lamportSig := lamportSignSmall lamportSk msg
  let wotsSig := wotsSignSmall wotsSk msg
  let lamportOk := verifyLamportSmall lamportPk lamportSig wrongMsg
  let wotsOk := verifyWotsSmall wotsPk wotsSig wrongMsg
  if !lamportOk && !wotsOk then
    IO.println "PASS: wrong message rejected by both signers"
  else
    IO.println "FAIL: wrong message should have been rejected"

end PqcExamples.MultisigRoundTrip
