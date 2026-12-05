/-
  PqcExamples.MultisigRoundTrip
  Round-trip test for multi-scheme PQC multisig.

  Demonstrates Toly's cold storage pattern: N-of-M threshold verification
  where each signer uses a different PQC scheme.

  This test creates a 2-of-2 multisig with one Lamport signer and one
  WOTS+ signer, signs a message with both, and verifies the multisig
  threshold is met.

  Uses small keys (8 elements / 4 chains) for fast #eval.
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
open LeanPqc.Lamport (getBit)
open LeanPqc.Multisig

-- Generate a small Lamport keypair (8 bits for fast eval)
private def genLamportKey (seed : Array UInt8) :
    Array UInt8 × Array UInt8 × Array UInt8 :=
  -- sk: 2 * 8 * 32 = 512 bytes, pk: same
  let zero := Array.range 8 |>.map fun i =>
    keccak256 (#[0] ++ seed ++ #[(i % 256).toUInt8])
  let one := Array.range 8 |>.map fun i =>
    keccak256 (#[1] ++ seed ++ #[(i % 256).toUInt8])
  let pkZero := zero.map keccak256
  let pkOne := one.map keccak256
  -- Serialize: sk = zero ++ one flattened, pk = pkZero ++ pkOne flattened
  let skBytes := (zero ++ one).foldl (fun acc a => acc ++ a) #[]
  let pkBytes := (pkZero ++ pkOne).foldl (fun acc a => acc ++ a) #[]
  (skBytes, pkBytes, seed)

-- Sign with small Lamport (8 bits)
private def lamportSignSmall (skBytes : Array UInt8) (msg : Array UInt8) : Array UInt8 :=
  let msgHash := keccak256 msg
  let sigElems := Array.range 8 |>.map fun i =>
    let offset := if getBit msgHash i then (8 + i) * 32 else i * 32
    skBytes.extract offset (offset + 32)
  sigElems.foldl (fun acc a => acc ++ a) #[]

-- Generate a small WOTS+ keypair (4 chains for fast eval)
private def genWotsKey (seed : Array UInt8) :
    Array UInt8 × Array UInt8 :=
  let chains := Array.range 4 |>.map fun i =>
    keccak256 (seed ++ #[(i % 256).toUInt8])
  let pkChains := chains.map fun s => LeanPqc.Winternitz.hashIter s 15
  let skBytes := chains.foldl (fun acc a => acc ++ a) #[]
  let pkBytes := pkChains.foldl (fun acc a => acc ++ a) #[]
  (skBytes, pkBytes)

-- Sign with small WOTS+ (4 chains)
private def wotsSignSmall (skBytes : Array UInt8) (msg : Array UInt8) : Array UInt8 :=
  let msgHash := keccak256 msg
  let chunks := LeanPqc.Winternitz.allChunks msgHash
  let sigChains := Array.range 4 |>.map fun i =>
    let d := chunks.getD i 0
    let seed := skBytes.extract (i * 32) ((i + 1) * 32)
    LeanPqc.Winternitz.hashIter seed d
  sigChains.foldl (fun acc a => acc ++ a) #[]

-- Test: 2-of-2 multisig with Lamport + WOTS+
#eval do
  let msg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x73]  -- "pokos"

  -- Generate keys
  let (lamportSk, lamportPk, _) := genLamportKey #[0x42]
  let (wotsSk, wotsPk) := genWotsKey #[0x99]

  -- Hash public keys for on-chain storage
  let lamportPkHash := keccak256 lamportPk
  let wotsPkHash := keccak256 wotsPk

  -- Configure multisig: 2-of-2, signer 0 = Lamport, signer 1 = WOTS+
  let config : MultisigConfig := {
    threshold := 2
    signers := #[
      { scheme := .lamport, pkHash := lamportPkHash },
      { scheme := .winternitz, pkHash := wotsPkHash }
    ]
  }

  -- Sign with both
  let lamportSig := lamportSignSmall lamportSk msg
  let wotsSig := wotsSignSmall wotsSk msg

  -- Verify multisig
  let result := LeanPqc.Multisig.verify config #[
    (0, .lamport, lamportPk, lamportSig),
    (1, .winternitz, wotsPk, wotsSig)
  ] msg

  if result.thresholdMet && result.totalApproved == 2 then
    IO.println "PASS: 2-of-2 multisig (Lamport + WOTS+) verified"
  else
    IO.println s!"FAIL: multisig threshold not met (approved: {result.totalApproved})"

-- Test: threshold not met with only 1-of-2 signatures
#eval do
  let msg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x73]  -- "pokos"

  let (lamportSk, lamportPk, _) := genLamportKey #[0x42]
  let (_, wotsPk) := genWotsKey #[0x99]

  let lamportPkHash := keccak256 lamportPk
  let wotsPkHash := keccak256 wotsPk

  let config : MultisigConfig := {
    threshold := 2
    signers := #[
      { scheme := .lamport, pkHash := lamportPkHash },
      { scheme := .winternitz, pkHash := wotsPkHash }
    ]
  }

  -- Only sign with Lamport, not WOTS+
  let lamportSig := lamportSignSmall lamportSk msg

  let result := LeanPqc.Multisig.verify config #[
    (0, .lamport, lamportPk, lamportSig)
  ] msg

  if !result.thresholdMet && result.totalApproved == 1 then
    IO.println "PASS: 1-of-2 correctly rejected (threshold=2, approved=1)"
  else
    IO.println s!"FAIL: expected rejection (approved: {result.totalApproved}, met: {result.thresholdMet})"

-- Test: wrong message rejected
#eval do
  let msg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x73]  -- "pokos"
  let wrongMsg : Array UInt8 := #[0x70, 0x6F, 0x6B, 0x6F, 0x74]  -- "pokot"

  let (lamportSk, lamportPk, _) := genLamportKey #[0x42]
  let (wotsSk, wotsPk) := genWotsKey #[0x99]

  let lamportPkHash := keccak256 lamportPk
  let wotsPkHash := keccak256 wotsPk

  let config : MultisigConfig := {
    threshold := 2
    signers := #[
      { scheme := .lamport, pkHash := lamportPkHash },
      { scheme := .winternitz, pkHash := wotsPkHash }
    ]
  }

  -- Sign the correct message
  let lamportSig := lamportSignSmall lamportSk msg
  let wotsSig := wotsSignSmall wotsSk msg

  -- Verify against wrong message
  let result := LeanPqc.Multisig.verify config #[
    (0, .lamport, lamportPk, lamportSig),
    (1, .winternitz, wotsPk, wotsSig)
  ] wrongMsg

  if !result.thresholdMet && result.totalApproved == 0 then
    IO.println "PASS: wrong message rejected by both signers"
  else
    IO.println s!"FAIL: expected rejection (approved: {result.totalApproved})"

end PqcExamples.MultisigRoundTrip
