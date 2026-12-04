/-
  Examples.WinternitzRoundTrip
  Executable WOTS+ round-trip: generate key, sign, verify.
  Uses 4 chains (not 67) for fast #eval.
-/

import LeanPqc.Winternitz.Types
import LeanPqc.Winternitz.Verify
import LeanPqc.Hash.Keccak256

open LeanPqc.Hash
open LeanPqc.Winternitz

/-- Small WOTS+ key (4 chains for fast eval). -/
private def genSmallWotsKey (seed : Array UInt8) : PrivateKey :=
  let chains := Array.range 4 |>.map fun i =>
    keccak256 (seed ++ #[(i % 256).toUInt8])
  { chains := chains }

private def deriveSmallWotsPK (sk : PrivateKey) : PublicKey :=
  { chains := sk.chains.map fun seed => hashIter seed (w - 1) }

/-- Sign with 4 chains, using first 4 chunks of message hash. -/
private def signSmallWots (sk : PrivateKey) (msg : Array UInt8) : Signature :=
  let msgHash := keccak256 msg
  let chunks := allChunks msgHash
  let sigChains := Array.range 4 |>.map fun i =>
    let d := chunks.getD i 0
    let seed := sk.chains.getD i #[]
    hashIter seed d
  { chains := sigChains }

/-- Verify with 4 chains. -/
private def verifySmallWots (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  let msgHash := keccak256 msg
  let chunks := allChunks msgHash
  let checks := Array.range 4 |>.map fun i =>
    let d := chunks.getD i 0
    let remaining := w - 1 - d
    let sigElem := sig.chains.getD i #[]
    let computed := hashIter sigElem remaining
    let pkElem := pk.chains.getD i #[]
    computed == pkElem
  checks.all (· == true)

#eval do
  let sk := genSmallWotsKey #[0x99]
  let pk := deriveSmallWotsPK sk
  let msg : Array UInt8 := #[0x57, 0x4F, 0x54, 0x53]  -- "WOTS"
  let sig := signSmallWots sk msg
  let valid := verifySmallWots pk sig msg
  if valid then
    IO.println "PASS: WOTS+ sign-then-verify succeeded"
  else
    IO.println "FAIL: WOTS+ sign-then-verify failed"
  let wrongMsg : Array UInt8 := #[0x57, 0x4F, 0x54, 0x54]  -- "WOTT"
  let invalidResult := verifySmallWots pk sig wrongMsg
  if !invalidResult then
    IO.println "PASS: WOTS+ wrong message correctly rejected"
  else
    IO.println "FAIL: WOTS+ wrong message incorrectly accepted"
