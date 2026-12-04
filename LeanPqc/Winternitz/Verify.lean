/-
  LeanPqc.Winternitz.Verify
  WOTS+ signature generation and verification.

  Key insight: hash^(w-1-d)(hash^d(sk[i])) = hash^(w-1)(sk[i]) = pk[i]
-/

import LeanPqc.Winternitz.Types
import LeanPqc.Hash.Keccak256

namespace LeanPqc.Winternitz

open LeanPqc.Hash

/-- Iterate keccak256 `n` times. -/
def hashIter (x : Array UInt8) : Nat → Array UInt8
  | 0 => x
  | n + 1 => keccak256 (hashIter x n)

/-- Derive public key: hash each seed w-1 times. -/
def derivePublicKey (sk : PrivateKey) : PublicKey :=
  { chains := sk.chains.map fun seed => hashIter seed (w - 1) }

/-- Sign: for each chunk d_i, hash seed d_i times. -/
def sign (sk : PrivateKey) (msg : Array UInt8) : Signature :=
  let msgHash := keccak256 msg
  let chunks := allChunks msgHash
  let sigChains := Array.range totalChains |>.map fun i =>
    let d := chunks.getD i 0
    let seed := sk.chains.getD i #[]
    hashIter seed d
  { chains := sigChains }

/-- Verify: for each chunk d_i, hash sig element (w-1-d_i) more times
    and check against public key. -/
def verify (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  let msgHash := keccak256 msg
  let chunks := allChunks msgHash
  let checks := Array.range totalChains |>.map fun i =>
    let d := chunks.getD i 0
    let remaining := w - 1 - d
    let sigElem := sig.chains.getD i #[]
    let computed := hashIter sigElem remaining
    let pkElem := pk.chains.getD i #[]
    computed == pkElem
  checks.all (· == true)

end LeanPqc.Winternitz
