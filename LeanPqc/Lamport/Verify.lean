/-
  LeanPqc.Lamport.Verify
  Lamport signature generation and verification.
-/

import LeanPqc.Lamport.Types
import LeanPqc.Hash.Keccak256

namespace LeanPqc.Lamport

open LeanPqc.Hash

/-- Derive a public key from a private key by hashing each element. -/
def derivePublicKey (sk : PrivateKey) : PublicKey :=
  { zero := sk.zero.map keccak256
    one := sk.one.map keccak256 }

/-- Sign a message: hash it, then for each bit reveal the corresponding
    private key element. -/
def sign (sk : PrivateKey) (msg : Array UInt8) : Signature :=
  let msgHash := keccak256 msg
  let elements := Array.range 256 |>.map fun i =>
    if getBit msgHash i then
      sk.one.getD i #[]
    else
      sk.zero.getD i #[]
  { elements := elements }

/-- Verify a single signature element against the corresponding public key element. -/
@[inline] def verifyElement (sigElem pkElem : Array UInt8) : Bool :=
  keccak256 sigElem == pkElem

/-- Verify a Lamport signature against a public key and message.
    For each bit of the message hash:
      - bit 0: check keccak256(sig[i]) == pk.zero[i]
      - bit 1: check keccak256(sig[i]) == pk.one[i]
    All 256 checks must pass. -/
def verify (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  let msgHash := keccak256 msg
  let checks := Array.range 256 |>.map fun i =>
    let sigElem := sig.elements.getD i #[]
    let pkElem :=
      if getBit msgHash i then
        pk.one.getD i #[]
      else
        pk.zero.getD i #[]
    verifyElement sigElem pkElem
  checks.all (· == true)

end LeanPqc.Lamport
