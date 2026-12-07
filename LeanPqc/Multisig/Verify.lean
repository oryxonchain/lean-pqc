/-
  LeanPqc.Multisig.Verify
  N-of-M threshold verification across heterogeneous PQC schemes.

  Each signer provides their full signature + public key data.
  Verification dispatches to the actual scheme-specific verify function.

  Designed for Toly's cold storage model: "rely on a multisig with 3
  different pqc schemes for cold storage. Rotate each one as they harden."
-/

import LeanPqc.Multisig.Types
import LeanPqc.Lamport.Types
import LeanPqc.Lamport.Verify
import LeanPqc.Winternitz.Types
import LeanPqc.Winternitz.Verify
import LeanPqc.Falcon.Encoding
import LeanPqc.MlDsa.Encoding
import LeanPqc.Sphincs.Encoding
import LeanPqc.Hash.Keccak256

namespace LeanPqc.Multisig

open LeanPqc.Hash
open LeanPqc.Lamport (verifyElement getBit)

/-- Verify a Lamport signature given raw arrays.
    pk: 512 * 32 bytes (zero-chain then one-chain hashes)
    sig: 256 * 32 bytes (revealed preimages)
    Hashes each sig element and compares against the pk element
    selected by the corresponding message hash bit. -/
def verifyLamportRaw (pk sig msg : Array UInt8) : Bool :=
  if pk.size < 512 * 32 || sig.size < 256 * 32 then false
  else
    let msgHash := keccak256 msg
    let check := List.range 256 |>.all fun i =>
      let sigElem := sig.extract (i * 32) ((i + 1) * 32)
      let pkOffset := if getBit msgHash i then (256 + i) * 32 else i * 32
      let pkElem := pk.extract pkOffset (pkOffset + 32)
      keccak256 sigElem == pkElem
    check

/-- Verify a WOTS+ signature given raw arrays.
    pk: 67 * 32 bytes (chain tops)
    sig: 67 * 32 bytes (chain intermediates)
    For each chunk value d, hashes sig element (w-1-d) times
    and compares against pk element. -/
def verifyWinternitzRaw (pk sig msg : Array UInt8) : Bool :=
  if pk.size < 67 * 32 || sig.size < 67 * 32 then false
  else
    let msgHash := keccak256 msg
    let chunks := LeanPqc.Winternitz.allChunks msgHash
    let check := List.range 67 |>.all fun i =>
      let d := chunks.getD i 0
      let remaining := 15 - d  -- w - 1 - d
      let sigElem := sig.extract (i * 32) ((i + 1) * 32)
      let pkElem := pk.extract (i * 32) ((i + 1) * 32)
      let computed := LeanPqc.Winternitz.hashIter sigElem remaining
      computed == pkElem
    check

/-- Verify a single signer's signature by dispatching to the actual
    scheme-specific verification function.
    pkData: the full serialized public key
    sigData: the full serialized signature
    msg: the message that was signed -/
def verifySigner (scheme : Scheme) (pkData sigData msg : Array UInt8) : Bool :=
  match scheme with
  | .lamport    => verifyLamportRaw pkData sigData msg
  | .winternitz => verifyWinternitzRaw pkData sigData msg
  | .falcon     => LeanPqc.Falcon.verifyFromBytes pkData sigData msg
  | .mlDsa      => LeanPqc.MlDsa.verifyFromBytes pkData sigData msg
  | .sphincs    => LeanPqc.Sphincs.verifyFromBytes pkData sigData msg

/-- Count approved signers. -/
def countApproved (approvals : Array SignerApproval) : Nat :=
  approvals.foldl (fun acc a => if a.approved then acc + 1 else acc) 0

/-- Check if a signer index has already been seen in the approvals list.
    Prevents the same signer from being counted twice. -/
def isDuplicate (approvals : Array SignerApproval) (idx : Nat) : Bool :=
  approvals.any fun a => a.signerIndex == idx

/-- Full multisig verification.
    Each signature entry: (signer index, scheme, pk bytes, sig bytes).
    Checks scheme matches config, verifies signature, counts approvals.
    Rejects duplicate signer indices and out-of-range indices. -/
def verify (config : MultisigConfig) (signatures : Array (Nat × Scheme × Array UInt8 × Array UInt8))
    (msg : Array UInt8) : MultisigResult :=
  let approvals := signatures.foldl (fun (acc : Array SignerApproval) (idx, scheme, pkData, sigData) =>
    -- Reject out-of-range signer index
    if idx >= config.signers.size then
      acc.push { signerIndex := idx, scheme := scheme, approved := false }
    -- Reject duplicate signer index
    else if isDuplicate acc idx then
      acc.push { signerIndex := idx, scheme := scheme, approved := false }
    else
      let signer := config.signers.getD idx { scheme := .lamport, pkHash := #[] }
      let schemeMatch := signer.scheme == scheme
      let pkHashMatch := keccak256 pkData == signer.pkHash
      let sigValid := verifySigner scheme pkData sigData msg
      let approved := schemeMatch && pkHashMatch && sigValid
      acc.push { signerIndex := idx, scheme := scheme, approved := approved }
  ) #[]
  let totalApproved := countApproved approvals
  { approvals := approvals
    totalApproved := totalApproved
    thresholdMet := totalApproved ≥ config.threshold }

end LeanPqc.Multisig
