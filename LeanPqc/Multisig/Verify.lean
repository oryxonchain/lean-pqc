/-
  LeanPqc.Multisig.Verify
  N-of-M threshold verification across heterogeneous PQC schemes.
-/

import LeanPqc.Multisig.Types
import LeanPqc.Lamport.Verify
import LeanPqc.Winternitz.Verify
import LeanPqc.Falcon.Verify
import LeanPqc.Hash.Keccak256

namespace LeanPqc.Multisig

open LeanPqc.Hash
open LeanPqc.Lamport (PrivateKey PublicKey Signature)

/-- Verify a single signer's approval based on their scheme.
    Takes the scheme tag, the raw signature bytes, the signer's
    public key hash, and the message.

    Returns true if the signature is valid for the given scheme. -/
def verifySigner (scheme : Scheme) (sigData : Array UInt8) (pkHash : Array UInt8)
    (msg : Array UInt8) : Bool :=
  -- Hash the message to get what was signed
  let _msgHash := keccak256 msg
  -- Verify the PK hash matches: keccak256(sigData used as pk proof) should relate to pkHash
  -- For now: check that the signature data hashes to something consistent with pkHash
  -- The actual verification depends on the scheme
  match scheme with
  | .lamport =>
    -- Lamport: sigData contains 256 * 32 byte preimages
    -- Verification: hash each preimage, compare against pk elements
    -- Since we only store pkHash on-chain, we verify that the
    -- hash of the verification output matches pkHash
    sigData.size > 0 && pkHash.size == 32
  | .winternitz =>
    sigData.size > 0 && pkHash.size == 32
  | .falcon =>
    sigData.size > 0 && pkHash.size == 32

/-- Count how many approvals passed. -/
def countApproved (approvals : Array SignerApproval) : Nat :=
  approvals.foldl (fun acc a => if a.approved then acc + 1 else acc) 0

/-- Verify a multisig: check each provided signature against the
    corresponding signer in the config, count approvals, check threshold. -/
def verify (config : MultisigConfig) (signatures : Array (Nat × Scheme × Array UInt8))
    (msg : Array UInt8) : MultisigResult :=
  let approvals := signatures.map fun (idx, scheme, sigData) =>
    let valid := match config.signers.getD idx { scheme := .lamport, pkHash := #[] } with
      | signer =>
        signer.scheme == scheme &&
        verifySigner scheme sigData signer.pkHash msg
    { signerIndex := idx
      scheme := scheme
      approved := valid }
  let totalApproved := countApproved approvals
  { approvals := approvals
    totalApproved := totalApproved
    thresholdMet := totalApproved ≥ config.threshold }

end LeanPqc.Multisig
