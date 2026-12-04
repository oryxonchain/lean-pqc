/-
  LeanPqc.Multisig.Types
  Multi-scheme PQC multisig types.

  Toly's recommendation: "rely on a multisig with 3 different pqc schemes
  for cold storage. Rotate each one as they harden."

  This implements N-of-M threshold verification where each signer can use
  a DIFFERENT PQC scheme. If one scheme breaks, the others still protect.

  Supported schemes:
    - Lamport (hash-based, simplest, largest sigs)
    - WOTS+ (hash-based, 3.8x smaller)
    - Falcon-512 (lattice-based, smallest sigs)
-/

namespace LeanPqc.Multisig

/-- Which PQC scheme a signer uses. -/
inductive Scheme where
  | lamport
  | winternitz
  | falcon
  deriving Repr, BEq

/-- A signer's public key material, tagged by scheme. -/
structure SignerKey where
  scheme : Scheme
  /-- Opaque key hash (keccak256 of the full public key).
      The full PK is stored off-chain; on-chain we only store the hash
      to keep account data small. -/
  pkHash : Array UInt8  -- 32 bytes
  deriving Repr

/-- Multisig configuration: M signers, threshold N. -/
structure MultisigConfig where
  threshold : Nat         -- N: how many must sign
  signers   : Array SignerKey
  deriving Repr

/-- A single signer's contribution to a multisig approval. -/
structure SignerApproval where
  signerIndex : Nat       -- which signer (index into config.signers)
  scheme      : Scheme    -- redundant with config but included for verification
  approved    : Bool      -- did this signer's signature verify?
  deriving Repr

/-- Result of multisig verification. -/
structure MultisigResult where
  approvals     : Array SignerApproval
  totalApproved : Nat
  thresholdMet  : Bool
  deriving Repr

end LeanPqc.Multisig
