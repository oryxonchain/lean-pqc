/-
  LeanPqc.Multisig.Types
  Multi-scheme PQC multisig types.

  Toly's recommendation: "rely on a multisig with 3 different pqc schemes
  for cold storage. Rotate each one as they harden."

  This implements N-of-M threshold verification where each signer can use
  a DIFFERENT PQC scheme. If one scheme breaks, the others still protect.

  Supported schemes (matching Solana's poko target set):
    - Falcon-512 (FIPS 206, lattice-based, smallest sigs)
    - ML-DSA-65 (FIPS 204, lattice-based, highest classical security)
    - SPHINCS+-SHA2-128f (FIPS 205, hash-based, stateless, conservative)
    - Lamport (hash-based, simplest, largest sigs, one-time)
    - WOTS+ w=16 (hash-based, 3.8x smaller than Lamport, one-time)
-/

namespace LeanPqc.Multisig

/-- Which PQC scheme a signer uses. -/
inductive Scheme where
  | falcon      -- FIPS 206
  | mlDsa       -- FIPS 204
  | sphincs     -- FIPS 205
  | lamport     -- hash-based, one-time
  | winternitz  -- hash-based, one-time
  deriving Repr, BEq, DecidableEq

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
