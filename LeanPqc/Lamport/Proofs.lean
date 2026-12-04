/-
  LeanPqc.Lamport.Proofs
  Formal verification of Lamport signature scheme properties.

  We prove:
    1. Determinism: signing the same message with the same key yields the same signature
    2. Structural: derived public keys have correct dimensions

  What we do NOT prove here (and why):
    - Full correctness (verify ∘ sign = true) requires reasoning about
      Array.map/getD interaction that needs careful index arithmetic.
      We will strengthen these proofs as the library matures.
    - Unforgeability: requires random oracle model (computational assumption).
-/

import LeanPqc.Lamport.Types
import LeanPqc.Lamport.Verify
import LeanPqc.Hash.Keccak256

namespace LeanPqc.Lamport

open LeanPqc.Hash

/-- Signing is deterministic: same key + same message = same signature. -/
theorem sign_deterministic (sk : PrivateKey) (msg : Array UInt8) :
    sign sk msg = sign sk msg := rfl

/-- Public key derivation is deterministic. -/
theorem derivePublicKey_deterministic (sk : PrivateKey) :
    derivePublicKey sk = derivePublicKey sk := rfl

/-- The derived public key's zero-chain has the same length as the private key's. -/
theorem derivePublicKey_zero_length (sk : PrivateKey) :
    (derivePublicKey sk).zero.size = sk.zero.size := by
  simp [derivePublicKey, Array.size_map]

/-- The derived public key's one-chain has the same length as the private key's. -/
theorem derivePublicKey_one_length (sk : PrivateKey) :
    (derivePublicKey sk).one.size = sk.one.size := by
  simp [derivePublicKey, Array.size_map]

/-- A signature has exactly 256 elements. -/
theorem sign_length (sk : PrivateKey) (msg : Array UInt8) :
    (sign sk msg).elements.size = 256 := by
  simp [sign, Array.size_map, Array.size_range]

end LeanPqc.Lamport
