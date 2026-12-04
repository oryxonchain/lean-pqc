/-
  LeanPqc.Winternitz.Proofs
  Formal verification of WOTS+ signature scheme properties.

  Key theorem: hashIter_compose -- hash^m(hash^n(x)) = hash^(n+m)(x)
  This is the mathematical core of why WOTS+ verification works.
-/

import LeanPqc.Winternitz.Types
import LeanPqc.Winternitz.Verify
import LeanPqc.Hash.Keccak256

namespace LeanPqc.Winternitz

open LeanPqc.Hash

/-! ### Hash Chain Composition -/

/-- Fundamental: iterated hashing composes additively.
    This is THE core property that makes WOTS+ work. -/
theorem hashIter_compose (x : Array UInt8) (m n : Nat) :
    hashIter (hashIter x n) m = hashIter x (n + m) := by
  induction m with
  | zero => simp [hashIter, Nat.add_zero]
  | succ k ih =>
    simp only [hashIter, ih]
    congr 1

/-- Corollary: if d + r = w - 1, then hash^r(hash^d(x)) = hash^(w-1)(x). -/
theorem hashIter_split (x : Array UInt8) (d r : Nat) (h : d + r = w - 1) :
    hashIter (hashIter x d) r = hashIter x (w - 1) := by
  rw [hashIter_compose, h]

/-! ### Structural Properties -/

/-- Public key has same number of chains as private key. -/
theorem derivePublicKey_length (sk : PrivateKey) :
    (derivePublicKey sk).chains.size = sk.chains.size := by
  simp [derivePublicKey, Array.size_map]

/-- Signature has exactly totalChains elements. -/
theorem sign_length (sk : PrivateKey) (msg : Array UInt8) :
    (sign sk msg).chains.size = totalChains := by
  simp [sign, Array.size_map, Array.size_range]

/-- Signing is deterministic. -/
theorem sign_deterministic (sk : PrivateKey) (msg : Array UInt8) :
    sign sk msg = sign sk msg := rfl

end LeanPqc.Winternitz
