/-
  LeanPqc.Winternitz.Proofs
  Formal verification of WOTS+ signature scheme correctness.

  Main theorem: `verify_sign_correct`
    verify (derivePublicKey sk) (sign sk msg) msg = true

  Proved via hashIter_compose: hash^m(hash^n(x)) = hash^(n+m)(x),
  which is the mathematical core of why WOTS+ verification works.
-/

import LeanPqc.Winternitz.Types
import LeanPqc.Winternitz.Verify
import LeanPqc.Hash.Keccak256

set_option maxHeartbeats 400000

namespace LeanPqc.Winternitz

open LeanPqc.Hash

/-! ### Helper Lemmas -/

private theorem array_map_getD_eq (a : Array α) (f : α → β) (i : Nat) (da : α) (db : β)
    (hi : i < a.size) : (a.map f).getD i db = f (a.getD i da) := by
  simp [Array.getD, Array.size_map, hi]

private theorem array_range_map_getD (n : Nat) (f : Nat → α) (i : Nat) (d : α)
    (hi : i < n) : (Array.range n |>.map f).getD i d = f i := by
  simp [Array.getD, Array.size_map, Array.size_range, hi]

private theorem array_all_true_of_getD {f : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → f i = true) :
    (Array.range n |>.map f).all (· == true) = true := by
  rw [Array.all_eq_true]
  intro j hj
  simp [Array.size_map, Array.size_range] at hj
  simp [Array.getElem_map, Array.getElem_range, h j hj]

private theorem getD_eq_getElemQ (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a[i]?.getD d := by
  simp [Array.getD]; split <;> simp_all

/-! ### Core Hash Chain Properties -/

/-- Fundamental: iterated hashing composes additively. -/
theorem hashIter_compose (x : Array UInt8) (m n : Nat) :
    hashIter (hashIter x n) m = hashIter x (n + m) := by
  induction m with
  | zero => simp [hashIter, Nat.add_zero]
  | succ k ih =>
    simp only [hashIter, ih]
    congr 1

/-- If d + r = w - 1, then hash^r(hash^d(x)) = hash^(w-1)(x). -/
theorem hashIter_split (x : Array UInt8) (d r : Nat) (h : d + r = w - 1) :
    hashIter (hashIter x d) r = hashIter x (w - 1) := by
  rw [hashIter_compose, h]

/-! ### Structural Properties -/

theorem derivePublicKey_length (sk : PrivateKey) :
    (derivePublicKey sk).chains.size = sk.chains.size := by
  simp [derivePublicKey, Array.size_map]

theorem sign_length (sk : PrivateKey) (msg : Array UInt8) :
    (sign sk msg).chains.size = totalChains := by
  simp [sign, Array.size_map, Array.size_range]

/-! ### End-to-End Correctness -/

/-- Per-element correctness: for chain i, hashing the signature element
    (w-1-d_i) more times yields the public key element. -/
theorem verify_element_correct (sk : PrivateKey) (msg : Array UInt8) (i : Nat)
    (hi : i < totalChains) (hskLen : sk.chains.size ≥ totalChains)
    (hd : (allChunks (keccak256 msg)).getD i 0 < w) :
    hashIter ((sign sk msg).chains[i]?.getD #[]) (w - 1 - (allChunks (keccak256 msg))[i]?.getD 0) =
      (derivePublicKey sk).chains[i]?.getD #[] := by
  rw [← getD_eq_getElemQ, ← getD_eq_getElemQ, ← getD_eq_getElemQ]
  simp only [sign, derivePublicKey]
  rw [array_range_map_getD totalChains _ i _ hi]
  rw [array_map_getD_eq sk.chains (fun seed => hashIter seed (w - 1)) i #[] #[] (by omega)]
  rw [hashIter_compose]
  congr 1; omega

/-- **Main correctness theorem**: a signature produced by `sign` with private key `sk`
    always passes `verify` against the derived public key for the same message.

    verify (derivePublicKey sk) (sign sk msg) msg = true

    Requires the private key to have at least totalChains elements,
    and all chunk values to be in [0, w). -/
theorem verify_sign_correct (sk : PrivateKey) (msg : Array UInt8)
    (hskLen : sk.chains.size ≥ totalChains)
    (hchunks : ∀ i, i < totalChains → (allChunks (keccak256 msg)).getD i 0 < w) :
    verify (derivePublicKey sk) (sign sk msg) msg = true := by
  unfold verify
  apply array_all_true_of_getD
  intro i hi
  have h := verify_element_correct sk msg i hi hskLen (hchunks i hi)
  simp [h]

end LeanPqc.Winternitz
