/-
  LeanPqc.Lamport.Proofs
  Formal verification of Lamport signature scheme correctness.

  Main theorem: `verify_sign_correct`
    verify (derivePublicKey sk) (sign sk msg) msg = true

  Honestly generated signatures always verify against the derived public key.
  Requires sk.zero.size ≥ 256 and sk.one.size ≥ 256 (any correctly generated key).
-/

import LeanPqc.Lamport.Types
import LeanPqc.Lamport.Verify
import LeanPqc.Hash.Keccak256

set_option maxHeartbeats 400000

namespace LeanPqc.Lamport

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

/-! ### Structural Properties -/

/-- Public key zero-chain preserves dimension. -/
theorem derivePublicKey_zero_length (sk : PrivateKey) :
    (derivePublicKey sk).zero.size = sk.zero.size := by
  simp [derivePublicKey, Array.size_map]

/-- Public key one-chain preserves dimension. -/
theorem derivePublicKey_one_length (sk : PrivateKey) :
    (derivePublicKey sk).one.size = sk.one.size := by
  simp [derivePublicKey, Array.size_map]

/-- Signature always has exactly 256 elements. -/
theorem sign_length (sk : PrivateKey) (msg : Array UInt8) :
    (sign sk msg).elements.size = 256 := by
  simp [sign, Array.size_map, Array.size_range]

/-! ### End-to-End Correctness -/

/-- Per-element correctness: for any bit position i, the i-th signature
    element hashes to the corresponding public key element. -/
theorem verify_element_correct (sk : PrivateKey) (msg : Array UInt8) (i : Nat)
    (hi : i < 256) (hzLen : sk.zero.size ≥ 256) (hoLen : sk.one.size ≥ 256) :
    verifyElement
      ((sign sk msg).elements.getD i #[])
      (if getBit (keccak256 msg) i then (derivePublicKey sk).one.getD i #[]
       else (derivePublicKey sk).zero.getD i #[])
    = true := by
  unfold sign derivePublicKey verifyElement
  simp only []
  rw [array_range_map_getD 256 _ i _ hi]
  split
  · rw [array_map_getD_eq sk.one keccak256 i #[] #[] (by omega)]; simp
  · rw [array_map_getD_eq sk.zero keccak256 i #[] #[] (by omega)]; simp

/-- **Main correctness theorem**: a signature produced by `sign` with private key `sk`
    always passes `verify` against the derived public key for the same message.

    verify (derivePublicKey sk) (sign sk msg) msg = true -/
theorem verify_sign_correct (sk : PrivateKey) (msg : Array UInt8)
    (hzLen : sk.zero.size ≥ 256) (hoLen : sk.one.size ≥ 256) :
    verify (derivePublicKey sk) (sign sk msg) msg = true := by
  unfold verify
  apply array_all_true_of_getD
  intro i hi
  exact verify_element_correct sk msg i hi hzLen hoLen

end LeanPqc.Lamport
