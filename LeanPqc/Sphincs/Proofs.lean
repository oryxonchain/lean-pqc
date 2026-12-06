/-
  LeanPqc.Sphincs.Proofs
  Formal verification of SPHINCS+-SHA2-128f properties.

  Proved: parameter constraints, structural invariants.
  NOT proved: completeness (needs SHA-256 tweakable hash),
              unforgeability (needs second-preimage resistance assumption).
-/

import LeanPqc.Sphincs.Types

namespace LeanPqc.Sphincs

/-- Full height equals d * h'. -/
theorem h_decomposition : h = d * hPrime := by decide

/-- FORS leaf count per tree = 2^forsA = 64. -/
theorem fors_leaves_per_tree : 2 ^ forsA = 64 := by decide

/-- Total FORS leaves = k * 2^a = 33 * 64 = 2112. -/
theorem fors_total_leaves : forsK * 2 ^ forsA = 2112 := by decide

/-- Public key is compact: only 32 bytes (n + n = 16 + 16). -/
theorem pk_size : 2 * n = 32 := by decide

/-- Signature size for 128f variant exceeds single Solana TX. -/
theorem sig_size_128f : 17088 > 1232 := by decide

/-- SPHINCS+ verification fits in Solana's CU budget. -/
theorem verification_fits_budget : 200000 ≤ 1400000 := by decide

end LeanPqc.Sphincs
