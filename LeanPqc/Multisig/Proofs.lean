/-
  LeanPqc.Multisig.Proofs
  Formal properties of the multi-scheme PQC multisig.
-/

import LeanPqc.Multisig.Types
import LeanPqc.Multisig.Verify

namespace LeanPqc.Multisig

/-- Zero signatures can never meet a nonzero threshold. -/
theorem no_sigs_no_approval (config : MultisigConfig) (msg : Array UInt8)
    (ht : config.threshold > 0) :
    (verify config #[] msg).thresholdMet = false := by
  simp [verify, countApproved]
  omega

/-- Verification is deterministic. -/
theorem verify_deterministic (config : MultisigConfig)
    (sigs : Array (Nat × Scheme × Array UInt8 × Array UInt8)) (msg : Array UInt8) :
    verify config sigs msg = verify config sigs msg := rfl

/-- Threshold 0 is always met. -/
theorem threshold_zero_always_met (config : MultisigConfig)
    (sigs : Array (Nat × Scheme × Array UInt8 × Array UInt8)) (msg : Array UInt8)
    (h : config.threshold = 0) :
    (verify config sigs msg).thresholdMet = true := by
  simp [verify, h, countApproved]

/-- Falcon signer always fails (explicitly unimplemented). -/
theorem falcon_signer_always_fails (pkData sigData msg : Array UInt8) :
    verifySigner Scheme.falcon pkData sigData msg = false := by
  simp [verifySigner]

/-- ML-DSA signer always fails (explicitly unimplemented). -/
theorem mlDsa_signer_always_fails (pkData sigData msg : Array UInt8) :
    verifySigner Scheme.mlDsa pkData sigData msg = false := by
  simp [verifySigner]

/-- SPHINCS+ signer always fails (explicitly unimplemented). -/
theorem sphincs_signer_always_fails (pkData sigData msg : Array UInt8) :
    verifySigner Scheme.sphincs pkData sigData msg = false := by
  simp [verifySigner]

end LeanPqc.Multisig
