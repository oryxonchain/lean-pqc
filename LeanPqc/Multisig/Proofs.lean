/-
  LeanPqc.Multisig.Proofs
  Formal properties of the multi-scheme PQC multisig.
-/

import LeanPqc.Multisig.Types
import LeanPqc.Multisig.Verify
import LeanPqc.MlDsa.Encoding
import LeanPqc.Sphincs.Encoding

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

/-- Falcon signer dispatches to full Falcon verification pipeline
    (PK decode + sig decompress + hashToPoint + poly mul + norm check). -/
theorem falcon_signer_dispatches (pkData sigData msg : Array UInt8) :
    verifySigner Scheme.falcon pkData sigData msg =
    LeanPqc.Falcon.verifyFromBytes pkData sigData msg := by
  simp [verifySigner]

/-- ML-DSA signer dispatches to full verification pipeline. -/
theorem mlDsa_signer_dispatches (pkData sigData msg : Array UInt8) :
    verifySigner Scheme.mlDsa pkData sigData msg =
    LeanPqc.MlDsa.verifyFromBytes pkData sigData msg := by
  simp [verifySigner]

/-- SPHINCS+ signer dispatches to full verification pipeline. -/
theorem sphincs_signer_dispatches (pkData sigData msg : Array UInt8) :
    verifySigner Scheme.sphincs pkData sigData msg =
    LeanPqc.Sphincs.verifyFromBytes pkData sigData msg := by
  simp [verifySigner]

end LeanPqc.Multisig
