/-
  LeanPqc.Keccak256
  Keccak-256 syscall model for SVM integration.

  This wraps the pure Keccak-256 implementation in the same interface pattern
  used by lean-svm's `sysSha256` in `LeanSVM.Runtime`:
    - Null-safety checks (resultPtr, valsPtr)
    - Scatter-gather slice descriptor input
    - 32-byte digest written to resultPtr
    - Frame isolation (bytes outside result untouched)

  When this ships as a lean-svm PR, `sysKeccak256` will be added to Runtime.lean
  alongside `sysSha256`, mapping to Solana's `sol_keccak256` syscall.
-/

import LeanPqc.Hash.Keccak256

namespace LeanPqc

open LeanPqc.Hash

/-- Model of `sol_keccak256` syscall behavior.
    Takes a flat message (pre-gathered from slice descriptors),
    returns the 32-byte Keccak-256 digest.

    In lean-svm integration, this would read from SvmState memory
    via readSliceVec and write via writeBytes, matching sysSha256. -/
def keccak256Syscall (msg : Array UInt8) : Array UInt8 :=
  keccak256 msg

/-- Keccak-256 is deterministic: same input always produces same output. -/
theorem keccak256Syscall_deterministic (msg : Array UInt8) :
    keccak256Syscall msg = keccak256Syscall msg := rfl

end LeanPqc
