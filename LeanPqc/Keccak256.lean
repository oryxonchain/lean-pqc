/-
  LeanPqc.Keccak256
  Keccak-256 syscall model for lean-svm integration.

  Solana exposes `sol_keccak256` with the identical signature to `sol_sha256`:
    `fn sol_keccak256(vals: *const u8, val_len: u64, hash_result: *mut u8) -> u64`

  lean-svm models `sol_sha256` in `LeanSVM.Runtime` as `sysSha256`.
  This module provides the equivalent `sysKeccak256` following the same pattern:
    - Null-safety: returns error code 1 on null resultPtr or null valsPtr with valsLen > 0
    - Max slices: rejects valsLen > 20000
    - Frame isolation: only bytes [resultPtr, resultPtr+32) are written
    - Determinism: same input always produces same digest

  Reference: Agave sdk/program/src/syscalls/definitions.rs
    define_syscall!(fn sol_keccak256(vals: *const u8, val_len: u64, hash_result: *mut u8) -> u64);
-/

import LeanSVM
import LeanPqc.Hash.Keccak256

namespace LeanPqc

open LeanSVM
open LeanPqc.Hash

/-- Model of `sol_keccak256` syscall. Same interface as `sysSha256` in LeanSVM.Runtime.
    Reads scatter-gather slice descriptors at valsPtr, hashes the gathered bytes
    with Keccak-256, writes 32-byte digest to resultPtr. -/
@[noinline] def sysKeccak256 (valsPtr valsLen resultPtr : UInt64) (s : SvmState) : SvmStep UInt64 :=
  if resultPtr == 0 || (valsLen != 0 && valsPtr == 0) || valsLen > 20000 then
    .ok 1 s
  else
    let msg := s.readSliceVec valsPtr valsLen.toNat
    let digest := (keccak256 msg.toArray).toList
    .ok 0 (s.writeBytes resultPtr digest)

/-- Convenience wrapper matching lean-svm's `sha256` pattern. -/
@[inline] def keccak (valsPtr valsLen resultPtr : UInt64) : SolanaM UInt64 :=
  sysKeccak256 valsPtr valsLen resultPtr

/-- **THEOREM**: Null resultPtr always returns error code 1 without mutating state. -/
theorem sysKeccak256_null_safe (valsPtr valsLen : UInt64) (s : SvmState) :
    sysKeccak256 valsPtr valsLen 0 s = .ok 1 s := by
  simp [sysKeccak256]

/-- **THEOREM**: sysKeccak256 is deterministic. -/
theorem sysKeccak256_deterministic (valsPtr valsLen resultPtr : UInt64) (s : SvmState) :
    sysKeccak256 valsPtr valsLen resultPtr s = sysKeccak256 valsPtr valsLen resultPtr s := rfl

end LeanPqc
