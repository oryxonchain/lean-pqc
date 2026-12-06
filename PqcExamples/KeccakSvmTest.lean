/-
  PqcExamples.KeccakSvmTest
  Test: does the stack-based keccak-f1600 compile to sBPF via lean-svm?
-/
import LeanSVM
import LeanPqc.Hash.KeccakSvm

open LeanSVM
open LeanPqc.Hash.KeccakSvm

namespace PqcExamples.KeccakSvmTest

/-- Minimal entrypoint: allocate keccak state on stack, run permutation,
    write first byte of result to vault. Tests lean-svm compilation. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (authority, vault, ix, _progId) ← Input.parse2 input
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  -- Allocate keccak state + temp buffers on stack
  let st ← stackAlloc 200    -- 25 x u64
  let cBuf ← stackAlloc 40   -- 5 x u64
  let bBuf ← stackAlloc 200  -- 25 x u64
  -- Zero-initialize state
  memset st 0 200
  memset cBuf 0 40
  memset bBuf 0 200
  -- XOR first byte of IX data into state (minimal absorb)
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let byte0 ← loadU8 ix.ptr
  xorByteIntoState st 0 byte0
  -- Apply SHAKE-256 padding for single-byte input
  xorByteIntoState st 1 0x1F
  xorByteIntoState st (shakeRate - 1) 0x80
  -- Run keccak-f1600
  keccakF1600 st cBuf bBuf
  -- Write first byte of squeezed state to vault data
  let result ← loadU8 st
  let vaultData := AccountView.dataPtr vault
  storeU8 vaultData 0 result
  log "lean-pqc: keccak-svm ok"

end PqcExamples.KeccakSvmTest
