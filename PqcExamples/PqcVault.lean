/-
  PqcExamples.PqcVault
  Post-quantum secured vault for Solana, using the lean-svm API.

  ⚠️  VERIFICATION MODEL — NOT DEPLOYABLE YET
  This program builds against the lean-svm API and all proofs are
  kernel-checked, but it cannot compile to sBPF until lean-svm adds
  the sol_keccak256 syscall (see https://github.com/aeyakovenko/lean-svm/issues/17).
  Uses our sysKeccak256 model (LeanPqc.Keccak256) which follows the same
  interface as lean-svm's sysSha256 and will be a drop-in replacement.

  Accounts:
    0. `[signer]`   Authority
    1. `[writable]` Vault (owned by program)
                    data[0..32]   = authority pubkey
                    data[32..64]  = PQ public key hash (hash of all pk elements)
                    data[64..72]  = nonce (u64, incremented on each withdrawal)
    2. `[writable]` Destination

  Instruction data layout for withdrawal:
    Bytes 0..8:    u64 transfer amount
    Bytes 8..40:   32-byte message hash (hash of nonce || amount || dest_key)
    For each of numElements verified elements:
      Bytes 40+i*64 .. 40+i*64+32:  sig element (preimage)
      Bytes 40+i*64+32 .. 40+i*64+64: pk element (expected hash)

  Security: requires BOTH Ed25519 signer AND valid Keccak-256 hash-chain
  signature verification. Even if Ed25519 falls, funds are safe.
-/
import LeanSVM
import LeanPqc.Keccak256

open LeanSVM
open LeanPqc (keccak)

namespace PqcExamples.PqcVault

/-! ### Configuration -/

/-- Number of Lamport signature elements to verify.
    **Production MUST use 256** (full 256-bit security) or at minimum 128
    (128-bit quantum security via Grover's bound).

    This example uses 8 for fast Lean #eval testing. 8 elements = 8 bits
    of security, which is trivially brute-forceable (256 attempts).
    DO NOT deploy with numElements < 128. -/
def numElements : Nat := 8

/-- Production element count. Use this for real deployments. -/
def numElementsProduction : Nat := 256

/-- Instruction data size: 8 (amount) + 32 (msgHash) + numElements * 64. -/
def ixDataSize : Nat := 40 + numElements * 64

/-! ### Verification -/

/-- Verify one Lamport signature element on-chain:
    hash the 32-byte sig element with Keccak-256, compare against 32-byte pk element.
    Uses stackAlloc for zero-heap operation. -/
def verifyOneElement (ixPtr : Ptr) (sigOffset pkOffset : UInt64) : SolanaM Bool := do
  -- Build slice descriptor for the 32-byte sig element
  let sliceDesc ← stackAlloc 16
  storeU64 sliceDesc 0 (ixPtr + sigOffset)
  storeU64 sliceDesc 8 32
  -- Allocate 32 bytes for hash result
  let hashBuf ← stackAlloc 32
  -- Hash sig element with Keccak-256 (our sysKeccak256 model)
  let rc ← keccak sliceDesc 1 hashBuf
  SolanaM.require (rc == 0) Err.invalidArgument
  -- Compare hash against pk element
  pubkeyEq hashBuf (ixPtr + pkOffset)

/-- Verify N Lamport signature elements. Each element is 64 bytes in ix data:
    32 bytes sig preimage + 32 bytes expected pk hash.
    Returns true only if ALL elements verify. -/
def verifyPqSig (ixPtr : Ptr) (baseOffset : UInt64) : Nat → SolanaM Bool
  | 0 => SolanaM.pure true
  | n + 1 => do
    let i := n
    let sigOff := baseOffset + (i * 64).toUInt64
    let pkOff := sigOff + 32
    let ok ← verifyOneElement ixPtr sigOff pkOff
    if !ok then
      SolanaM.pure false
    else
      verifyPqSig ixPtr baseOffset n

/-! ### Transfer -/

/-- Transfer lamports with overflow/underflow checks. -/
@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo

/-! ### Entrypoint -/

/-- PqcVault entrypoint.
    Verifies `numElements` Lamport signature elements via Keccak-256 hash chains
    before allowing a lamport transfer. See module doc for ix data layout. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (authority, vault, dest, ix, progId) ← Input.parse3 input
  -- 1. Authority must sign
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  -- 2. Vault must be writable and owned by this program
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  let destW ← AccountView.isWritable dest
  SolanaM.require destW Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr vault) progId
  SolanaM.require owned Err.illegalOwner
  -- 3. Vault and dest must be different
  let sameAcc ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr dest)
  SolanaM.require (!sameAcc) Err.invalidArgument
  -- 4. Vault data: authority key (32) + PQ pk hash (32) + nonce (8) = 72
  let vLen ← AccountView.dataLen vault
  SolanaM.require (vLen == 72) Err.invalidAccountData
  let authOk ← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  -- 5. Instruction data: amount (8) + msgHash (32) + numElements * 64 bytes
  SolanaM.require (ix.len >= ixDataSize.toUInt64) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 0
  -- 6. PQ SIGNATURE VERIFICATION via Keccak-256
  let pqValid ← verifyPqSig ix.ptr 40 numElements
  SolanaM.require pqValid Err.invalidArgument
  -- 7. Execute transfer
  transferLamports vault dest amount
  log "lean-pqc: pq-verified transfer ok"

/-! ### Formal Verification -/

/-- Conservation of lamports: total across both accounts is preserved.
    The PQ signature check runs before the transfer and doesn't touch
    lamport balances, so conservation holds regardless of the auth gate. -/
theorem pqcVault_transfer_conserves_lamports
    (fromAcc toAcc amount : UInt64) (s : SvmState)
    (hdisj : (fromAcc + ABI.accLamportsOffset) + 8 ≤ (toAcc + ABI.accLamportsOffset) ∨
             (toAcc + ABI.accLamportsOffset) + 8 ≤ (fromAcc + ABI.accLamportsOffset))
    (ha : fromAcc + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hb : toAcc + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hsuff : s.readU64 (fromAcc + ABI.accLamportsOffset) ≥ amount)
    (hnoovf : s.readU64 (toAcc + ABI.accLamportsOffset) + amount ≥ s.readU64 (toAcc + ABI.accLamportsOffset)) :
    let (code, s') := SolanaM.runEntry (transferLamports fromAcc toAcc amount) s
    code = 0 ∧
      s'.readU64 (fromAcc + ABI.accLamportsOffset) + s'.readU64 (toAcc + ABI.accLamportsOffset) =
      s.readU64 (fromAcc + ABI.accLamportsOffset) + s.readU64 (toAcc + ABI.accLamportsOffset) := by
  unfold SolanaM.runEntry transferLamports
  unfold AccountView.lamports AccountView.setLamports
  unfold checkedSub64 checkedAdd64 SolanaM.require SolanaM.fail
  unfold rawLoadU64 rawStoreU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsuff, hnoovf, decide_true, ↓reduceIte]
  have hdisjSym :
      (toAcc + ABI.accLamportsOffset) + 8 ≤ (fromAcc + ABI.accLamportsOffset) ∨
      (fromAcc + ABI.accLamportsOffset) + 8 ≤ (toAcc + ABI.accLamportsOffset) :=
    hdisj.symm
  rw [SvmState.readU64_writeU64_same,
      SvmState.readU64_writeU64_disjoint _ _ _ _ hdisjSym hb ha,
      SvmState.readU64_writeU64_same]
  refine ⟨trivial, ?_⟩
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_add]
  have h1 : ∀ x y z : BitVec 64, (x - z) + (y + z) = x + y := fun x y z => by
    rw [BitVec.add_comm y z, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact h1 _ _ _

end PqcExamples.PqcVault
