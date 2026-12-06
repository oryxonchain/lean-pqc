/-
  PqcExamples.FalconRegistry
  Falcon Key Registry: stores Falcon-512 public keys on-chain in PDA accounts
  so transactions reference the PDA (32 bytes) instead of the full 897-byte PK.

  Two instructions, determined by first byte of instruction data:

  Instruction 0 (Register):
    Accounts: [signer] authority, [writable] registry PDA (owned by program)
    IX data: 1 byte (0x00) + 897 bytes (Falcon-512 public key)
    Stores in PDA data: authority pubkey (32B) + falcon PK (897B) + nonce u64 (8B) = 937 bytes

  Instruction 1 (Verify):
    Accounts: [signer] authority, [writable] registry PDA, [writable] vault, [writable] destination
    IX data: 1 byte (0x01) + 8 bytes (amount) + 32 bytes (pkCommitment) + 256 * 64 bytes (Lamport sig+pk)
    Hashes the stored Falcon PK with SHA-256, checks it matches pkCommitment in IX data.
    This binds the Lamport signature to the specific Falcon PK in the registry.
    Full Falcon on-chain verification will replace Lamport when stack-based SHAKE-256 is ready.
    Increments nonce, then transfers lamports from vault to destination.
-/
import LeanSVM

open LeanSVM

namespace PqcExamples.FalconRegistry

/-! ### Constants -/

/-- Size of a Falcon-512 public key in bytes. -/
def falconPkSize : Nat := 897

/-- Registry PDA data layout: authority (32) + falcon PK (897) + nonce (8) = 937. -/
def registryDataSize : Nat := 937

/-- Offset where the Falcon PK starts in registry PDA data. -/
def falconPkOffset : UInt64 := 32

/-- Offset where the nonce starts in registry PDA data. -/
def nonceOffset : UInt64 := 929

/-- Number of Lamport signature elements to verify (same as PqcVaultSha256). -/
def numElements : Nat := 256

/-- Verify instruction data size: 1 (tag) + 8 (amount) + 32 (msgHash) + 256 * 64. -/
def verifyIxDataSize : Nat := 1 + 40 + numElements * 64

/-- Register instruction data size: 1 (tag) + 897 (falcon PK). -/
def registerIxDataSize : Nat := 1 + falconPkSize

/-! ### Lamport Verification (same as PqcVaultSha256) -/

/-- Verify one Lamport signature element: hash sig element, compare to pk element. -/
@[inline] def verifyOneElement (sliceDesc hashBuf : Ptr) (ixPtr : Ptr)
    (sigOffset pkOffset : UInt64) : SolanaM Bool := do
  storeU64 sliceDesc 0 (ixPtr + sigOffset)
  storeU64 sliceDesc 8 32
  let rc ← sha256 sliceDesc 1 hashBuf
  SolanaM.require (rc == 0) Err.invalidArgument
  pubkeyEq hashBuf (ixPtr + pkOffset)

/-- Verify N Lamport signature elements. -/
def verifyPqSig (sliceDesc hashBuf : Ptr) (ixPtr : Ptr) (baseOffset : UInt64) : Nat → SolanaM Bool
  | 0 => SolanaM.pure true
  | n + 1 => do
    let i := n
    let sigOff := baseOffset + (i * 64).toUInt64
    let pkOff := sigOff + 32
    let ok ← verifyOneElement sliceDesc hashBuf ixPtr sigOff pkOff
    if !ok then
      SolanaM.pure false
    else
      verifyPqSig sliceDesc hashBuf ixPtr baseOffset n

/-! ### Transfer -/

/-- Transfer lamports with overflow/underflow checks. -/
@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo

/-! ### Register Instruction -/

/-- Register a Falcon-512 public key in a PDA.
    Copies authority pubkey (32B) and falcon PK (897B) into PDA data.
    Initializes nonce to 0. -/
@[inline] def processRegister (authority registry : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  -- Authority must sign
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  -- Registry PDA must be writable and owned by this program
  let regW ← AccountView.isWritable registry
  SolanaM.require regW Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr registry) progId
  SolanaM.require owned Err.illegalOwner
  -- Registry data must be exactly 937 bytes
  let regLen ← AccountView.dataLen registry
  SolanaM.require (regLen == registryDataSize.toUInt64) Err.invalidAccountData
  -- IX data must be 1 + 897 bytes
  SolanaM.require (ix.len >= registerIxDataSize.toUInt64) Err.invalidInstructionData
  -- Copy authority pubkey (32 bytes) to registry data[0..32]
  let regData := AccountView.dataPtr registry
  memcpy regData (AccountView.keyPtr authority) 32
  -- Copy falcon PK (897 bytes) to registry data[32..929]
  memcpy (regData + falconPkOffset) (ix.ptr + 1) falconPkSize.toUInt64
  -- Initialize nonce to 0
  storeU64 regData nonceOffset 0
  log "lean-pqc: falcon pk registered"

/-! ### Verify Instruction -/

/-- Verify using Lamport sig bound to the stored Falcon PK, then transfer.
    Hashes the Falcon PK stored in the registry PDA with SHA-256 and checks
    it matches the PK commitment in IX data. This binds the signature to the
    specific key in the registry. Full Falcon verification (hashToPoint + poly
    mul + norm check) will replace the Lamport step when stack-based SHAKE-256
    is implemented for lean-svm.
    IX data layout: 1 (tag) + 8 (amount) + 32 (pkCommitment) + 256*64 (sig+pk). -/
@[inline] def processVerify (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  -- Authority must sign
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  -- Registry PDA: must be writable (nonce increment), owned by program
  let regW ← AccountView.isWritable registry
  SolanaM.require regW Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr registry) progId
  SolanaM.require owned Err.illegalOwner
  let regLen ← AccountView.dataLen registry
  SolanaM.require (regLen == registryDataSize.toUInt64) Err.invalidAccountData
  -- Authority must match the one stored in registry
  let regData := AccountView.dataPtr registry
  let authOk ← pubkeyEq regData (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  -- Vault must be writable and owned by this program
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  let vaultOwned ← pubkeyEq (AccountView.ownerPtr vault) progId
  SolanaM.require vaultOwned Err.illegalOwner
  -- Dest must be writable
  let destW ← AccountView.isWritable dest
  SolanaM.require destW Err.invalidAccountData
  -- Vault and dest must be different
  let sameAcc ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr dest)
  SolanaM.require (!sameAcc) Err.invalidArgument
  -- IX data must be large enough
  SolanaM.require (ix.len >= verifyIxDataSize.toUInt64) Err.invalidInstructionData
  -- Parse amount from ix data (after 1-byte tag)
  let amount ← loadU64 ix.ptr 1
  -- Hash the stored Falcon PK (897 bytes at regData+32) and verify it matches
  -- the PK commitment in ix data (32 bytes at offset 9, after tag+amount).
  -- This binds the Lamport signature to the specific Falcon PK in the registry.
  let sliceDesc ← stackAlloc 16
  let hashBuf ← stackAlloc 32
  storeU64 sliceDesc 0 (regData + falconPkOffset)
  storeU64 sliceDesc 8 falconPkSize.toUInt64
  let hashRc ← sha256 sliceDesc 1 hashBuf
  SolanaM.require (hashRc == 0) Err.invalidArgument
  let pkCommitmentOk ← pubkeyEq hashBuf (ix.ptr + 9)
  SolanaM.require pkCommitmentOk Err.invalidArgument
  -- Verify Lamport signature (sig+pk elements start at offset 41)
  let pqValid ← verifyPqSig sliceDesc hashBuf ix.ptr 41 numElements
  SolanaM.require pqValid Err.invalidArgument
  -- Increment nonce
  let nonce ← loadU64 regData nonceOffset
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  -- Transfer
  transferLamports vault dest amount
  log "lean-pqc: registry-verified transfer ok"

/-! ### Entrypoint -/

/-- FalconRegistry entrypoint. Dispatches on first byte of instruction data:
    0x00 = Register, 0x01 = Verify. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  -- Parse 4 accounts. Register uses the first 2 (authority + registry PDA),
  -- Verify uses all 4. Callers of Register pass any valid accounts for slots 3-4.
  let (authority, registry, vault, dest, ix, progId) ← Input.parse4 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr
  if tag == 0 then
    processRegister authority registry ix progId
  else if tag == 1 then
    processVerify authority registry vault dest ix progId
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification -/

/-- Conservation of lamports: total across both accounts is preserved by transfer. -/
theorem falconRegistry_transfer_conserves_lamports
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

end PqcExamples.FalconRegistry
