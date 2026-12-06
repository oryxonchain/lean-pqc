/-
  PqcExamples.FalconRegistry
  Falcon Key Registry: stores Falcon-512 prepared public keys (NTT form)
  on-chain in PDA accounts. Verifies Falcon-512 signatures using
  SHAKE-256 hashToPoint + NTT-domain polynomial multiplication + norm check.

  Two instructions, determined by first byte of instruction data:

  Instruction 0 (Register):
    Accounts: [signer] authority, [writable] registry PDA (owned by program)
    IX data: 1 byte (0x00) + 1024 bytes (prepared Falcon PK in NTT form, 512 x u16)
    Stores in PDA data: authority pubkey (32B) + prepared PK (1024B) + nonce u64 (8B) = 1064 bytes
    The PK is NTT-transformed offchain before registration.

  Instruction 1 (Verify):
    Accounts: [signer] authority, [writable] registry PDA, [writable] vault, [writable] destination
    IX data: 1 byte (0x01) + 8 bytes (amount) + 40 bytes (salt) + 8 bytes (msgLen)
             + variable (message) + 1024 bytes (s1 in NTT form, 512 x u16)
    Reads prepared PK from registry PDA.
    Runs full Falcon-512 verification: hashToPoint + pointwise mul + sub + norm check.
    Increments nonce, then transfers lamports from vault to destination.
-/
import LeanSVM
import LeanPqc.Falcon.SvmVerify

open LeanSVM
open LeanPqc.Falcon.SvmVerify

namespace PqcExamples.FalconRegistry

/-! ### Constants -/

/-- Size of prepared Falcon PK (NTT form): 512 x u16 = 1024 bytes. -/
def preparedPkSize : Nat := 1024

/-- Registry PDA data layout: authority (32) + prepared PK (1024) + nonce (8) = 1064. -/
def registryDataSize : Nat := 1064

/-- Offset where the prepared PK starts in registry PDA data. -/
def pkOffset : UInt64 := 32

/-- Offset where the nonce starts in registry PDA data. -/
def nonceOffset : UInt64 := 1056

/-- Register IX data size: 1 (tag) + 1024 (prepared PK). -/
def registerIxDataSize : Nat := 1 + preparedPkSize

/-! ### Transfer -/

@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo

/-! ### Register Instruction -/

/-- Register a prepared Falcon-512 public key (NTT form) in a PDA.
    The PK must be NTT-transformed offchain before registration. -/
@[inline] def processRegister (authority registry : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  let regW ← AccountView.isWritable registry
  SolanaM.require regW Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr registry) progId
  SolanaM.require owned Err.illegalOwner
  let regLen ← AccountView.dataLen registry
  SolanaM.require (regLen == registryDataSize.toUInt64) Err.invalidAccountData
  SolanaM.require (ix.len >= registerIxDataSize.toUInt64) Err.invalidInstructionData
  let regData := AccountView.dataPtr registry
  -- Copy authority pubkey (32 bytes)
  memcpy regData (AccountView.keyPtr authority) 32
  -- Copy prepared PK (1024 bytes)
  memcpy (regData + pkOffset) (ix.ptr + 1) preparedPkSize.toUInt64
  -- Initialize nonce to 0
  storeU64 regData nonceOffset 0
  log "lean-pqc: falcon pk registered (ntt form)"

/-! ### Verify Instruction -/

/-- Verify a Falcon-512 signature and transfer lamports.
    Runs full verification: hashToPoint + pointwise NTT mul + sub + norm check.
    IX data: 1 (tag) + 8 (amount) + 40 (salt) + 8 (msgLen) + msg + 1024 (s1 NTT). -/
@[inline] def processVerify (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  -- Authority must sign
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  -- Registry PDA: writable (nonce increment), owned by program
  let regW ← AccountView.isWritable registry
  SolanaM.require regW Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr registry) progId
  SolanaM.require owned Err.illegalOwner
  let regLen ← AccountView.dataLen registry
  SolanaM.require (regLen == registryDataSize.toUInt64) Err.invalidAccountData
  -- Authority must match stored authority
  let regData := AccountView.dataPtr registry
  let authOk ← pubkeyEq regData (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  -- Vault must be writable and owned by program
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
  -- Parse IX data: tag(1) + amount(8) + salt(40) + msgLen(8) + msg(var) + s1(1024)
  SolanaM.require (ix.len >= 1081) Err.invalidInstructionData  -- minimum: 1+8+40+8+0+1024
  let amount ← loadU64 ix.ptr 1
  let saltPtr := ix.ptr + 9
  let msgLen ← loadU64 ix.ptr 49
  SolanaM.require (msgLen < 96) Err.invalidInstructionData  -- single-block SHAKE limit
  let msgPtr := ix.ptr + 57
  let s1Ntt := ix.ptr + 57 + msgLen
  -- Verify total IX size covers s1
  SolanaM.require (ix.len >= 57 + msgLen + 1024) Err.invalidInstructionData
  -- Prepared PK in registry at regData + pkOffset
  let hNtt := regData + pkOffset
  -- Full Falcon-512 verification
  let valid ← falconVerifyNtt hNtt s1Ntt saltPtr msgPtr msgLen
  SolanaM.require valid Err.invalidArgument
  -- Increment nonce
  let nonce ← loadU64 regData nonceOffset
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  -- Transfer
  transferLamports vault dest amount
  log "lean-pqc: falcon-512 verified, transfer ok"

/-! ### Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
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
