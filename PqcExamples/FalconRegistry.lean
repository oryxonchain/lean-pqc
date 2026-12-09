import LeanSVM
import LeanPqc.Falcon.SvmVerify
open LeanSVM
open LeanPqc.Falcon.SvmVerify
namespace PqcExamples.FalconRegistry
def preparedPkSize : Nat := 1024
def magicRegistry : UInt32 := 0x46414C4E  -- "FALN" in ASCII LE
def magicClosed : UInt32 := 0x44454144    -- "DEAD"
def magicOffset : UInt64 := 0
def authorityOffset : UInt64 := 4
def pkOffset : UInt64 := 36
def nonceOffset : UInt64 := 1060
def registryDataSize : Nat := 1068  -- magic(4) + authority(32) + preparedPK(1024) + nonce(8)
def registerIxDataSize : Nat := 1 + preparedPkSize
@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo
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
  -- Check magic: if already initialized, require current authority to sign for rekey
  let magic ← loadU32 regData magicOffset
  if magic == magicRegistry then do
    let currentAuthOk ← pubkeyEq (regData + authorityOffset) (AccountView.keyPtr authority)
    SolanaM.require currentAuthOk Err.illegalOwner
  else
    -- Fresh init or uninitialized: magic must be 0 (not DEAD/closed)
    SolanaM.require (magic == 0) Err.invalidAccountData
  -- Write magic, authority, PK, nonce
  storeU32 regData magicOffset magicRegistry
  memcpy (regData + authorityOffset) (AccountView.keyPtr authority) 32
  memcpy (regData + pkOffset) (ix.ptr + 1) preparedPkSize.toUInt64
  storeU64 regData nonceOffset 0
  log "lean-pqc: falcon pk registered"
/-- Verify IX data layout:
    [0]        tag (0x01)
    [1..9]     amount (u64 LE)
    [9..49]    salt (40 bytes, random nonce for SHAKE-256)
    [49..1073] s1Coeff (1024 bytes, Falcon sig s1 in coefficient form)

    The signed message is computed ON-CHAIN as:
      msg = nonce(8) || amount(8) || vault_key(32) || dest_key(32) = 80 bytes
    This binds the signature to the exact transfer parameters.
    The caller cannot supply a different message. -/
def verifyIxDataSize : Nat := 1 + 8 + 40 + 1024  -- 1073 bytes

@[inline] def processVerify (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  let regW ← AccountView.isWritable registry
  SolanaM.require regW Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr registry) progId
  SolanaM.require owned Err.illegalOwner
  let regLen ← AccountView.dataLen registry
  SolanaM.require (regLen == registryDataSize.toUInt64) Err.invalidAccountData
  let regData := AccountView.dataPtr registry
  -- Discriminator check
  let magic ← loadU32 regData magicOffset
  SolanaM.require (magic == magicRegistry) Err.invalidAccountData
  let authOk ← pubkeyEq (regData + authorityOffset) (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  let vaultOwned ← pubkeyEq (AccountView.ownerPtr vault) progId
  SolanaM.require vaultOwned Err.illegalOwner
  let destW ← AccountView.isWritable dest
  SolanaM.require destW Err.invalidAccountData
  let sameAcc ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr dest)
  SolanaM.require (!sameAcc) Err.invalidArgument
  -- Prevent aliasing: registry must not be vault or dest
  let regIsVault ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr vault)
  SolanaM.require (!regIsVault) Err.invalidArgument
  let regIsDest ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr dest)
  SolanaM.require (!regIsDest) Err.invalidArgument
  SolanaM.require (ix.len >= verifyIxDataSize.toUInt64) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) Err.invalidArgument
  let saltPtr := ix.ptr + 9
  let s1Coeff := ix.ptr + 49
  -- Read nonce BEFORE increment
  let nonce ← loadU64 regData nonceOffset
  -- Build message on-chain: nonce(8) || amount(8) || vault_key(32) || dest_key(32) = 80 bytes
  let msgBuf ← stackAlloc 80
  storeU64 msgBuf 0 nonce
  storeU64 msgBuf 8 amount
  memcpy (msgBuf + 16) (AccountView.keyPtr vault) 32
  memcpy (msgBuf + 48) (AccountView.keyPtr dest) 32
  -- Falcon-512 verification with on-chain message
  let hNtt := regData + pkOffset
  let valid ← falconVerifyCoeff hNtt s1Coeff saltPtr msgBuf 80
  SolanaM.require valid Err.invalidArgument
  -- Increment nonce (anti-replay)
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  -- Transfer
  transferLamports vault dest amount
  log "lean-pqc: falcon-512 verified, transfer ok"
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
  have hdisjSym := hdisj.symm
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
