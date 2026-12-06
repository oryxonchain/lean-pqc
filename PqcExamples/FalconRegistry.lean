/-
  PqcExamples.FalconRegistry
  Falcon Key Registry: stores Falcon-512 prepared public keys (NTT form)
  on-chain in PDA accounts. Verifies Falcon-512 signatures using
  SHAKE-256 hashToPoint + NTT-domain polynomial multiplication + norm check.

  Instructions (first byte of IX data):

  0x00 - InitRegistry:
    Writes authority pubkey, zeros nonce. Call once after createAccount.
    Accounts: [signer] authority, [writable] registry PDA
    IX data: 1 byte (0x00)

  0x01 - Verify:
    Full Falcon-512 signature verification + transfer.
    Accounts: [signer] authority, [writable] registry PDA, [writable] vault, [writable] dest
    IX data: 1 (tag) + 8 (amount) + 40 (salt) + 8 (msgLen) + msg + 1024 (s1 NTT)

  0x02 - WritePkChunk:
    Write up to 512 bytes of prepared PK at a given offset. Call twice
    (offset 0 with first 512 bytes, offset 512 with second 512 bytes)
    to write the full 1024-byte prepared PK.
    Accounts: [signer] authority, [writable] registry PDA
    IX data: 1 (tag) + 2 (offset u16 LE) + up to 512 bytes of PK data

  PDA layout (1064 bytes):
    [0..32]      authority ed25519 pubkey
    [32..1056]   prepared Falcon PK (NTT form, 512 x u16 LE)
    [1056..1064] nonce (u64, anti-replay)
-/
import LeanSVM
import LeanPqc.Falcon.SvmVerify

open LeanSVM
open LeanPqc.Falcon.SvmVerify

namespace PqcExamples.FalconRegistry

/-! ### Constants -/

def preparedPkSize : Nat := 1024
def registryDataSize : Nat := 1064
def pkOffset : UInt64 := 32
def nonceOffset : UInt64 := 1056

/-! ### Transfer -/

@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo

/-! ### InitRegistry (0x00) -/

@[inline] def processInit (authority registry : AccountView)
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
  memcpy regData (AccountView.keyPtr authority) 32
  storeU64 regData nonceOffset 0
  log "lean-pqc: registry initialized"

/-! ### WritePkChunk (0x02) -/

@[inline] def processWriteChunk (authority registry : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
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
  -- IX data: 1 (tag) + 2 (offset u16 LE) + chunk bytes
  SolanaM.require (ix.len >= 4) Err.invalidInstructionData  -- at least tag + offset + 1 byte
  let offsetLo ← loadU8 ix.ptr 1
  let offsetHi ← loadU8 ix.ptr 2
  let chunkOffset := offsetLo.toUInt64 ||| (offsetHi.toUInt64 <<< 8)
  let chunkLen := ix.len - 3
  -- Bounds check: offset + chunkLen must fit in PK area (1024 bytes)
  SolanaM.require (chunkOffset + chunkLen <= preparedPkSize.toUInt64) Err.invalidInstructionData
  SolanaM.require (chunkLen <= 512) Err.invalidInstructionData
  -- Copy chunk to registry data at pkOffset + chunkOffset
  memcpy (regData + pkOffset + chunkOffset) (ix.ptr + 3) chunkLen
  log "lean-pqc: pk chunk written"

/-! ### Verify (0x01) -/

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
  let authOk ← pubkeyEq regData (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  let vaultOwned ← pubkeyEq (AccountView.ownerPtr vault) progId
  SolanaM.require vaultOwned Err.illegalOwner
  let destW ← AccountView.isWritable dest
  SolanaM.require destW Err.invalidAccountData
  let sameAcc ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr dest)
  SolanaM.require (!sameAcc) Err.invalidArgument
  SolanaM.require (ix.len >= 1081) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  let saltPtr := ix.ptr + 9
  let msgLen ← loadU64 ix.ptr 49
  SolanaM.require (msgLen < 96) Err.invalidInstructionData
  let msgPtr := ix.ptr + 57
  let s1Ntt := ix.ptr + 57 + msgLen
  SolanaM.require (ix.len >= 57 + msgLen + 1024) Err.invalidInstructionData
  let hNtt := regData + pkOffset
  let valid ← falconVerifyNtt hNtt s1Ntt saltPtr msgPtr msgLen
  SolanaM.require valid Err.invalidArgument
  let nonce ← loadU64 regData nonceOffset
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  transferLamports vault dest amount
  log "lean-pqc: falcon-512 verified, transfer ok"

/-! ### Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (authority, registry, vault, dest, ix, progId) ← Input.parse4 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr
  if tag == 0 then
    processInit authority registry progId
  else if tag == 1 then
    processVerify authority registry vault dest ix progId
  else if tag == 2 then
    processWriteChunk authority registry ix progId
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
  have hdisjSym :=  hdisj.symm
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
