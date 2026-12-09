/-
  PqcExamples.FalconRegistry
  On-chain Falcon-512 key registry and PQ-gated vault for Solana.

  Account layout (Registry, 1068 bytes):
    [0..4]       FALN magic (0x46414C4E)
    [4..36]      authority ed25519 pubkey
    [36..1060]   prepared Falcon-512 PK: NTT(h) * N_inv mod q (512 x u16 LE, each < 12289)
    [1060..1068] nonce (u64 LE, incremented on each verified transfer)

  Instructions:
    0x00 Register (init-only): tag(1) + preparedPk(1024) = 1025 bytes.
         Immutable once initialized (magic == 0 required) so classical Ed25519
         cannot overwrite a registered PQ key or reset its nonce.
    0x01 Verify: tag(1) + amount(8) + salt(40) + s1Coeff(1024) = 1073 bytes.
         On-chain domain-separated signed message (144 bytes):
           progId(32) || registry_key(32) || nonce(8) || amount(8) || vault_key(32) || dest_key(32)
-/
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
def verifyIxDataSize : Nat := 1 + 8 + 40 + 1024  -- 1073 bytes
def signedMsgSize : UInt64 := 144  -- progId(32) + registry(32) + nonce(8) + amount(8) + vault(32) + dest(32)

@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo

@[inline] def processRegister (authority registry : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup authority Err.invalidAccountData
  AccountView.requireNonDup registry Err.invalidAccountData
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
  -- Init-only: reject already-initialized (FALN) or closed (DEAD) accounts.
  -- Classical Ed25519 alone must never overwrite a registered PQ public key or reset nonce.
  let magic ← loadU32 regData magicOffset
  SolanaM.require (magic == 0) Err.accountAlreadyInitialized
  -- Validate all 512 prepared PK coefficients are canonical (< q = 12289)
  let pkPtr := ix.ptr + 1
  let pkCanonical ← checkCoeffsLtQ pkPtr 512
  SolanaM.require pkCanonical Err.invalidInstructionData
  -- Write magic, authority, prepared PK, nonce = 0
  storeU32 regData magicOffset magicRegistry
  pubkeyCopy (regData + authorityOffset) (AccountView.keyPtr authority)
  memcpy (regData + pkOffset) pkPtr preparedPkSize.toUInt64
  storeU64 regData nonceOffset 0
  log "lean-pqc: falcon pk registered"

@[inline] def processVerify (authority registry vault destRaw : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup authority Err.invalidAccountData
  AccountView.requireNonDup registry Err.invalidAccountData
  AccountView.requireNonDup vault Err.invalidAccountData
  -- Allow dest to legitimately alias authority (index 0), reject any other dup index
  let dest ← AccountView.resolveDup destRaw 0 authority Err.invalidAccountData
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
  -- Read nonce before increment
  let nonce ← loadU64 regData nonceOffset
  -- Build domain-separated message on-chain (144 bytes):
  -- progId(32) || registry(32) || nonce(8) || amount(8) || vault(32) || dest(32)
  let msgBuf ← stackAlloc 144
  pubkeyCopy msgBuf progId
  pubkeyCopy (msgBuf + 32) (AccountView.keyPtr registry)
  storeU64 msgBuf 64 nonce
  storeU64 msgBuf 72 amount
  pubkeyCopy (msgBuf + 80) (AccountView.keyPtr vault)
  pubkeyCopy (msgBuf + 112) (AccountView.keyPtr dest)
  -- Falcon-512 verification over domain-separated message
  let hNttScaled := regData + pkOffset
  let valid ← falconVerifyCoeff hNttScaled s1Coeff saltPtr msgBuf signedMsgSize
  SolanaM.require valid Err.invalidArgument
  -- Increment nonce (anti-replay)
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  -- Transfer lamports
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

/-! ### Formal Verification (Pure Lean 4 Kernel) -/

/-- Conservation of lamports across disjoint vault and destination accounts. -/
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

/-- Register rejects unsigned authority without mutating state. -/
theorem falconRegistry_register_rejects_unsigned
    (authority registry : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hUnsig : s.readU8 (authority + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processRegister authority registry ix progId) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold SolanaM.require SolanaM.fail rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hndA, hndR, hUnsig]

/-- Register rejects re-initialization of an already-initialized registry (prevents Ed25519 key hijack). -/
theorem falconRegistry_register_rejects_reinit
    (authority registry : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hWrt : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hIx : ix.len ≥ registerIxDataSize.toUInt64)
    (hMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) ≠ 0) :
    SolanaM.runEntry (processRegister authority registry ix progId) s =
      (Err.accountAlreadyInitialized, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hSig, hWrt, hOwn, hLen, hIx, hMagic]

/-- Verify rejects unsigned authority without mutating state. -/
theorem falconRegistry_verify_rejects_unsigned
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hUnsig : s.readU8 (authority + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processVerify authority registry vault dest ix progId) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processVerify AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold SolanaM.require SolanaM.fail rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hndA, hndR, hndV, hndD, hUnsig]

/-- Verify rejects uninitialized or tombstoned registry accounts (magic != FALN). -/
theorem falconRegistry_verify_rejects_bad_magic
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hWrt : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hBadMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) ≠ magicRegistry) :
    SolanaM.runEntry (processVerify authority registry vault dest ix progId) s =
      (Err.invalidAccountData, s) := by
  unfold SolanaM.runEntry processVerify AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hWrt, hOwn, hLen, hBadMagic]

end PqcExamples.FalconRegistry
