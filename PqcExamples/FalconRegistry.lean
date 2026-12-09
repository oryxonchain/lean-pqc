/-
  PqcExamples.FalconRegistry (v0.8.0)
  On-chain Falcon-512 key registry and two-way bound PQ-gated vault for Solana.

  Account layouts:
    Registry (1100 bytes):
      [0..4]       FALN magic (0x46414C4E)
      [4..36]      authority ed25519 pubkey
      [36..1060]   prepared Falcon-512 PK: NTT(h) * N_inv mod q (512 x u16 LE, each < 12289)
      [1060..1068] nonce (u64 LE, incremented on each verified transfer)
      [1068..1100] bound vault pubkey (32 bytes, immutable once registered)

    Vault (36 bytes):
      [0..4]       VALT magic (0x544C4156)
      [4..36]      bound registry pubkey (32 bytes, immutable once registered)

  Security invariant:
    Register (0x00) is init-only on BOTH registry (magic == 0) and vault (magic == 0),
    atomically writing a mutual pubkey binding (registry.vault = vault.key and
    vault.registry = registry.key). Every verify instruction checks BOTH directions
    of the binding so no attacker-controlled registry can ever drain a foreign vault.

  Instructions:
    0x00 Register (init-only, 1025 bytes): tag(1) + preparedPk(1024).
         Accounts: [authority (signer), registry (w), vault (w), _dest]
    0x01 Verify (strict FIPS 206 SHAKE-256, uncompressed s1, 1073 B):
         tag(1) + amount(8) + salt(40) + s1Coeff(1024).
    0x02 VerifyCompressed (strict FIPS 206 SHAKE-256 + Golomb-Rice, ~675 B, fits legacy 1232 B & v1):
         tag(1) + amount(8) + header(1 = 0x39) + salt(40) + compressedS1(compLen).
    0x03 VerifySolFalcon (Solana-native sol_keccak256 CTR XOF, uncompressed s1, 1073 B, < 100k CU):
         tag(1) + amount(8) + salt(40) + s1Coeff(1024).
    0x04 VerifySolFalconCompressed (Solana-native sol_keccak256 CTR XOF + Golomb-Rice, ~675 B):
         tag(1) + amount(8) + header(1 = 0x39) + salt(40) + compressedS1(compLen).
         Accounts for 0x01..0x04: [authority (signer), registry (w), vault (w), dest (w)]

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
def magicVault : UInt32 := 0x544C4156     -- "VALT" in ASCII LE
def falconSigHeader : UInt8 := 0x39       -- FIPS 206 Falcon-512 compressed header (0x30 | log2(512))

def magicOffset : UInt64 := 0
def authorityOffset : UInt64 := 4
def pkOffset : UInt64 := 36
def nonceOffset : UInt64 := 1060
def boundVaultOffset : UInt64 := 1068
def registryDataSize : Nat := 1100  -- magic(4) + authority(32) + preparedPK(1024) + nonce(8) + vault(32)

def vaultMagicOffset : UInt64 := 0
def vaultRegistryOffset : UInt64 := 4
def vaultDataSize : Nat := 36       -- magic(4) + registry(32)

def registerIxDataSize : Nat := 1 + preparedPkSize            -- 1025 bytes
def verifyIxDataSize : Nat := 1 + 8 + 40 + 1024               -- 1073 bytes (uncompressed s1)
def verifyCompressedMinSize : Nat := 1 + 8 + 1 + 40 + 1       -- 51 bytes min (typical ~675 bytes)
def verifyCompressedMaxSize : Nat := 1 + 8 + 1 + 40 + 1024    -- 1074 bytes max
def signedMsgSize : UInt64 := 144  -- progId(32) + registry(32) + nonce(8) + amount(8) + vault(32) + dest(32)

@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo

@[inline] def processRegister (authority registry vault : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup authority Err.invalidAccountData
  AccountView.requireNonDup registry Err.invalidAccountData
  AccountView.requireNonDup vault Err.invalidAccountData
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  let regW ← AccountView.isWritable registry
  SolanaM.require regW Err.invalidAccountData
  let regOwned ← pubkeyEq (AccountView.ownerPtr registry) progId
  SolanaM.require regOwned Err.illegalOwner
  let regLen ← AccountView.dataLen registry
  SolanaM.require (regLen == registryDataSize.toUInt64) Err.invalidAccountData
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  let vaultOwned ← pubkeyEq (AccountView.ownerPtr vault) progId
  SolanaM.require vaultOwned Err.illegalOwner
  let vaultLen ← AccountView.dataLen vault
  SolanaM.require (vaultLen == vaultDataSize.toUInt64) Err.invalidAccountData
  let regIsVault ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr vault)
  SolanaM.require (!regIsVault) Err.invalidArgument
  SolanaM.require (ix.len >= registerIxDataSize.toUInt64) Err.invalidInstructionData
  let regData := AccountView.dataPtr registry
  let vaultData := AccountView.dataPtr vault
  -- Init-only on BOTH registry and vault: prevents Ed25519 key overwrite AND foreign vault hijack.
  let regMagic ← loadU32 regData magicOffset
  SolanaM.require (regMagic == 0) Err.accountAlreadyInitialized
  let vaultMagic ← loadU32 vaultData vaultMagicOffset
  SolanaM.require (vaultMagic == 0) Err.accountAlreadyInitialized
  -- Validate all 512 prepared PK coefficients are canonical (< q = 12289)
  let pkPtr := ix.ptr + 1
  let pkCanonical ← checkCoeffsLtQ pkPtr 512
  SolanaM.require pkCanonical Err.invalidInstructionData
  -- Atomically initialize two-way bound registry <-> vault pair
  storeU32 regData magicOffset magicRegistry
  pubkeyCopy (regData + authorityOffset) (AccountView.keyPtr authority)
  memcpy (regData + pkOffset) pkPtr preparedPkSize.toUInt64
  storeU64 regData nonceOffset 0
  pubkeyCopy (regData + boundVaultOffset) (AccountView.keyPtr vault)
  storeU32 vaultData vaultMagicOffset magicVault
  pubkeyCopy (vaultData + vaultRegistryOffset) (AccountView.keyPtr registry)
  log "lean-pqc: falcon pk & vault bound"

/-- Shared authorization, two-way vault binding, and account aliasing guard for verify paths.
    Returns `(dest, nonce)` on success. -/
@[inline] def validateVerifyAccounts (authority registry vault destRaw : AccountView)
    (progId : Ptr) : SolanaM (AccountView × UInt64) := do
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
  -- Registry discriminator & authority check
  let magic ← loadU32 regData magicOffset
  SolanaM.require (magic == magicRegistry) Err.invalidAccountData
  let authOk ← pubkeyEq (regData + authorityOffset) (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  -- Vault ownership, size, discriminator, and strict two-way binding to registry
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  let vaultOwned ← pubkeyEq (AccountView.ownerPtr vault) progId
  SolanaM.require vaultOwned Err.illegalOwner
  let vaultLen ← AccountView.dataLen vault
  SolanaM.require (vaultLen == vaultDataSize.toUInt64) Err.invalidAccountData
  let vaultData := AccountView.dataPtr vault
  let vaultMagic ← loadU32 vaultData vaultMagicOffset
  SolanaM.require (vaultMagic == magicVault) Err.invalidAccountData
  let regVaultOk ← pubkeyEq (regData + boundVaultOffset) (AccountView.keyPtr vault)
  SolanaM.require regVaultOk Err.illegalOwner
  let vaultRegOk ← pubkeyEq (vaultData + vaultRegistryOffset) (AccountView.keyPtr registry)
  SolanaM.require vaultRegOk Err.illegalOwner
  -- Destination writability and anti-aliasing checks
  let destW ← AccountView.isWritable dest
  SolanaM.require destW Err.invalidAccountData
  let sameAcc ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr dest)
  SolanaM.require (!sameAcc) Err.invalidArgument
  let regIsVault ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr vault)
  SolanaM.require (!regIsVault) Err.invalidArgument
  let regIsDest ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr dest)
  SolanaM.require (!regIsDest) Err.invalidArgument
  let nonce ← loadU64 regData nonceOffset
  SolanaM.pure (dest, nonce)

@[inline] def buildDomainMsg144 (msgBuf progId : Ptr) (registry vault dest : AccountView)
    (nonce amount : UInt64) : SolanaM Unit := do
  pubkeyCopy msgBuf progId
  pubkeyCopy (msgBuf + 32) (AccountView.keyPtr registry)
  storeU64 msgBuf 64 nonce
  storeU64 msgBuf 72 amount
  pubkeyCopy (msgBuf + 80) (AccountView.keyPtr vault)
  pubkeyCopy (msgBuf + 112) (AccountView.keyPtr dest)

@[inline] def processVerify (authority registry vault destRaw : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  let (dest, nonce) ← validateVerifyAccounts authority registry vault destRaw progId
  SolanaM.require (ix.len >= verifyIxDataSize.toUInt64) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) Err.invalidArgument
  let saltPtr := ix.ptr + 9
  let s1Coeff := ix.ptr + 49
  let msgBuf ← stackAlloc 144
  buildDomainMsg144 msgBuf progId registry vault dest nonce amount
  let regData := AccountView.dataPtr registry
  let hNttScaled := regData + pkOffset
  let valid ← falconVerifyCoeff144 hNttScaled s1Coeff saltPtr msgBuf
  SolanaM.require valid Err.invalidArgument
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  transferLamports vault dest amount
  log "lean-pqc: falcon-512 verified, transfer ok"

@[inline] def processVerifyCompressed (authority registry vault destRaw : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let (dest, nonce) ← validateVerifyAccounts authority registry vault destRaw progId
  SolanaM.require (ix.len >= verifyCompressedMinSize.toUInt64) Err.invalidInstructionData
  SolanaM.require (ix.len <= verifyCompressedMaxSize.toUInt64) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) Err.invalidArgument
  let hdr ← loadU8 ix.ptr 9
  SolanaM.require (hdr == falconSigHeader) Err.invalidInstructionData
  let saltPtr := ix.ptr + 10
  let compPtr := ix.ptr + 50
  let compLen := ix.len - 50
  let msgBuf ← stackAlloc 144
  buildDomainMsg144 msgBuf progId registry vault dest nonce amount
  let regData := AccountView.dataPtr registry
  let hNttScaled := regData + pkOffset
  let valid ← falconVerifyCompressed144 hNttScaled saltPtr compPtr compLen msgBuf
  SolanaM.require valid Err.invalidArgument
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  transferLamports vault dest amount
  log "lean-pqc: falcon-512 compressed verified, transfer ok"

@[inline] def processVerifySol (authority registry vault destRaw : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  let (dest, nonce) ← validateVerifyAccounts authority registry vault destRaw progId
  SolanaM.require (ix.len >= verifyIxDataSize.toUInt64) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) Err.invalidArgument
  let saltPtr := ix.ptr + 9
  let s1Coeff := ix.ptr + 49
  let msgBuf ← stackAlloc 144
  buildDomainMsg144 msgBuf progId registry vault dest nonce amount
  let regData := AccountView.dataPtr registry
  let hNttScaled := regData + pkOffset
  let valid ← falconVerifySolCoeff144 hNttScaled s1Coeff saltPtr msgBuf
  SolanaM.require valid Err.invalidArgument
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  transferLamports vault dest amount
  log "lean-pqc: solfalcon verified, transfer ok"

@[inline] def processVerifySolCompressed (authority registry vault destRaw : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let (dest, nonce) ← validateVerifyAccounts authority registry vault destRaw progId
  SolanaM.require (ix.len >= verifyCompressedMinSize.toUInt64) Err.invalidInstructionData
  SolanaM.require (ix.len <= verifyCompressedMaxSize.toUInt64) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) Err.invalidArgument
  let hdr ← loadU8 ix.ptr 9
  SolanaM.require (hdr == falconSigHeader) Err.invalidInstructionData
  let saltPtr := ix.ptr + 10
  let compPtr := ix.ptr + 50
  let compLen := ix.len - 50
  let msgBuf ← stackAlloc 144
  buildDomainMsg144 msgBuf progId registry vault dest nonce amount
  let regData := AccountView.dataPtr registry
  let hNttScaled := regData + pkOffset
  let valid ← falconVerifySolCompressed144 hNttScaled saltPtr compPtr compLen msgBuf
  SolanaM.require valid Err.invalidArgument
  let newNonce ← checkedAdd64 nonce 1
  storeU64 regData nonceOffset newNonce
  transferLamports vault dest amount
  log "lean-pqc: solfalcon compressed verified, transfer ok"

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (authority, registry, vault, destRaw, ix, progId) ← Input.parse4 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr
  if tag == 0 then
    processRegister authority registry vault ix progId
  else if tag >= 1 && tag <= 4 then do
    let (dest, nonce) ← validateVerifyAccounts authority registry vault destRaw progId
    let isComp := (tag == 2) || (tag == 4)
    if isComp then do
      SolanaM.require (ix.len >= verifyCompressedMinSize.toUInt64) Err.invalidInstructionData
      SolanaM.require (ix.len <= verifyCompressedMaxSize.toUInt64) Err.invalidInstructionData
    else
      SolanaM.require (ix.len >= verifyIxDataSize.toUInt64) Err.invalidInstructionData
    let amount ← loadU64 ix.ptr 1
    SolanaM.require (amount > 0) Err.invalidArgument
    let msgBuf ← stackAlloc 144
    buildDomainMsg144 msgBuf progId registry vault dest nonce amount
    let regData := AccountView.dataPtr registry
    let hNttScaled := regData + pkOffset
    let valid ←
      if tag == 1 then
        falconVerifyCoeff144 hNttScaled (ix.ptr + 49) (ix.ptr + 9) msgBuf
      else if tag == 3 then
        falconVerifySolCoeff144 hNttScaled (ix.ptr + 49) (ix.ptr + 9) msgBuf
      else do
        let hdr ← loadU8 ix.ptr 9
        SolanaM.require (hdr == falconSigHeader) Err.invalidInstructionData
        let saltPtr := ix.ptr + 10
        let compPtr := ix.ptr + 50
        let compLen := ix.len - 50
        if tag == 2 then
          falconVerifyCompressed144 hNttScaled saltPtr compPtr compLen msgBuf
        else
          falconVerifySolCompressed144 hNttScaled saltPtr compPtr compLen msgBuf
    SolanaM.require valid Err.invalidArgument
    let newNonce ← checkedAdd64 nonce 1
    storeU64 regData nonceOffset newNonce
    transferLamports vault dest amount
    if tag == 1 then log "lean-pqc: falcon-512 verified, transfer ok"
    else if tag == 2 then log "lean-pqc: falcon-512 compressed verified, transfer ok"
    else if tag == 3 then log "lean-pqc: solfalcon verified, transfer ok"
    else log "lean-pqc: solfalcon compressed verified, transfer ok"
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
    (authority registry vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hUnsig : s.readU8 (authority + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processRegister authority registry vault ix progId) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold SolanaM.require SolanaM.fail rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hndA, hndR, hndV, hUnsig]

/-- Register rejects re-initialization of an already-initialized registry (prevents Ed25519 key hijack). -/
theorem falconRegistry_register_rejects_reinit
    (authority registry vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hNeq : pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr vault) s = .ok false s)
    (hIx : ix.len ≥ registerIxDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) ≠ 0) :
    SolanaM.runEntry (processRegister authority registry vault ix progId) s =
      (Err.accountAlreadyInitialized, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hSig, hRegW, hRegOwn, hRegLen,
        hVaultW, hVaultOwn, hVaultLen, hNeq, hIx, hRegMagic]

/-- Register rejects binding an already-initialized vault (prevents cross-registry vault hijacking). -/
theorem falconRegistry_register_rejects_bound_vault
    (authority registry vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hNeq : pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr vault) s = .ok false s)
    (hIx : ix.len ≥ registerIxDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) = 0)
    (hVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOffset) ≠ 0) :
    SolanaM.runEntry (processRegister authority registry vault ix progId) s =
      (Err.accountAlreadyInitialized, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hSig, hRegW, hRegOwn, hRegLen,
        hVaultW, hVaultOwn, hVaultLen, hNeq, hIx, hRegMagic, hVaultMagic]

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
  unfold SolanaM.runEntry processVerify validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold SolanaM.require SolanaM.fail rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hndA, hndR, hndV, hndD, hUnsig]

/-- Verify rejects uninitialized registry accounts (magic != FALN). -/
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
  unfold SolanaM.runEntry processVerify validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hWrt, hOwn, hLen, hBadMagic]

/-- Verify rejects an uninitialized vault account (magic != VALT) without mutating state. -/
theorem falconRegistry_verify_rejects_unbound_vault
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) = magicRegistry)
    (hAuth : pubkeyEq (registry + ABI.accDataOffset + authorityOffset) (AccountView.keyPtr authority) s = .ok true s)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hBadVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOffset) ≠ magicVault) :
    SolanaM.runEntry (processVerify authority registry vault dest ix progId) s =
      (Err.invalidAccountData, s) := by
  unfold SolanaM.runEntry processVerify validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hRegW, hRegOwn, hRegLen, hRegMagic,
        hAuth, hVaultW, hVaultOwn, hVaultLen, hBadVaultMagic]

/-- Verify rejects draining a foreign vault whose pubkey does not match registry.vault (prevents cross-vault drain). -/
theorem falconRegistry_verify_rejects_foreign_vault_on_registry
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) = magicRegistry)
    (hAuth : pubkeyEq (registry + ABI.accDataOffset + authorityOffset) (AccountView.keyPtr authority) s = .ok true s)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOffset) = magicVault)
    (hMismatch : pubkeyEq (registry + ABI.accDataOffset + boundVaultOffset) (AccountView.keyPtr vault) s = .ok false s) :
    SolanaM.runEntry (processVerify authority registry vault dest ix progId) s =
      (Err.illegalOwner, s) := by
  unfold SolanaM.runEntry processVerify validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hRegW, hRegOwn, hRegLen, hRegMagic,
        hAuth, hVaultW, hVaultOwn, hVaultLen, hVaultMagic, hMismatch]

/-- Verify rejects draining a vault whose stored vault.registry does not match registry.key (mutual binding check). -/
theorem falconRegistry_verify_rejects_foreign_registry_on_vault
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) = magicRegistry)
    (hAuth : pubkeyEq (registry + ABI.accDataOffset + authorityOffset) (AccountView.keyPtr authority) s = .ok true s)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOffset) = magicVault)
    (hRegVault : pubkeyEq (registry + ABI.accDataOffset + boundVaultOffset) (AccountView.keyPtr vault) s = .ok true s)
    (hVaultRegMismatch : pubkeyEq (vault + ABI.accDataOffset + vaultRegistryOffset) (AccountView.keyPtr registry) s = .ok false s) :
    SolanaM.runEntry (processVerify authority registry vault dest ix progId) s =
      (Err.illegalOwner, s) := by
  unfold SolanaM.runEntry processVerify validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hRegW, hRegOwn, hRegLen, hRegMagic,
        hAuth, hVaultW, hVaultOwn, hVaultLen, hVaultMagic, hRegVault, hVaultRegMismatch]

/-- VerifyCompressed shares the exact same foreign-vault rejection invariant without mutating state. -/
theorem falconRegistry_verifyCompressed_rejects_foreign_vault
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) = magicRegistry)
    (hAuth : pubkeyEq (registry + ABI.accDataOffset + authorityOffset) (AccountView.keyPtr authority) s = .ok true s)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOffset) = magicVault)
    (hMismatch : pubkeyEq (registry + ABI.accDataOffset + boundVaultOffset) (AccountView.keyPtr vault) s = .ok false s) :
    SolanaM.runEntry (processVerifyCompressed authority registry vault dest ix progId) s =
      (Err.illegalOwner, s) := by
  unfold SolanaM.runEntry processVerifyCompressed validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hRegW, hRegOwn, hRegLen, hRegMagic,
        hAuth, hVaultW, hVaultOwn, hVaultLen, hVaultMagic, hMismatch]

/-- Verify rejects zero-amount transfers without mutating state. -/
theorem falconRegistry_verify_rejects_zero_amount
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hVal : validateVerifyAccounts authority registry vault dest progId s = .ok (dest, s.readU64 (registry + ABI.accDataOffset + nonceOffset)) s)
    (hIx : ix.len ≥ verifyIxDataSize.toUInt64)
    (hZero : s.readU64 (ix.ptr + 1) = 0) :
    SolanaM.runEntry (processVerify authority registry vault dest ix progId) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processVerify loadU64 rawLoadU64 SolanaM.require SolanaM.fail
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, hVal, hIx, hZero]

/-- Verify never increments nonce or transfers lamports when Falcon-512 verification returns false. -/
theorem falconRegistry_verify_rejects_invalid_sig
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s s1 s2 : SvmState) (nonce amount : UInt64) (msgBuf : Ptr)
    (hVal : validateVerifyAccounts authority registry vault dest progId s = .ok (dest, nonce) s)
    (hIx : ix.len ≥ verifyIxDataSize.toUInt64)
    (hAmt : s.readU64 (ix.ptr + 1) = amount)
    (hPos : amount > 0)
    (hAlloc : stackAlloc 144 s = .ok msgBuf s1)
    (hMsg : buildDomainMsg144 msgBuf progId registry vault dest nonce amount s1 = .ok () s2)
    (hInv : falconVerifyCoeff144 (AccountView.dataPtr registry + pkOffset) (ix.ptr + 49) (ix.ptr + 9) msgBuf s2 = .ok false s2) :
    SolanaM.runEntry (processVerify authority registry vault dest ix progId) s =
      (Err.invalidArgument, s2) := by
  unfold SolanaM.runEntry processVerify loadU64 rawLoadU64 SolanaM.require SolanaM.fail
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, hVal, hIx, hAmt, hPos, hAlloc, hMsg, hInv]

/-- VerifySolFalcon (0x03) shares the exact two-way foreign-vault rejection invariant. -/
theorem falconRegistry_verifySol_rejects_foreign_vault
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) = magicRegistry)
    (hAuth : pubkeyEq (registry + ABI.accDataOffset + authorityOffset) (AccountView.keyPtr authority) s = .ok true s)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOffset) = magicVault)
    (hMismatch : pubkeyEq (registry + ABI.accDataOffset + boundVaultOffset) (AccountView.keyPtr vault) s = .ok false s) :
    SolanaM.runEntry (processVerifySol authority registry vault dest ix progId) s =
      (Err.illegalOwner, s) := by
  unfold SolanaM.runEntry processVerifySol validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hRegW, hRegOwn, hRegLen, hRegMagic,
        hAuth, hVaultW, hVaultOwn, hVaultLen, hVaultMagic, hMismatch]

/-- VerifySolFalconCompressed (0x04) shares the exact two-way foreign-vault rejection invariant. -/
theorem falconRegistry_verifySolCompressed_rejects_foreign_vault
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hndR : s.readU8 registry = ABI.nonDupMarker)
    (hndV : s.readU8 vault = ABI.nonDupMarker)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hRegW : s.readU8 (registry + ABI.accIsWritableOffset) ≠ 0)
    (hRegOwn : pubkeyEq (AccountView.ownerPtr registry) progId s = .ok true s)
    (hRegLen : s.readU64 (registry + ABI.accDataLenOffset) = registryDataSize.toUInt64)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + magicOffset) = magicRegistry)
    (hAuth : pubkeyEq (registry + ABI.accDataOffset + authorityOffset) (AccountView.keyPtr authority) s = .ok true s)
    (hVaultW : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0)
    (hVaultOwn : pubkeyEq (AccountView.ownerPtr vault) progId s = .ok true s)
    (hVaultLen : s.readU64 (vault + ABI.accDataLenOffset) = vaultDataSize.toUInt64)
    (hVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOffset) = magicVault)
    (hMismatch : pubkeyEq (registry + ABI.accDataOffset + boundVaultOffset) (AccountView.keyPtr vault) s = .ok false s) :
    SolanaM.runEntry (processVerifySolCompressed authority registry vault dest ix progId) s =
      (Err.illegalOwner, s) := by
  unfold SolanaM.runEntry processVerifySolCompressed validateVerifyAccounts
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hndD, hSig, hRegW, hRegOwn, hRegLen, hRegMagic,
        hAuth, hVaultW, hVaultOwn, hVaultLen, hVaultMagic, hMismatch]

/-- VerifySolFalcon (0x03) never mutates nonce or transfers lamports on invalid signature. -/
theorem falconRegistry_verifySol_rejects_invalid_sig
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s s1 s2 : SvmState) (nonce amount : UInt64) (msgBuf : Ptr)
    (hVal : validateVerifyAccounts authority registry vault dest progId s = .ok (dest, nonce) s)
    (hIx : ix.len ≥ verifyIxDataSize.toUInt64)
    (hAmt : s.readU64 (ix.ptr + 1) = amount)
    (hPos : amount > 0)
    (hAlloc : stackAlloc 144 s = .ok msgBuf s1)
    (hMsg : buildDomainMsg144 msgBuf progId registry vault dest nonce amount s1 = .ok () s2)
    (hInv : falconVerifySolCoeff144 (AccountView.dataPtr registry + pkOffset) (ix.ptr + 49) (ix.ptr + 9) msgBuf s2 = .ok false s2) :
    SolanaM.runEntry (processVerifySol authority registry vault dest ix progId) s =
      (Err.invalidArgument, s2) := by
  unfold SolanaM.runEntry processVerifySol loadU64 rawLoadU64 SolanaM.require SolanaM.fail
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, hVal, hIx, hAmt, hPos, hAlloc, hMsg, hInv]

end PqcExamples.FalconRegistry
