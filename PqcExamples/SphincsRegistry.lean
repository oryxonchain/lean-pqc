/-
  PqcExamples.SphincsRegistry (v0.1.0)
  Two-tier pure hash-based post-quantum key registry and two-way bound vault for Solana.

  Architecture (100% pure hash-based FIPS 205 SHA2 via native `sol_sha256`, zero lattice assumptions):
    Tier 1 - Hot Spend Key (Nonce-Bound XMSS, h in {8, 12, 16} -> 256 / 4,096 / 65,536 leaves):
      - 688 B (h=8), 752 B (h=12), 816 B (h=16, 64k spends) signatures
      - Fits single legacy/v0 1,232 B Solana mainnet TX (~55k-75k avg CU)
      - Final leaf (2^h - 1) is strictly reserved for RotateByLeaf so automated bots can never
        exhaust their last leaf on a spend and lose single-TX self-rotation
    Tier 2 - Cold Recovery & Asset Storage Key (Stateless Scaled FIPS 205 SPHINCS+ `SLH-DSA-128-q64`):
      - n=16, w=16, d=1, h=8, k=11, a=13 (3,168 B signature, 132.7-bit PQ up to 64 stateless uses)
      - Enforces recovery_nonce < 64 on-chain so FORS security bound is never exceeded
      - Permissionless relayable (no hot Ed25519 signer needed): recovers vault even if hot server
        loses both Ed25519 key and XMSS state
      - Works on current mainnet via 3-chunk SigBuffer staging (0x03 + 0x04/0x06) and in a single
        Solana v1 (4,096 B) TX via direct paths (0x05/0x07)

  Account layouts:
    Registry (160 bytes):
      [0..4]     SPHX magic (0x53504858)
      [4..36]    authority ed25519 pubkey
      [36..68]   spend_pk: PK.seed(16) || PK.root(16) (hot XMSS key)
      [68..76]   spend_nonce (u64 LE: next unused leaf index)
      [76..80]   spend_height (u32 LE: 8, 12, or 16)
      [80..84]   epoch (u32 LE: incremented on every key rotation)
      [84..116]  recovery_pk: PK.seed(16) || PK.root(16) (cold stateless SLH-DSA-128-q64, immutable)
      [116..124] recovery_nonce (u64 LE: strictly < 64)
      [124..156] bound_vault pubkey (32 bytes, immutable once registered)
      [156..160] reserved (u32 LE = 0)

    Vault (36 bytes):
      [0..4]     VALT magic (0x544C4156)
      [4..36]    bound_registry pubkey (32 bytes, immutable once registered)

    SigBuffer (3,240 bytes):
      [0..4]     SBUF magic (0x42554653)
      [4..36]    bound_registry pubkey (32 bytes, bound on init)
      [36..68]   uploader pubkey (32 bytes, authorized chunk writer)
      [68..72]   written_len (u32 LE, contiguous bytes staged; 3168 when ready)
      [72..3240] sig_data (3,168 bytes raw SLH-DSA-128-q64 signature)
-/
import LeanSVM
import LeanPqc.Sphincs.SvmVerify

open LeanSVM
open LeanPqc.Sphincs.SvmVerify

namespace PqcExamples.SphincsRegistry

/-! ### Account Discriminators, Offsets & Sizes -/

def magicRegistry : UInt32 := 0x53504858   -- "SPHX"
def magicVault : UInt32 := 0x544C4156      -- "VALT"
def magicSigBuffer : UInt32 := 0x42554653  -- "SBUF"

def regMagicOff : UInt64 := 0
def regAuthorityOff : UInt64 := 4
def regSpendPkOff : UInt64 := 36
def regSpendNonceOff : UInt64 := 68
def regSpendHeightOff : UInt64 := 76
def regEpochOff : UInt64 := 80
def regRecoveryPkOff : UInt64 := 84
def regRecoveryNonceOff : UInt64 := 116
def regBoundVaultOff : UInt64 := 124
def regReservedOff : UInt64 := 156
def registryDataSize : Nat := 160

def vaultMagicOff : UInt64 := 0
def vaultRegistryOff : UInt64 := 4
def vaultDataSize : Nat := 36

def bufMagicOff : UInt64 := 0
def bufRegistryOff : UInt64 := 4
def bufUploaderOff : UInt64 := 36
def bufWrittenLenOff : UInt64 := 68
def bufSigDataOff : UInt64 := 72
def sigBufferDataSize : Nat := 3240

def registerIxSize : UInt64 := 69        -- tag(1) + height(4) + spendPk(32) + recoveryPk(32)
def rotateRecoveryIxSize : UInt64 := 69  -- tag(1) + newHeight(4) + newSpendPk(32) + newAuth(32)
def recoverTransferIxSize : UInt64 := 9  -- tag(1) + amount(8)

def domSpendXmss : UInt8 := 0x01
def domRotateByLeaf : UInt8 := 0x02
def domRotateByRecovery : UInt8 := 0x04
def domRecoverTransfer : UInt8 := 0x06

def maxEpochU32 : UInt64 := 0xFFFFFFFF

/-! ### Shared Pure & On-Chain Helpers -/

@[inline] def isValidSpendHeight (h : UInt64) : Bool :=
  h == 8 || h == 12 || h == 16

@[inline] def maxLeavesForHeight (h : UInt64) : UInt64 :=
  (1 : UInt64) <<< h

@[inline] def xmssSigSizeForHeight (h : UInt64) : UInt64 :=
  wotsSigBytes + (h <<< 4)

@[inline] def transferLamports (fromAcc toAcc : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBal ← AccountView.lamports fromAcc
  let newFrom ← checkedSub64 fromBal amount Err.insufficientFunds
  let toBal   ← AccountView.lamports toAcc
  let newTo   ← checkedAdd64 toBal amount
  AccountView.setLamports fromAcc newFrom
  AccountView.setLamports toAcc newTo

@[inline] def validateRegistryHeader (registry : AccountView) (progId : Ptr) (needWritable : Bool) : SolanaM Unit := do
  AccountView.requireNonDup registry Err.invalidAccountData
  if needWritable then do
    let w ← AccountView.isWritable registry
    SolanaM.require w Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr registry) progId
  SolanaM.require owned Err.illegalOwner
  let len ← AccountView.dataLen registry
  SolanaM.require (len == registryDataSize.toUInt64) Err.invalidAccountData
  let magic ← loadU32 (AccountView.dataPtr registry) regMagicOff
  SolanaM.require (magic == magicRegistry) Err.invalidAccountData

@[inline] def validateVaultBinding (registry vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault Err.invalidAccountData
  let vaultW ← AccountView.isWritable vault
  SolanaM.require vaultW Err.invalidAccountData
  let vaultOwned ← pubkeyEq (AccountView.ownerPtr vault) progId
  SolanaM.require vaultOwned Err.illegalOwner
  let vaultLen ← AccountView.dataLen vault
  SolanaM.require (vaultLen == vaultDataSize.toUInt64) Err.invalidAccountData
  let regIsVault ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr vault)
  SolanaM.require (!regIsVault) Err.invalidArgument
  let regData := AccountView.dataPtr registry
  let vaultData := AccountView.dataPtr vault
  let vaultMagic ← loadU32 vaultData vaultMagicOff
  SolanaM.require (vaultMagic == magicVault) Err.invalidAccountData
  let regVaultOk ← pubkeyEq (regData + regBoundVaultOff) (AccountView.keyPtr vault)
  SolanaM.require regVaultOk Err.illegalOwner
  let vaultRegOk ← pubkeyEq (vaultData + vaultRegistryOff) (AccountView.keyPtr registry)
  SolanaM.require vaultRegOk Err.illegalOwner

@[inline] def validateDestAccount (registry vault dest : AccountView) : SolanaM Unit := do
  let destW ← AccountView.isWritable dest
  SolanaM.require destW Err.invalidAccountData
  let sameVault ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr dest)
  SolanaM.require (!sameVault) Err.invalidArgument
  let sameReg ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr dest)
  SolanaM.require (!sameReg) Err.invalidArgument

@[inline] def validateReadySigBuffer (registry sigBuf : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup sigBuf Err.invalidAccountData
  let bufW ← AccountView.isWritable sigBuf
  SolanaM.require bufW Err.invalidAccountData
  let bufOwned ← pubkeyEq (AccountView.ownerPtr sigBuf) progId
  SolanaM.require bufOwned Err.illegalOwner
  let bufLen ← AccountView.dataLen sigBuf
  SolanaM.require (bufLen == sigBufferDataSize.toUInt64) Err.invalidAccountData
  let sameReg ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr sigBuf)
  SolanaM.require (!sameReg) Err.invalidArgument
  let bufData := AccountView.dataPtr sigBuf
  let bufMagic ← loadU32 bufData bufMagicOff
  SolanaM.require (bufMagic == magicSigBuffer) Err.invalidAccountData
  let regMatch ← pubkeyEq (bufData + bufRegistryOff) (AccountView.keyPtr registry)
  SolanaM.require regMatch Err.illegalOwner
  let wLen ← loadU32 bufData bufWrittenLenOff
  SolanaM.require (wLen.toUInt64 == sphincsSigSize) Err.invalidInstructionData

/-! ### Domain-Separated Signed Message Builders -/

/-- Build 149-byte transfer domain message (for 0x01 SpendXmss or 0x06 RecoverTransfer):
    domTag(1) || progId(32) || registry(32) || epoch(4) || nonce(8) || amount(8) || vault(32) || dest(32). -/
@[inline] def buildTransferMsg149 (msgBuf progId : Ptr) (domTag : UInt8)
    (registry vault dest : AccountView) (epoch : UInt32) (nonce amount : UInt64) : SolanaM Unit := do
  storeU8 msgBuf 0 domTag
  pubkeyCopy (msgBuf + 1) progId
  pubkeyCopy (msgBuf + 33) (AccountView.keyPtr registry)
  storeU32 msgBuf 65 epoch
  storeU64 msgBuf 69 nonce
  storeU64 msgBuf 77 amount
  pubkeyCopy (msgBuf + 85) (AccountView.keyPtr vault)
  pubkeyCopy (msgBuf + 117) (AccountView.keyPtr dest)

/-- Build 113-byte leaf rotation domain message (for 0x02 RotateByLeaf):
    0x02(1) || progId(32) || registry(32) || epoch(4) || spendNonce(8) || newHeight(4) || newSpendPk(32). -/
@[inline] def buildLeafRotateMsg113 (msgBuf progId : Ptr) (registry : AccountView)
    (epoch : UInt32) (spendNonce : UInt64) (newHeight : UInt32) (newSpendPkPtr : Ptr) : SolanaM Unit := do
  storeU8 msgBuf 0 domRotateByLeaf
  pubkeyCopy (msgBuf + 1) progId
  pubkeyCopy (msgBuf + 33) (AccountView.keyPtr registry)
  storeU32 msgBuf 65 epoch
  storeU64 msgBuf 69 spendNonce
  storeU32 msgBuf 77 newHeight
  pubkeyCopy (msgBuf + 81) newSpendPkPtr

/-- Build 145-byte cold recovery rotation domain message (for 0x04/0x05 RotateByRecovery):
    0x04(1) || progId(32) || registry(32) || epoch(4) || recoveryNonce(8) || newHeight(4) || newSpendPk(32) || newAuth(32). -/
@[inline] def buildRecoveryRotateMsg145 (msgBuf progId : Ptr) (registry : AccountView)
    (epoch : UInt32) (recoveryNonce : UInt64) (newHeight : UInt32)
    (newSpendPkPtr newAuthPtr : Ptr) : SolanaM Unit := do
  storeU8 msgBuf 0 domRotateByRecovery
  pubkeyCopy (msgBuf + 1) progId
  pubkeyCopy (msgBuf + 33) (AccountView.keyPtr registry)
  storeU32 msgBuf 65 epoch
  storeU64 msgBuf 69 recoveryNonce
  storeU32 msgBuf 77 newHeight
  pubkeyCopy (msgBuf + 81) newSpendPkPtr
  pubkeyCopy (msgBuf + 113) newAuthPtr

/-! ### Instruction Handlers -/

/-- 0x00 Register (init-only): atomically binds Registry <-> Vault with hot XMSS + cold SPHINCS+ keys.
    Accounts: [authority (signer), registry (w), vault (w)]
    Data (69 B): tag(1) + spend_height(4) + spend_pk(32) + recovery_pk(32). -/
@[inline] def processRegister (authority registry vault : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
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
  SolanaM.require (ix.len == registerIxSize) Err.invalidInstructionData
  let spendHeight ← loadU32 ix.ptr 1
  SolanaM.require (isValidSpendHeight spendHeight.toUInt64) Err.invalidInstructionData
  let regData := AccountView.dataPtr registry
  let vaultData := AccountView.dataPtr vault
  let regMagic ← loadU32 regData regMagicOff
  SolanaM.require (regMagic == 0) Err.accountAlreadyInitialized
  let vaultMagic ← loadU32 vaultData vaultMagicOff
  SolanaM.require (vaultMagic == 0) Err.accountAlreadyInitialized
  storeU32 regData regMagicOff magicRegistry
  pubkeyCopy (regData + regAuthorityOff) (AccountView.keyPtr authority)
  pubkeyCopy (regData + regSpendPkOff) (ix.ptr + 5)
  storeU64 regData regSpendNonceOff 0
  storeU32 regData regSpendHeightOff spendHeight
  storeU32 regData regEpochOff 0
  pubkeyCopy (regData + regRecoveryPkOff) (ix.ptr + 37)
  storeU64 regData regRecoveryNonceOff 0
  pubkeyCopy (regData + regBoundVaultOff) (AccountView.keyPtr vault)
  storeU32 regData regReservedOff 0
  storeU32 vaultData vaultMagicOff magicVault
  pubkeyCopy (vaultData + vaultRegistryOff) (AccountView.keyPtr registry)
  log "lean-pqc: sphincs/xmss registry & vault bound"

/-- 0x01 SpendXmss: fast single-TX hot XMSS spend (688 B / 752 B / 816 B sig).
    Strictly reserves final leaf (2^h - 1) for RotateByLeaf.
    Accounts: [authority (signer), registry (w), vault (w), dest (w)]
    Data: tag(1) + amount(8) + xmss_sig(560 + 16*h). -/
@[inline] def processSpendXmss (authority registry vault destRaw : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup authority Err.invalidAccountData
  validateRegistryHeader registry progId true
  validateVaultBinding registry vault progId
  let dest ← AccountView.resolveDup destRaw 0 authority Err.invalidAccountData
  validateDestAccount registry vault dest
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  let regData := AccountView.dataPtr registry
  let authOk ← pubkeyEq (regData + regAuthorityOff) (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  let spendHeight ← loadU32 regData regSpendHeightOff
  let hU64 := spendHeight.toUInt64
  SolanaM.require (isValidSpendHeight hU64) Err.invalidAccountData
  let spendNonce ← loadU64 regData regSpendNonceOff
  let maxSpends := maxLeavesForHeight hU64 - 1
  -- Final leaf (2^h - 1) is reserved exclusively for RotateByLeaf
  SolanaM.require (spendNonce < maxSpends) Err.invalidArgument
  let expectedLen := 9 + xmssSigSizeForHeight hU64
  SolanaM.require (ix.len == expectedLen) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) Err.invalidArgument
  let epoch ← loadU32 regData regEpochOff
  let msgBuf ← stackAlloc 152
  buildTransferMsg149 msgBuf progId domSpendXmss registry vault dest epoch spendNonce amount
  let valid ← verifyXmssSvm (regData + regSpendPkOff) (ix.ptr + 9) msgBuf 149 spendNonce hU64
  SolanaM.require valid Err.invalidArgument
  storeU64 regData regSpendNonceOff (spendNonce + 1)
  transferLamports vault dest amount
  log "lean-pqc: xmss spend verified, transfer ok"

/-- 0x02 RotateByLeaf: single-TX self-rotation authorized by the next unused XMSS leaf
    (including the reserved final leaf 2^h - 1).
    Accounts: [authority (signer), registry (w)]
    Data: tag(1) + new_spend_height(4) + new_spend_pk(32) + xmss_sig(560 + 16*h). -/
@[inline] def processRotateByLeaf (authority registry : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup authority Err.invalidAccountData
  validateRegistryHeader registry progId true
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  let regData := AccountView.dataPtr registry
  let authOk ← pubkeyEq (regData + regAuthorityOff) (AccountView.keyPtr authority)
  SolanaM.require authOk Err.illegalOwner
  let spendHeight ← loadU32 regData regSpendHeightOff
  let hU64 := spendHeight.toUInt64
  SolanaM.require (isValidSpendHeight hU64) Err.invalidAccountData
  let spendNonce ← loadU64 regData regSpendNonceOff
  SolanaM.require (spendNonce < maxLeavesForHeight hU64) Err.invalidArgument
  let epoch ← loadU32 regData regEpochOff
  SolanaM.require (epoch.toUInt64 < maxEpochU32) Err.invalidArgument
  let expectedLen := 37 + xmssSigSizeForHeight hU64
  SolanaM.require (ix.len == expectedLen) Err.invalidInstructionData
  let newHeight ← loadU32 ix.ptr 1
  SolanaM.require (isValidSpendHeight newHeight.toUInt64) Err.invalidInstructionData
  let msgBuf ← stackAlloc 120
  buildLeafRotateMsg113 msgBuf progId registry epoch spendNonce newHeight (ix.ptr + 5)
  let valid ← verifyXmssSvm (regData + regSpendPkOff) (ix.ptr + 37) msgBuf 113 spendNonce hU64
  SolanaM.require valid Err.invalidArgument
  pubkeyCopy (regData + regSpendPkOff) (ix.ptr + 5)
  storeU32 regData regSpendHeightOff newHeight
  storeU64 regData regSpendNonceOff 0
  storeU32 regData regEpochOff (epoch + 1)
  log "lean-pqc: xmss leaf key rotation ok"

/-- 0x03 StageSig: upload contiguous chunks of a 3,168 B stateless SPHINCS+ signature into SigBuffer.
    Accounts: [uploader (signer), registry (r), sig_buffer (w)]
    Data: tag(1) + offset(4) + chunk(1..). -/
@[inline] def processStageSig (uploader registry sigBuf : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup uploader Err.invalidAccountData
  validateRegistryHeader registry progId false
  AccountView.requireNonDup sigBuf Err.invalidAccountData
  let signed ← AccountView.isSigner uploader
  SolanaM.require signed Err.missingRequiredSignature
  let bufW ← AccountView.isWritable sigBuf
  SolanaM.require bufW Err.invalidAccountData
  let bufOwned ← pubkeyEq (AccountView.ownerPtr sigBuf) progId
  SolanaM.require bufOwned Err.illegalOwner
  let bufLen ← AccountView.dataLen sigBuf
  SolanaM.require (bufLen == sigBufferDataSize.toUInt64) Err.invalidAccountData
  let sameReg ← pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr sigBuf)
  SolanaM.require (!sameReg) Err.invalidArgument
  SolanaM.require (ix.len > 5) Err.invalidInstructionData
  let offset := (← loadU32 ix.ptr 1).toUInt64
  let chunkLen := ix.len - 5
  SolanaM.require (offset <= sphincsSigSize) Err.invalidInstructionData
  SolanaM.require (chunkLen <= sphincsSigSize - offset) Err.invalidInstructionData
  let bufData := AccountView.dataPtr sigBuf
  let bufMagic ← loadU32 bufData bufMagicOff
  if bufMagic == 0 then do
    SolanaM.require (offset == 0) Err.invalidInstructionData
    storeU32 bufData bufMagicOff magicSigBuffer
    pubkeyCopy (bufData + bufRegistryOff) (AccountView.keyPtr registry)
    pubkeyCopy (bufData + bufUploaderOff) (AccountView.keyPtr uploader)
  else do
    SolanaM.require (bufMagic == magicSigBuffer) Err.invalidAccountData
    let regOk ← pubkeyEq (bufData + bufRegistryOff) (AccountView.keyPtr registry)
    SolanaM.require regOk Err.illegalOwner
    let upOk ← pubkeyEq (bufData + bufUploaderOff) (AccountView.keyPtr uploader)
    SolanaM.require upOk Err.illegalOwner
    let prevLen := (← loadU32 bufData bufWrittenLenOff).toUInt64
    SolanaM.require (offset == 0 || offset == prevLen) Err.invalidInstructionData
  memcpy (bufData + bufSigDataOff + offset) (ix.ptr + 5) chunkLen
  storeU32 bufData bufWrittenLenOff (offset + chunkLen).toUInt32
  log "lean-pqc: sphincs sig chunk staged"

/-- Core handler for 0x04 RotateByRecoveryStaged & 0x05 RotateByRecoveryDirect. -/
@[inline] def processRotateByRecoveryCore (registry : AccountView) (ix : LeanSVM.ByteSlice)
    (sigPtr progId : Ptr) : SolanaM Unit := do
  let regData := AccountView.dataPtr registry
  let epoch ← loadU32 regData regEpochOff
  SolanaM.require (epoch.toUInt64 < maxEpochU32) Err.invalidArgument
  let recNonce ← loadU64 regData regRecoveryNonceOff
  SolanaM.require (recNonce < sphincsMaxSigs) Err.invalidArgument
  let newHeight ← loadU32 ix.ptr 1
  SolanaM.require (isValidSpendHeight newHeight.toUInt64) Err.invalidInstructionData
  let msgBuf ← stackAlloc 152
  buildRecoveryRotateMsg145 msgBuf progId registry epoch recNonce newHeight (ix.ptr + 5) (ix.ptr + 37)
  let valid ← verifyScaledSphincsSvm (regData + regRecoveryPkOff) sigPtr msgBuf 145
  SolanaM.require valid Err.invalidArgument
  pubkeyCopy (regData + regAuthorityOff) (ix.ptr + 37)
  pubkeyCopy (regData + regSpendPkOff) (ix.ptr + 5)
  storeU32 regData regSpendHeightOff newHeight
  storeU64 regData regSpendNonceOff 0
  storeU32 regData regEpochOff (epoch + 1)
  storeU64 regData regRecoveryNonceOff (recNonce + 1)
  log "lean-pqc: sphincs cold recovery rotation ok"

/-- Core handler for 0x06 RecoverTransferStaged & 0x07 RecoverTransferDirect. -/
@[inline] def processRecoverTransferCore (registry vault dest : AccountView)
    (ix : LeanSVM.ByteSlice) (sigPtr progId : Ptr) : SolanaM Unit := do
  let regData := AccountView.dataPtr registry
  let recNonce ← loadU64 regData regRecoveryNonceOff
  SolanaM.require (recNonce < sphincsMaxSigs) Err.invalidArgument
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) Err.invalidArgument
  let epoch ← loadU32 regData regEpochOff
  let msgBuf ← stackAlloc 152
  buildTransferMsg149 msgBuf progId domRecoverTransfer registry vault dest epoch recNonce amount
  let valid ← verifyScaledSphincsSvm (regData + regRecoveryPkOff) sigPtr msgBuf 149
  SolanaM.require valid Err.invalidArgument
  storeU64 regData regRecoveryNonceOff (recNonce + 1)
  transferLamports vault dest amount
  log "lean-pqc: sphincs cold recovery transfer ok"

/-! ### Program Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr
  if tag == 0 then do
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    let a1 ← AccountView.nextCursor a0
    let a2 ← AccountView.nextCursor a1
    processRegister a0 a1 a2 ix progId
  else if tag == 1 then do
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let a1 ← AccountView.nextCursor a0
    let a2 ← AccountView.nextCursor a1
    let a3 ← AccountView.nextCursor a2
    processSpendXmss a0 a1 a2 a3 ix progId
  else if tag == 2 then do
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    let a1 ← AccountView.nextCursor a0
    processRotateByLeaf a0 a1 ix progId
  else if tag == 3 then do
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    let a1 ← AccountView.nextCursor a0
    let a2 ← AccountView.nextCursor a1
    processStageSig a0 a1 a2 ix progId
  else if tag == 4 || tag == 5 then do
    let isStaged := tag == 4
    let reqAccs : UInt64 := if isStaged then 2 else 1
    SolanaM.require (n >= reqAccs) Err.notEnoughAccountKeys
    validateRegistryHeader a0 progId true
    if isStaged then do
      SolanaM.require (ix.len == rotateRecoveryIxSize) Err.invalidInstructionData
      let a1 ← AccountView.nextCursor a0
      validateReadySigBuffer a0 a1 progId
      processRotateByRecoveryCore a0 ix (AccountView.dataPtr a1 + bufSigDataOff) progId
      storeU32 (AccountView.dataPtr a1) bufWrittenLenOff 0
    else do
      SolanaM.require (ix.len == rotateRecoveryIxSize + sphincsSigSize) Err.invalidInstructionData
      processRotateByRecoveryCore a0 ix (ix.ptr + rotateRecoveryIxSize) progId
  else if tag == 6 || tag == 7 then do
    let isStaged := tag == 6
    let reqAccs : UInt64 := if isStaged then 4 else 3
    SolanaM.require (n >= reqAccs) Err.notEnoughAccountKeys
    let a1 ← AccountView.nextCursor a0
    let a2 ← AccountView.nextCursor a1
    validateRegistryHeader a0 progId true
    validateVaultBinding a0 a1 progId
    AccountView.requireNonDup a2 Err.invalidAccountData
    validateDestAccount a0 a1 a2
    if isStaged then do
      SolanaM.require (ix.len == recoverTransferIxSize) Err.invalidInstructionData
      let a3 ← AccountView.nextCursor a2
      validateReadySigBuffer a0 a3 progId
      let bufIsVault ← pubkeyEq (AccountView.keyPtr a1) (AccountView.keyPtr a3)
      SolanaM.require (!bufIsVault) Err.invalidArgument
      let bufIsDest ← pubkeyEq (AccountView.keyPtr a2) (AccountView.keyPtr a3)
      SolanaM.require (!bufIsDest) Err.invalidArgument
      processRecoverTransferCore a0 a1 a2 ix (AccountView.dataPtr a3 + bufSigDataOff) progId
      storeU32 (AccountView.dataPtr a3) bufWrittenLenOff 0
    else do
      SolanaM.require (ix.len == recoverTransferIxSize + sphincsSigSize) Err.invalidInstructionData
      processRecoverTransferCore a0 a1 a2 ix (ix.ptr + recoverTransferIxSize) progId
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification (Pure Lean 4 Kernel Contract Invariants) -/

/-- 1. Conservation of lamports across disjoint vault and destination accounts. -/
theorem sphincsRegistry_transfer_conserves_lamports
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

/-- 2. Register rejects unsigned authority without mutating state. -/
theorem sphincsRegistry_register_rejects_unsigned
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

/-- 3. Register rejects unsupported spend heights (must be 8, 12, or 16). -/
theorem sphincsRegistry_register_rejects_invalid_height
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
    (hIx : ix.len = registerIxSize)
    (hBadH : isValidSpendHeight (s.readU32 (ix.ptr + 1)).toUInt64 = false) :
    SolanaM.runEntry (processRegister authority registry vault ix progId) s =
      (Err.invalidInstructionData, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hSig, hRegW, hRegOwn, hRegLen,
        hVaultW, hVaultOwn, hVaultLen, hNeq, hIx, hBadH]

/-- 4. Register rejects re-initialization of an initialized registry (prevents key hijack). -/
theorem sphincsRegistry_register_rejects_reinit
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
    (hIx : ix.len = registerIxSize)
    (hGoodH : isValidSpendHeight (s.readU32 (ix.ptr + 1)).toUInt64 = true)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + regMagicOff) ≠ 0) :
    SolanaM.runEntry (processRegister authority registry vault ix progId) s =
      (Err.accountAlreadyInitialized, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hSig, hRegW, hRegOwn, hRegLen,
        hVaultW, hVaultOwn, hVaultLen, hNeq, hIx, hGoodH, hRegMagic]

/-- 5. Register rejects binding an already-initialized vault (prevents cross-registry vault hijack). -/
theorem sphincsRegistry_register_rejects_bound_vault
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
    (hIx : ix.len = registerIxSize)
    (hGoodH : isValidSpendHeight (s.readU32 (ix.ptr + 1)).toUInt64 = true)
    (hRegMagic : s.readU32 (registry + ABI.accDataOffset + regMagicOff) = 0)
    (hVaultMagic : s.readU32 (vault + ABI.accDataOffset + vaultMagicOff) ≠ 0) :
    SolanaM.runEntry (processRegister authority registry vault ix progId) s =
      (Err.accountAlreadyInitialized, s) := by
  unfold SolanaM.runEntry processRegister AccountView.requireNonDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen AccountView.dataPtr loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hndR, hndV, hSig, hRegW, hRegOwn, hRegLen,
        hVaultW, hVaultOwn, hVaultLen, hNeq, hIx, hGoodH, hRegMagic, hVaultMagic]

/-- 6. SpendXmss strictly reserves the final leaf (2^h - 1) for RotateByLeaf:
    any spend attempt with spend_nonce >= 2^h - 1 is rejected without mutating state. -/
theorem sphincsRegistry_spend_rejects_reserved_final_leaf
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hRegOk : validateRegistryHeader registry progId true s = .ok () s)
    (hVaultOk : validateVaultBinding registry vault progId s = .ok () s)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hDestOk : validateDestAccount registry vault dest s = .ok () s)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hAuth : pubkeyEq (AccountView.dataPtr registry + regAuthorityOff) (AccountView.keyPtr authority) s = .ok true s)
    (hValidH : isValidSpendHeight (s.readU32 (AccountView.dataPtr registry + regSpendHeightOff)).toUInt64 = true)
    (hAtCap : ¬ (s.readU64 (AccountView.dataPtr registry + regSpendNonceOff) <
                 maxLeavesForHeight (s.readU32 (AccountView.dataPtr registry + regSpendHeightOff)).toUInt64 - 1)) :
    SolanaM.runEntry (processSpendXmss authority registry vault dest ix progId) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processSpendXmss
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold loadU32 loadU64 SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hRegOk, hVaultOk, hndD, hDestOk, hSig, hAuth, hValidH, hAtCap]

/-- 7. SpendXmss rejects zero-amount transfers without mutating state. -/
theorem sphincsRegistry_spend_rejects_zero_amount
    (authority registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hRegOk : validateRegistryHeader registry progId true s = .ok () s)
    (hVaultOk : validateVaultBinding registry vault progId s = .ok () s)
    (hndD : s.readU8 dest = ABI.nonDupMarker)
    (hDestOk : validateDestAccount registry vault dest s = .ok () s)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hAuth : pubkeyEq (AccountView.dataPtr registry + regAuthorityOff) (AccountView.keyPtr authority) s = .ok true s)
    (hValidH : isValidSpendHeight (s.readU32 (AccountView.dataPtr registry + regSpendHeightOff)).toUInt64 = true)
    (hUnderCap : s.readU64 (AccountView.dataPtr registry + regSpendNonceOff) <
                 maxLeavesForHeight (s.readU32 (AccountView.dataPtr registry + regSpendHeightOff)).toUInt64 - 1)
    (hIxLen : ix.len = 9 + xmssSigSizeForHeight (s.readU32 (AccountView.dataPtr registry + regSpendHeightOff)).toUInt64)
    (hZeroAmt : s.readU64 (ix.ptr + 1) = 0) :
    SolanaM.runEntry (processSpendXmss authority registry vault dest ix progId) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processSpendXmss
  unfold AccountView.requireNonDup AccountView.resolveDup AccountView.isSigner
  unfold loadU32 loadU64 SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hRegOk, hVaultOk, hndD, hDestOk, hSig, hAuth, hValidH, hUnderCap, hIxLen, hZeroAmt]

/-- 8. RotateByLeaf rejects exhausted XMSS trees (spend_nonce >= 2^h) without mutating state. -/
theorem sphincsRegistry_rotate_leaf_rejects_exhausted
    (authority registry : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndA : s.readU8 authority = ABI.nonDupMarker)
    (hRegOk : validateRegistryHeader registry progId true s = .ok () s)
    (hSig : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (hAuth : pubkeyEq (AccountView.dataPtr registry + regAuthorityOff) (AccountView.keyPtr authority) s = .ok true s)
    (hValidH : isValidSpendHeight (s.readU32 (AccountView.dataPtr registry + regSpendHeightOff)).toUInt64 = true)
    (hExhausted : ¬ (s.readU64 (AccountView.dataPtr registry + regSpendNonceOff) <
                     maxLeavesForHeight (s.readU32 (AccountView.dataPtr registry + regSpendHeightOff)).toUInt64)) :
    SolanaM.runEntry (processRotateByLeaf authority registry ix progId) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processRotateByLeaf
  unfold AccountView.requireNonDup AccountView.isSigner
  unfold loadU32 loadU64 SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndA, hRegOk, hSig, hAuth, hValidH, hExhausted]

/-- 9. RotateByRecovery enforces the stateless SLH-DSA-128-q64 cap (recovery_nonce < 64)
    so the 132.7-bit FORS multi-target security bound can never be exceeded on-chain. -/
theorem sphincsRegistry_rotate_recovery_enforces_cap
    (registry : AccountView) (ix : LeanSVM.ByteSlice) (sigPtr progId : Ptr) (s : SvmState)
    (hEpoch : (s.readU32 (AccountView.dataPtr registry + regEpochOff)).toUInt64 < maxEpochU32)
    (hAtCap : ¬ (s.readU64 (AccountView.dataPtr registry + regRecoveryNonceOff) < sphincsMaxSigs)) :
    SolanaM.runEntry (processRotateByRecoveryCore registry ix sigPtr progId) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processRotateByRecoveryCore
  unfold loadU32 loadU64 SolanaM.require SolanaM.fail rawLoadU32 rawLoadU64
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, hEpoch, hAtCap]

/-- 10. RecoverTransfer enforces the stateless SLH-DSA-128-q64 cap (recovery_nonce < 64). -/
theorem sphincsRegistry_recover_transfer_enforces_cap
    (registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (sigPtr progId : Ptr) (s : SvmState)
    (hAtCap : ¬ (s.readU64 (AccountView.dataPtr registry + regRecoveryNonceOff) < sphincsMaxSigs)) :
    SolanaM.runEntry (processRecoverTransferCore registry vault dest ix sigPtr progId) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processRecoverTransferCore
  unfold loadU64 SolanaM.require SolanaM.fail rawLoadU64
  simp [Bind.bind, SolanaM.bind, hAtCap]

/-- 11. RecoverTransfer rejects zero-amount sweeps without mutating state. -/
theorem sphincsRegistry_recover_transfer_rejects_zero_amount
    (registry vault dest : AccountView) (ix : LeanSVM.ByteSlice) (sigPtr progId : Ptr) (s : SvmState)
    (hUnderCap : s.readU64 (AccountView.dataPtr registry + regRecoveryNonceOff) < sphincsMaxSigs)
    (hZeroAmt : s.readU64 (ix.ptr + 1) = 0) :
    SolanaM.runEntry (processRecoverTransferCore registry vault dest ix sigPtr progId) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processRecoverTransferCore
  unfold loadU64 SolanaM.require SolanaM.fail rawLoadU64
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, hUnderCap, hZeroAmt]

/-- 12. StageSig rejects any chunk write exceeding the 3,168-byte SigBuffer capacity. -/
theorem sphincsRegistry_stage_rejects_oob_offset
    (uploader registry sigBuf : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hndU : s.readU8 uploader = ABI.nonDupMarker)
    (hRegOk : validateRegistryHeader registry progId false s = .ok () s)
    (hndB : s.readU8 sigBuf = ABI.nonDupMarker)
    (hSig : s.readU8 (uploader + ABI.accIsSignerOffset) ≠ 0)
    (hBufW : s.readU8 (sigBuf + ABI.accIsWritableOffset) ≠ 0)
    (hBufOwn : pubkeyEq (AccountView.ownerPtr sigBuf) progId s = .ok true s)
    (hBufLen : s.readU64 (sigBuf + ABI.accDataLenOffset) = sigBufferDataSize.toUInt64)
    (hNeq : pubkeyEq (AccountView.keyPtr registry) (AccountView.keyPtr sigBuf) s = .ok false s)
    (hIxGt : ix.len > 5)
    (hOob : ¬ ((s.readU32 (ix.ptr + 1)).toUInt64 ≤ sphincsSigSize)) :
    SolanaM.runEntry (processStageSig uploader registry sigBuf ix progId) s =
      (Err.invalidInstructionData, s) := by
  unfold SolanaM.runEntry processStageSig AccountView.requireNonDup AccountView.isSigner
  unfold AccountView.isWritable AccountView.dataLen loadU32
  unfold SolanaM.require SolanaM.fail rawLoadU8 rawLoadU32 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        hndU, hRegOk, hndB, hSig, hBufW, hBufOwn, hBufLen, hNeq, hIxGt, hOob]

end PqcExamples.SphincsRegistry
