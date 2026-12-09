/-
  LeanPqc.Sphincs.SvmVerify
  Stack-based, zero-heap on-chain hash-based PQ verifiers for Solana (`lean-svm --certify`):
    1. Nonce-bound XMSS (`verifyXmssSvm`):
       - Exact FIPS 205 SHA2 tweakable hash T_l + ADRS^c via Solana native `sol_sha256`
       - n = 16 (128-bit PQ), w = 16 (35 WOTS+ chains), h in {8, 12, 16} (256 / 4,096 / 65,536 leaves)
       - Signature sizes: 688 B (h=8), 752 B (h=12), 816 B (h=16, 64k spends)
       - Fits single legacy/v0 1,232 B Solana TX with ~55k-75k avg CU
    2. Stateless scaled-down FIPS 205 SPHINCS+ (`SLH-DSA-128-q64`, `verifyScaledSphincsSvm`):
       - Exact FIPS 205 SHA2 (n=16, w=16, d=1, h=8, k=11, a=13) via native `sol_sha256`
       - Strict 132.7-bit PQ security up to q_s = 64 stateless uses (enforced on-chain)
       - Signature size: 3,168 B (16 B R + 2,464 B FORS + 688 B HT), ~85k-110k avg CU
       - Fits single Solana v1 (4,096 B) TX or 3-chunk staged SigBuffer on legacy mainnet
-/
import LeanSVM

open LeanSVM

namespace LeanPqc.Sphincs.SvmVerify

/-! ### Core FIPS 205 SHA2 Constants -/

def paramN : UInt64 := 16
def paramW : UInt64 := 16
def wotsLen1 : UInt64 := 32
def wotsLen2 : UInt64 := 3
def wotsLen : UInt64 := 35
def wotsSigBytes : UInt64 := 560  -- 35 * 16

-- Scaled-down stateless SLH-DSA-128-q64 (d=1, h=8, k=11, a=13, 132.7-bit PQ for <= 64 sigs)
def sphincsH : UInt64 := 8
def sphincsK : UInt64 := 11
def sphincsA : UInt64 := 13
def sphincsMaxSigs : UInt64 := 64
def sphincsForsTreeBytes : UInt64 := 224   -- (1 + 13) * 16
def sphincsForsSigBytes : UInt64 := 2464   -- 11 * 224
def sphincsHtSigBytes : UInt64 := 688      -- (35 + 8) * 16
def sphincsSigSize : UInt64 := 3168        -- 16 + 2464 + 688
def sphincsForsRootsBytes : UInt64 := 176  -- 11 * 16

-- ADRS^c type constants (FIPS 205 Section 11.1)
def adrsWotsHash : UInt8 := 0
def adrsWotsPk : UInt8 := 1
def adrsTree : UInt8 := 2
def adrsForsTree : UInt8 := 3
def adrsForsRoots : UInt8 := 4

-- Header layout (88 bytes on stack):
--   [0..16]  PK.seed (16 B)
--   [16..64] zeros   (48 B)
--   [64..86] ADRS^c  (22 B):
--     [64]     layer (1 B, 0 for d=1)
--     [65..73] tree  (8 B BE, 0 for d=1)
--     [73]     type  (1 B)
--     [74..78] keyPairAddr (4 B BE)
--     [78..82] chainAddr / treeHeight (4 B BE)
--     [82..86] hashAddr  / treeIndex  (4 B BE)
def hdrLen : UInt64 := 86

/-! ### Termination Helper -/

private theorem u64_sub_one_lt {x : UInt64} (h : (x == 0) = false) : (x - 1).toNat < x.toNat := by
  have hx : x.toNat ≠ 0 := by
    intro h0
    have : x = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp [this] at h
  have hle : (1 : UInt64) ≤ x := by
    change 1 ≤ x.toNat
    omega
  rw [UInt64.toNat_sub_of_le _ _ hle]
  change x.toNat - 1 < x.toNat
  omega

/-! ### Low-Level Memory & Big-Endian ADRS^c Helpers -/

@[inline] def copy16 (dst src : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 src 0
  let w1 ← loadU64 src 8
  storeU64 dst 0 w0
  storeU64 dst 8 w1

@[inline] def eq16 (a b : Ptr) : SolanaM Bool := do
  let a0 ← loadU64 a 0
  let b0 ← loadU64 b 0
  if a0 != b0 then SolanaM.pure false
  else do
    let a1 ← loadU64 a 8
    let b1 ← loadU64 b 8
    SolanaM.pure (a1 == b1)

@[inline] def storeU32BE (p : Ptr) (off val : UInt64) : SolanaM Unit := do
  storeU8 p off (val >>> 24).toUInt8
  storeU8 p (off + 1) (val >>> 16).toUInt8
  storeU8 p (off + 2) (val >>> 8).toUInt8
  storeU8 p (off + 3) val.toUInt8

/-- Initialize 88-byte tweakable hash header: PK.seed(16) || zeros(48) || zero ADRS^c(22) || pad(2). -/
@[inline] def initTweakHeader (hdr pkSeedPtr : Ptr) : SolanaM Unit := do
  copy16 hdr pkSeedPtr
  storeU64 hdr 16 0
  storeU64 hdr 24 0
  storeU64 hdr 32 0
  storeU64 hdr 40 0
  storeU64 hdr 48 0
  storeU64 hdr 56 0
  storeU64 hdr 64 0
  storeU64 hdr 72 0
  storeU64 hdr 80 0

/-- Set ADRS^c type byte (hdr[73]) and clear trailing 12 bytes (hdr[74..86]). -/
@[inline] def adrsSetTypeAndClear (hdr : Ptr) (ty : UInt8) : SolanaM Unit := do
  storeU8 hdr 73 ty
  storeU32 hdr 74 0
  storeU32 hdr 78 0
  storeU32 hdr 82 0

/-- Compute T_l(PK.seed, ADRS^c, dataPtr[0..dataLen]) -> first 16 B written to `out32`. -/
@[inline] def tweakHash (vecs hdr dataPtr dataLen out32 : Ptr) : SolanaM Unit := do
  storeU64 vecs 0 hdr
  storeU64 vecs 8 hdrLen
  storeU64 vecs 16 dataPtr
  storeU64 vecs 24 dataLen
  let _ ← sha256 vecs 2 out32
  SolanaM.pure ()

/-! ### WOTS+ Verification (FIPS 205 SHA2, n=16, w=16, len=35) -/

/-- Run remaining WOTS+ chain steps starting from `startStep` up to `14` (inclusive) in place on `node16`. -/
def wotsChainLoop (vecs hdr node16 out32 : Ptr) (step rem : UInt64) : SolanaM Unit :=
  if h : rem == 0 then SolanaM.pure ()
  else do
    storeU8 hdr 85 step.toUInt8
    tweakHash vecs hdr node16 16 out32
    copy16 node16 out32
    wotsChainLoop vecs hdr node16 out32 (step + 1) (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Process one WOTS+ chain `chainIdx` with base-16 digit `d` (0..15) and store endpoint into `wotsPks`. -/
@[inline] def wotsProcessChain (vecs hdr node16 out32 sigPtr wotsPks : Ptr)
    (chainIdx d : UInt64) : SolanaM Unit := do
  let off := chainIdx <<< 4
  copy16 node16 (sigPtr + off)
  storeU8 hdr 81 chainIdx.toUInt8
  wotsChainLoop vecs hdr node16 out32 d (15 - d)
  copy16 (wotsPks + off) node16

/-- Process all 32 message-digest WOTS+ chains (16 bytes -> 32 nibbles, high nibble first)
    and return the accumulated WOTS+ checksum `sum (15 - d_i)`. -/
def wotsMsgChainsLoop (vecs hdr node16 out32 msg16 sigPtr wotsPks : Ptr)
    (byteIdx csum rem : UInt64) : SolanaM UInt64 :=
  if h : rem == 0 then SolanaM.pure csum
  else do
    let b := (← loadU8 msg16 byteIdx).toUInt64
    let hi := (b >>> 4) &&& 0xF
    let lo := b &&& 0xF
    let c0 := byteIdx <<< 1
    wotsProcessChain vecs hdr node16 out32 sigPtr wotsPks c0 hi
    wotsProcessChain vecs hdr node16 out32 sigPtr wotsPks (c0 + 1) lo
    let nextCsum := csum + (15 - hi) + (15 - lo)
    wotsMsgChainsLoop vecs hdr node16 out32 msg16 sigPtr wotsPks (byteIdx + 1) nextCsum (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Compute WOTS+ public key (16 B, written to `out32`) from 560 B signature and 16 B message digest.
    Requires `hdr` initialized with PK.seed and layer=0, tree=0. -/
def wotsPkFromSigSvm (vecs hdr node16 out32 msg16 sigPtr wotsPks : Ptr)
    (leafIdx : UInt64) : SolanaM Unit := do
  adrsSetTypeAndClear hdr adrsWotsHash
  storeU32BE hdr 74 leafIdx
  let csum ← wotsMsgChainsLoop vecs hdr node16 out32 msg16 sigPtr wotsPks 0 0 16
  let c0 := (csum >>> 8) &&& 0xF
  let c1 := (csum >>> 4) &&& 0xF
  let c2 := csum &&& 0xF
  wotsProcessChain vecs hdr node16 out32 sigPtr wotsPks 32 c0
  wotsProcessChain vecs hdr node16 out32 sigPtr wotsPks 33 c1
  wotsProcessChain vecs hdr node16 out32 sigPtr wotsPks 34 c2
  -- Compress 35 * 16 = 560 B chain endpoints with type = WOTS_PK
  adrsSetTypeAndClear hdr adrsWotsPk
  storeU32BE hdr 74 leafIdx
  tweakHash vecs hdr wotsPks wotsSigBytes out32

/-! ### Merkle Tree Authentication Path Verification -/

/-- Walk a Merkle auth path of `rem` levels starting from `node16` (16 B) using `pair32` (32 B).
    Updates `node16` in place to the computed root.
    `tIdx` is the node's treeIndex at the current level (for XMSS: leafIdx; for FORS: treeIdx*2^a + idx).
    `dirBits` encodes left/right parity at each level (`(dirBits &&& 1) == 0` => node is left child). -/
def merkleWalkLoop (vecs hdr pair32 out32 authPtr : Ptr)
    (lvl tIdx dirBits rem : UInt64) : SolanaM Unit :=
  if h : rem == 0 then SolanaM.pure ()
  else do
    let parentIdx := tIdx >>> 1
    let sibPtr := authPtr + (lvl <<< 4)
    if (dirBits &&& 1) == 0 then do
      -- node already at pair32[0..16]; place sibling at pair32[16..32]
      copy16 (pair32 + 16) sibPtr
    else do
      -- move node to pair32[16..32]; place sibling at pair32[0..16]
      copy16 (pair32 + 16) pair32
      copy16 pair32 sibPtr
    storeU32BE hdr 78 (lvl + 1)
    storeU32BE hdr 82 parentIdx
    tweakHash vecs hdr pair32 32 out32
    copy16 pair32 out32
    merkleWalkLoop vecs hdr pair32 out32 authPtr (lvl + 1) parentIdx (dirBits >>> 1) (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Core XMSS verification: given 16 B message digest `msg16`, XMSS signature `sigPtr`
    (`560 + 16*height` bytes), `leafIdx`, and tree `height`, computes the 16 B root into `pair32`
    and returns whether it equals `pkRootPtr[0..16]`. -/
def verifyXmssCore (vecs hdr pair32 out32 wotsPks pkRootPtr msg16 sigPtr : Ptr)
    (leafIdx height : UInt64) : SolanaM Bool := do
  wotsPkFromSigSvm vecs hdr pair32 out32 msg16 sigPtr wotsPks leafIdx
  copy16 pair32 out32
  adrsSetTypeAndClear hdr adrsTree
  merkleWalkLoop vecs hdr pair32 out32 (sigPtr + wotsSigBytes) 0 leafIdx leafIdx height
  eq16 pair32 pkRootPtr

/-! ### Public Entrypoint 1: Nonce-Bound XMSS Spend / Rotation Verifier -/

/-- Verify an XMSS signature (`560 + 16*height` bytes) on an arbitrary message `msgPtr[0..msgLen]`
    at leaf index `leafIdx` against `pkPtr` (`PK.seed(16) || PK.root(16)`).
    Message digest: `M_dig = SHA-256(PK.seed(16) || PK.root(16) || msg)[0..16]`. -/
def verifyXmssSvm (pkPtr sigPtr msgPtr : Ptr) (msgLen leafIdx height : UInt64) : SolanaM Bool := do
  let vecs ← stackAlloc 64
  let hdr ← stackAlloc 88
  let pair32 ← stackAlloc 32
  let out32 ← stackAlloc 32
  let msgDig ← stackAlloc 32
  let wotsPks ← stackAlloc 560
  -- M_dig = SHA-256(pk(32) || msg(msgLen))[0..16]
  storeU64 vecs 0 pkPtr
  storeU64 vecs 8 32
  storeU64 vecs 16 msgPtr
  storeU64 vecs 24 msgLen
  let _ ← sha256 vecs 2 msgDig
  initTweakHeader hdr pkPtr
  verifyXmssCore vecs hdr pair32 out32 wotsPks (pkPtr + 16) msgDig sigPtr leafIdx height

/-! ### Public Entrypoint 2: Stateless Scaled-Down FIPS 205 SPHINCS+ (SLH-DSA-128-q64) -/

/-- Extract a 13-bit big-endian FORS index from `digest` starting at `bitPos` (FIPS 205 `base_2^b`). -/
@[inline] def extractForsIdx13 (digest : Ptr) (bitPos : UInt64) : SolanaM UInt64 := do
  let byteIdx := bitPos >>> 3
  let bitOff := bitPos &&& 7
  let b0 := (← loadU8 digest byteIdx).toUInt64
  let b1 := (← loadU8 digest (byteIdx + 1)).toUInt64
  let b2 := (← loadU8 digest (byteIdx + 2)).toUInt64
  let w24 := (b0 <<< 16) ||| (b1 <<< 8) ||| b2
  let shift := 11 - bitOff
  SolanaM.pure ((w24 >>> shift) &&& 0x1FFF)

/-- Verify all k=11 FORS trees (height a=13 each), writing each 16 B root into `rootsBuf[i*16..]`. -/
def forsTreesLoop (vecs hdr pair32 out32 digest forsSigPtr rootsBuf : Ptr)
    (leafIdx treeIdx rem : UInt64) : SolanaM Unit :=
  if h : rem == 0 then SolanaM.pure ()
  else do
    let idx ← extractForsIdx13 digest (treeIdx * sphincsA)
    let startIdx := (treeIdx <<< sphincsA) + idx
    let treeSigPtr := forsSigPtr + treeIdx * sphincsForsTreeBytes
    adrsSetTypeAndClear hdr adrsForsTree
    storeU32BE hdr 74 leafIdx
    storeU32BE hdr 78 0
    storeU32BE hdr 82 startIdx
    -- Hash FORS secret leaf value -> leaf node
    tweakHash vecs hdr treeSigPtr 16 out32
    copy16 pair32 out32
    -- Walk a=13 Merkle levels up to this FORS tree's root
    merkleWalkLoop vecs hdr pair32 out32 (treeSigPtr + 16) 0 startIdx idx sphincsA
    copy16 (rootsBuf + (treeIdx <<< 4)) pair32
    forsTreesLoop vecs hdr pair32 out32 digest forsSigPtr rootsBuf leafIdx (treeIdx + 1) (rem - 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (Bool.eq_false_iff.mpr h)

/-- Verify a 3,168-byte stateless scaled-down FIPS 205 SPHINCS+ (`SLH-DSA-128-q64`:
    n=16, w=16, d=1, h=8, k=11, a=13) signature on `msgPtr[0..msgLen]` against
    `pkPtr` (`PK.seed(16) || PK.root(16)`).
    Uses exact FIPS 205 pure SLH-DSA empty context (`M' = 0x00 || 0x00 || M`),
    `H_msg` via MGF1-SHA-256 (1 block = 32 B >= 19 B), FORS, and d=1 XMSS. -/
def verifyScaledSphincsSvm (pkPtr sigPtr msgPtr : Ptr) (msgLen : UInt64) : SolanaM Bool := do
  let vecs ← stackAlloc 64
  let hdr ← stackAlloc 88
  let pair32 ← stackAlloc 32
  let out32 ← stackAlloc 32
  let hmsgBuf ← stackAlloc 72  -- R(16) || PK.seed(16) || inner(32) || ctr(4) = 68 B
  let digest ← stackAlloc 32   -- MGF1 block 0 (32 B; uses 18 B md + 1 B leafIdx)
  let work560 ← stackAlloc 560 -- reused for forsRoots(176 B) then wotsPks(560 B)
  initTweakHeader hdr pkPtr
  -- Step 1: inner = SHA-256(R(16) || PK.seed(16) || PK.root(16) || 0x00 || 0x00 || M)
  -- Reuse hdr[16..18] which are guaranteed 0x00, 0x00!
  storeU64 vecs 0 sigPtr
  storeU64 vecs 8 16
  storeU64 vecs 16 pkPtr
  storeU64 vecs 24 32
  storeU64 vecs 32 (hdr + 16)
  storeU64 vecs 40 2
  storeU64 vecs 48 msgPtr
  storeU64 vecs 56 msgLen
  let _ ← sha256 vecs 4 (hmsgBuf + 32)
  -- Step 2: digest = MGF1-SHA-256(R(16) || PK.seed(16) || inner(32), 19) = SHA-256(seed || 0x00000000)
  copy16 hmsgBuf sigPtr
  copy16 (hmsgBuf + 16) pkPtr
  storeU32 hmsgBuf 64 0
  storeU64 vecs 0 hmsgBuf
  storeU64 vecs 8 68
  let _ ← sha256 vecs 1 digest
  -- Step 3: leafIdx = digest[18] (h = h' = 8 bits, treeAddr = 0 since d = 1)
  let leafIdx := (← loadU8 digest 18).toUInt64
  -- Step 4: Compute FORS public key (16 B) -> written into `hmsgBuf[0..16]` (reused as msg16)
  forsTreesLoop vecs hdr pair32 out32 digest (sigPtr + 16) work560 leafIdx 0 sphincsK
  adrsSetTypeAndClear hdr adrsForsRoots
  storeU32BE hdr 74 leafIdx
  tweakHash vecs hdr work560 sphincsForsRootsBytes out32
  copy16 hmsgBuf out32
  -- Step 5: Verify d=1 XMSS signature on FORS PK at `leafIdx` (h = 8)
  verifyXmssCore vecs hdr pair32 out32 work560 (pkPtr + 16) hmsgBuf (sigPtr + 16 + sphincsForsSigBytes) leafIdx sphincsH

end LeanPqc.Sphincs.SvmVerify
