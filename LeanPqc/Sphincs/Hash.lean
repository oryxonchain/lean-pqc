/-
  LeanPqc.Sphincs.Hash
  SHA-256 tweakable hash functions and ADRS for SPHINCS+-SHA2-128f (FIPS 205).

  SPHINCS+ uses "tweakable" hash functions parameterized by a public seed
  and an address (ADRS). The address encodes the position in the hypertree,
  FORS tree, or WOTS+ chain, ensuring domain separation.

  For SHA2-128f with n=16:
    - Th(pk.seed, ADRS, msg) = SHA-256(pk.seed || ADRS || msg)[0..n]
    - PRF(pk.seed, sk.seed, ADRS) = SHA-256(pk.seed || ADRS || sk.seed)[0..n]
    - H_msg(R, pk.seed, pk.root, msg) = SHA-256(R || pk.seed || pk.root || msg)

  ADRS is a 32-byte address structure encoding:
    - layer address (4 bytes)
    - tree address (12 bytes)
    - type (4 bytes): 0=WOTS+, 1=WOTS+ pk compression, 2=hash tree, 3=FORS tree, 4=FORS roots, 5=WOTS+ PRF
    - key pair address / tree height / tree index (remaining bytes)
-/

import LeanPqc.Sphincs.Types
import LeanPqc.Hash.Sha256

namespace LeanPqc.Sphincs

open LeanPqc.Hash

/-- ADRS type constants per FIPS 205 Section 11.1. -/
def adrsWotsHash : UInt8 := 0
def adrsWotsPk : UInt8 := 1
def adrsTree : UInt8 := 2
def adrsForsTree : UInt8 := 3
def adrsForsRoots : UInt8 := 4
def adrsWotsPrf : UInt8 := 5

/-- A 32-byte ADRS (address) structure. -/
structure ADRS where
  bytes : Array UInt8  -- exactly 32 bytes
  deriving Repr

/-- Create a zero ADRS. -/
def ADRS.zero : ADRS := { bytes := Array.replicate 32 (0 : UInt8) }

/-- Set the layer address (bytes 0..3, big-endian). -/
def ADRS.setLayer (a : ADRS) (layer : Nat) : ADRS :=
  { bytes := a.bytes.setIfInBounds 0 0 |>.setIfInBounds 1 0
      |>.setIfInBounds 2 0 |>.setIfInBounds 3 layer.toUInt8 }

/-- Set the tree address (bytes 4..15, big-endian 96-bit; low 64 bits at bytes 8..15). -/
def ADRS.setTreeAddr (a : ADRS) (tree : Nat) : ADRS :=
  { bytes := a.bytes
      |>.setIfInBounds 4 0 |>.setIfInBounds 5 0
      |>.setIfInBounds 6 0 |>.setIfInBounds 7 0
      |>.setIfInBounds 8 (tree >>> 56).toUInt8
      |>.setIfInBounds 9 (tree >>> 48).toUInt8
      |>.setIfInBounds 10 (tree >>> 40).toUInt8
      |>.setIfInBounds 11 (tree >>> 32).toUInt8
      |>.setIfInBounds 12 (tree >>> 24).toUInt8
      |>.setIfInBounds 13 (tree >>> 16).toUInt8
      |>.setIfInBounds 14 (tree >>> 8).toUInt8
      |>.setIfInBounds 15 tree.toUInt8 }

/-- Set the type field (bytes 16..19). Per FIPS 205 Section 4.2, setting type clears trailing bytes 20..31. -/
def ADRS.setTypeAndClear (a : ADRS) (ty : UInt8) : ADRS :=
  { bytes := a.bytes.setIfInBounds 16 0 |>.setIfInBounds 17 0
      |>.setIfInBounds 18 0 |>.setIfInBounds 19 ty
      |>.setIfInBounds 20 0 |>.setIfInBounds 21 0 |>.setIfInBounds 22 0 |>.setIfInBounds 23 0
      |>.setIfInBounds 24 0 |>.setIfInBounds 25 0 |>.setIfInBounds 26 0 |>.setIfInBounds 27 0
      |>.setIfInBounds 28 0 |>.setIfInBounds 29 0 |>.setIfInBounds 30 0 |>.setIfInBounds 31 0 }

/-- Set the type field (bytes 16..19) while preserving trailing bytes (e.g. keyPairAddr). -/
def ADRS.setType (a : ADRS) (ty : UInt8) : ADRS :=
  { bytes := a.bytes.setIfInBounds 16 0 |>.setIfInBounds 17 0
      |>.setIfInBounds 18 0 |>.setIfInBounds 19 ty }

/-- Set the tree height (byte 24..27 for tree/FORS addresses). -/
def ADRS.setTreeHeight (a : ADRS) (height : Nat) : ADRS :=
  { bytes := a.bytes.setIfInBounds 24 0 |>.setIfInBounds 25 0
      |>.setIfInBounds 26 0 |>.setIfInBounds 27 height.toUInt8 }

/-- Set the tree index (bytes 28..31). -/
def ADRS.setTreeIndex (a : ADRS) (idx : Nat) : ADRS :=
  { bytes := a.bytes.setIfInBounds 28 (idx >>> 24).toUInt8
      |>.setIfInBounds 29 (idx >>> 16).toUInt8
      |>.setIfInBounds 30 (idx >>> 8).toUInt8
      |>.setIfInBounds 31 idx.toUInt8 }

/-- Set the key pair address (bytes 20..23, big-endian 32-bit). -/
def ADRS.setKeyPairAddr (a : ADRS) (kp : Nat) : ADRS :=
  { bytes := a.bytes.setIfInBounds 20 (kp >>> 24).toUInt8
      |>.setIfInBounds 21 (kp >>> 16).toUInt8
      |>.setIfInBounds 22 (kp >>> 8).toUInt8
      |>.setIfInBounds 23 kp.toUInt8 }

/-- Set the chain address (bytes 24..27 for WOTS+). -/
def ADRS.setChainAddr (a : ADRS) (chain : Nat) : ADRS :=
  { bytes := a.bytes.setIfInBounds 24 0 |>.setIfInBounds 25 0
      |>.setIfInBounds 26 0 |>.setIfInBounds 27 chain.toUInt8 }

/-- Set the hash address (bytes 28..31 for WOTS+ chain step). -/
def ADRS.setHashAddr (a : ADRS) (hash : Nat) : ADRS :=
  ADRS.setTreeIndex a hash

/-! ### Tweakable hash functions -/

/-- Compress 32-byte ADRS to 22-byte ADRS^c per FIPS 205 Section 11.2 (SHA2 instantiation):
    layer(1) || tree(8) || type(1) || trailing(12). -/
def ADRS.compress (a : ADRS) : Array UInt8 :=
  #[a.bytes.getD 3 0] ++
  a.bytes.extract 8 16 ++
  #[a.bytes.getD 19 0] ++
  a.bytes.extract 20 32

/-- Tweakable hash for FIPS 205 SHA2-128f:
    T_l(PK.seed, ADRS, M) = SHA-256(PK.seed || toByte(0, 64 - n) || ADRS^c || M)[0..n]. -/
def th (pkSeed : Array UInt8) (adrs : ADRS) (msg : Array UInt8) : Array UInt8 :=
  let pad := Array.replicate (64 - n) (0 : UInt8)
  let digest := sha256 (pkSeed ++ pad ++ adrs.compress ++ msg)
  digest.extract 0 n

/-- PRF for secret value generation (FIPS 205 SHA2-128f). -/
def prf (pkSeed skSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  let pad := Array.replicate (64 - n) (0 : UInt8)
  let digest := sha256 (pkSeed ++ pad ++ adrs.compress ++ skSeed)
  digest.extract 0 n

/-- MGF1-SHA-256 producing `outLen` bytes. -/
def mgf1Sha256 (seed : Array UInt8) (outLen : Nat) : Array UInt8 :=
  let blocks := (outLen + 31) / 32
  let out := List.range blocks |>.foldl (fun acc ctr =>
    let ctrBytes : Array UInt8 := #[
      (ctr >>> 24).toUInt8,
      (ctr >>> 16).toUInt8,
      (ctr >>> 8).toUInt8,
      ctr.toUInt8
    ]
    acc ++ sha256 (seed ++ ctrBytes)
  ) #[]
  out.extract 0 outLen

/-- Message hash H_msg(R, PK.seed, PK.root, M') per FIPS 205 SHA2-128f (pure SLH-DSA empty context: M' = 0x00 || 0x00 || M):
    MGF1-SHA-256(R || PK.seed || SHA-256(R || PK.seed || PK.root || 0x00 || 0x00 || M), m=34). -/
def hmsg (r pkSeed pkRoot msg : Array UInt8) : Array UInt8 :=
  let mPrime := #[0, 0] ++ msg
  let inner := sha256 (r ++ pkSeed ++ pkRoot ++ mPrime)
  mgf1Sha256 (r ++ pkSeed ++ inner) 34

/-! ### WOTS+ chain (SHA-256 based, internal to SPHINCS+) -/

/-- WOTS+ chain: iterate the tweakable hash `steps` times.
    chain(x, start, steps, pkSeed, adrs) -/
def wotsChain (x : Array UInt8) (start steps : Nat) (pkSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  List.range steps |>.foldl (fun val i =>
    let adrs' := adrs.setHashAddr (start + i)
    th pkSeed adrs' val
  ) x

/-- Number of WOTS+ chains: len = len1 + len2.
    For n=16, w=16: len1 = 2*n/log2(w) = 8, len2 = 3. Total = 11. -/
def wotsLen1 : Nat := 32  -- ceil(8*n / log2(w)) = ceil(128/4) = 32
def wotsLen2 : Nat := 3   -- floor(log2(wotsLen1*(w-1)) / log2(w)) + 1 = 3
def wotsLen : Nat := wotsLen1 + wotsLen2  -- 35

/-- Compute WOTS+ public key from signature.
    For each chain i, complete the chain from sig[i] at position msg[i] to position w-1. -/
def wotsPkFromSig (sig : Array (Array UInt8)) (msgDigest : Array Nat) (pkSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  let chains := Array.range wotsLen |>.map fun i =>
    let steps := w - 1 - msgDigest.getD i 0
    let adrs' := adrs.setChainAddr i
    wotsChain (sig.getD i #[]) (msgDigest.getD i 0) steps pkSeed adrs'
  -- Compress: Th(pkSeed, adrs_pk, chains concatenated) with chain/hash bytes cleared
  let adrs' := adrs.setType adrsWotsPk |>.setChainAddr 0 |>.setHashAddr 0
  let concat := chains.foldl (· ++ ·) #[]
  th pkSeed adrs' concat

/-! ### Merkle tree computation -/

/-- Compute a Merkle tree root from a leaf and authentication path.
    Walks up the tree, hashing with the auth path nodes at each level. -/
def computeRoot (leaf : Array UInt8) (authPath : Array (Array UInt8)) (leafIdx : Nat)
    (pkSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  let (root, _) := authPath.foldl (fun (node, idx) sibling =>
    let adrs' := adrs.setTreeHeight (idx + 1) |>.setTreeIndex (leafIdx >>> (idx + 1))
    let parent := if (leafIdx >>> idx) % 2 == 0 then
      th pkSeed adrs' (node ++ sibling)
    else
      th pkSeed adrs' (sibling ++ node)
    (parent, idx + 1)
  ) (leaf, 0)
  root

/-! ### FORS verification -/

/-- Verify one FORS tree: compute leaf from secret value, walk auth path to root. -/
def forsTreeRoot (leafSecret : Array UInt8) (authPath : Array (Array UInt8))
    (treeIdx leafIdx : Nat) (pkSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  let startIdx := treeIdx * (1 <<< forsA) + leafIdx
  let adrs0 := adrs.setType adrsForsTree |>.setTreeHeight 0 |>.setTreeIndex startIdx
  let leaf := th pkSeed adrs0 leafSecret
  let (root, _) := authPath.foldl (fun (node, lvl) sibling =>
    let parentIdx := startIdx >>> (lvl + 1)
    let adrs' := adrs.setType adrsForsTree |>.setTreeHeight (lvl + 1) |>.setTreeIndex parentIdx
    let parent := if (leafIdx >>> lvl) % 2 == 0 then
      th pkSeed adrs' (node ++ sibling)
    else
      th pkSeed adrs' (sibling ++ node)
    (parent, lvl + 1)
  ) (leaf, 0)
  root

/-- Compute FORS public key from FORS signature.
    Hashes all k tree roots together. -/
def forsPkFromSig (forsSig : ForsSig) (msgIndices : Array Nat) (pkSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  let roots := Array.range forsK |>.map fun i =>
    let (leafSecret, authPath) := forsSig.trees.getD i (#[], #[])
    let leafIdx := msgIndices.getD i 0
    forsTreeRoot leafSecret authPath i leafIdx pkSeed adrs
  let adrs' := adrs.setType adrsForsRoots |>.setTreeHeight 0 |>.setTreeIndex 0
  let concat := roots.foldl (· ++ ·) #[]
  th pkSeed adrs' concat

/-! ### Message digest to FORS indices -/

/-- Extract k FORS tree indices from message digest per FIPS 205 Algorithm 4 (`base_2^b`, big-endian bits). -/
def msgToForsIndices (digest : Array UInt8) : Array Nat :=
  Array.range forsK |>.map fun i =>
    List.range forsA |>.foldl (fun acc j =>
      let bitPos := i * forsA + j
      let b := (digest.getD (bitPos >>> 3) 0).toNat
      let bit := (b >>> (7 - (bitPos &&& 7))) &&& 1
      (acc <<< 1) ||| bit
    ) 0

end LeanPqc.Sphincs
