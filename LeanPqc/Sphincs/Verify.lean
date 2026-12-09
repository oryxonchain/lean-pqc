/-
  LeanPqc.Sphincs.Verify
  SPHINCS+-SHA2-128f (FIPS 205) signature verification.

  Full verification algorithm:
    1. Compute message digest from (R, pk.seed, pk.root, msg)
    2. Extract FORS indices from digest
    3. Compute FORS public key from FORS signature
    4. Verify hypertree: for each of d layers, verify XMSS signature
    5. Final XMSS root must equal pk.root
-/

import LeanPqc.Sphincs.Types
import LeanPqc.Sphincs.Hash

namespace LeanPqc.Sphincs

/-- Extract tree address and leaf index from the digest per FIPS 205 Section 10.2:
    mdBytes = ceil(k*a/8) = 25,
    treeBytes = ceil((h - h')/8) = 8 -> toInt(digest[25..33]) mod 2^63,
    leafBytes = ceil(h'/8) = 1 -> toInt(digest[33..34]) mod 2^3. -/
private def bytesToNatBE (data : Array UInt8) (start len : Nat) : Nat :=
  List.range len |>.foldl (fun acc i =>
    (acc <<< 8) ||| (data.getD (start + i) 0).toNat
  ) 0

private def extractTreeLeaf (digest : Array UInt8) (mdBytes treeBits leafBits : Nat) : Nat × Nat :=
  let treeBytes := (treeBits + 7) / 8
  let leafBytes := (leafBits + 7) / 8
  let treeAddr := bytesToNatBE digest mdBytes treeBytes % (1 <<< treeBits)
  let leafIdx := bytesToNatBE digest (mdBytes + treeBytes) leafBytes % (1 <<< leafBits)
  (treeAddr, leafIdx)

/-- Check that FORS signature has the expected structure. -/
def checkForsStructure (sig : ForsSig) : Bool :=
  sig.trees.size == forsK &&
  sig.trees.all fun (leaf, path) =>
    leaf.size == n && path.size == forsA && path.all (·.size == n)

/-- Check that hypertree signature has d layers. -/
def checkHtStructure (sig : HtSig) : Bool :=
  sig.layers.size == d

/-- Extract WOTS+ message digest (base-w representation, FIPS 205 big-endian nibbles).
    For w=16, high nibble first then low nibble; checksum digits big-endian. -/
def wotsBaseW (msg : Array UInt8) : Array Nat :=
  let msgDigits := Array.range wotsLen1 |>.map fun i =>
    let byteIdx := i / 2
    let b := (msg.getD byteIdx 0).toNat
    if i % 2 == 0 then (b >>> 4) &&& 0xF else b &&& 0xF
  let csum := msgDigits.foldl (fun acc d => acc + (w - 1 - d)) 0
  let csumDigits := Array.range wotsLen2 |>.map fun i =>
    let shift := (wotsLen2 - 1 - i) * 4
    (csum >>> shift) &&& 0xF
  msgDigits ++ csumDigits

/-- Verify one layer of the hypertree: verify the XMSS signature and
    compute the root that the next layer should match. -/
def verifyXmssLayer (xmssSig : XmssSig) (msg : Array UInt8) (leafIdx : Nat)
    (pkSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  let msgBaseW := wotsBaseW msg
  let wotsAdrs := adrs.setTypeAndClear adrsWotsHash |>.setKeyPairAddr leafIdx
  -- Compute WOTS+ pk from sig
  let wotsPk := wotsPkFromSig xmssSig.wotsSig msgBaseW pkSeed wotsAdrs
  -- Walk the Merkle auth path to compute the root (type=TREE, keyPairAddr=0)
  let treeAdrs := adrs.setTypeAndClear adrsTree
  computeRoot wotsPk xmssSig.authPath leafIdx pkSeed treeAdrs

/-- Verify the full hypertree signature.
    Walks d layers bottom-up, each layer's root becomes the next layer's message. -/
def verifyHypertree (htSig : HtSig) (forsRoot : Array UInt8)
    (pkSeed : Array UInt8) (treeAddr : Nat) (leafIdx : Nat) : Array UInt8 :=
  let (root, _, _) := List.range d |>.foldl (fun (msg, tIdx, lIdx) layer =>
    let xmssSig := htSig.layers.getD layer { wotsSig := #[], authPath := #[] }
    let adrs := ADRS.zero.setLayer layer |>.setTreeAddr tIdx
    let newRoot := verifyXmssLayer xmssSig msg (lIdx % (1 <<< hPrime)) pkSeed adrs
    let newLIdx := tIdx % (1 <<< hPrime)
    let newTIdx := tIdx >>> hPrime
    (newRoot, newTIdx, newLIdx)
  ) (forsRoot, treeAddr, leafIdx)
  root

/-- Verify a SPHINCS+-SHA2-128f signature.
    Full FIPS 205 verification algorithm.

    1. Structural checks (FORS dimensions, HT layers, randomizer)
    2. Compute message digest H_msg(R, pk.seed, pk.root, msg)
    3. Extract tree address, leaf index, and FORS indices from digest
    4. Compute FORS public key from FORS signature
    5. Verify hypertree: d layers of XMSS verification
    6. Compare final root to pk.root -/
def verify (pk : PublicKey) (sig : Signature) (msg : Array UInt8) : Bool :=
  -- Structural checks
  if !checkForsStructure sig.forsSig then false
  else if !checkHtStructure sig.htSig then false
  else if sig.randomizer.size != n then false
  else
    -- Step 1: compute message digest
    let digest := hmsg sig.randomizer pk.seed pk.root msg
    -- Step 2: extract FORS indices and (treeAddr, leafIdx)
    let forsIndices := msgToForsIndices digest
    let mdBytes : Nat := (forsK * forsA + 7) / 8  -- 25
    let treeBits : Nat := h - hPrime  -- 63
    let leafBits : Nat := hPrime  -- 3
    let (treeAddr, leafIdx) := extractTreeLeaf digest mdBytes treeBits leafBits
    -- Step 3: compute FORS public key (layer=0, tree=treeAddr, kp=leafIdx)
    let forsAdrs := ADRS.zero.setTreeAddr treeAddr |>.setTypeAndClear adrsForsTree |>.setKeyPairAddr leafIdx
    let forsPk := forsPkFromSig sig.forsSig forsIndices pk.seed forsAdrs
    -- Step 4: verify hypertree
    let computedRoot := verifyHypertree sig.htSig forsPk pk.seed treeAddr leafIdx
    -- Step 5: compare
    computedRoot == pk.root

end LeanPqc.Sphincs
