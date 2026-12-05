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

/-- Check that FORS signature has the expected structure. -/
def checkForsStructure (sig : ForsSig) : Bool :=
  sig.trees.size == forsK &&
  sig.trees.all fun (leaf, path) =>
    leaf.size == n && path.size == forsA && path.all (·.size == n)

/-- Check that hypertree signature has d layers. -/
def checkHtStructure (sig : HtSig) : Bool :=
  sig.layers.size == d

/-- Extract WOTS+ message digest (base-w representation) from an n-byte value.
    For w=16, each nibble is one digit. Returns wotsLen values. -/
def wotsBaseW (msg : Array UInt8) : Array Nat :=
  -- len1 message digits (nibbles of msg)
  let msgDigits := Array.range wotsLen1 |>.map fun i =>
    let byteIdx := i / 2
    let b := (msg.getD byteIdx 0).toNat
    if i % 2 == 0 then b &&& 0xF else b >>> 4
  -- Compute checksum
  let csum := msgDigits.foldl (fun acc d => acc + (w - 1 - d)) 0
  -- len2 checksum digits
  let csumDigits := Array.range wotsLen2 |>.map fun i =>
    (csum >>> (i * 4)) &&& 0xF
  msgDigits ++ csumDigits

/-- Verify one layer of the hypertree: verify the XMSS signature and
    compute the root that the next layer should match. -/
def verifyXmssLayer (xmssSig : XmssSig) (msg : Array UInt8) (leafIdx : Nat)
    (pkSeed : Array UInt8) (adrs : ADRS) : Array UInt8 :=
  let msgBaseW := wotsBaseW msg
  let adrs' := adrs.setType adrsWotsHash |>.setKeyPairAddr leafIdx
  -- Compute WOTS+ pk from sig
  let wotsPk := wotsPkFromSig xmssSig.wotsSig msgBaseW pkSeed adrs'
  -- Walk the Merkle auth path to compute the root
  let treeAdrs := adrs.setType adrsTree
  computeRoot wotsPk xmssSig.authPath leafIdx pkSeed treeAdrs

/-- Verify the full hypertree signature.
    Walks d layers bottom-up, each layer's root becomes the next layer's message. -/
def verifyHypertree (htSig : HtSig) (forsRoot : Array UInt8)
    (pkSeed : Array UInt8) (treeAddr : Nat) (leafIdx : Nat) : Array UInt8 :=
  let (root, _, _) := List.range d |>.foldl (fun (msg, tIdx, lIdx) layer =>
    let xmssSig := htSig.layers.getD layer { wotsSig := #[], authPath := #[] }
    let adrs := ADRS.zero.setLayer layer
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
    3. Extract FORS indices from digest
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
    -- Step 2: extract FORS indices
    let forsIndices := msgToForsIndices digest
    -- Step 3: compute FORS public key
    let forsAdrs := ADRS.zero.setType adrsForsTree
    let forsPk := forsPkFromSig sig.forsSig forsIndices pk.seed forsAdrs
    -- Step 4: extract tree address and leaf index from digest
    -- For 128f: tree address from digest bytes, leaf index from remaining bits
    let treeAddr := (digest.getD 22 0).toNat * 256 + (digest.getD 23 0).toNat
    let leafIdx := (digest.getD 24 0).toNat
    -- Step 5: verify hypertree
    let computedRoot := verifyHypertree sig.htSig forsPk pk.seed treeAddr leafIdx
    -- Step 6: compare
    computedRoot == pk.root

end LeanPqc.Sphincs
