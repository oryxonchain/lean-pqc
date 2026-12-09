/**
 * Pure hash-based post-quantum cryptography for Solana (`SphincsRegistry`).
 *
 * Implements two FIPS 205 SHA2-compatible tiers matching `LeanPqc.Sphincs.SvmVerify`:
 *   1. Hot Spend Tier: Nonce-bound XMSS (n=16, w=16, h in {8, 12, 16})
 *      - 688 B (h=8, 256 leaves), 752 B (h=12, 4,096 leaves), 816 B (h=16, 65,536 leaves)
 *      - Fits a single 1,232 B Solana legacy/v0 TX (~55k-75k avg CU via native sol_sha256)
 *      - Final leaf (2^h - 1) is reserved on-chain for single-TX RotateByLeaf
 *   2. Cold Recovery & Asset Storage Tier: Stateless Scaled FIPS 205 SPHINCS+ (SLH-DSA-128-q64)
 *      - n=16, w=16, d=1, h=8, k=11, a=13 (3,168 B sig, 132.7-bit PQ for up to 64 stateless uses)
 *      - Fits a single Solana v1 (4,096 B) TX or 3-chunk SigBuffer staging on legacy mainnet
 */

import { createHash, randomBytes } from "node:crypto";

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

export const SPHINCS_N = 16;
export const SPHINCS_W = 16;
export const WOTS_LEN1 = 32;
export const WOTS_LEN2 = 3;
export const WOTS_LEN = 35;
export const WOTS_SIG_BYTES = WOTS_LEN * SPHINCS_N; // 560

export const SLH_DSA_Q64_H = 8;
export const SLH_DSA_Q64_K = 11;
export const SLH_DSA_Q64_A = 13;
export const SLH_DSA_Q64_MAX_SIGS = 64;
export const SLH_DSA_Q64_FORS_TREE_BYTES = (1 + SLH_DSA_Q64_A) * SPHINCS_N; // 224
export const SLH_DSA_Q64_FORS_SIG_BYTES = SLH_DSA_Q64_K * SLH_DSA_Q64_FORS_TREE_BYTES; // 2464
export const SLH_DSA_Q64_HT_SIG_BYTES = (WOTS_LEN + SLH_DSA_Q64_H) * SPHINCS_N; // 688
export const SLH_DSA_Q64_SIG_SIZE = SPHINCS_N + SLH_DSA_Q64_FORS_SIG_BYTES + SLH_DSA_Q64_HT_SIG_BYTES; // 3168

export const SPHINCS_REGISTRY_PROGRAM_ID = "GoraGqyuFAqDQaYbFrXALSK3Drw9M9ZdSrejau13VzNV";
export const SPHINCS_REGISTRY_DATA_SIZE = 160;
export const SPHINCS_VAULT_DATA_SIZE = 36;
export const SPHINCS_SIG_BUFFER_DATA_SIZE = 3240;

export const MAGIC_SPHX = 0x53504858;
export const MAGIC_VALT = 0x544c4156;
export const MAGIC_SBUF = 0x42554653;

export const DOM_SPEND_XMSS = 0x01;
export const DOM_ROTATE_BY_LEAF = 0x02;
export const DOM_ROTATE_BY_RECOVERY = 0x04;
export const DOM_RECOVER_TRANSFER = 0x06;

const ADRS_WOTS_HASH = 0;
const ADRS_WOTS_PK = 1;
const ADRS_TREE = 2;
const ADRS_FORS_TREE = 3;
const ADRS_FORS_ROOTS = 4;
const ADRS_WOTS_PRF = 5;
const ADRS_FORS_PRF = 6;

export type SpendHeight = 8 | 12 | 16;

// ---------------------------------------------------------------------------
// Low-level FIPS 205 SHA2 tweakable hash primitives
// ---------------------------------------------------------------------------

function makeHdr(pkSeed: Uint8Array): Uint8Array {
  if (pkSeed.length !== SPHINCS_N) throw new Error("pkSeed must be 16 bytes");
  const hdr = new Uint8Array(86);
  hdr.set(pkSeed, 0);
  // [16..64] zero pad, [64..86] ADRS^c
  return hdr;
}

function setAdrsTypeAndClear(hdr: Uint8Array, ty: number): void {
  hdr[73] = ty & 0xff;
  hdr.fill(0, 74, 86);
}

function setU32BE(buf: Uint8Array, off: number, val: number): void {
  buf[off] = (val >>> 24) & 0xff;
  buf[off + 1] = (val >>> 16) & 0xff;
  buf[off + 2] = (val >>> 8) & 0xff;
  buf[off + 3] = val & 0xff;
}

function tweakHash(hdr: Uint8Array, msg: Uint8Array): Uint8Array {
  const h = createHash("sha256");
  h.update(hdr);
  h.update(msg);
  return h.digest().subarray(0, SPHINCS_N);
}

function sha256Concat(...parts: Uint8Array[]): Uint8Array {
  const h = createHash("sha256");
  for (const p of parts) h.update(p);
  return h.digest();
}

function wotsBaseW(msg16: Uint8Array): Uint8Array {
  if (msg16.length !== 16) throw new Error("WOTS+ digest must be 16 bytes");
  const digits = new Uint8Array(WOTS_LEN);
  let csum = 0;
  for (let i = 0; i < 16; i++) {
    const b = msg16[i];
    const hi = (b >>> 4) & 0xf;
    const lo = b & 0xf;
    digits[i * 2] = hi;
    digits[i * 2 + 1] = lo;
    csum += (15 - hi) + (15 - lo);
  }
  digits[32] = (csum >>> 8) & 0xf;
  digits[33] = (csum >>> 4) & 0xf;
  digits[34] = csum & 0xf;
  return digits;
}

function wotsChain(hdr: Uint8Array, x: Uint8Array, start: number, steps: number): Uint8Array {
  let cur = x;
  for (let i = 0; i < steps; i++) {
    hdr[85] = (start + i) & 0xff;
    cur = tweakHash(hdr, cur);
  }
  return cur;
}

function wotsGenLeaf(hdr: Uint8Array, skSeed: Uint8Array, leafIdx: number): Uint8Array {
  const pks = new Uint8Array(WOTS_SIG_BYTES);
  for (let chain = 0; chain < WOTS_LEN; chain++) {
    setAdrsTypeAndClear(hdr, ADRS_WOTS_PRF);
    setU32BE(hdr, 74, leafIdx);
    setU32BE(hdr, 78, chain);
    const skElem = tweakHash(hdr, skSeed);

    setAdrsTypeAndClear(hdr, ADRS_WOTS_HASH);
    setU32BE(hdr, 74, leafIdx);
    setU32BE(hdr, 78, chain);
    const pkElem = wotsChain(hdr, skElem, 0, 15);
    pks.set(pkElem, chain * SPHINCS_N);
  }
  setAdrsTypeAndClear(hdr, ADRS_WOTS_PK);
  setU32BE(hdr, 74, leafIdx);
  return tweakHash(hdr, pks);
}

function wotsSignDigest(hdr: Uint8Array, skSeed: Uint8Array, leafIdx: number, msg16: Uint8Array): Uint8Array {
  const digits = wotsBaseW(msg16);
  const sig = new Uint8Array(WOTS_SIG_BYTES);
  for (let chain = 0; chain < WOTS_LEN; chain++) {
    setAdrsTypeAndClear(hdr, ADRS_WOTS_PRF);
    setU32BE(hdr, 74, leafIdx);
    setU32BE(hdr, 78, chain);
    const skElem = tweakHash(hdr, skSeed);

    setAdrsTypeAndClear(hdr, ADRS_WOTS_HASH);
    setU32BE(hdr, 74, leafIdx);
    setU32BE(hdr, 78, chain);
    const sigElem = wotsChain(hdr, skElem, 0, digits[chain]);
    sig.set(sigElem, chain * SPHINCS_N);
  }
  return sig;
}

function wotsPkFromSig(hdr: Uint8Array, sig: Uint8Array, leafIdx: number, msg16: Uint8Array): Uint8Array {
  const digits = wotsBaseW(msg16);
  const pks = new Uint8Array(WOTS_SIG_BYTES);
  setAdrsTypeAndClear(hdr, ADRS_WOTS_HASH);
  setU32BE(hdr, 74, leafIdx);
  for (let chain = 0; chain < WOTS_LEN; chain++) {
    hdr[81] = chain & 0xff;
    const elem = sig.subarray(chain * SPHINCS_N, (chain + 1) * SPHINCS_N);
    const d = digits[chain];
    const end = wotsChain(hdr, elem, d, 15 - d);
    pks.set(end, chain * SPHINCS_N);
  }
  setAdrsTypeAndClear(hdr, ADRS_WOTS_PK);
  setU32BE(hdr, 74, leafIdx);
  return tweakHash(hdr, pks);
}

/** Build a complete binary Merkle tree stored as levels[0..height], where levels[0] are leaves. */
function buildMerkleTree(hdr: Uint8Array, leaves: Uint8Array, height: number): Uint8Array[] {
  const levels: Uint8Array[] = [leaves];
  setAdrsTypeAndClear(hdr, ADRS_TREE);
  const pair = new Uint8Array(32);
  let cur = leaves;
  let count = 1 << height;
  for (let lvl = 0; lvl < height; lvl++) {
    const nextCount = count >>> 1;
    const next = new Uint8Array(nextCount * SPHINCS_N);
    setU32BE(hdr, 78, lvl + 1);
    for (let idx = 0; idx < nextCount; idx++) {
      pair.set(cur.subarray(idx * 2 * SPHINCS_N, (idx * 2 + 1) * SPHINCS_N), 0);
      pair.set(cur.subarray((idx * 2 + 1) * SPHINCS_N, (idx * 2 + 2) * SPHINCS_N), 16);
      setU32BE(hdr, 82, idx);
      next.set(tweakHash(hdr, pair), idx * SPHINCS_N);
    }
    levels.push(next);
    cur = next;
    count = nextCount;
  }
  return levels;
}

function extractAuthPath(levels: Uint8Array[], leafIdx: number, height: number): Uint8Array {
  const auth = new Uint8Array(height * SPHINCS_N);
  let idx = leafIdx;
  for (let lvl = 0; lvl < height; lvl++) {
    const sib = idx ^ 1;
    auth.set(levels[lvl].subarray(sib * SPHINCS_N, (sib + 1) * SPHINCS_N), lvl * SPHINCS_N);
    idx >>>= 1;
  }
  return auth;
}

function walkMerklePath(
  hdr: Uint8Array,
  leaf: Uint8Array,
  authPath: Uint8Array,
  startTreeIdx: number,
  dirBits: number,
  height: number
): Uint8Array {
  const pair = new Uint8Array(32);
  let node = leaf;
  let tIdx = startTreeIdx;
  let dir = dirBits;
  for (let lvl = 0; lvl < height; lvl++) {
    const sib = authPath.subarray(lvl * SPHINCS_N, (lvl + 1) * SPHINCS_N);
    tIdx >>>= 1;
    if ((dir & 1) === 0) {
      pair.set(node, 0);
      pair.set(sib, 16);
    } else {
      pair.set(sib, 0);
      pair.set(node, 16);
    }
    setU32BE(hdr, 78, lvl + 1);
    setU32BE(hdr, 82, tIdx);
    node = tweakHash(hdr, pair);
    dir >>>= 1;
  }
  return node;
}

function bytesEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) diff |= a[i] ^ b[i];
  return diff === 0;
}

// ---------------------------------------------------------------------------
// Tier 1: Hot Spend Key — Nonce-Bound XMSS (h in {8, 12, 16})
// ---------------------------------------------------------------------------

export interface XmssKeypair {
  height: SpendHeight;
  skSeed: Uint8Array; // 16 B
  pkSeed: Uint8Array; // 16 B
  root: Uint8Array;   // 16 B
  publicKey: Uint8Array; // 32 B: pkSeed || root
  levels: Uint8Array[];  // cached Merkle tree for O(h) signing
}

export function xmssSigSize(height: SpendHeight): number {
  return WOTS_SIG_BYTES + height * SPHINCS_N;
}

export function xmssKeygen(
  height: SpendHeight = 8,
  skSeed: Uint8Array = randomBytes(SPHINCS_N),
  pkSeed: Uint8Array = randomBytes(SPHINCS_N)
): XmssKeypair {
  if (height !== 8 && height !== 12 && height !== 16) {
    throw new Error(`Unsupported XMSS spend height: ${height}`);
  }
  const hdr = makeHdr(pkSeed);
  const numLeaves = 1 << height;
  const leaves = new Uint8Array(numLeaves * SPHINCS_N);
  for (let i = 0; i < numLeaves; i++) {
    leaves.set(wotsGenLeaf(hdr, skSeed, i), i * SPHINCS_N);
  }
  const levels = buildMerkleTree(hdr, leaves, height);
  const root = levels[height].slice(0, SPHINCS_N);
  const publicKey = new Uint8Array(32);
  publicKey.set(pkSeed, 0);
  publicKey.set(root, 16);
  return { height, skSeed: new Uint8Array(skSeed), pkSeed: new Uint8Array(pkSeed), root, publicKey, levels };
}

export function xmssSign(kp: XmssKeypair, leafIdx: number, msg: Uint8Array): Uint8Array {
  const maxLeaves = 1 << kp.height;
  if (leafIdx < 0 || leafIdx >= maxLeaves) {
    throw new Error(`leafIdx ${leafIdx} out of range [0, ${maxLeaves})`);
  }
  const msgDig = sha256Concat(kp.publicKey, msg).subarray(0, SPHINCS_N);
  const hdr = makeHdr(kp.pkSeed);
  const wotsSig = wotsSignDigest(hdr, kp.skSeed, leafIdx, msgDig);
  const authPath = extractAuthPath(kp.levels, leafIdx, kp.height);
  const sig = new Uint8Array(wotsSig.length + authPath.length);
  sig.set(wotsSig, 0);
  sig.set(authPath, wotsSig.length);
  return sig;
}

export function xmssVerify(
  publicKey: Uint8Array,
  sig: Uint8Array,
  leafIdx: number,
  msg: Uint8Array,
  height: SpendHeight
): boolean {
  if (publicKey.length !== 32) return false;
  if (sig.length !== xmssSigSize(height)) return false;
  const maxLeaves = 1 << height;
  if (leafIdx < 0 || leafIdx >= maxLeaves) return false;
  const pkSeed = publicKey.subarray(0, 16);
  const pkRoot = publicKey.subarray(16, 32);
  const msgDig = sha256Concat(publicKey, msg).subarray(0, SPHINCS_N);
  const hdr = makeHdr(pkSeed);
  const wotsPk = wotsPkFromSig(hdr, sig.subarray(0, WOTS_SIG_BYTES), leafIdx, msgDig);
  setAdrsTypeAndClear(hdr, ADRS_TREE);
  const root = walkMerklePath(hdr, wotsPk, sig.subarray(WOTS_SIG_BYTES), leafIdx, leafIdx, height);
  return bytesEqual(root, pkRoot);
}

// ---------------------------------------------------------------------------
// Tier 2: Cold Recovery Key — Stateless SLH-DSA-128-q64 (3,168 B sig)
// ---------------------------------------------------------------------------

export interface SphincsQ64Keypair {
  skSeed: Uint8Array;    // 16 B
  skPrf: Uint8Array;     // 16 B
  pkSeed: Uint8Array;    // 16 B
  root: Uint8Array;      // 16 B
  publicKey: Uint8Array; // 32 B: pkSeed || root
  htLevels: Uint8Array[]; // cached h=8 XMSS tree (256 leaves)
}

export function sphincsQ64Keygen(
  skSeed: Uint8Array = randomBytes(SPHINCS_N),
  skPrf: Uint8Array = randomBytes(SPHINCS_N),
  pkSeed: Uint8Array = randomBytes(SPHINCS_N)
): SphincsQ64Keypair {
  const xm = xmssKeygen(SLH_DSA_Q64_H as SpendHeight, skSeed, pkSeed);
  return {
    skSeed: xm.skSeed,
    skPrf: new Uint8Array(skPrf),
    pkSeed: xm.pkSeed,
    root: xm.root,
    publicKey: xm.publicKey,
    htLevels: xm.levels,
  };
}

function extractForsIdx13(digest: Uint8Array, bitPos: number): number {
  const byteIdx = bitPos >>> 3;
  const bitOff = bitPos & 7;
  const w24 = (digest[byteIdx] << 16) | (digest[byteIdx + 1] << 8) | digest[byteIdx + 2];
  return (w24 >>> (11 - bitOff)) & 0x1fff;
}

function sphincsHmsg(r: Uint8Array, publicKey: Uint8Array, msg: Uint8Array): Uint8Array {
  const dom2 = new Uint8Array([0, 0]);
  const inner = sha256Concat(r, publicKey, dom2, msg);
  const ctr0 = new Uint8Array(4); // 0x00000000
  return sha256Concat(r, publicKey.subarray(0, 16), inner, ctr0);
}

function forsSignAndPk(
  hdr: Uint8Array,
  skSeed: Uint8Array,
  leafIdx: number,
  digest: Uint8Array
): { forsSig: Uint8Array; forsPk: Uint8Array } {
  const forsSig = new Uint8Array(SLH_DSA_Q64_FORS_SIG_BYTES);
  const roots = new Uint8Array(SLH_DSA_Q64_K * SPHINCS_N);
  const numLeaves = 1 << SLH_DSA_Q64_A; // 8192
  const pair = new Uint8Array(32);

  for (let t = 0; t < SLH_DSA_Q64_K; t++) {
    const idx = extractForsIdx13(digest, t * SLH_DSA_Q64_A);
    const treeBase = t << SLH_DSA_Q64_A;
    // Build FORS tree t (2^13 = 8192 leaves)
    const leaves = new Uint8Array(numLeaves * SPHINCS_N);
    let chosenSk: Uint8Array = new Uint8Array(SPHINCS_N);
    for (let j = 0; j < numLeaves; j++) {
      const globalIdx = treeBase + j;
      setAdrsTypeAndClear(hdr, ADRS_FORS_PRF);
      setU32BE(hdr, 74, leafIdx);
      setU32BE(hdr, 82, globalIdx);
      const skVal = tweakHash(hdr, skSeed);
      if (j === idx) chosenSk = skVal;

      setAdrsTypeAndClear(hdr, ADRS_FORS_TREE);
      setU32BE(hdr, 74, leafIdx);
      setU32BE(hdr, 78, 0);
      setU32BE(hdr, 82, globalIdx);
      leaves.set(tweakHash(hdr, skVal), j * SPHINCS_N);
    }
    // Build Merkle levels for FORS tree t (using FORS_TREE address + treeBase offset)
    const levels: Uint8Array[] = [leaves];
    let cur = leaves;
    let count = numLeaves;
    setAdrsTypeAndClear(hdr, ADRS_FORS_TREE);
    setU32BE(hdr, 74, leafIdx);
    for (let lvl = 0; lvl < SLH_DSA_Q64_A; lvl++) {
      const nextCount = count >>> 1;
      const next = new Uint8Array(nextCount * SPHINCS_N);
      const lvlBase = treeBase >>> (lvl + 1);
      setU32BE(hdr, 78, lvl + 1);
      for (let j = 0; j < nextCount; j++) {
        pair.set(cur.subarray(j * 2 * SPHINCS_N, (j * 2 + 1) * SPHINCS_N), 0);
        pair.set(cur.subarray((j * 2 + 1) * SPHINCS_N, (j * 2 + 2) * SPHINCS_N), 16);
        setU32BE(hdr, 82, lvlBase + j);
        next.set(tweakHash(hdr, pair), j * SPHINCS_N);
      }
      levels.push(next);
      cur = next;
      count = nextCount;
    }

    const treeOff = t * SLH_DSA_Q64_FORS_TREE_BYTES;
    forsSig.set(chosenSk, treeOff);
    const authPath = extractAuthPath(levels, idx, SLH_DSA_Q64_A);
    forsSig.set(authPath, treeOff + SPHINCS_N);
    roots.set(levels[SLH_DSA_Q64_A].subarray(0, SPHINCS_N), t * SPHINCS_N);
  }

  setAdrsTypeAndClear(hdr, ADRS_FORS_ROOTS);
  setU32BE(hdr, 74, leafIdx);
  const forsPk = tweakHash(hdr, roots);
  return { forsSig, forsPk };
}

export function sphincsQ64Sign(
  kp: SphincsQ64Keypair,
  msg: Uint8Array,
  optRand: Uint8Array = kp.pkSeed
): Uint8Array {
  if (optRand.length !== SPHINCS_N) throw new Error("optRand must be 16 bytes");
  const dom2 = new Uint8Array([0, 0]);
  const r = sha256Concat(kp.skPrf, optRand, dom2, msg).subarray(0, SPHINCS_N);
  const digest = sphincsHmsg(r, kp.publicKey, msg);
  const leafIdx = digest[18];

  const hdr = makeHdr(kp.pkSeed);
  const { forsSig, forsPk } = forsSignAndPk(hdr, kp.skSeed, leafIdx, digest);

  const wotsSig = wotsSignDigest(hdr, kp.skSeed, leafIdx, forsPk);
  const authPath = extractAuthPath(kp.htLevels, leafIdx, SLH_DSA_Q64_H);

  const sig = new Uint8Array(SLH_DSA_Q64_SIG_SIZE);
  sig.set(r, 0);
  sig.set(forsSig, SPHINCS_N);
  sig.set(wotsSig, SPHINCS_N + SLH_DSA_Q64_FORS_SIG_BYTES);
  sig.set(authPath, SPHINCS_N + SLH_DSA_Q64_FORS_SIG_BYTES + WOTS_SIG_BYTES);
  return sig;
}

export function sphincsQ64Verify(
  publicKey: Uint8Array,
  sig: Uint8Array,
  msg: Uint8Array
): boolean {
  if (publicKey.length !== 32 || sig.length !== SLH_DSA_Q64_SIG_SIZE) return false;
  const pkSeed = publicKey.subarray(0, 16);
  const pkRoot = publicKey.subarray(16, 32);
  const r = sig.subarray(0, 16);
  const digest = sphincsHmsg(r, publicKey, msg);
  const leafIdx = digest[18];

  const hdr = makeHdr(pkSeed);
  const roots = new Uint8Array(SLH_DSA_Q64_K * SPHINCS_N);
  const forsBase = SPHINCS_N;
  for (let t = 0; t < SLH_DSA_Q64_K; t++) {
    const idx = extractForsIdx13(digest, t * SLH_DSA_Q64_A);
    const startIdx = (t << SLH_DSA_Q64_A) + idx;
    const treeOff = forsBase + t * SLH_DSA_Q64_FORS_TREE_BYTES;
    const skVal = sig.subarray(treeOff, treeOff + SPHINCS_N);
    const authPath = sig.subarray(treeOff + SPHINCS_N, treeOff + SLH_DSA_Q64_FORS_TREE_BYTES);

    setAdrsTypeAndClear(hdr, ADRS_FORS_TREE);
    setU32BE(hdr, 74, leafIdx);
    setU32BE(hdr, 78, 0);
    setU32BE(hdr, 82, startIdx);
    const leaf = tweakHash(hdr, skVal);
    const treeRoot = walkMerklePath(hdr, leaf, authPath, startIdx, idx, SLH_DSA_Q64_A);
    roots.set(treeRoot, t * SPHINCS_N);
  }
  setAdrsTypeAndClear(hdr, ADRS_FORS_ROOTS);
  setU32BE(hdr, 74, leafIdx);
  const forsPk = tweakHash(hdr, roots);

  const htBase = SPHINCS_N + SLH_DSA_Q64_FORS_SIG_BYTES;
  const wotsPk = wotsPkFromSig(hdr, sig.subarray(htBase, htBase + WOTS_SIG_BYTES), leafIdx, forsPk);
  setAdrsTypeAndClear(hdr, ADRS_TREE);
  const root = walkMerklePath(
    hdr,
    wotsPk,
    sig.subarray(htBase + WOTS_SIG_BYTES, htBase + SLH_DSA_Q64_HT_SIG_BYTES),
    leafIdx,
    leafIdx,
    SLH_DSA_Q64_H
  );
  return bytesEqual(root, pkRoot);
}

// ---------------------------------------------------------------------------
// Solana SphincsRegistry Domain Messages, Instruction Builders & Decoders
// ---------------------------------------------------------------------------

function writeU32LE(buf: Uint8Array, off: number, val: number): void {
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  dv.setUint32(off, val >>> 0, true);
}

function writeU64LE(buf: Uint8Array, off: number, val: bigint): void {
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  dv.setBigUint64(off, val, true);
}

function assert32(name: string, b: Uint8Array): void {
  if (b.length !== 32) throw new Error(`${name} must be 32 bytes (got ${b.length})`);
}

/** 149 B domain message for 0x01 SpendXmss or 0x06/0x07 RecoverTransfer. */
export function buildSphincsTransferMessage(
  domTag: typeof DOM_SPEND_XMSS | typeof DOM_RECOVER_TRANSFER,
  programId: Uint8Array,
  registry: Uint8Array,
  epoch: number,
  nonce: bigint,
  amount: bigint,
  vault: Uint8Array,
  dest: Uint8Array
): Uint8Array {
  assert32("programId", programId);
  assert32("registry", registry);
  assert32("vault", vault);
  assert32("dest", dest);
  const buf = new Uint8Array(149);
  buf[0] = domTag;
  buf.set(programId, 1);
  buf.set(registry, 33);
  writeU32LE(buf, 65, epoch);
  writeU64LE(buf, 69, nonce);
  writeU64LE(buf, 77, amount);
  buf.set(vault, 85);
  buf.set(dest, 117);
  return buf;
}

/** 113 B domain message for 0x02 RotateByLeaf. */
export function buildLeafRotateMessage(
  programId: Uint8Array,
  registry: Uint8Array,
  epoch: number,
  spendNonce: bigint,
  newHeight: SpendHeight,
  newSpendPk: Uint8Array
): Uint8Array {
  assert32("programId", programId);
  assert32("registry", registry);
  assert32("newSpendPk", newSpendPk);
  const buf = new Uint8Array(113);
  buf[0] = DOM_ROTATE_BY_LEAF;
  buf.set(programId, 1);
  buf.set(registry, 33);
  writeU32LE(buf, 65, epoch);
  writeU64LE(buf, 69, spendNonce);
  writeU32LE(buf, 77, newHeight);
  buf.set(newSpendPk, 81);
  return buf;
}

/** 145 B domain message for 0x04/0x05 RotateByRecovery. */
export function buildRecoveryRotateMessage(
  programId: Uint8Array,
  registry: Uint8Array,
  epoch: number,
  recoveryNonce: bigint,
  newHeight: SpendHeight,
  newSpendPk: Uint8Array,
  newAuthority: Uint8Array
): Uint8Array {
  assert32("programId", programId);
  assert32("registry", registry);
  assert32("newSpendPk", newSpendPk);
  assert32("newAuthority", newAuthority);
  const buf = new Uint8Array(145);
  buf[0] = DOM_ROTATE_BY_RECOVERY;
  buf.set(programId, 1);
  buf.set(registry, 33);
  writeU32LE(buf, 65, epoch);
  writeU64LE(buf, 69, recoveryNonce);
  writeU32LE(buf, 77, newHeight);
  buf.set(newSpendPk, 81);
  buf.set(newAuthority, 113);
  return buf;
}

/** 0x00 Register (69 B): tag(1) + spendHeight(4) + spendPk(32) + recoveryPk(32). */
export function encodeRegisterSphincsIx(
  spendHeight: SpendHeight,
  spendPk: Uint8Array,
  recoveryPk: Uint8Array
): Uint8Array {
  assert32("spendPk", spendPk);
  assert32("recoveryPk", recoveryPk);
  const data = new Uint8Array(69);
  data[0] = 0x00;
  writeU32LE(data, 1, spendHeight);
  data.set(spendPk, 5);
  data.set(recoveryPk, 37);
  return data;
}

/** 0x01 SpendXmss (9 + sigLen B): tag(1) + amount(8) + xmssSig. */
export function encodeSpendXmssIx(amount: bigint, xmssSig: Uint8Array): Uint8Array {
  const data = new Uint8Array(9 + xmssSig.length);
  data[0] = 0x01;
  writeU64LE(data, 1, amount);
  data.set(xmssSig, 9);
  return data;
}

/** 0x02 RotateByLeaf (37 + sigLen B): tag(1) + newHeight(4) + newSpendPk(32) + xmssSig. */
export function encodeRotateByLeafIx(
  newHeight: SpendHeight,
  newSpendPk: Uint8Array,
  xmssSig: Uint8Array
): Uint8Array {
  assert32("newSpendPk", newSpendPk);
  const data = new Uint8Array(37 + xmssSig.length);
  data[0] = 0x02;
  writeU32LE(data, 1, newHeight);
  data.set(newSpendPk, 5);
  data.set(xmssSig, 37);
  return data;
}

/** 0x03 StageSig (5 + chunkLen B): tag(1) + offset(4) + chunk. */
export function encodeStageSigIx(offset: number, chunk: Uint8Array): Uint8Array {
  const data = new Uint8Array(5 + chunk.length);
  data[0] = 0x03;
  writeU32LE(data, 1, offset);
  data.set(chunk, 5);
  return data;
}

/** Split a 3,168 B SLH-DSA-128-q64 signature into contiguous StageSig instruction payloads. */
export function buildStageSigChunks(sig: Uint8Array, maxChunkBytes = 900): Uint8Array[] {
  if (sig.length !== SLH_DSA_Q64_SIG_SIZE) {
    throw new Error(`Expected ${SLH_DSA_Q64_SIG_SIZE} B signature, got ${sig.length}`);
  }
  const ixs: Uint8Array[] = [];
  for (let off = 0; off < sig.length; off += maxChunkBytes) {
    const end = Math.min(off + maxChunkBytes, sig.length);
    ixs.push(encodeStageSigIx(off, sig.subarray(off, end)));
  }
  return ixs;
}

/** 0x04 RotateByRecoveryStaged (69 B). */
export function encodeRotateByRecoveryStagedIx(
  newHeight: SpendHeight,
  newSpendPk: Uint8Array,
  newAuthority: Uint8Array
): Uint8Array {
  assert32("newSpendPk", newSpendPk);
  assert32("newAuthority", newAuthority);
  const data = new Uint8Array(69);
  data[0] = 0x04;
  writeU32LE(data, 1, newHeight);
  data.set(newSpendPk, 5);
  data.set(newAuthority, 37);
  return data;
}

/** 0x05 RotateByRecoveryDirect (3,237 B, single Solana v1 TX). */
export function encodeRotateByRecoveryDirectIx(
  newHeight: SpendHeight,
  newSpendPk: Uint8Array,
  newAuthority: Uint8Array,
  sphincsSig: Uint8Array
): Uint8Array {
  assert32("newSpendPk", newSpendPk);
  assert32("newAuthority", newAuthority);
  if (sphincsSig.length !== SLH_DSA_Q64_SIG_SIZE) {
    throw new Error(`Expected ${SLH_DSA_Q64_SIG_SIZE} B signature`);
  }
  const data = new Uint8Array(69 + SLH_DSA_Q64_SIG_SIZE);
  data[0] = 0x05;
  writeU32LE(data, 1, newHeight);
  data.set(newSpendPk, 5);
  data.set(newAuthority, 37);
  data.set(sphincsSig, 69);
  return data;
}

/** 0x06 RecoverTransferStaged (9 B). */
export function encodeRecoverTransferStagedIx(amount: bigint): Uint8Array {
  const data = new Uint8Array(9);
  data[0] = 0x06;
  writeU64LE(data, 1, amount);
  return data;
}

/** 0x07 RecoverTransferDirect (3,177 B, single Solana v1 TX). */
export function encodeRecoverTransferDirectIx(amount: bigint, sphincsSig: Uint8Array): Uint8Array {
  if (sphincsSig.length !== SLH_DSA_Q64_SIG_SIZE) {
    throw new Error(`Expected ${SLH_DSA_Q64_SIG_SIZE} B signature`);
  }
  const data = new Uint8Array(9 + SLH_DSA_Q64_SIG_SIZE);
  data[0] = 0x07;
  writeU64LE(data, 1, amount);
  data.set(sphincsSig, 9);
  return data;
}

export interface DecodedSphincsRegistry {
  magic: number;
  authority: Uint8Array;
  spendPk: Uint8Array;
  spendNonce: bigint;
  spendHeight: number;
  epoch: number;
  recoveryPk: Uint8Array;
  recoveryNonce: bigint;
  boundVault: Uint8Array;
}

export function decodeSphincsRegistry(data: Uint8Array): DecodedSphincsRegistry {
  if (data.length !== SPHINCS_REGISTRY_DATA_SIZE) {
    throw new Error(`Expected ${SPHINCS_REGISTRY_DATA_SIZE} B registry data, got ${data.length}`);
  }
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  return {
    magic: dv.getUint32(0, true),
    authority: data.slice(4, 36),
    spendPk: data.slice(36, 68),
    spendNonce: dv.getBigUint64(68, true),
    spendHeight: dv.getUint32(76, true),
    epoch: dv.getUint32(80, true),
    recoveryPk: data.slice(84, 116),
    recoveryNonce: dv.getBigUint64(116, true),
    boundVault: data.slice(124, 156),
  };
}
