import { keccak256 } from "./keccak";

/**
 * WOTS+ (Winternitz One-Time Signature Plus) with w=16.
 * 
 * 3.8x smaller signatures than Lamport (2,144 vs 8,192 bytes).
 * Same quantum security level.
 * 
 * Parameters:
 *   w = 16 (4-bit chunks)
 *   msgChunks = 64
 *   csumChunks = 3
 *   totalChains = 67
 *   Signature: 67 * 32 = 2,144 bytes
 */

const W = 16;
const LOG_W = 4;
const MSG_CHUNKS = 64;
const CSUM_CHUNKS = 3;
const TOTAL_CHAINS = MSG_CHUNKS + CSUM_CHUNKS; // 67

export interface WotsPrivateKey {
  chains: Uint8Array[]; // 67 entries, each 32 bytes
}

export interface WotsPublicKey {
  chains: Uint8Array[]; // 67 entries, each 32 bytes
}

export interface WotsSignature {
  chains: Uint8Array[]; // 67 entries, each 32 bytes
}

/** Iterate keccak256 n times. */
function hashIter(x: Uint8Array, n: number): Uint8Array {
  let result = x;
  for (let i = 0; i < n; i++) {
    result = keccak256(result);
  }
  return result;
}

/** Extract a 4-bit chunk from a byte array. */
function getChunk(data: Uint8Array, chunkIdx: number): number {
  const byteIdx = Math.floor(chunkIdx / 2);
  const nibbleHigh = chunkIdx % 2 === 1;
  const b = data[byteIdx] || 0;
  return nibbleHigh ? (b >> 4) & 0xf : b & 0xf;
}

/** Compute checksum over message chunks. */
function computeChecksum(msgHash: Uint8Array): number {
  let sum = 0;
  for (let i = 0; i < MSG_CHUNKS; i++) {
    sum += W - 1 - getChunk(msgHash, i);
  }
  return sum;
}

/** Get all chunk values: 64 message + 3 checksum = 67. */
function allChunks(msgHash: Uint8Array): number[] {
  const chunks: number[] = [];
  for (let i = 0; i < MSG_CHUNKS; i++) {
    chunks.push(getChunk(msgHash, i));
  }
  const csum = computeChecksum(msgHash);
  chunks.push(csum & 0xf);
  chunks.push((csum >> 4) & 0xf);
  chunks.push((csum >> 8) & 0xf);
  return chunks;
}

/** Generate a WOTS+ private key from randomness. */
export function generatePrivateKey(): WotsPrivateKey {
  const chains: Uint8Array[] = [];
  for (let i = 0; i < TOTAL_CHAINS; i++) {
    const seed = new Uint8Array(32);
    crypto.getRandomValues(seed);
    chains.push(seed);
  }
  return { chains };
}

/** Generate a deterministic WOTS+ private key from seed (testing only). */
export function generatePrivateKeyFromSeed(seed: Uint8Array): WotsPrivateKey {
  const chains: Uint8Array[] = [];
  for (let i = 0; i < TOTAL_CHAINS; i++) {
    chains.push(keccak256(new Uint8Array([...seed, i & 0xff])));
  }
  return { chains };
}

/** Derive public key: hash each seed w-1 times. */
export function derivePublicKey(sk: WotsPrivateKey): WotsPublicKey {
  return {
    chains: sk.chains.map((seed) => hashIter(seed, W - 1)),
  };
}

/** Sign: for each chunk d, hash seed d times. */
export function sign(sk: WotsPrivateKey, msg: Uint8Array): WotsSignature {
  const msgHash = keccak256(msg);
  const chunks = allChunks(msgHash);
  return {
    chains: chunks.map((d, i) => hashIter(sk.chains[i], d)),
  };
}

/** Verify: for each chunk d, hash sig element (w-1-d) more times, compare to pk. */
export function verify(
  pk: WotsPublicKey,
  sig: WotsSignature,
  msg: Uint8Array
): boolean {
  const msgHash = keccak256(msg);
  const chunks = allChunks(msgHash);
  for (let i = 0; i < TOTAL_CHAINS; i++) {
    const d = chunks[i];
    const remaining = W - 1 - d;
    const computed = hashIter(sig.chains[i], remaining);
    if (!arraysEqual(computed, pk.chains[i])) return false;
  }
  return true;
}

/** Serialize signature (67 * 32 = 2144 bytes). */
export function serializeSignature(sig: WotsSignature): Uint8Array {
  const result = new Uint8Array(TOTAL_CHAINS * 32);
  for (let i = 0; i < TOTAL_CHAINS; i++) {
    result.set(sig.chains[i], i * 32);
  }
  return result;
}

/** Deserialize signature. */
export function deserializeSignature(data: Uint8Array): WotsSignature {
  const chains: Uint8Array[] = [];
  for (let i = 0; i < TOTAL_CHAINS; i++) {
    chains.push(data.slice(i * 32, (i + 1) * 32));
  }
  return { chains };
}

function arraysEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}
