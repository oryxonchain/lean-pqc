import { keccak256 } from "./keccak";

/**
 * Lamport one-time signature scheme.
 * 
 * Key generation: 2 * 256 random 32-byte values
 * Signing: for each bit of hash(msg), reveal zero-chain or one-chain element
 * Verification: hash each revealed element, compare against public key
 * 
 * Security: 256-bit classical, 128-bit quantum (Grover's bound)
 * Signature size: 256 * 32 = 8,192 bytes
 * Public key size: 512 * 32 = 16,384 bytes
 */

export interface LamportPrivateKey {
  zero: Uint8Array[]; // 256 entries, each 32 bytes
  one: Uint8Array[];  // 256 entries, each 32 bytes
}

export interface LamportPublicKey {
  zero: Uint8Array[]; // 256 entries, each 32 bytes (hashes)
  one: Uint8Array[];  // 256 entries, each 32 bytes (hashes)
}

export interface LamportSignature {
  elements: Uint8Array[]; // 256 entries, each 32 bytes
}

/** Extract bit i from a byte array (bit 0 = LSB of byte 0). */
function getBit(hash: Uint8Array, i: number): boolean {
  const byteIdx = Math.floor(i / 8);
  const bitIdx = i % 8;
  return ((hash[byteIdx] >> bitIdx) & 1) === 1;
}

/**
 * Generate a Lamport private key from cryptographically secure randomness.
 * IMPORTANT: each key must be used for exactly ONE signature.
 */
export function generatePrivateKey(): LamportPrivateKey {
  const zero: Uint8Array[] = [];
  const one: Uint8Array[] = [];
  for (let i = 0; i < 256; i++) {
    const z = new Uint8Array(32);
    const o = new Uint8Array(32);
    crypto.getRandomValues(z);
    crypto.getRandomValues(o);
    zero.push(z);
    one.push(o);
  }
  return { zero, one };
}

/**
 * Generate a deterministic private key from a seed (for testing only).
 * NOT for production use.
 */
export function generatePrivateKeyFromSeed(seed: Uint8Array): LamportPrivateKey {
  const zero: Uint8Array[] = [];
  const one: Uint8Array[] = [];
  for (let i = 0; i < 256; i++) {
    const zInput = new Uint8Array([0, ...seed, i & 0xff]);
    const oInput = new Uint8Array([1, ...seed, i & 0xff]);
    zero.push(keccak256(zInput));
    one.push(keccak256(oInput));
  }
  return { zero, one };
}

/** Derive the public key by hashing each private key element. */
export function derivePublicKey(sk: LamportPrivateKey): LamportPublicKey {
  return {
    zero: sk.zero.map((e) => keccak256(e)),
    one: sk.one.map((e) => keccak256(e)),
  };
}

/** Sign a message. The private key MUST NOT be reused after this. */
export function sign(sk: LamportPrivateKey, msg: Uint8Array): LamportSignature {
  const msgHash = keccak256(msg);
  const elements: Uint8Array[] = [];
  for (let i = 0; i < 256; i++) {
    elements.push(getBit(msgHash, i) ? sk.one[i] : sk.zero[i]);
  }
  return { elements };
}

/** Verify a Lamport signature against a public key and message. */
export function verify(
  pk: LamportPublicKey,
  sig: LamportSignature,
  msg: Uint8Array
): boolean {
  const msgHash = keccak256(msg);
  for (let i = 0; i < 256; i++) {
    const sigElem = sig.elements[i];
    const pkElem = getBit(msgHash, i) ? pk.one[i] : pk.zero[i];
    const hash = keccak256(sigElem);
    if (!arraysEqual(hash, pkElem)) return false;
  }
  return true;
}

/** Serialize a Lamport signature to bytes (256 * 32 = 8192 bytes). */
export function serializeSignature(sig: LamportSignature): Uint8Array {
  const result = new Uint8Array(256 * 32);
  for (let i = 0; i < 256; i++) {
    result.set(sig.elements[i], i * 32);
  }
  return result;
}

/** Deserialize a Lamport signature from bytes. */
export function deserializeSignature(data: Uint8Array): LamportSignature {
  const elements: Uint8Array[] = [];
  for (let i = 0; i < 256; i++) {
    elements.push(data.slice(i * 32, (i + 1) * 32));
  }
  return { elements };
}

/** Serialize a public key to bytes (512 * 32 = 16384 bytes). */
export function serializePublicKey(pk: LamportPublicKey): Uint8Array {
  const result = new Uint8Array(512 * 32);
  for (let i = 0; i < 256; i++) {
    result.set(pk.zero[i], i * 32);
    result.set(pk.one[i], (256 + i) * 32);
  }
  return result;
}

function arraysEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}
