import { shake256 } from "js-sha3";

// Falcon-512 parameters
const N = 512;
const Q = 12289;
const BETA_SQ = 34034726; // sig_bound^2

/**
 * Falcon-512 public key: polynomial h with 512 coefficients in Z_q.
 */
export interface FalconPublicKey {
  h: Uint16Array; // 512 coefficients, each in [0, q)
}

/**
 * Falcon-512 signature: 40-byte salt + polynomial s1 with 512 coefficients.
 */
export interface FalconSignature {
  salt: Uint8Array; // 40 bytes
  s1: Uint16Array; // 512 coefficients in [0, q)
}

/**
 * Hash (salt || message) to a polynomial in Z_q[x]/(x^n+1) via SHAKE-256
 * with rejection sampling. Per Falcon reference implementation.
 *
 * Reads 2 bytes big-endian, accepts if < 5*q = 61445, reduces mod q.
 */
export function hashToPoint(salt: Uint8Array, msg: Uint8Array): Uint16Array {
  const input = new Uint8Array(salt.length + msg.length);
  input.set(salt);
  input.set(msg, salt.length);

  const xofOutput = new Uint8Array(
    shake256.create(5120 * 8).update(input).arrayBuffer()
  );

  const coeffs = new Uint16Array(N);
  let pos = 0;
  let count = 0;
  const bound = 5 * Q; // 61445

  while (count < N && pos + 1 < xofOutput.length) {
    // Big-endian uint16
    const t = (xofOutput[pos] << 8) | xofOutput[pos + 1];
    pos += 2;
    if (t < bound) {
      coeffs[count] = t % Q;
      count++;
    }
  }

  return coeffs;
}

/**
 * Schoolbook polynomial multiplication mod (x^n + 1) mod q.
 * For i+j >= n, coefficient wraps with sign flip (negacyclic).
 */
function polyMul(a: Uint16Array, b: Uint16Array): Uint16Array {
  const result = new Int32Array(N); // use Int32 for intermediate accumulation

  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      const prod = a[i] * b[j];
      const idx = i + j;
      if (idx < N) {
        result[idx] = ((result[idx] + prod) % Q + Q) % Q;
      } else {
        const wrapIdx = idx - N;
        result[wrapIdx] = ((result[wrapIdx] - prod % Q) % Q + Q) % Q;
      }
    }
  }

  const out = new Uint16Array(N);
  for (let i = 0; i < N; i++) {
    out[i] = ((result[i] % Q) + Q) % Q;
  }
  return out;
}

/**
 * Subtract two polynomials mod q: a - b.
 */
function polySub(a: Uint16Array, b: Uint16Array): Uint16Array {
  const result = new Uint16Array(N);
  for (let i = 0; i < N; i++) {
    result[i] = (a[i] + Q - b[i]) % Q;
  }
  return result;
}

/**
 * Compute squared L2 norm of a polynomial (centered representation).
 * Coefficients > q/2 are interpreted as negative.
 */
function sqNorm(a: Uint16Array): number {
  let sum = 0;
  const half = Q >> 1;
  for (let i = 0; i < N; i++) {
    const c = a[i];
    const signed = c > half ? c - Q : c;
    sum += signed * signed;
  }
  return sum;
}

/**
 * Verify a Falcon-512 signature.
 *
 * 1. Compute c = HashToPoint(salt || msg) via SHAKE-256
 * 2. Compute s0 = c - s1 * h (mod q, mod x^n+1)
 * 3. Check ||(s0, s1)||^2 <= beta^2
 */
export function verify(
  pk: FalconPublicKey,
  sig: FalconSignature,
  msg: Uint8Array
): boolean {
  const c = hashToPoint(sig.salt, msg);
  const s1h = polyMul(sig.s1, pk.h);
  const s0 = polySub(c, s1h);
  const normSq = sqNorm(s0) + sqNorm(sig.s1);
  return normSq <= BETA_SQ;
}

/**
 * Decode a Falcon-512 public key from raw bytes.
 * PK is 897 bytes: 1 byte header + 896 bytes (512 coefficients, 14 bits each).
 */
export function decodePublicKey(pkBytes: Uint8Array): FalconPublicKey | null {
  if (pkBytes.length !== 897) return null;
  // Header byte should be 0x09 (log2(512) + 1)
  const h = new Uint16Array(N);
  // 14-bit packing, big-endian
  let bitPos = 8; // skip header byte
  for (let i = 0; i < N; i++) {
    let val = 0;
    for (let b = 13; b >= 0; b--) {
      const byteIdx = Math.floor(bitPos / 8);
      const bitIdx = 7 - (bitPos % 8);
      if (byteIdx < pkBytes.length && (pkBytes[byteIdx] >> bitIdx) & 1) {
        val |= 1 << b;
      }
      bitPos++;
    }
    if (val >= Q) return null;
    h[i] = val;
  }
  return { h };
}

/**
 * Decode a Falcon-512 signature from raw bytes (compressed format).
 * This is a simplified decoder. For production, use the full Falcon
 * compressed signature format (variable-length encoding).
 *
 * For now, accepts raw (salt + s1 coefficients) format matching our
 * test vectors where s1 is stored as 512 uint16 values.
 */
export function decodeSignature(
  salt: Uint8Array,
  s1Coeffs: Uint16Array
): FalconSignature {
  return { salt, s1: s1Coeffs };
}
