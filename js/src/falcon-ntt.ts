/**
 * Falcon-512 negacyclic NTT over Z_q[x]/(x^512 + 1), q = 12289.
 *
 * Uses Cooley-Tukey (forward) and Gentleman-Sande (inverse) butterflies
 * with primitive 1024-th root of unity psi = 49 and bit-reversed twiddle
 * factors ZETAS[k] = psi^bitrev9(k) mod q.
 *
 * Matches LeanPqc.Falcon.SvmVerify and blueshift-gg/solana-falcon512.
 * Satisfies: nttInverse(mulNtt(nttForward(a), nttForward(b))) = a * b mod (x^512 + 1).
 */

export const Q = 12289;
export const N = 512;
export const PSI = 49;
export const PSI_INV = 1254;   // 49^-1 mod 12289
export const N_INV = 12265;    // 512^-1 mod 12289

function powMod(base: number, exp: number, mod: number): number {
  let result = 1;
  let b = ((base % mod) + mod) % mod;
  let e = exp;
  while (e > 0) {
    if (e & 1) result = (result * b) % mod;
    b = (b * b) % mod;
    e >>= 1;
  }
  return result;
}

function bitrev9(x: number): number {
  let r = 0;
  let v = x;
  for (let i = 0; i < 9; i++) {
    r = (r << 1) | (v & 1);
    v >>= 1;
  }
  return r;
}

/** Precomputed forward twiddle factors: psi^bitrev9(k) mod q. */
export const ZETAS: number[] = Array.from({ length: N }, (_, k) =>
  powMod(PSI, bitrev9(k), Q)
);

/** Precomputed inverse twiddle factors: psi_inv^bitrev9(k) mod q. */
export const INV_ZETAS: number[] = Array.from({ length: N }, (_, k) =>
  powMod(PSI_INV, bitrev9(k), Q)
);

function normalizeCoeff(c: number): number {
  return ((c % Q) + Q) % Q;
}

/**
 * Forward negacyclic NTT (Cooley-Tukey butterfly, len = 256 down to 1).
 * Input: 512 coefficients in Z_q.
 * Output: 512 NTT-domain coefficients in [0, q-1].
 */
export function nttForward(coeffs: number[]): number[] {
  if (coeffs.length !== N) throw new Error(`Expected ${N} coefficients, got ${coeffs.length}`);
  const r = coeffs.map(normalizeCoeff);
  let k = 1;
  for (let len = 256; len >= 1; len >>= 1) {
    for (let start = 0; start < N; start += 2 * len) {
      const z = ZETAS[k++];
      for (let j = start; j < start + len; j++) {
        const t = (r[j + len] * z) % Q;
        r[j + len] = (r[j] + Q - t) % Q;
        r[j] = (r[j] + t) % Q;
      }
    }
  }
  return r;
}

/**
 * Unscaled inverse negacyclic NTT (Gentleman-Sande butterfly, len = 1 up to 256).
 * Returns N * invNTT(f) mod q. Used when N_INV is pre-folded into the prepared PK.
 */
export function nttInverseUnscaled(coeffs: number[]): number[] {
  if (coeffs.length !== N) throw new Error(`Expected ${N} coefficients, got ${coeffs.length}`);
  const r = coeffs.map(normalizeCoeff);
  for (let len = 1; len <= 256; len <<= 1) {
    const kBase = N / (2 * len);
    let groupIdx = 0;
    for (let start = 0; start < N; start += 2 * len) {
      const z = INV_ZETAS[kBase + groupIdx++];
      for (let j = start; j < start + len; j++) {
        const u = r[j];
        const v = r[j + len];
        r[j] = (u + v) % Q;
        r[j + len] = ((u + Q - v) * z) % Q;
      }
    }
  }
  return r;
}

/**
 * Full inverse negacyclic NTT (Gentleman-Sande butterfly + 1/N scaling).
 * Input: 512 NTT-domain coefficients in Z_q.
 * Output: 512 coefficient-domain values in [0, q-1].
 */
export function nttInverse(coeffs: number[]): number[] {
  const r = nttInverseUnscaled(coeffs);
  for (let i = 0; i < N; i++) {
    r[i] = (r[i] * N_INV) % Q;
  }
  return r;
}

/** Pointwise multiplication in NTT domain. */
export function mulNtt(a: number[], b: number[]): number[] {
  if (a.length !== N || b.length !== N) {
    throw new Error(`Expected ${N} coefficients for both operands`);
  }
  const out = new Array<number>(N);
  for (let i = 0; i < N; i++) {
    out[i] = (normalizeCoeff(a[i]) * normalizeCoeff(b[i])) % Q;
  }
  return out;
}

/**
 * Prepare a Falcon-512 public key for on-chain storage in FalconRegistry.
 * Computes NTT(h) * N_INV mod q so on-chain verification skips the final 1/N scaling loop.
 */
export function preparePubkey(h: number[]): number[] {
  return nttForward(h).map((v) => (v * N_INV) % Q);
}

/**
 * Serialize 512 coefficients (each in [0, q-1]) to 1024 bytes (little-endian u16).
 */
export function serializeCoeffs(coeffs: ArrayLike<number>): Uint8Array {
  if (coeffs.length !== N) throw new Error(`Expected ${N} coefficients, got ${coeffs.length}`);
  const bytes = new Uint8Array(N * 2);
  for (let i = 0; i < N; i++) {
    const v = coeffs[i];
    if (!Number.isInteger(v) || v < 0 || v >= Q) {
      throw new Error(`Coefficient ${i} out of range [0, ${Q - 1}]: ${v}`);
    }
    bytes[i * 2] = v & 0xFF;
    bytes[i * 2 + 1] = (v >> 8) & 0xFF;
  }
  return bytes;
}

/** Serialize prepared PK (512 x u16) to 1024 bytes (little-endian u16). */
export function serializePreparedPk(nttCoeffs: ArrayLike<number>): Uint8Array {
  return serializeCoeffs(nttCoeffs);
}

/**
 * Serialize signature polynomial s1 in coefficient form (1024 bytes, u16 LE).
 * Matches FalconRegistry on-chain verify instruction (which computes fwdNTT on-chain).
 */
export function serializeS1Coeff(s1: ArrayLike<number>): Uint8Array {
  return serializeCoeffs(s1);
}

/**
 * Serialize s1 polynomial in NTT form (1024 bytes, u16 LE).
 * Kept for callers working directly in the NTT domain.
 */
export function serializeS1Ntt(s1: number[]): Uint8Array {
  return serializeCoeffs(nttForward(s1));
}
