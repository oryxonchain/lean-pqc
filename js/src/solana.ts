import { keccak256 } from "./keccak";
import { createHash } from "crypto";

/**
 * Solana transaction builders for PQ signature verification.
 *
 * Supports:
 *   1. FalconRegistry (v0.9.0, two-way bound registry <-> vault):
 *      - Registry account: 1100 bytes (FALN + authority + preparedPk + nonce + boundVault)
 *      - Vault account:    36 bytes   (VALT + boundRegistry)
 *      - Register (0x00): tag(1) + preparedPk(1024) = 1025 bytes (init-only on both accounts)
 *      - Verify (0x01):   tag(1) + amount(8) + salt(40) + s1Coeff(1024) = 1073 B (strict FIPS 206 v1)
 *      - VerifyCompressed (0x02): tag(1) + amount(8) + compressedSig (~675 B, strict FIPS 206 legacy & v1)
 *      - VerifySolFalcon (0x03): tag(1) + amount(8) + salt(40) + s1Coeff(1024) = 1073 B (Solana-native Keccak256-CTR XOF, <100k CU)
 *      - VerifySolFalconCompressed (0x04): tag(1) + amount(8) + compressedSig (~675 B, Keccak256-CTR XOF + Golomb-Rice)
 *        Signed message (computed on-chain, 144 bytes):
 *        progId(32) || registry(32) || nonce(8) || amount(8) || vault(32) || dest(32)
 *   2. PqcVault / PqcVaultSha256 (Lamport reference vaults):
 *      - Layout: amount(8) + 256*sig(32) + 256*pkZero(32) + 256*pkOne(32) = 24584 bytes
 *      - PK commitment: iterative hash chain over pkZero[0..255] || pkOne[0..255]
 */

export type HashFunction = "keccak256" | "sha256";

function sha256(data: Uint8Array): Uint8Array {
  const h = createHash("sha256");
  h.update(data);
  return new Uint8Array(h.digest());
}

function hashWith(fn: HashFunction, data: Uint8Array): Uint8Array {
  return fn === "sha256" ? sha256(data) : keccak256(data);
}

/**
 * Lamport private key for on-chain reference vault use.
 * Each key must be used for exactly ONE signature.
 */
export interface LamportOnChainKey {
  zero: Uint8Array[]; // 256 entries, each 32 bytes
  one: Uint8Array[];  // 256 entries, each 32 bytes
  pkZero: Uint8Array[]; // hashed zero elements
  pkOne: Uint8Array[];  // hashed one elements
  hashFn: HashFunction;
}

/**
 * Generate a Lamport keypair for reference vault verification.
 */
export function generateOnChainKey(hashFn: HashFunction = "sha256"): LamportOnChainKey {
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
  return {
    zero,
    one,
    pkZero: zero.map((e) => hashWith(hashFn, e)),
    pkOne: one.map((e) => hashWith(hashFn, e)),
    hashFn,
  };
}

/**
 * Compute the 32-byte PK commitment matching PqcVault / PqcVaultSha256 on-chain:
 * Iterative hash chain over all 512 PK elements (pkZero[0..255], then pkOne[0..255]):
 *   acc = H(pk[0])
 *   acc = H(acc || pk[i]) for i = 1..511
 */
export function publicKeyHash(key: LamportOnChainKey): Uint8Array {
  const allPks = [...key.pkZero, ...key.pkOne];
  let acc = hashWith(key.hashFn, allPks[0]);
  const pair = new Uint8Array(64);
  for (let i = 1; i < allPks.length; i++) {
    pair.set(acc, 0);
    pair.set(allPks[i], 32);
    acc = hashWith(key.hashFn, pair);
  }
  return acc;
}

function getBit(hash: Uint8Array, i: number): boolean {
  return ((hash[Math.floor(i / 8)] >> (i % 8)) & 1) === 1;
}

/**
 * Build the instruction data for a Lamport reference vault withdrawal.
 * On-chain message hash: H(programId(32) || vault(32) || nonce(8) || amount(8) || dest(32))
 *
 * Layout: amount(8) + 256 * sig(32) + 256 * pkZero(32) + 256 * pkOne(32) = 24584 bytes
 */
export function buildWithdrawInstruction(
  key: LamportOnChainKey,
  amount: bigint,
  nonce: bigint,
  destPubkey: Uint8Array,
  programId: Uint8Array = new Uint8Array(32),
  vaultPubkey: Uint8Array = new Uint8Array(32)
): Uint8Array {
  const hash = key.hashFn === "sha256" ? sha256 : keccak256;

  const msgBuf = new Uint8Array(32 + 32 + 8 + 8 + 32);
  const view = new DataView(msgBuf.buffer);
  msgBuf.set(programId, 0);
  msgBuf.set(vaultPubkey, 32);
  view.setBigUint64(64, nonce, true);
  view.setBigUint64(72, amount, true);
  msgBuf.set(destPubkey, 80);
  const msgHash = hash(msgBuf);

  const ixData = new Uint8Array(8 + 256 * 32 + 512 * 32);
  const ixView = new DataView(ixData.buffer);
  ixView.setBigUint64(0, amount, true);

  for (let i = 0; i < 256; i++) {
    const sigElem = getBit(msgHash, i) ? key.one[i] : key.zero[i];
    ixData.set(sigElem, 8 + i * 32);
  }
  const pkZeroBase = 8 + 256 * 32;
  const pkOneBase = pkZeroBase + 256 * 32;
  for (let i = 0; i < 256; i++) {
    ixData.set(key.pkZero[i], pkZeroBase + i * 32);
    ixData.set(key.pkOne[i], pkOneBase + i * 32);
  }

  return ixData;
}

/**
 * Build the exact 144-byte domain-separated message signed for FalconRegistry verify:
 *   progId(32) || registry(32) || nonce(8 LE) || amount(8 LE) || vault(32) || dest(32)
 */
export function buildRegistryMessage(params: {
  programId: Uint8Array;
  registry: Uint8Array;
  nonce: bigint;
  amount: bigint;
  vault: Uint8Array;
  dest: Uint8Array;
}): Uint8Array {
  if (params.programId.length !== 32) throw new Error("programId must be 32 bytes");
  if (params.registry.length !== 32) throw new Error("registry must be 32 bytes");
  if (params.vault.length !== 32) throw new Error("vault must be 32 bytes");
  if (params.dest.length !== 32) throw new Error("dest must be 32 bytes");

  const msg = new Uint8Array(144);
  const view = new DataView(msg.buffer);
  msg.set(params.programId, 0);
  msg.set(params.registry, 32);
  view.setBigUint64(64, params.nonce, true);
  view.setBigUint64(72, params.amount, true);
  msg.set(params.vault, 80);
  msg.set(params.dest, 112);
  return msg;
}

/**
 * Build instruction data for FalconRegistry register instruction (init-only).
 * Stores a prepared Falcon-512 public key (NTT(h) * N_INV mod q) in a registry account.
 *
 * Layout: 1 byte (0x00 tag) + 1024 bytes (prepared PK, 512 x u16 LE, each < 12289)
 */
export function buildRegistryRegisterInstruction(preparedPkBytes: Uint8Array): Uint8Array {
  if (preparedPkBytes.length !== 1024) {
    throw new Error(`Prepared PK must be 1024 bytes, got ${preparedPkBytes.length}`);
  }
  const ix = new Uint8Array(1 + 1024);
  ix[0] = 0x00;
  ix.set(preparedPkBytes, 1);
  return ix;
}

/**
 * Build FalconRegistry verify instruction data.
 *
 * Layout: tag(1) + amount(8) + salt(40) + s1Coeff(1024) = 1073 bytes
 *
 * s1CoeffBytes must be 512 coefficients in coefficient form (each in [0, 12288], u16 LE).
 * Use serializeS1Coeff() from falcon-ntt.ts.
 *
 * The signed message is computed on-chain as:
 *   progId(32) || registry(32) || nonce(8) || amount(8) || vault(32) || dest(32) = 144 bytes
 */
export function buildRegistryVerifyInstruction(
  amount: bigint,
  salt: Uint8Array,
  s1CoeffBytes: Uint8Array
): Uint8Array {
  if (salt.length !== 40) {
    throw new Error(`Salt must be 40 bytes, got ${salt.length}`);
  }
  if (s1CoeffBytes.length !== 1024) {
    throw new Error(`s1 coefficients must be 1024 bytes, got ${s1CoeffBytes.length}`);
  }
  const ix = new Uint8Array(1073);
  const view = new DataView(ix.buffer);
  ix[0] = 0x01;
  view.setBigUint64(1, amount, true);
  ix.set(salt, 9);
  ix.set(s1CoeffBytes, 49);
  return ix;
}

/**
 * Build FalconRegistry verifyCompressed instruction data (0x02, FIPS 206 Golomb-Rice).
 *
 * Layout: tag(1 = 0x02) + amount(8 LE) + compressedSig(header 0x39 + salt 40 B + compressed s1)
 * Typical total length: ~675 bytes (fits both legacy 1,232 B and Solana v1 4,096 B TXs).
 */
export function buildRegistryVerifyCompressedInstruction(
  amount: bigint,
  compressedSig: Uint8Array
): Uint8Array {
  if (compressedSig.length < 42 || compressedSig.length > 1065) {
    throw new Error(`Compressed Falcon-512 sig must be 42..1065 bytes, got ${compressedSig.length}`);
  }
  if (compressedSig[0] !== 0x39) {
    throw new Error(`Invalid Falcon-512 compressed header: expected 0x39, got 0x${compressedSig[0].toString(16)}`);
  }
  const ix = new Uint8Array(1 + 8 + compressedSig.length);
  const view = new DataView(ix.buffer);
  ix[0] = 0x02;
  view.setBigUint64(1, amount, true);
  ix.set(compressedSig, 9);
  return ix;
}

/**
 * Compute Solana-native SolFalcon `hashToPoint` (Keccak256-CTR XOF matching `sol_keccak256`):
 *   seed = Keccak256(salt(40) || msg)
 *   blk[ctr] = Keccak256(seed || ctr_u16_le) -> 16 big-endian u16 candidates, accept < 61445 mod 12289.
 */
export function hashToPointKeccakCtr(salt: Uint8Array, msg: Uint8Array): number[] {
  if (salt.length !== 40) throw new Error(`Salt must be 40 bytes, got ${salt.length}`);
  const combined = new Uint8Array(salt.length + msg.length);
  combined.set(salt, 0);
  combined.set(msg, salt.length);
  const seed = keccak256(combined);
  const ctrBuf = new Uint8Array(34);
  ctrBuf.set(seed, 0);
  const out: number[] = [];
  for (let ctr = 0; ctr < 64 && out.length < 512; ctr++) {
    ctrBuf[32] = ctr & 0xff;
    ctrBuf[33] = (ctr >> 8) & 0xff;
    const blk = keccak256(ctrBuf);
    for (let i = 0; i < 32 && out.length < 512; i += 2) {
      const t = (blk[i] << 8) | blk[i + 1];
      if (t < 61445) out.push(t % 12289);
    }
  }
  if (out.length !== 512) throw new Error("Keccak-CTR hashToPoint exhausted 64 blocks");
  return out;
}

/**
 * Build FalconRegistry VerifySolFalcon instruction data (0x03, Solana-native Keccak256-CTR XOF, < 100k CU).
 * Layout: tag(1 = 0x03) + amount(8 LE) + salt(40) + s1Coeff(1024) = 1073 bytes.
 */
export function buildRegistryVerifySolFalconInstruction(
  amount: bigint,
  salt: Uint8Array,
  s1CoeffBytes: Uint8Array
): Uint8Array {
  const ix = buildRegistryVerifyInstruction(amount, salt, s1CoeffBytes);
  ix[0] = 0x03;
  return ix;
}

/**
 * Build FalconRegistry VerifySolFalconCompressed instruction data (0x04, Keccak256-CTR XOF + FIPS 206 Golomb-Rice).
 * Layout: tag(1 = 0x04) + amount(8 LE) + compressedSig(header 0x39 + salt 40 B + compS1).
 */
export function buildRegistryVerifySolFalconCompressedInstruction(
  amount: bigint,
  compressedSig: Uint8Array
): Uint8Array {
  const ix = buildRegistryVerifyCompressedInstruction(amount, compressedSig);
  ix[0] = 0x04;
  return ix;
}

/**
 * Build a TransactionInstruction-compatible object for FalconRegistry register (v0.8.0).
 * Atomically binds registry (1100 B, magic == 0) and vault (36 B, magic == 0) two-way.
 */
export function buildRegistryRegisterIx(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  registryPda: Uint8Array;
  vault: Uint8Array;
  preparedPkBytes: Uint8Array;
  dummyAccount?: Uint8Array;
}): {
  programId: Uint8Array;
  keys: { pubkey: Uint8Array; isSigner: boolean; isWritable: boolean }[];
  data: Uint8Array;
} {
  const dummy = new Uint8Array(32);
  return {
    programId: params.programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: false },
      { pubkey: params.registryPda, isSigner: false, isWritable: true },
      { pubkey: params.vault, isSigner: false, isWritable: true },
      { pubkey: params.dummyAccount || dummy, isSigner: false, isWritable: false },
    ],
    data: buildRegistryRegisterInstruction(params.preparedPkBytes),
  };
}

/**
 * Build a TransactionInstruction-compatible object for FalconRegistry verifyCompressed (0x02).
 * Accepts a standard FIPS 206 compressed Falcon-512 signature (0x39 || salt(40) || compS1).
 */
export function buildRegistryVerifyCompressedIx(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  registryPda: Uint8Array;
  vault: Uint8Array;
  dest: Uint8Array;
  amount: bigint;
  compressedSig: Uint8Array;
}): {
  programId: Uint8Array;
  keys: { pubkey: Uint8Array; isSigner: boolean; isWritable: boolean }[];
  data: Uint8Array;
} {
  return {
    programId: params.programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: false },
      { pubkey: params.registryPda, isSigner: false, isWritable: true },
      { pubkey: params.vault, isSigner: false, isWritable: true },
      { pubkey: params.dest, isSigner: false, isWritable: true },
    ],
    data: buildRegistryVerifyCompressedInstruction(params.amount, params.compressedSig),
  };
}

/**
 * Build a TransactionInstruction-compatible object for FalconRegistry verifySolFalcon (0x03, < 100k CU).
 */
export function buildRegistryVerifySolFalconIx(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  registryPda: Uint8Array;
  vault: Uint8Array;
  dest: Uint8Array;
  amount: bigint;
  salt: Uint8Array;
  s1CoeffBytes: Uint8Array;
}): {
  programId: Uint8Array;
  keys: { pubkey: Uint8Array; isSigner: boolean; isWritable: boolean }[];
  data: Uint8Array;
} {
  return {
    programId: params.programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: false },
      { pubkey: params.registryPda, isSigner: false, isWritable: true },
      { pubkey: params.vault, isSigner: false, isWritable: true },
      { pubkey: params.dest, isSigner: false, isWritable: true },
    ],
    data: buildRegistryVerifySolFalconInstruction(params.amount, params.salt, params.s1CoeffBytes),
  };
}

/**
 * Build a TransactionInstruction-compatible object for FalconRegistry verifySolFalconCompressed (0x04).
 */
export function buildRegistryVerifySolFalconCompressedIx(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  registryPda: Uint8Array;
  vault: Uint8Array;
  dest: Uint8Array;
  amount: bigint;
  compressedSig: Uint8Array;
}): {
  programId: Uint8Array;
  keys: { pubkey: Uint8Array; isSigner: boolean; isWritable: boolean }[];
  data: Uint8Array;
} {
  return {
    programId: params.programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: false },
      { pubkey: params.registryPda, isSigner: false, isWritable: true },
      { pubkey: params.vault, isSigner: false, isWritable: true },
      { pubkey: params.dest, isSigner: false, isWritable: true },
    ],
    data: buildRegistryVerifySolFalconCompressedInstruction(params.amount, params.compressedSig),
  };
}

/**
 * Build a TransactionInstruction-compatible object for FalconRegistry verify+transfer.
 * s1CoeffBytes: 1024 bytes, coefficient-form s1 from serializeS1Coeff().
 */
export function buildRegistryVerifyIx(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  registryPda: Uint8Array;
  vault: Uint8Array;
  dest: Uint8Array;
  amount: bigint;
  salt: Uint8Array;
  s1CoeffBytes: Uint8Array;
}): {
  programId: Uint8Array;
  keys: { pubkey: Uint8Array; isSigner: boolean; isWritable: boolean }[];
  data: Uint8Array;
} {
  return {
    programId: params.programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: false },
      { pubkey: params.registryPda, isSigner: false, isWritable: true },
      { pubkey: params.vault, isSigner: false, isWritable: true },
      { pubkey: params.dest, isSigner: false, isWritable: true },
    ],
    data: buildRegistryVerifyInstruction(params.amount, params.salt, params.s1CoeffBytes),
  };
}

/**
 * Build a TransactionInstruction-compatible object for Lamport reference vault withdrawal.
 */
export function buildPqVerifyInstruction(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  vault: Uint8Array;
  dest: Uint8Array;
  key: LamportOnChainKey;
  amount: bigint;
  nonce: bigint;
}): {
  programId: Uint8Array;
  keys: { pubkey: Uint8Array; isSigner: boolean; isWritable: boolean }[];
  data: Uint8Array;
} {
  return {
    programId: params.programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: false },
      { pubkey: params.vault, isSigner: false, isWritable: true },
      { pubkey: params.dest, isSigner: false, isWritable: true },
    ],
    data: buildWithdrawInstruction(
      params.key,
      params.amount,
      params.nonce,
      params.dest,
      params.programId,
      params.vault
    ),
  };
}

/** Mainnet program ID for the Falcon Key Registry. */
export const FALCON_REGISTRY_PROGRAM_ID = "7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp";
/** Registry account size in bytes (v0.8.0: FALN + authority + preparedPk + nonce + boundVault). */
export const FALCON_REGISTRY_DATA_SIZE = 1100;
/** Bound vault account size in bytes (v0.8.0: VALT + boundRegistry). */
export const FALCON_VAULT_DATA_SIZE = 36;
