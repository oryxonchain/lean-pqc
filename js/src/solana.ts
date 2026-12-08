import { keccak256 } from "./keccak";
import { createHash } from "crypto";

/**
 * Solana transaction builders for PQ signature verification.
 *
 * Builds instruction data matching the PqcVault and PqcVaultSha256
 * on-chain program layouts. Works with @solana/web3.js TransactionInstruction.
 *
 * PqcVault instruction data layout:
 *   Bytes 0..8:    u64 transfer amount (little-endian)
 *   Bytes 8..40:   32-byte message hash
 *   For each of 256 elements:
 *     Bytes 40+i*64 .. 40+i*64+32:  sig element (preimage)
 *     Bytes 40+i*64+32 .. 40+i*64+64: pk element (expected hash)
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
 * Lamport private key for on-chain use.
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
 * Generate a Lamport keypair for on-chain verification.
 * @param hashFn Which hash to use. "sha256" for PqcVaultSha256 (deployable now),
 *               "keccak256" for PqcVault (when sol_keccak256 lands in lean-svm).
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
 * Compute the public key hash for on-chain storage.
 * This 32-byte hash is stored in the vault's account data at bytes 32..64.
 */
export function publicKeyHash(key: LamportOnChainKey): Uint8Array {
  const all = new Uint8Array(512 * 32);
  for (let i = 0; i < 256; i++) {
    all.set(key.pkZero[i], i * 32);
    all.set(key.pkOne[i], (256 + i) * 32);
  }
  return hashWith(key.hashFn, all);
}

function getBit(hash: Uint8Array, i: number): boolean {
  return ((hash[Math.floor(i / 8)] >> (i % 8)) & 1) === 1;
}

/**
 * Build the instruction data for a PQ-verified withdrawal.
 * The on-chain program computes msgHash from nonce || amount || dest_key,
 * so the client just needs to sign with the same parameters.
 *
 * Layout: amount(8) + 256 * (sig_elem(32) + pk_elem(32)) = 16392 bytes
 *
 * @param key The Lamport private key (must not have been used before)
 * @param amount Transfer amount in lamports
 * @param nonce Current vault nonce (u64)
 * @param destPubkey Destination account public key (32 bytes)
 * @returns Instruction data buffer ready to submit
 */
export function buildWithdrawInstruction(
  key: LamportOnChainKey,
  amount: bigint,
  nonce: bigint,
  destPubkey: Uint8Array
): Uint8Array {
  const hash = key.hashFn === "sha256" ? sha256 : keccak256;

  // Compute message hash: hash(nonce || amount || dest_key)
  // Same computation the on-chain program does
  const msgBuf = new Uint8Array(8 + 8 + 32);
  const view = new DataView(msgBuf.buffer);
  view.setBigUint64(0, nonce, true);
  view.setBigUint64(8, amount, true);
  msgBuf.set(destPubkey, 16);
  const msgHash = hash(msgBuf);

  // Sign: for each bit of msgHash, reveal the corresponding preimage
  const sigElements: Uint8Array[] = [];
  const pkElements: Uint8Array[] = [];
  for (let i = 0; i < 256; i++) {
    if (getBit(msgHash, i)) {
      sigElements.push(key.one[i]);
      pkElements.push(key.pkOne[i]);
    } else {
      sigElements.push(key.zero[i]);
      pkElements.push(key.pkZero[i]);
    }
  }

  // Build instruction data: amount(8) + 256 * (sig(32) + pk(32))
  const ixData = new Uint8Array(8 + 256 * 64);
  const ixView = new DataView(ixData.buffer);
  ixView.setBigUint64(0, amount, true);

  for (let i = 0; i < 256; i++) {
    const offset = 8 + i * 64;
    ixData.set(sigElements[i], offset);
    ixData.set(pkElements[i], offset + 32);
  }

  return ixData;
}

/**
 * Build instruction data for FalconRegistry register instruction.
 * Stores a prepared Falcon-512 public key (NTT form) in a PDA.
 *
 * Layout: 1 byte (0x00 tag) + 1024 bytes (prepared PK, 512 x u16 LE)
 * Use preparePubkey() + serializePreparedPk() from falcon-ntt.ts to
 * transform a raw PK before calling this.
 */
export function buildRegistryRegisterInstruction(preparedPkBytes: Uint8Array): Uint8Array {
  if (preparedPkBytes.length !== 1024) {
    throw new Error(`Prepared PK must be 1024 bytes, got ${preparedPkBytes.length}`);
  }
  const ix = new Uint8Array(1 + 1024);
  ix[0] = 0x00; // register tag
  ix.set(preparedPkBytes, 1);
  return ix;
}

/**
 * Build instruction data for FalconRegistry verify instruction.
 * Full Falcon-512 verification: hashToPoint + NTT pointwise mul + norm check.
 *
 * Layout: 1 byte (0x01 tag) + 8 bytes (amount LE) + 40 bytes (salt)
 *         + 8 bytes (msgLen LE) + variable (message) + 1024 bytes (s1 NTT form)
 *
 * Use serializeS1Ntt() from falcon-ntt.ts to NTT-transform s1 before calling.
 */
/**
 * Build FalconRegistry verify instruction data.
 *
 * Layout: tag(1) + amount(8) + salt(40) + s1Ntt(1024) = 1073 bytes
 *
 * The signed message is computed ON-CHAIN as:
 *   msg = nonce(8) || amount(8) || vault_key(32) || dest_key(32) = 80 bytes
 * The caller signs this message offchain (knowing the nonce, amount, vault, dest)
 * and the program recomputes it to verify the signature matches.
 */
export function buildRegistryVerifyInstruction(
  amount: bigint,
  salt: Uint8Array,
  s1NttBytes: Uint8Array
): Uint8Array {
  if (salt.length !== 40) {
    throw new Error(`Salt must be 40 bytes, got ${salt.length}`);
  }
  if (s1NttBytes.length !== 1024) {
    throw new Error(`s1 NTT must be 1024 bytes, got ${s1NttBytes.length}`);
  }
  // tag(1) + amount(8) + salt(40) + s1(1024) = 1073
  const ix = new Uint8Array(1073);
  const view = new DataView(ix.buffer);
  ix[0] = 0x01; // verify tag
  view.setBigUint64(1, amount, true); // LE
  ix.set(salt, 9);
  ix.set(s1NttBytes, 49);
  return ix;
}

/**
 * Build a TransactionInstruction-compatible object for FalconRegistry register.
 * preparedPkBytes: 1024 bytes, NTT-form prepared PK from preparePubkey().
 */
export function buildRegistryRegisterIx(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  registryPda: Uint8Array;
  preparedPkBytes: Uint8Array;
  dummyAccount1?: Uint8Array;
  dummyAccount2?: Uint8Array;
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
      { pubkey: params.dummyAccount1 || dummy, isSigner: false, isWritable: false },
      { pubkey: params.dummyAccount2 || dummy, isSigner: false, isWritable: false },
    ],
    data: buildRegistryRegisterInstruction(params.preparedPkBytes),
  };
}

/**
 * Build a TransactionInstruction-compatible object for FalconRegistry verify+transfer.
 * s1NttBytes: 1024 bytes, NTT-form s1 from serializeS1Ntt().
 */
export function buildRegistryVerifyIx(params: {
  programId: Uint8Array;
  authority: Uint8Array;
  registryPda: Uint8Array;
  vault: Uint8Array;
  dest: Uint8Array;
  amount: bigint;
  salt: Uint8Array;
  s1NttBytes: Uint8Array;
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
    data: buildRegistryVerifyInstruction(params.amount, params.salt, params.s1NttBytes),
  };
}

/**
 * Build a TransactionInstruction-compatible object for PQ withdrawal.
 * Use with @solana/web3.js:
 *
 *   const ix = buildPqVerifyInstruction({ programId, authority, vault, dest, key, amount, nonce })
 *   const tx = new Transaction().add(new TransactionInstruction(ix))
 */
export function buildPqVerifyInstruction(params: {
  programId: Uint8Array; // 32 bytes
  authority: Uint8Array; // 32 bytes, signer
  vault: Uint8Array;     // 32 bytes, writable, owned by program
  dest: Uint8Array;      // 32 bytes, writable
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
    data: buildWithdrawInstruction(params.key, params.amount, params.nonce, params.dest),
  };
}

/** Mainnet program ID for the Falcon Key Registry. */
export const FALCON_REGISTRY_PROGRAM_ID = "7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp";
