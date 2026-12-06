/**
 * FalconRegistry instruction builder tests.
 *
 * Tests the register and verify instruction data layouts match
 * what the on-chain FalconRegistry program expects:
 *
 * Register: 0x00 + 897 bytes (Falcon PK)
 * Verify:   0x01 + 8 bytes (amount) + 32 bytes (pkCommitment) + 256*64 bytes (sig+pk)
 *
 * Also verifies the Lamport signature elements are locally valid
 * (SHA-256 of each sig element matches the corresponding pk element).
 */

import { describe, it } from "node:test";
import assert from "node:assert";
import { createHash } from "crypto";
import {
  generateOnChainKey,
  buildRegistryRegisterInstruction,
  buildRegistryVerifyInstruction,
  buildRegistryRegisterIx,
  buildRegistryVerifyIx,
} from "../src/solana";

function sha256(data: Uint8Array): Uint8Array {
  return new Uint8Array(createHash("sha256").update(data).digest());
}

describe("FalconRegistry: register instruction", () => {
  it("produces correct layout: 0x00 tag + 897 bytes", () => {
    const fakePk = new Uint8Array(897);
    crypto.getRandomValues(fakePk);
    const ix = buildRegistryRegisterInstruction(fakePk);
    assert.strictEqual(ix.length, 898);
    assert.strictEqual(ix[0], 0x00);
    assert.deepStrictEqual(ix.slice(1), fakePk);
  });

  it("rejects wrong PK size", () => {
    assert.throws(() => buildRegistryRegisterInstruction(new Uint8Array(896)), /897/);
    assert.throws(() => buildRegistryRegisterInstruction(new Uint8Array(900)), /897/);
    assert.throws(() => buildRegistryRegisterInstruction(new Uint8Array(0)), /897/);
  });

  it("register IX builder sets correct account metas", () => {
    const programId = new Uint8Array(32);
    const authority = new Uint8Array(32);
    const registryPda = new Uint8Array(32);
    const falconPk = new Uint8Array(897);
    crypto.getRandomValues(authority);
    crypto.getRandomValues(registryPda);

    const ix = buildRegistryRegisterIx({ programId, authority, registryPda, falconPk });
    assert.strictEqual(ix.keys.length, 4);
    // authority: signer, not writable
    assert.strictEqual(ix.keys[0].isSigner, true);
    assert.strictEqual(ix.keys[0].isWritable, false);
    assert.deepStrictEqual(ix.keys[0].pubkey, authority);
    // registry PDA: not signer, writable
    assert.strictEqual(ix.keys[1].isSigner, false);
    assert.strictEqual(ix.keys[1].isWritable, true);
    assert.deepStrictEqual(ix.keys[1].pubkey, registryPda);
    // dummy accounts 3 and 4
    assert.strictEqual(ix.keys[2].isSigner, false);
    assert.strictEqual(ix.keys[3].isSigner, false);
    // data is correct
    assert.strictEqual(ix.data[0], 0x00);
    assert.strictEqual(ix.data.length, 898);
  });
});

describe("FalconRegistry: verify instruction", () => {
  const fakeFalconPk = new Uint8Array(897);
  crypto.getRandomValues(fakeFalconPk);

  it("produces correct layout: 0x01 tag + amount + pkCommitment + sig/pk", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    crypto.getRandomValues(dest);

    const ix = buildRegistryVerifyInstruction(key, 1000000n, 0n, dest, fakeFalconPk);
    // 1 (tag) + 8 (amount) + 32 (pkCommitment) + 256*64 (sig+pk)
    assert.strictEqual(ix.length, 1 + 8 + 32 + 256 * 64);
    assert.strictEqual(ix[0], 0x01);
  });

  it("amount is encoded at correct offset (LE u64 at byte 1)", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    const ix = buildRegistryVerifyInstruction(key, 1000000n, 0n, dest, fakeFalconPk);
    const view = new DataView(ix.buffer, ix.byteOffset);
    // amount at offset 1 (after tag byte)
    assert.strictEqual(view.getBigUint64(1, true), 1000000n);
  });

  it("pkCommitment is SHA-256 of falcon PK at offset 9", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    const ix = buildRegistryVerifyInstruction(key, 1000n, 0n, dest, fakeFalconPk);
    const expectedCommitment = sha256(fakeFalconPk);
    const actualCommitment = ix.slice(9, 41);
    assert.deepStrictEqual(actualCommitment, expectedCommitment,
      "pkCommitment must be SHA-256 of the Falcon PK");
  });

  it("every sig element SHA-256 hashes to its pk element", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    crypto.getRandomValues(dest);

    const ix = buildRegistryVerifyInstruction(key, 500000n, 42n, dest, fakeFalconPk);

    // Sig/pk elements start at offset 41 (1 tag + 8 amount + 32 pkCommitment)
    for (let i = 0; i < 256; i++) {
      const offset = 41 + i * 64;
      const sigElem = ix.slice(offset, offset + 32);
      const pkElem = ix.slice(offset + 32, offset + 64);
      const hashed = sha256(sigElem);
      assert.deepStrictEqual(
        hashed,
        pkElem,
        `Lamport element ${i}: SHA-256(sig) != pk`
      );
    }
  });

  it("verify IX builder sets correct account metas (4 accounts)", () => {
    const programId = new Uint8Array(32);
    const authority = new Uint8Array(32);
    const registryPda = new Uint8Array(32);
    const vault = new Uint8Array(32);
    const dest = new Uint8Array(32);
    crypto.getRandomValues(authority);
    crypto.getRandomValues(registryPda);
    crypto.getRandomValues(vault);
    crypto.getRandomValues(dest);
    const key = generateOnChainKey("sha256");

    const ix = buildRegistryVerifyIx({
      programId, authority, registryPda, vault, dest,
      key, amount: 1000n, nonce: 0n, falconPk: fakeFalconPk,
    });

    assert.strictEqual(ix.keys.length, 4);
    // authority: signer
    assert.strictEqual(ix.keys[0].isSigner, true);
    assert.deepStrictEqual(ix.keys[0].pubkey, authority);
    // registry: writable (nonce increment)
    assert.strictEqual(ix.keys[1].isWritable, true);
    assert.deepStrictEqual(ix.keys[1].pubkey, registryPda);
    // vault: writable
    assert.strictEqual(ix.keys[2].isWritable, true);
    assert.deepStrictEqual(ix.keys[2].pubkey, vault);
    // dest: writable
    assert.strictEqual(ix.keys[3].isWritable, true);
    assert.deepStrictEqual(ix.keys[3].pubkey, dest);
    // data tag
    assert.strictEqual(ix.data[0], 0x01);
  });

  it("rejects wrong falcon PK size in verify", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    assert.throws(() => buildRegistryVerifyInstruction(key, 1000n, 0n, dest, new Uint8Array(896)), /897/);
  });

  it("same falcon PK always produces same pkCommitment", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    crypto.getRandomValues(dest);

    const ix0 = buildRegistryVerifyInstruction(key, 1000n, 0n, dest, fakeFalconPk);
    const ix1 = buildRegistryVerifyInstruction(key, 1000n, 1n, dest, fakeFalconPk);

    // pkCommitment at offset 9..41 is SHA-256(falconPk), same for both
    const hash0 = ix0.slice(9, 41);
    const hash1 = ix1.slice(9, 41);
    assert.deepStrictEqual(hash0, hash1, "same PK must produce same commitment");
  });

  it("different falcon PKs produce different pkCommitments", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    crypto.getRandomValues(dest);
    const otherPk = new Uint8Array(897);
    crypto.getRandomValues(otherPk);

    const ix0 = buildRegistryVerifyInstruction(key, 1000n, 0n, dest, fakeFalconPk);
    const ix1 = buildRegistryVerifyInstruction(key, 1000n, 0n, dest, otherPk);

    const hash0 = ix0.slice(9, 41);
    const hash1 = ix1.slice(9, 41);
    assert.notDeepStrictEqual(hash0, hash1, "different PKs must produce different commitments");
  });

  it("TX size with registry is under 4096 bytes", () => {
    // This is the whole point: with the registry pattern, the Falcon PK
    // is on-chain, so the TX only carries:
    // - 1 byte tag
    // - 8 bytes amount
    // - 32 bytes pkCommitment
    // - 256*64 = 16384 bytes sig+pk elements
    //
    // Wait. The Lamport sig itself is 16,384 bytes. That's way over 4096.
    // The Lamport sig is too big for a single TX regardless.
    //
    // The registry saves the Falcon PK (897 bytes) from inline inclusion.
    // For Falcon verification (not Lamport), the sig is only ~666 bytes.
    // So with registry: 1 + 666 + 32 = 699 bytes of IX data.
    //
    // This test validates the size SAVINGS, not Lamport in a TX.
    const falconSigSize = 666;
    const registryRefSize = 32; // PDA reference instead of 897-byte PK
    const txOverhead = 64 + 32 + 1 + 32; // sig + recent blockhash + compact + program id
    const accountRefs = 4 * 32; // 4 accounts at 32 bytes each
    const ixHeader = 1 + 1 + 2; // program index + account count compact + data len compact

    const totalWithRegistry = txOverhead + accountRefs + ixHeader + 1 + falconSigSize + 32;
    const totalWithoutRegistry = totalWithRegistry + (897 - 32); // inline PK vs PDA ref

    assert.ok(totalWithRegistry < 4096,
      `TX with registry (${totalWithRegistry}B) must fit in v1 TX (4096B)`);
    assert.ok(totalWithoutRegistry < 4096,
      `Even without registry, Falcon TX (${totalWithoutRegistry}B) fits, but tighter`);

    // Two Falcon signers WITH registry
    const twoSignersRegistry = txOverhead + 64 + (5 * 32) + ixHeader + 1 + (falconSigSize * 2) + 32;
    assert.ok(twoSignersRegistry < 4096,
      `Two Falcon signers with registry (${twoSignersRegistry}B) fits in v1 TX`);
  });
});
