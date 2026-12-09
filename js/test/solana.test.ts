import { describe, it } from "node:test";
import assert from "node:assert";
import { createHash } from "crypto";
import {
  generateOnChainKey,
  publicKeyHash,
  buildWithdrawInstruction,
  buildPqVerifyInstruction,
} from "../src/solana";

function sha256(d: Uint8Array): Uint8Array {
  return new Uint8Array(createHash("sha256").update(d).digest());
}

describe("solana tx builders (Lamport reference vault)", () => {
  it("generateOnChainKey produces correct sizes (sha256 and keccak256)", () => {
    const key = generateOnChainKey("sha256");
    assert.strictEqual(key.zero.length, 256);
    assert.strictEqual(key.one.length, 256);
    assert.strictEqual(key.pkZero.length, 256);
    assert.strictEqual(key.pkOne.length, 256);
    assert.strictEqual(key.zero[0].length, 32);
    assert.strictEqual(key.pkZero[0].length, 32);

    const kKey = generateOnChainKey("keccak256");
    assert.strictEqual(kKey.zero.length, 256);
    assert.strictEqual(kKey.hashFn, "keccak256");
  });

  it("publicKeyHash computes 512-element iterative chain commitment", () => {
    const key = generateOnChainKey("sha256");
    const hash = publicKeyHash(key);
    assert.strictEqual(hash.length, 32);
  });

  it("buildWithdrawInstruction produces 24584 bytes (amount + 256 sig + 512 pk)", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    crypto.getRandomValues(dest);
    const ix = buildWithdrawInstruction(key, 1000000n, 0n, dest);
    assert.strictEqual(ix.length, 8 + 256 * 32 + 512 * 32);
    const view = new DataView(ix.buffer);
    assert.strictEqual(view.getBigUint64(0, true), 1000000n);
  });

  it("instruction data verifies against bit-selected pkZero/pkOne and 512-element commitment", () => {
    const key = generateOnChainKey("sha256");
    const programId = new Uint8Array(32).fill(0x01);
    const vault = new Uint8Array(32).fill(0x02);
    const dest = new Uint8Array(32).fill(0x03);
    const amount = 500000n;
    const nonce = 42n;

    const ix = buildWithdrawInstruction(key, amount, nonce, dest, programId, vault);

    // Recompute domain-separated message hash
    const meta = new Uint8Array(112);
    const mv = new DataView(meta.buffer);
    meta.set(programId, 0);
    meta.set(vault, 32);
    mv.setBigUint64(64, nonce, true);
    mv.setBigUint64(72, amount, true);
    meta.set(dest, 80);
    const msgHash = sha256(meta);

    // Verify 512-element PK chain commitment
    const pkZeroBase = 8 + 256 * 32;
    const pkOneBase = pkZeroBase + 256 * 32;
    let acc = sha256(ix.slice(pkZeroBase, pkZeroBase + 32));
    const pair = new Uint8Array(64);
    for (let i = 1; i < 512; i++) {
      pair.set(acc, 0);
      pair.set(ix.slice(pkZeroBase + i * 32, pkZeroBase + (i + 1) * 32), 32);
      acc = sha256(pair);
    }
    assert.deepStrictEqual(acc, publicKeyHash(key));

    // Verify bit-selected preimages
    for (let i = 0; i < 256; i++) {
      const bit = ((msgHash[Math.floor(i / 8)] >> (i % 8)) & 1) === 1;
      const sigElem = ix.slice(8 + i * 32, 8 + (i + 1) * 32);
      const expectedPkBase = bit ? pkOneBase : pkZeroBase;
      const expectedPk = ix.slice(expectedPkBase + i * 32, expectedPkBase + (i + 1) * 32);
      assert.deepStrictEqual(sha256(sigElem), expectedPk, `bit ${i} mismatch`);
    }
  });

  it("buildPqVerifyInstruction returns correct structure", () => {
    const key = generateOnChainKey("sha256");
    const programId = new Uint8Array(32);
    const authority = new Uint8Array(32);
    const vault = new Uint8Array(32);
    const dest = new Uint8Array(32);

    const ix = buildPqVerifyInstruction({
      programId, authority, vault, dest,
      key, amount: 1000n, nonce: 0n,
    });

    assert.strictEqual(ix.keys.length, 3);
    assert.strictEqual(ix.keys[0].isSigner, true);
    assert.strictEqual(ix.keys[1].isWritable, true);
    assert.strictEqual(ix.keys[2].isWritable, true);
    assert.strictEqual(ix.data.length, 8 + 256 * 32 + 512 * 32);
  });
});
