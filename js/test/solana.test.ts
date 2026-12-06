import { describe, it } from "node:test";
import assert from "node:assert";
import {
  generateOnChainKey,
  publicKeyHash,
  buildWithdrawInstruction,
  buildPqVerifyInstruction,
} from "../src/solana";
import { keccak256 } from "../src/keccak";

describe("solana tx builders", () => {
  it("generateOnChainKey produces correct sizes (sha256)", () => {
    const key = generateOnChainKey("sha256");
    assert.strictEqual(key.zero.length, 256);
    assert.strictEqual(key.one.length, 256);
    assert.strictEqual(key.pkZero.length, 256);
    assert.strictEqual(key.pkOne.length, 256);
    assert.strictEqual(key.zero[0].length, 32);
    assert.strictEqual(key.pkZero[0].length, 32);
    assert.strictEqual(key.hashFn, "sha256");
  });

  it("generateOnChainKey produces correct sizes (keccak256)", () => {
    const key = generateOnChainKey("keccak256");
    assert.strictEqual(key.zero.length, 256);
    assert.strictEqual(key.hashFn, "keccak256");
  });

  it("publicKeyHash returns 32 bytes", () => {
    const key = generateOnChainKey("sha256");
    const hash = publicKeyHash(key);
    assert.strictEqual(hash.length, 32);
  });

  it("buildWithdrawInstruction produces correct size", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    crypto.getRandomValues(dest);
    const ix = buildWithdrawInstruction(key, 1000000n, 0n, dest);
    // 8 (amount) + 32 (msgHash) + 256 * 64 (sig+pk elements) = 16424
    assert.strictEqual(ix.length, 8 + 32 + 256 * 64);
  });

  it("buildWithdrawInstruction encodes amount correctly", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    const ix = buildWithdrawInstruction(key, 1000000n, 0n, dest);
    const view = new DataView(ix.buffer);
    assert.strictEqual(view.getBigUint64(0, true), 1000000n);
  });

  it("instruction data verifies locally", () => {
    const key = generateOnChainKey("sha256");
    const dest = new Uint8Array(32);
    crypto.getRandomValues(dest);
    const amount = 500000n;
    const nonce = 42n;

    const ix = buildWithdrawInstruction(key, amount, nonce, dest);

    // Extract and verify each sig element
    const { createHash } = require("crypto");
    const sha256 = (d: Uint8Array) => new Uint8Array(createHash("sha256").update(d).digest());

    const msgHash = ix.slice(8, 40);
    let allValid = true;
    for (let i = 0; i < 256; i++) {
      const offset = 40 + i * 64;
      const sigElem = ix.slice(offset, offset + 32);
      const pkElem = ix.slice(offset + 32, offset + 64);
      const hashed = sha256(sigElem);
      if (Buffer.from(hashed).toString("hex") !== Buffer.from(pkElem).toString("hex")) {
        allValid = false;
        break;
      }
    }
    assert.strictEqual(allValid, true);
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
    assert.strictEqual(ix.keys[0].isWritable, false);
    assert.strictEqual(ix.keys[1].isSigner, false);
    assert.strictEqual(ix.keys[1].isWritable, true);
    assert.strictEqual(ix.keys[2].isSigner, false);
    assert.strictEqual(ix.keys[2].isWritable, true);
    assert.strictEqual(ix.data.length, 8 + 32 + 256 * 64);
  });
});
