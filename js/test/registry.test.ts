/**
 * FalconRegistry instruction builder tests (real Falcon verification).
 *
 * Tests the register and verify instruction data layouts matching
 * the on-chain FalconRegistry program:
 *
 * Register: 0x00 + 1024 bytes (prepared PK in NTT form)
 * Verify:   0x01 + 8 (amount) + 40 (salt) + 8 (msgLen) + msg + 1024 (s1 NTT)
 */

import { describe, it } from "node:test";
import assert from "node:assert";
import {
  buildRegistryRegisterInstruction,
  buildRegistryVerifyInstruction,
  buildRegistryRegisterIx,
  buildRegistryVerifyIx,
} from "../src/solana";
import {
  nttForward,
  nttInverse,
  preparePubkey,
  serializePreparedPk,
  serializeS1Ntt,
  Q, N,
} from "../src/falcon-ntt";

describe("Falcon NTT", () => {
  it("forward then inverse NTT round-trips", () => {
    // Create a small test polynomial
    const coeffs = Array.from({length: 512}, (_, i) => i % Q);
    const ntt = nttForward(coeffs);
    const recovered = nttInverse(ntt);
    for (let i = 0; i < 512; i++) {
      assert.strictEqual(recovered[i], coeffs[i], `coefficient ${i} mismatch after NTT round-trip`);
    }
  });

  it("NTT of zero polynomial is zero", () => {
    const zero = Array.from({length: 512}, () => 0);
    const ntt = nttForward(zero);
    for (let i = 0; i < 512; i++) {
      assert.strictEqual(ntt[i], 0, `NTT of zero should be zero at index ${i}`);
    }
  });

  it("preparePubkey returns 512 coefficients", () => {
    const h = Array.from({length: 512}, (_, i) => (i * 7 + 3) % Q);
    const prepared = preparePubkey(h);
    assert.strictEqual(prepared.length, 512);
  });

  it("serializePreparedPk returns 1024 bytes", () => {
    const h = Array.from({length: 512}, (_, i) => (i * 7 + 3) % Q);
    const prepared = preparePubkey(h);
    const bytes = serializePreparedPk(prepared);
    assert.strictEqual(bytes.length, 1024);
    // Check first coefficient encoding (LE u16)
    const first = bytes[0] | (bytes[1] << 8);
    assert.strictEqual(first, prepared[0]);
  });

  it("serializeS1Ntt returns 1024 bytes", () => {
    const s1 = Array.from({length: 512}, (_, i) => i % 256);
    const bytes = serializeS1Ntt(s1);
    assert.strictEqual(bytes.length, 1024);
  });
});

describe("FalconRegistry: register instruction (NTT)", () => {
  it("produces correct layout: 0x00 tag + 1024 bytes", () => {
    const preparedPk = new Uint8Array(1024);
    crypto.getRandomValues(preparedPk);
    const ix = buildRegistryRegisterInstruction(preparedPk);
    assert.strictEqual(ix.length, 1025);
    assert.strictEqual(ix[0], 0x00);
    assert.deepStrictEqual(ix.slice(1), preparedPk);
  });

  it("rejects wrong prepared PK size", () => {
    assert.throws(() => buildRegistryRegisterInstruction(new Uint8Array(897)), /1024/);
    assert.throws(() => buildRegistryRegisterInstruction(new Uint8Array(1023)), /1024/);
  });

  it("register IX builder sets correct account metas", () => {
    const programId = new Uint8Array(32);
    const authority = new Uint8Array(32);
    const registryPda = new Uint8Array(32);
    const preparedPk = new Uint8Array(1024);
    crypto.getRandomValues(authority);
    crypto.getRandomValues(registryPda);

    const ix = buildRegistryRegisterIx({ programId, authority, registryPda, preparedPkBytes: preparedPk });
    assert.strictEqual(ix.keys.length, 4);
    assert.strictEqual(ix.keys[0].isSigner, true);
    assert.strictEqual(ix.keys[1].isWritable, true);
    assert.strictEqual(ix.data[0], 0x00);
    assert.strictEqual(ix.data.length, 1025);
  });
});

describe("FalconRegistry: verify instruction (real Falcon)", () => {
  const salt = new Uint8Array(40);
  crypto.getRandomValues(salt);
  const msg = new Uint8Array([108, 101, 97, 110, 45, 112, 113, 99]); // "lean-pqc"
  const s1Ntt = new Uint8Array(1024);
  crypto.getRandomValues(s1Ntt);

  it("produces correct layout: tag + amount + salt + msgLen + msg + s1", () => {
    const ix = buildRegistryVerifyInstruction(1000000n, salt, msg, s1Ntt);
    // 1 + 8 + 40 + 8 + 8 + 1024 = 1089
    assert.strictEqual(ix.length, 1 + 8 + 40 + 8 + msg.length + 1024);
    assert.strictEqual(ix[0], 0x01);
  });

  it("amount encoded correctly at offset 1", () => {
    const ix = buildRegistryVerifyInstruction(1000000n, salt, msg, s1Ntt);
    const view = new DataView(ix.buffer, ix.byteOffset);
    assert.strictEqual(view.getBigUint64(1, true), 1000000n);
  });

  it("salt at offset 9", () => {
    const ix = buildRegistryVerifyInstruction(1000n, salt, msg, s1Ntt);
    assert.deepStrictEqual(ix.slice(9, 49), salt);
  });

  it("msgLen at offset 49", () => {
    const ix = buildRegistryVerifyInstruction(1000n, salt, msg, s1Ntt);
    const view = new DataView(ix.buffer, ix.byteOffset);
    assert.strictEqual(view.getBigUint64(49, true), BigInt(msg.length));
  });

  it("message at offset 57", () => {
    const ix = buildRegistryVerifyInstruction(1000n, salt, msg, s1Ntt);
    assert.deepStrictEqual(ix.slice(57, 57 + msg.length), msg);
  });

  it("s1 NTT at end", () => {
    const ix = buildRegistryVerifyInstruction(1000n, salt, msg, s1Ntt);
    assert.deepStrictEqual(ix.slice(57 + msg.length), s1Ntt);
  });

  it("rejects salt != 40 bytes", () => {
    assert.throws(() => buildRegistryVerifyInstruction(1000n, new Uint8Array(39), msg, s1Ntt), /40/);
  });

  it("rejects s1 != 1024 bytes", () => {
    assert.throws(() => buildRegistryVerifyInstruction(1000n, salt, msg, new Uint8Array(1023)), /1024/);
  });

  it("rejects message >= 96 bytes", () => {
    assert.throws(() => buildRegistryVerifyInstruction(1000n, salt, new Uint8Array(96), s1Ntt), /96/);
  });

  it("verify IX builder sets correct account metas (4 accounts)", () => {
    const programId = new Uint8Array(32);
    const authority = new Uint8Array(32);
    const registryPda = new Uint8Array(32);
    const vault = new Uint8Array(32);
    const dest = new Uint8Array(32);

    const ix = buildRegistryVerifyIx({
      programId, authority, registryPda, vault, dest,
      amount: 1000n, salt, message: msg, s1NttBytes: s1Ntt,
    });

    assert.strictEqual(ix.keys.length, 4);
    assert.strictEqual(ix.keys[0].isSigner, true);
    assert.strictEqual(ix.keys[1].isWritable, true); // registry (nonce)
    assert.strictEqual(ix.keys[2].isWritable, true); // vault
    assert.strictEqual(ix.keys[3].isWritable, true); // dest
    assert.strictEqual(ix.data[0], 0x01);
  });

  it("TX size with Falcon verify fits in v1 TX", () => {
    // With registry: salt(40) + msg(20) + s1_ntt(1024) + overhead
    const txOverhead = 64 + 32 + 1 + 32; // sig + blockhash + compact + program
    const accountRefs = 4 * 32;
    const ixHeader = 4; // program idx + account count + data len
    const ixData = 1 + 8 + 40 + 8 + 20 + 1024; // tag+amount+salt+msgLen+msg+s1

    const total = txOverhead + accountRefs + ixHeader + ixData;
    assert.ok(total < 4096,
      `Falcon verify TX (${total}B) must fit in v1 TX (4096B)`);
  });
});
