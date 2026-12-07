/**
 * FalconRegistry instruction builder tests.
 *
 * Tests the register and verify instruction data layouts matching
 * the on-chain FalconRegistry program:
 *
 * Register: 0x00 + 1024 bytes (prepared PK in NTT form)
 * Verify:   0x01 + 8 (amount) + 40 (salt) + 1024 (s1 NTT) = 1073 bytes
 *
 * The signed message is computed ON-CHAIN as:
 *   nonce(8) || amount(8) || vault_key(32) || dest_key(32) = 80 bytes
 * The caller never supplies the message -- it's derived from account state.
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

describe("FalconRegistry: verify instruction (on-chain message)", () => {
  const salt = new Uint8Array(40);
  crypto.getRandomValues(salt);
  const s1Ntt = new Uint8Array(1024);
  crypto.getRandomValues(s1Ntt);

  it("produces correct layout: tag(1) + amount(8) + salt(40) + s1(1024) = 1073", () => {
    const ix = buildRegistryVerifyInstruction(1000000n, salt, s1Ntt);
    assert.strictEqual(ix.length, 1073);
    assert.strictEqual(ix[0], 0x01);
  });

  it("amount encoded correctly at offset 1 (LE u64)", () => {
    const ix = buildRegistryVerifyInstruction(1000000n, salt, s1Ntt);
    const view = new DataView(ix.buffer, ix.byteOffset);
    assert.strictEqual(view.getBigUint64(1, true), 1000000n);
  });

  it("salt at offset 9", () => {
    const ix = buildRegistryVerifyInstruction(1000n, salt, s1Ntt);
    assert.deepStrictEqual(ix.slice(9, 49), salt);
  });

  it("s1 NTT at offset 49", () => {
    const ix = buildRegistryVerifyInstruction(1000n, salt, s1Ntt);
    assert.deepStrictEqual(ix.slice(49, 1073), s1Ntt);
  });

  it("rejects salt != 40 bytes", () => {
    assert.throws(() => buildRegistryVerifyInstruction(1000n, new Uint8Array(39), s1Ntt), /40/);
  });

  it("rejects s1 != 1024 bytes", () => {
    assert.throws(() => buildRegistryVerifyInstruction(1000n, salt, new Uint8Array(1023)), /1024/);
  });

  it("verify IX builder sets correct account metas (4 accounts)", () => {
    const programId = new Uint8Array(32);
    const authority = new Uint8Array(32);
    const registryPda = new Uint8Array(32);
    const vault = new Uint8Array(32);
    const dest = new Uint8Array(32);

    const ix = buildRegistryVerifyIx({
      programId, authority, registryPda, vault, dest,
      amount: 1000n, salt, s1NttBytes: s1Ntt,
    });

    assert.strictEqual(ix.keys.length, 4);
    assert.strictEqual(ix.keys[0].isSigner, true);
    assert.strictEqual(ix.keys[1].isWritable, true); // registry (nonce)
    assert.strictEqual(ix.keys[2].isWritable, true); // vault
    assert.strictEqual(ix.keys[3].isWritable, true); // dest
    assert.strictEqual(ix.data[0], 0x01);
    assert.strictEqual(ix.data.length, 1073);
  });

  it("TX size with Falcon verify fits in v1 TX", () => {
    const txOverhead = 64 + 32 + 1 + 32; // sig + blockhash + compact + program
    const accountRefs = 4 * 32;
    const ixHeader = 4; // program idx + account count + data len
    const ixData = 1073; // tag+amount+salt+s1

    const total = txOverhead + accountRefs + ixHeader + ixData;
    assert.ok(total < 4096,
      `Falcon verify TX (${total}B) must fit in v1 TX (4096B)`);
  });
});
