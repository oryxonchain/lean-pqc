/**
 * FalconRegistry instruction builder and NTT tests.
 *
 * Verifies:
 *   1. CT/GS butterfly NTT satisfies negacyclic convolution mod (x^512 + 1)
 *      matching schoolbook multiplication exactly (not just round-trip).
 *   2. Pre-folded N_INV prepared PK matches unscaled inverse NTT.
 *   3. Register (0x00) and Verify (0x01) instruction builders + 144-byte domain message.
 */

import { describe, it } from "node:test";
import assert from "node:assert";
import {
  buildRegistryMessage,
  buildRegistryRegisterInstruction,
  buildRegistryVerifyInstruction,
  buildRegistryRegisterIx,
  buildRegistryVerifyIx,
} from "../src/solana";
import {
  nttForward,
  nttInverse,
  nttInverseUnscaled,
  mulNtt,
  preparePubkey,
  serializePreparedPk,
  serializeS1Coeff,
  Q, N,
} from "../src/falcon-ntt";

function schoolbookNegacyclic(a: number[], b: number[]): number[] {
  const out = new Array<number>(N).fill(0);
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      const prod = (a[i] * b[j]) % Q;
      if (i + j < N) {
        out[i + j] = (out[i + j] + prod) % Q;
      } else {
        out[i + j - N] = (out[i + j - N] + Q - prod) % Q;
      }
    }
  }
  return out;
}

describe("Falcon NTT (CT/GS butterfly)", () => {
  it("forward then inverse NTT round-trips", () => {
    const coeffs = Array.from({ length: 512 }, (_, i) => (i * 37 + 11) % Q);
    const ntt = nttForward(coeffs);
    const recovered = nttInverse(ntt);
    for (let i = 0; i < 512; i++) {
      assert.strictEqual(recovered[i], coeffs[i], `coefficient ${i} mismatch after NTT round-trip`);
    }
  });

  it("satisfies exact negacyclic convolution mod (x^512 + 1)", () => {
    const a = new Array<number>(512).fill(0);
    const b = new Array<number>(512).fill(0);
    // Test x^511 * x = -1 (mod x^512 + 1)
    a[511] = 1;
    b[1] = 1;
    const negOne = nttInverse(mulNtt(nttForward(a), nttForward(b)));
    assert.strictEqual(negOne[0], Q - 1);
    for (let i = 1; i < 512; i++) assert.strictEqual(negOne[i], 0);

    // Test dense polynomials against schoolbook multiplication
    const p = Array.from({ length: 512 }, (_, i) => (i * 2749 + 8191) % Q);
    const s = Array.from({ length: 512 }, (_, i) => (((i * 31 + 17) % 255) - 127 + Q) % Q);
    const expected = schoolbookNegacyclic(p, s);
    const viaNtt = nttInverse(mulNtt(nttForward(p), nttForward(s)));
    assert.deepStrictEqual(viaNtt, expected);
  });

  it("preparePubkey pre-folds N_INV so unscaled invNTT equals schoolbook product", () => {
    const h = Array.from({ length: 512 }, (_, i) => (i * 193 + 7) % Q);
    const s1 = Array.from({ length: 512 }, (_, i) => (((i * 13 + 5) % 101) - 50 + Q) % Q);
    const preparedH = preparePubkey(h);
    const product = nttInverseUnscaled(mulNtt(nttForward(s1), preparedH));
    const expected = schoolbookNegacyclic(s1, h);
    assert.deepStrictEqual(product, expected);
  });

  it("NTT of zero polynomial is zero", () => {
    const zero = Array.from({ length: 512 }, () => 0);
    const ntt = nttForward(zero);
    for (let i = 0; i < 512; i++) {
      assert.strictEqual(ntt[i], 0, `NTT of zero should be zero at index ${i}`);
    }
  });

  it("serializePreparedPk and serializeS1Coeff reject out-of-range coefficients", () => {
    const h = Array.from({ length: 512 }, (_, i) => (i * 7 + 3) % Q);
    const prepared = preparePubkey(h);
    const bytes = serializePreparedPk(prepared);
    assert.strictEqual(bytes.length, 1024);
    assert.strictEqual(bytes[0] | (bytes[1] << 8), prepared[0]);

    const bad = [...prepared];
    bad[0] = Q;
    assert.throws(() => serializePreparedPk(bad), /out of range/);
    assert.throws(() => serializeS1Coeff(bad), /out of range/);
  });
});

describe("FalconRegistry: register instruction (init-only)", () => {
  it("produces correct layout: 0x00 tag + 1024 bytes", () => {
    const h = Array.from({ length: 512 }, (_, i) => (i * 53 + 1) % Q);
    const preparedPk = serializePreparedPk(preparePubkey(h));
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

describe("FalconRegistry: verify instruction (144-byte domain-separated on-chain message)", () => {
  const salt = new Uint8Array(40);
  crypto.getRandomValues(salt);
  const s1Coeff = serializeS1Coeff(Array.from({ length: 512 }, (_, i) => i % 256));

  it("buildRegistryMessage produces exact 144-byte domain-separated layout", () => {
    const programId = new Uint8Array(32).fill(0x11);
    const registry = new Uint8Array(32).fill(0x22);
    const vault = new Uint8Array(32).fill(0x33);
    const dest = new Uint8Array(32).fill(0x44);
    const msg = buildRegistryMessage({
      programId, registry, nonce: 7n, amount: 123456n, vault, dest,
    });
    assert.strictEqual(msg.length, 144);
    assert.deepStrictEqual(msg.slice(0, 32), programId);
    assert.deepStrictEqual(msg.slice(32, 64), registry);
    const view = new DataView(msg.buffer);
    assert.strictEqual(view.getBigUint64(64, true), 7n);
    assert.strictEqual(view.getBigUint64(72, true), 123456n);
    assert.deepStrictEqual(msg.slice(80, 112), vault);
    assert.deepStrictEqual(msg.slice(112, 144), dest);
  });

  it("produces correct layout: tag(1) + amount(8) + salt(40) + s1Coeff(1024) = 1073", () => {
    const ix = buildRegistryVerifyInstruction(1000000n, salt, s1Coeff);
    assert.strictEqual(ix.length, 1073);
    assert.strictEqual(ix[0], 0x01);
    const view = new DataView(ix.buffer, ix.byteOffset);
    assert.strictEqual(view.getBigUint64(1, true), 1000000n);
    assert.deepStrictEqual(ix.slice(9, 49), salt);
    assert.deepStrictEqual(ix.slice(49, 1073), s1Coeff);
  });

  it("rejects salt != 40 bytes and s1 != 1024 bytes", () => {
    assert.throws(() => buildRegistryVerifyInstruction(1000n, new Uint8Array(39), s1Coeff), /40/);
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
      amount: 1000n, salt, s1CoeffBytes: s1Coeff,
    });

    assert.strictEqual(ix.keys.length, 4);
    assert.strictEqual(ix.keys[0].isSigner, true);
    assert.strictEqual(ix.keys[1].isWritable, true);
    assert.strictEqual(ix.keys[2].isWritable, true);
    assert.strictEqual(ix.keys[3].isWritable, true);
    assert.strictEqual(ix.data[0], 0x01);
    assert.strictEqual(ix.data.length, 1073);
  });

  it("TX size with Falcon verify fits in v1 TX", () => {
    const txOverhead = 64 + 32 + 1 + 32;
    const accountRefs = 4 * 32;
    const ixHeader = 4;
    const ixData = 1073;
    const total = txOverhead + accountRefs + ixHeader + ixData;
    assert.ok(total < 4096, `Falcon verify TX (${total}B) must fit in v1 TX (4096B)`);
  });
});
