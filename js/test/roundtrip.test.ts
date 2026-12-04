import { describe, it } from "node:test";
import assert from "node:assert";
import * as lamport from "../src/lamport";
import * as winternitz from "../src/winternitz";
import { keccak256 } from "../src/keccak";

describe("keccak256", () => {
  it("matches NIST empty vector", () => {
    const result = keccak256(new Uint8Array([]));
    const expected = "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470";
    const hex = Array.from(result).map(b => b.toString(16).padStart(2, "0")).join("");
    assert.strictEqual(hex, expected);
  });

  it("matches NIST 'abc' vector", () => {
    const result = keccak256(new Uint8Array([0x61, 0x62, 0x63]));
    const expected = "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45";
    const hex = Array.from(result).map(b => b.toString(16).padStart(2, "0")).join("");
    assert.strictEqual(hex, expected);
  });
});

describe("lamport", () => {
  it("sign then verify succeeds", () => {
    const sk = lamport.generatePrivateKeyFromSeed(new Uint8Array([0x42]));
    const pk = lamport.derivePublicKey(sk);
    const msg = new Uint8Array([0x48, 0x65, 0x6c, 0x6c, 0x6f]); // "Hello"
    const sig = lamport.sign(sk, msg);
    assert.strictEqual(lamport.verify(pk, sig, msg), true);
  });

  it("wrong message is rejected", () => {
    const sk = lamport.generatePrivateKeyFromSeed(new Uint8Array([0x42]));
    const pk = lamport.derivePublicKey(sk);
    const msg = new Uint8Array([0x48, 0x65, 0x6c, 0x6c, 0x6f]);
    const sig = lamport.sign(sk, msg);
    const wrongMsg = new Uint8Array([0x48, 0x65, 0x6c, 0x6c, 0x70]);
    assert.strictEqual(lamport.verify(pk, sig, wrongMsg), false);
  });

  it("signature serialization round-trips", () => {
    const sk = lamport.generatePrivateKeyFromSeed(new Uint8Array([0x99]));
    const msg = new Uint8Array([1, 2, 3]);
    const sig = lamport.sign(sk, msg);
    const bytes = lamport.serializeSignature(sig);
    assert.strictEqual(bytes.length, 256 * 32);
    const sig2 = lamport.deserializeSignature(bytes);
    const pk = lamport.derivePublicKey(sk);
    assert.strictEqual(lamport.verify(pk, sig2, msg), true);
  });
});

describe("winternitz", () => {
  it("sign then verify succeeds", () => {
    const sk = winternitz.generatePrivateKeyFromSeed(new Uint8Array([0x99]));
    const pk = winternitz.derivePublicKey(sk);
    const msg = new Uint8Array([0x57, 0x4f, 0x54, 0x53]); // "WOTS"
    const sig = winternitz.sign(sk, msg);
    assert.strictEqual(winternitz.verify(pk, sig, msg), true);
  });

  it("wrong message is rejected", () => {
    const sk = winternitz.generatePrivateKeyFromSeed(new Uint8Array([0x99]));
    const pk = winternitz.derivePublicKey(sk);
    const msg = new Uint8Array([0x57, 0x4f, 0x54, 0x53]);
    const sig = winternitz.sign(sk, msg);
    const wrongMsg = new Uint8Array([0x57, 0x4f, 0x54, 0x54]);
    assert.strictEqual(winternitz.verify(pk, sig, wrongMsg), false);
  });

  it("signature is 3.8x smaller than lamport", () => {
    const sk = winternitz.generatePrivateKeyFromSeed(new Uint8Array([0xAA]));
    const msg = new Uint8Array([1]);
    const sig = winternitz.sign(sk, msg);
    const bytes = winternitz.serializeSignature(sig);
    assert.strictEqual(bytes.length, 67 * 32); // 2144
    // Lamport would be 256 * 32 = 8192
    assert.ok(bytes.length < 8192 / 3);
  });
});
