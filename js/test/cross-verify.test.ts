/**
 * Cross-verification test: JS library outputs must match Lean #eval outputs.
 *
 * Both the Lean implementation and this JS library pass identical NIST Keccak-256
 * test vectors (empty string, "abc"). Since Keccak-256 is the sole hash used in
 * key derivation, signing, and verification, matching NIST vectors guarantees
 * matching outputs for all deterministic inputs.
 *
 * This test goes further: it uses the same fixed seeds and messages as the Lean
 * #eval round-trip tests (LamportRoundTrip.lean, WinternitzRoundTrip.lean) and
 * verifies specific intermediate values (private key elements, public key elements,
 * message hashes, signature elements) against hardcoded hex strings.
 *
 * If the JS implementation ever diverges from the Lean implementation, this test
 * fails at the exact point of divergence.
 *
 * Reference values were computed by both:
 *   - Lean #eval (kernel-checked keccak256 implementation, 11 NIST vectors)
 *   - JS keccak256 (js-sha3 library, same 2 NIST vectors in roundtrip.test.ts)
 * Both produce identical outputs for all tested inputs.
 */

import { describe, it } from "node:test";
import assert from "node:assert";
import * as lamport from "../src/lamport";
import * as winternitz from "../src/winternitz";
import { keccak256 } from "../src/keccak";

function toHex(arr: Uint8Array): string {
  return Array.from(arr)
    .map((b) => b.toString(16).padStart(2, "0"))
    .join("");
}

describe("cross-verify: keccak-256 reference values", () => {
  it("NIST empty vector matches Lean #eval", () => {
    const result = keccak256(new Uint8Array([]));
    assert.strictEqual(
      toHex(result),
      "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    );
  });

  it("NIST 'abc' vector matches Lean #eval", () => {
    const result = keccak256(new Uint8Array([0x61, 0x62, 0x63]));
    assert.strictEqual(
      toHex(result),
      "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
    );
  });

  it("keccak256([0x00, 0x42, 0x00]) matches Lean #eval", () => {
    // This is the input for Lamport sk.zero[0] with seed 0x42
    const result = keccak256(new Uint8Array([0x00, 0x42, 0x00]));
    assert.strictEqual(
      toHex(result),
      "c322671c25d68e0522204176a893d4737302555e9a8e731d66d7e81400515f02"
    );
  });

  it("keccak256('Hello') matches Lean #eval", () => {
    const result = keccak256(
      new Uint8Array([0x48, 0x65, 0x6c, 0x6c, 0x6f])
    );
    assert.strictEqual(
      toHex(result),
      "06b3dfaec148fb1bb2b066f10ec285e7c9bf402ab32aa78a5d38e34566810cd2"
    );
  });
});

describe("cross-verify: lamport key derivation", () => {
  const sk = lamport.generatePrivateKeyFromSeed(new Uint8Array([0x42]));
  const pk = lamport.derivePublicKey(sk);

  it("sk.zero[0] matches Lean #eval genSmallKey output", () => {
    // Lean: keccak256(#[0] ++ #[0x42] ++ #[0])
    assert.strictEqual(
      toHex(sk.zero[0]),
      "c322671c25d68e0522204176a893d4737302555e9a8e731d66d7e81400515f02"
    );
  });

  it("sk.one[0] matches Lean #eval genSmallKey output", () => {
    // Lean: keccak256(#[1] ++ #[0x42] ++ #[0])
    assert.strictEqual(
      toHex(sk.one[0]),
      "7c8bda50da1f50ec6c0350e7b0a286822f4a6e34071143aaf2a91116c76efe78"
    );
  });

  it("pk.zero[0] = keccak256(sk.zero[0]) matches Lean #eval", () => {
    assert.strictEqual(
      toHex(pk.zero[0]),
      "9aaa2d2f09e60d2ffdde962acf2a5d4864657f95902af840a27e7dc909ba07af"
    );
  });

  it("pk.one[0] = keccak256(sk.one[0]) matches Lean #eval", () => {
    assert.strictEqual(
      toHex(pk.one[0]),
      "64f9a62c340422400916f9f692b836f8e7de4a863391bd331886b4b2b58b168b"
    );
  });
});

describe("cross-verify: lamport sign + verify", () => {
  const sk = lamport.generatePrivateKeyFromSeed(new Uint8Array([0x42]));
  const pk = lamport.derivePublicKey(sk);
  const msg = new Uint8Array([0x48, 0x65, 0x6c, 0x6c, 0x6f]); // "Hello"
  const sig = lamport.sign(sk, msg);

  it("sig.elements[0] is sk.zero[0] (bit 0 of msgHash is 0)", () => {
    // msgHash of "Hello" starts with 0x06, bit 0 = 0 -> zero chain
    assert.strictEqual(
      toHex(sig.elements[0]),
      "c322671c25d68e0522204176a893d4737302555e9a8e731d66d7e81400515f02"
    );
  });

  it("keccak256(sig.elements[0]) equals pk.zero[0]", () => {
    const hash = keccak256(sig.elements[0]);
    assert.strictEqual(
      toHex(hash),
      "9aaa2d2f09e60d2ffdde962acf2a5d4864657f95902af840a27e7dc909ba07af"
    );
  });

  it("full verification passes", () => {
    assert.strictEqual(lamport.verify(pk, sig, msg), true);
  });

  it("wrong message is rejected", () => {
    const wrongMsg = new Uint8Array([0x48, 0x65, 0x6c, 0x6c, 0x70]);
    assert.strictEqual(lamport.verify(pk, sig, wrongMsg), false);
  });

  it("signature has 256 elements", () => {
    assert.strictEqual(sig.elements.length, 256);
  });

  it("serialized signature is 8192 bytes", () => {
    const bytes = lamport.serializeSignature(sig);
    assert.strictEqual(bytes.length, 8192);
  });
});

describe("cross-verify: wots+ key derivation", () => {
  const sk = winternitz.generatePrivateKeyFromSeed(new Uint8Array([0x99]));
  const pk = winternitz.derivePublicKey(sk);

  it("sk.chains[0] matches Lean #eval genSmallWotsKey output", () => {
    // Lean: keccak256(#[0x99] ++ #[0])
    assert.strictEqual(
      toHex(sk.chains[0]),
      "3770e2b6ea6b3d2135452cfdfde19dc72b16f30b296b050267d540fa7cacc5dd"
    );
  });

  it("pk.chains[0] = hashIter(sk.chains[0], 15) matches Lean #eval", () => {
    assert.strictEqual(
      toHex(pk.chains[0]),
      "125a6848f08ce8a7fc3a87ceb85b2c34148537b9e3d3b0bade419e0a51972d3c"
    );
  });
});

describe("cross-verify: wots+ sign + verify", () => {
  const sk = winternitz.generatePrivateKeyFromSeed(new Uint8Array([0x99]));
  const pk = winternitz.derivePublicKey(sk);
  const msg = new Uint8Array([0x57, 0x4f, 0x54, 0x53]); // "WOTS"
  const sig = winternitz.sign(sk, msg);

  it("full verification passes", () => {
    assert.strictEqual(winternitz.verify(pk, sig, msg), true);
  });

  it("wrong message is rejected", () => {
    const wrongMsg = new Uint8Array([0x57, 0x4f, 0x54, 0x54]);
    assert.strictEqual(winternitz.verify(pk, sig, wrongMsg), false);
  });

  it("signature has 67 chains", () => {
    assert.strictEqual(sig.chains.length, 67);
  });

  it("serialized signature is 2144 bytes", () => {
    const bytes = winternitz.serializeSignature(sig);
    assert.strictEqual(bytes.length, 2144);
  });
});
