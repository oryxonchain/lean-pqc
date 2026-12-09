import { describe, it } from "node:test";
import assert from "node:assert/strict";
import {
  xmssKeygen,
  xmssSign,
  xmssVerify,
  xmssSigSize,
  sphincsQ64Keygen,
  sphincsQ64Sign,
  sphincsQ64Verify,
  SLH_DSA_Q64_SIG_SIZE,
  DOM_SPEND_XMSS,
  DOM_RECOVER_TRANSFER,
  buildSphincsTransferMessage,
  buildLeafRotateMessage,
  buildRecoveryRotateMessage,
  encodeRegisterSphincsIx,
  encodeSpendXmssIx,
  encodeRotateByLeafIx,
  buildStageSigChunks,
  encodeRotateByRecoveryStagedIx,
  encodeRotateByRecoveryDirectIx,
  encodeRecoverTransferStagedIx,
  encodeRecoverTransferDirectIx,
} from "../src/sphincs";

function detBytes(seed: number, len: number): Uint8Array {
  const out = new Uint8Array(len);
  for (let i = 0; i < len; i++) out[i] = (seed * 31 + i * 17 + 7) & 0xff;
  return out;
}

describe("SphincsRegistry cryptographic primitives (XMSS + SLH-DSA-128-q64)", () => {
  it("XMSS h=8 (256 leaves): sign & verify leaf 0, mid, and reserved leaf 255", () => {
    const kp = xmssKeygen(8, detBytes(1, 16), detBytes(2, 16));
    assert.equal(kp.publicKey.length, 32);
    assert.equal(xmssSigSize(8), 688);

    for (const idx of [0, 42, 254, 255]) {
      const msg = new TextEncoder().encode(`xmss-h8-leaf-${idx}`);
      const sig = xmssSign(kp, idx, msg);
      assert.equal(sig.length, 688);
      assert.equal(xmssVerify(kp.publicKey, sig, idx, msg, 8), true);

      // Wrong leaf index rejected
      assert.equal(xmssVerify(kp.publicKey, sig, idx ^ 1, msg, 8), false);

      // Corrupted signature byte rejected
      const badSig = new Uint8Array(sig);
      badSig[0] ^= 0x01;
      assert.equal(xmssVerify(kp.publicKey, badSig, idx, msg, 8), false);

      // Corrupted auth path rejected
      const badAuth = new Uint8Array(sig);
      badAuth[sig.length - 1] ^= 0x80;
      assert.equal(xmssVerify(kp.publicKey, badAuth, idx, msg, 8), false);

      // Tampered message rejected
      const badMsg = new Uint8Array(msg);
      badMsg[0] ^= 0xff;
      assert.equal(xmssVerify(kp.publicKey, sig, idx, badMsg, 8), false);
    }
  });

  it("XMSS h=12 (4,096 leaves): sign & verify leaf 0 and reserved leaf 4095", () => {
    const kp = xmssKeygen(12, detBytes(3, 16), detBytes(4, 16));
    assert.equal(xmssSigSize(12), 752);
    const msg = new TextEncoder().encode("xmss-h12-rotation-leaf");
    const sig = xmssSign(kp, 4095, msg);
    assert.equal(sig.length, 752);
    assert.equal(xmssVerify(kp.publicKey, sig, 4095, msg, 12), true);
    assert.equal(xmssVerify(kp.publicKey, sig, 4094, msg, 12), false);
  });

  it("Stateless SLH-DSA-128-q64 (3,168 B): keygen, sign, verify & tamper checks", () => {
    const kp = sphincsQ64Keygen(detBytes(10, 16), detBytes(11, 16), detBytes(12, 16));
    assert.equal(kp.publicKey.length, 32);

    const msg = new TextEncoder().encode("lean-pqc stateless recovery transfer");
    const sig = sphincsQ64Sign(kp, msg);
    assert.equal(sig.length, SLH_DSA_Q64_SIG_SIZE);
    assert.equal(sig.length, 3168);
    assert.equal(sphincsQ64Verify(kp.publicKey, sig, msg), true);

    // Tampered R
    const badR = new Uint8Array(sig);
    badR[0] ^= 0x01;
    assert.equal(sphincsQ64Verify(kp.publicKey, badR, msg), false);

    // Tampered FORS leaf
    const badFors = new Uint8Array(sig);
    badFors[16] ^= 0x01;
    assert.equal(sphincsQ64Verify(kp.publicKey, badFors, msg), false);

    // Tampered HT WOTS+
    const badHt = new Uint8Array(sig);
    badHt[16 + 2464 + 10] ^= 0x01;
    assert.equal(sphincsQ64Verify(kp.publicKey, badHt, msg), false);

    // Tampered message
    const badMsg = new Uint8Array(msg);
    badMsg[0] ^= 0x01;
    assert.equal(sphincsQ64Verify(kp.publicKey, sig, badMsg), false);

    // Wrong PK
    const otherKp = sphincsQ64Keygen(detBytes(20, 16), detBytes(21, 16), detBytes(22, 16));
    assert.equal(sphincsQ64Verify(otherKp.publicKey, sig, msg), false);
  });

  it("SphincsRegistry instruction & domain message encoders match exact ABI lengths", () => {
    const p = detBytes(1, 32);
    const r = detBytes(2, 32);
    const v = detBytes(3, 32);
    const d = detBytes(4, 32);
    const spk = detBytes(5, 32);
    const rpk = detBytes(6, 32);

    assert.equal(buildSphincsTransferMessage(DOM_SPEND_XMSS, p, r, 0, 0n, 1000n, v, d).length, 149);
    assert.equal(buildSphincsTransferMessage(DOM_RECOVER_TRANSFER, p, r, 1, 0n, 5000n, v, d).length, 149);
    assert.equal(buildLeafRotateMessage(p, r, 0, 255n, 16, spk).length, 113);
    assert.equal(buildRecoveryRotateMessage(p, r, 0, 0n, 16, spk, d).length, 145);

    assert.equal(encodeRegisterSphincsIx(16, spk, rpk).length, 69);
    assert.equal(encodeSpendXmssIx(1000n, new Uint8Array(816)).length, 825);
    assert.equal(encodeRotateByLeafIx(16, spk, new Uint8Array(816)).length, 853);

    const dummySig = new Uint8Array(3168);
    const chunks = buildStageSigChunks(dummySig, 900);
    assert.equal(chunks.length, 4); // 900 + 900 + 900 + 468 = 3168
    assert.equal(encodeRotateByRecoveryStagedIx(16, spk, d).length, 69);
    assert.equal(encodeRotateByRecoveryDirectIx(16, spk, d, dummySig).length, 3237);
    assert.equal(encodeRecoverTransferStagedIx(5000n).length, 9);
    assert.equal(encodeRecoverTransferDirectIx(5000n, dummySig).length, 3177);
  });
});
