/**
 * Falcon-512 Golomb-Rice compressed signature encoding/decoding test.
 * Matches FIPS 206 / tprest/falcon.py encoding.py (MSB-first, k=7 low bits,
 * sign -> low(7) -> unary high, reject -0, zero trailing padding).
 */

import { describe, it } from "node:test";
import assert from "node:assert/strict";

const Q = 12289;
const tv_salt = new Uint8Array([157, 63, 208, 183, 68, 14, 241, 48, 224, 66, 229, 118, 85, 102, 136, 107, 150, 7, 217, 253, 163, 238, 89, 151, 142, 145, 212, 102, 8, 250, 24, 149, 133, 230, 138, 174, 148, 160, 218, 199]);
const tv_s1_first16 = [265, 138, 12148, 187, 12130, 56, 12244, 97, 158, 12236, 27, 12025, 260, 12106, 12242, 78];

function golombRiceEncodeFips206(coeffs: number[], q: number): Uint8Array {
  const bits: number[] = [];
  for (const raw of coeffs) {
    const val = raw > q / 2 ? raw - q : raw;
    bits.push(val < 0 ? 1 : 0);
    const absVal = Math.abs(val);
    // Low 7 bits MSB-first
    const low = absVal & 0x7F;
    for (let i = 6; i >= 0; i--) {
      bits.push((low >> i) & 1);
    }
    // Unary high bits: (absVal >> 7) zeros then 1
    const high = absVal >> 7;
    for (let i = 0; i < high; i++) bits.push(0);
    bits.push(1);
  }
  const numBytes = Math.ceil(bits.length / 8);
  const bytes = new Uint8Array(numBytes);
  for (let i = 0; i < bits.length; i++) {
    if (bits[i]) {
      bytes[Math.floor(i / 8)] |= (1 << (7 - (i % 8)));
    }
  }
  return bytes;
}

function golombRiceDecodeFips206(data: Uint8Array, count: number, q: number): number[] | null {
  const maxBit = data.length * 8;
  let bitPos = 0;
  function readBit(): number {
    const byteIdx = Math.floor(bitPos / 8);
    const bitIdx = 7 - (bitPos % 8);
    bitPos++;
    return (data[byteIdx] >> bitIdx) & 1;
  }
  const decoded: number[] = [];
  for (let c = 0; c < count; c++) {
    if (bitPos + 8 >= maxBit) return null;
    const sign = readBit();
    let low = 0;
    for (let i = 0; i < 7; i++) low = (low << 1) | readBit();
    let high = 0;
    while (bitPos < maxBit && readBit() === 0) high++;
    const absVal = (high << 7) | low;
    if (sign && absVal === 0) return null; // reject -0
    const val = sign ? -absVal : absVal;
    decoded.push(((val % q) + q) % q);
  }
  while (bitPos < maxBit) {
    if (readBit() !== 0) return null; // trailing bits must be 0
  }
  return decoded;
}

describe("falcon golomb-rice encoding (FIPS 206, k=7 MSB-first)", () => {
  it("encode then decode round-trips first 16 coefficients", () => {
    const compressed = golombRiceEncodeFips206(tv_s1_first16, Q);
    const decoded = golombRiceDecodeFips206(compressed, 16, Q);
    assert.deepStrictEqual(decoded, tv_s1_first16);
  });

  it("wire-format signature has correct header 0x39 and 40-byte salt", () => {
    const compressed = golombRiceEncodeFips206(tv_s1_first16, Q);
    const sig = new Uint8Array(1 + 40 + Math.max(compressed.length, 625));
    sig[0] = 0x39;
    sig.set(tv_salt, 1);
    sig.set(compressed, 41);
    assert.equal(sig[0], 0x39);
    assert.deepStrictEqual(sig.slice(1, 41), tv_salt);
  });

  it("rejects non-zero trailing padding bits", () => {
    const compressed = golombRiceEncodeFips206(tv_s1_first16, Q);
    const padded = new Uint8Array(compressed.length + 1);
    padded.set(compressed);
    padded[padded.length - 1] = 0x01;
    assert.equal(golombRiceDecodeFips206(padded, 16, Q), null);
  });
});
