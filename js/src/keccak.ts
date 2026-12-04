import { keccak256 as keccak256Hash } from "js-sha3";

/**
 * Keccak-256 hash returning a Uint8Array.
 * Matches the pure Lean implementation in LeanPqc.Hash.Keccak256.
 */
export function keccak256(data: Uint8Array): Uint8Array {
  return new Uint8Array(keccak256Hash.arrayBuffer(data));
}
