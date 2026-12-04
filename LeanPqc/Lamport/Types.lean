/-
  LeanPqc.Lamport.Types
  Core data types for Lamport one-time signature scheme.

  Security relies solely on preimage resistance of Keccak-256.
  No number theory, no lattices, no elliptic curves.

  Signature size: 256 * 32 = 8,192 bytes
  Public key size: 512 * 32 = 16,384 bytes
  Security: 256-bit classical, 128-bit quantum (Grover's)
-/

import LeanPqc.Hash.Keccak256

namespace LeanPqc.Lamport

open LeanPqc.Hash

/-- A Lamport private key: two arrays of 256 random 32-byte values.
    `zero[i]` is revealed if message bit `i` is 0.
    `one[i]` is revealed if message bit `i` is 1. -/
structure PrivateKey where
  zero : Array (Array UInt8)  -- 256 entries, each 32 bytes
  one  : Array (Array UInt8)  -- 256 entries, each 32 bytes
  deriving Repr

/-- A Lamport public key: hashes of each private key element. -/
structure PublicKey where
  zero : Array (Array UInt8)  -- 256 hashes
  one  : Array (Array UInt8)  -- 256 hashes
  deriving Repr

/-- A Lamport signature: 256 revealed private key elements. -/
structure Signature where
  elements : Array (Array UInt8)  -- 256 entries
  deriving Repr

/-- Extract bit `i` from a byte array (bit 0 = LSB of byte 0). -/
def getBit (hash : Array UInt8) (i : Nat) : Bool :=
  let byteIdx := i / 8
  let bitIdx := i % 8
  let b := hash.getD byteIdx 0
  (b >>> bitIdx.toUInt8) &&& 1 == 1

end LeanPqc.Lamport
