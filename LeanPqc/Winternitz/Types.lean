/-
  LeanPqc.Winternitz.Types
  Core data types for WOTS+ (Winternitz One-Time Signature Plus).

  w=16: process 4 bits at a time, 67 chains total.
  Signature: 2,144 bytes (3.8x smaller than Lamport).
  Same quantum security level.
-/

import LeanPqc.Hash.Keccak256

namespace LeanPqc.Winternitz

open LeanPqc.Hash

/-- Winternitz parameter. -/
def w : Nat := 16

/-- Bits per chunk. -/
def logW : Nat := 4

/-- Number of message chunks. -/
def msgChunks : Nat := 64

/-- Number of checksum chunks. -/
def csumChunks : Nat := 3

/-- Total chains. -/
def totalChains : Nat := msgChunks + csumChunks

/-- A WOTS+ private key. -/
structure PrivateKey where
  chains : Array (Array UInt8)
  deriving Repr

/-- A WOTS+ public key. -/
structure PublicKey where
  chains : Array (Array UInt8)
  deriving Repr

/-- A WOTS+ signature. -/
structure Signature where
  chains : Array (Array UInt8)
  deriving Repr

/-- Extract a 4-bit chunk from a byte array. -/
def getChunk (data : Array UInt8) (chunkIdx : Nat) : Nat :=
  let byteIdx := chunkIdx / 2
  let nibbleHigh := chunkIdx % 2 == 1
  let b := data.getD byteIdx 0
  if nibbleHigh then
    (b >>> 4).toNat
  else
    (b &&& 0x0F).toNat

/-- Compute the checksum over message chunks. -/
def computeChecksum (msgHash : Array UInt8) : Nat :=
  List.range msgChunks |>.foldl (fun acc i =>
    acc + (w - 1 - getChunk msgHash i)
  ) 0

/-- Encode checksum as 3 nibbles. -/
def checksumToChunks (csum : Nat) : Array Nat :=
  #[csum &&& 0xF, (csum >>> 4) &&& 0xF, (csum >>> 8) &&& 0xF]

/-- Get all chunk values: 64 message + 3 checksum = 67. -/
def allChunks (msgHash : Array UInt8) : Array Nat :=
  let msgC := Array.range msgChunks |>.map (getChunk msgHash)
  let csum := computeChecksum msgHash
  let csumC := checksumToChunks csum
  msgC.append csumC

end LeanPqc.Winternitz
