/-
  LeanPqc.Hash.Keccak256
  Pure, zero-dependency Keccak-256 (FIPS 202 / SHA-3 family) implementation in Lean 4.
  Used as the hash primitive for Lamport and Winternitz signature schemes.

  On-chain, this maps to Solana's `sol_keccak256` syscall.
  Off-chain, this pure implementation lets us prove properties about the hash
  without trusting the syscall.
-/

namespace LeanPqc.Hash

/-- Keccak-f[1600] round constants (24 rounds). -/
def keccakRC : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offsets for Keccak rho step, flattened 5x5. -/
def rotOffsets : Array Nat := #[
   0,  1, 62, 28, 27,
  36, 44,  6, 55, 20,
   3, 10, 43, 25, 39,
  41, 45, 15, 21,  8,
  18,  2, 61, 56, 14]

/-- 64-bit left rotation. -/
@[inline] def rotl64 (x : UInt64) (n : Nat) : UInt64 :=
  let n' := n % 64
  (x <<< n'.toUInt64) ||| (x >>> (64 - n').toUInt64)

/-- Index into a flat 5x5 state array. -/
@[inline] def idx (x y : Nat) : Nat := x * 5 + y

/-- Get element from state at (x, y). -/
@[inline] def getS (s : Array UInt64) (x y : Nat) : UInt64 :=
  s.getD (idx x y) 0

/-- Theta step. -/
def theta (st : Array UInt64) : Array UInt64 :=
  let c : Array UInt64 := Array.range 5 |>.map fun x =>
    getS st x 0 ^^^ getS st x 1 ^^^ getS st x 2 ^^^
    getS st x 3 ^^^ getS st x 4
  let d : Array UInt64 := Array.range 5 |>.map fun x =>
    c.getD ((x + 4) % 5) 0 ^^^ rotl64 (c.getD ((x + 1) % 5) 0) 1
  Array.range 25 |>.map fun i =>
    let x := i / 5
    let y := i % 5
    getS st x y ^^^ d.getD x 0

/-- Rho and Pi steps combined. -/
def rhoPi (st : Array UInt64) : Array UInt64 :=
  let init : Array UInt64 := Array.replicate 25 0
  List.range 5 |>.foldl (fun acc x =>
    List.range 5 |>.foldl (fun acc2 y =>
      let newX := y
      let newY := (2 * x + 3 * y) % 5
      let rot := rotOffsets.getD (x * 5 + y) 0
      let val := rotl64 (getS st x y) rot
      acc2.setIfInBounds (idx newX newY) val
    ) acc
  ) init

/-- Chi step. -/
def chi (st : Array UInt64) : Array UInt64 :=
  Array.range 25 |>.map fun i =>
    let x := i / 5
    let y := i % 5
    getS st x y ^^^ (~~~(getS st ((x + 1) % 5) y) &&& getS st ((x + 2) % 5) y)

/-- Iota step. -/
def iota (st : Array UInt64) (rc : UInt64) : Array UInt64 :=
  st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)

/-- One round of Keccak-f[1600]. -/
def keccakRound (st : Array UInt64) (rc : UInt64) : Array UInt64 :=
  iota (chi (rhoPi (theta st))) rc

/-- Full Keccak-f[1600] permutation (24 rounds). -/
def keccakF (st : Array UInt64) : Array UInt64 :=
  keccakRC.foldl (fun s rc => keccakRound s rc) st

/-- Absorb a single byte into the state at a given byte offset. -/
def absorbByte (st : Array UInt64) (byteIdx : Nat) (b : UInt8) : Array UInt64 :=
  let laneIdx := byteIdx / 8
  let byteInLane := byteIdx % 8
  let mask := b.toUInt64 <<< (byteInLane * 8).toUInt64
  st.setIfInBounds laneIdx (st.getD laneIdx 0 ^^^ mask)

/-- Absorb a block of bytes into the state. -/
def absorbBlock (st : Array UInt64) (block : Array UInt8) : Array UInt64 :=
  List.range block.size |>.foldl (fun s i => absorbByte s i (block.getD i 0)) st

/-- Keccak sponge: absorb with rate = 136 bytes (Keccak-256). -/
partial def absorbAll (st : Array UInt64) (msg : Array UInt8) (offset : Nat) : Array UInt64 :=
  let remaining := msg.size - offset
  if remaining >= 136 then
    let block := msg.extract offset (offset + 136)
    let st' := keccakF (absorbBlock st block)
    absorbAll st' msg (offset + 136)
  else
    let lastBlock := msg.extract offset msg.size
    let padLen := 136 - lastBlock.size
    let padded := if padLen == 1 then
      lastBlock.push 0x81
    else
      let mid := Array.replicate (padLen - 2) (0 : UInt8)
      lastBlock.push 0x01 |>.append mid |>.push 0x80
    keccakF (absorbBlock st padded)

/-- Extract 32 bytes from the state (squeeze). -/
def squeeze256 (st : Array UInt64) : Array UInt8 :=
  List.range 4 |>.foldl (fun acc i =>
    let w := st.getD i 0
    List.range 8 |>.foldl (fun acc2 j =>
      acc2.push (w >>> (j * 8).toUInt64).toUInt8
    ) acc
  ) #[]

/-- Keccak-256 hash function. -/
def keccak256 (msg : Array UInt8) : Array UInt8 :=
  let initState : Array UInt64 := Array.replicate 25 0
  let absorbed := absorbAll initState msg 0
  squeeze256 absorbed

/-- Keccak-256 on a List (convenience). -/
def keccak256L (msg : List UInt8) : List UInt8 :=
  (keccak256 msg.toArray).toList

end LeanPqc.Hash
