/-
  LeanPqc.Hash.Keccak256
  Pure, zero-dependency Keccak-256 (FIPS 202) implementation in Lean 4.

  State is a flat array of 25 UInt64 lanes.
  Lane index i corresponds to coordinates (x, y) = (i % 5, i / 5).
  FIPS 202 section 3.1.2: A[x,y] is at flat index 5*y + x.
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

/-- Rho rotation offsets, indexed by flat lane index (x + 5*y). -/
def rhoOffsets : Array Nat := #[
   0, 1, 62, 28, 27, 36, 44, 6, 55, 20,
   3, 10, 43, 25, 39, 41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

/-- Pi permutation: piLane[i] = source lane for destination lane i.
    pi: A'[y, 2x+3y mod 5] = A[x, y]
    dest = (2x+3y)%5 + 5*y... no, dest_x = y, dest_y = (2x+3y)%5
    dest flat index = dest_x + 5*dest_y = y + 5*((2x+3y)%5)
    For source flat index i = x + 5*y: x = i%5, y = i/5. -/
def piLane : Array Nat := #[
  0, 6, 12, 18, 24, 3, 9, 10, 16, 22,
  1, 7, 13, 19, 20, 4, 5, 11, 17, 23,
  2, 8, 14, 15, 21]

@[inline] def rotl64 (x : UInt64) (n : Nat) : UInt64 :=
  if n == 0 then x
  else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- One round of Keccak-f[1600]. -/
def keccakRound (st : Array UInt64) (rc : UInt64) : Array UInt64 :=
  -- θ (theta)
  let c := Array.range 5 |>.map fun x =>
    st.getD x 0 ^^^ st.getD (x+5) 0 ^^^ st.getD (x+10) 0 ^^^
    st.getD (x+15) 0 ^^^ st.getD (x+20) 0
  let st := Array.range 25 |>.map fun i =>
    let x := i % 5
    let d := c.getD ((x+4)%5) 0 ^^^ rotl64 (c.getD ((x+1)%5) 0) 1
    st.getD i 0 ^^^ d
  -- ρ (rho) + π (pi)
  let st2 := Array.range 25 |>.map fun i =>
    let src := piLane.getD i 0
    rotl64 (st.getD src 0) (rhoOffsets.getD src 0)
  -- χ (chi)
  let st3 := Array.range 25 |>.map fun i =>
    let x := i % 5
    let y := i / 5
    st2.getD i 0 ^^^ (~~~(st2.getD (((x+1)%5) + 5*y) 0) &&& st2.getD (((x+2)%5) + 5*y) 0)
  -- ι (iota)
  st3.setIfInBounds 0 (st3.getD 0 0 ^^^ rc)

/-- Full Keccak-f[1600] permutation (24 rounds). -/
def keccakF (st : Array UInt64) : Array UInt64 :=
  keccakRC.foldl (fun s rc => keccakRound s rc) st

/-- Absorb a byte into the state. -/
def absorbByte (st : Array UInt64) (byteIdx : Nat) (b : UInt8) : Array UInt64 :=
  let laneIdx := byteIdx / 8
  let byteInLane := byteIdx % 8
  let mask := b.toUInt64 <<< (byteInLane * 8).toUInt64
  st.setIfInBounds laneIdx (st.getD laneIdx 0 ^^^ mask)

/-- Absorb a block of bytes into the state. -/
def absorbBlock (st : Array UInt64) (block : Array UInt8) : Array UInt64 :=
  List.range block.size |>.foldl (fun s i => absorbByte s i (block.getD i 0)) st

/-- Keccak sponge: absorb with rate = 136 bytes (Keccak-256). -/
def absorbAll (st : Array UInt64) (msg : Array UInt8) (offset : Nat) : Array UInt64 :=
  if h : offset + 136 ≤ msg.size then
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
termination_by msg.size - offset
decreasing_by omega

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
