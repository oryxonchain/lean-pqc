/-
  LeanPqc.Hash.KeccakSvm
  Stack-based Keccak-f[1600] permutation for lean-svm on-chain use.

  Register-clean, zero-spill round structure with Keccak 6-lane complementing:
  - Complement mask M = {1, 2, 8, 12, 17, 20} applied once before/after 24 rounds,
    reducing Chi bitwise NOTs from 25 -> 5 per round (480 insns saved per permutation).
  - Phase 1 (Theta C): compute 5 column parities into cBuf one column at a time (2 live regs).
  - Phase 2 (Fused Theta D + Rho + Pi): per column x, compute D[x] once in a register,
    then load s[x+5y], XOR D[x], rotate by rho, and store directly to b[pi].
  - Phase 3 (Fused Chi + Iota): process 5 rows from b -> s (5 live regs/row), folding the
    round constant rcVal directly into lane 0 without reloading s[0] or branching on round.
-/
import LeanSVM

open LeanSVM

namespace LeanPqc.Hash.KeccakSvm

/-! ### Bitwise & stack access helpers -/

@[inline] def rotl64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x <<< n) ||| (x >>> (64 - n))

@[inline] def st8 (_buf : Ptr) (idx : Nat) : UInt64 := (idx * 8).toUInt64
@[inline] def ld (buf : Ptr) (idx : Nat) : SolanaM UInt64 := loadU64 buf (st8 buf idx)
@[inline] def sv (buf : Ptr) (idx : Nat) (v : UInt64) : SolanaM Unit := storeU64 buf (st8 buf idx) v

/-! ### Round constants (retained for compatibility) -/

def rc (r : Nat) : UInt64 :=
  match r with
  | 0  => 0x0000000000000001 | 1  => 0x0000000000008082
  | 2  => 0x800000000000808A | 3  => 0x8000000080008000
  | 4  => 0x000000000000808B | 5  => 0x0000000080000001
  | 6  => 0x8000000080008081 | 7  => 0x8000000000008009
  | 8  => 0x000000000000008A | 9  => 0x0000000000000088
  | 10 => 0x0000000080008009 | 11 => 0x000000008000000A
  | 12 => 0x000000008000808B | 13 => 0x800000000000008B
  | 14 => 0x8000000000008089 | 15 => 0x8000000000008003
  | 16 => 0x8000000000008002 | 17 => 0x8000000000000080
  | 18 => 0x000000000000800A | 19 => 0x800000008000000A
  | 20 => 0x8000000080008081 | 21 => 0x8000000000008080
  | 22 => 0x0000000080000001 | 23 => 0x8000000080008008
  | _  => 0

@[inline] private def colXor (s : Ptr) (x : Nat) : SolanaM UInt64 := do
  let a ← ld s x
  let v1 ← ld s (x + 5);  let a := a ^^^ v1
  let v2 ← ld s (x + 10); let a := a ^^^ v2
  let v3 ← ld s (x + 15); let a := a ^^^ v3
  let v4 ← ld s (x + 20); SolanaM.pure (a ^^^ v4)

@[inline] private def thetaRhoPiLane (s b : Ptr) (src dst : Nat) (d rot : UInt64) : SolanaM Unit := do
  let v ← ld s src
  sv b dst (rotl64 (v ^^^ d) rot)

@[inline] private def toggleComplementMask (s : Ptr) : SolanaM Unit := do
  let l1  ← ld s 1;  sv s 1  (l1  ^^^ 0xFFFFFFFFFFFFFFFF)
  let l2  ← ld s 2;  sv s 2  (l2  ^^^ 0xFFFFFFFFFFFFFFFF)
  let l8  ← ld s 8;  sv s 8  (l8  ^^^ 0xFFFFFFFFFFFFFFFF)
  let l12 ← ld s 12; sv s 12 (l12 ^^^ 0xFFFFFFFFFFFFFFFF)
  let l17 ← ld s 17; sv s 17 (l17 ^^^ 0xFFFFFFFFFFFFFFFF)
  let l20 ← ld s 20; sv s 20 (l20 ^^^ 0xFFFFFFFFFFFFFFFF)

/-! ### One full lane-complemented round (only 5 NOTs in Chi, zero spills) -/

def keccakRoundCompRc (s c b : Ptr) (rcVal : UInt64) : SolanaM Unit := do
  -- === PHASE 1: THETA C ===
  let c0 ← colXor s 0; sv c 0 c0
  let c1 ← colXor s 1; sv c 1 c1
  let c2 ← colXor s 2; sv c 2 c2
  let c3 ← colXor s 3; sv c 3 c3
  let c4 ← colXor s 4; sv c 4 c4
  -- === PHASE 2: FUSED THETA D + RHO + PI ===
  let c4' ← ld c 4; let c1' ← ld c 1
  let d0 := c4' ^^^ rotl64 c1' 1
  let v0 ← ld s 0; sv b 0 (v0 ^^^ d0)
  thetaRhoPiLane s b 5  16 d0 36
  thetaRhoPiLane s b 10 7  d0 3
  thetaRhoPiLane s b 15 23 d0 41
  thetaRhoPiLane s b 20 14 d0 18
  let c0' ← ld c 0; let c2' ← ld c 2
  let d1 := c0' ^^^ rotl64 c2' 1
  thetaRhoPiLane s b 1  10 d1 1
  thetaRhoPiLane s b 6  1  d1 44
  thetaRhoPiLane s b 11 17 d1 10
  thetaRhoPiLane s b 16 8  d1 45
  thetaRhoPiLane s b 21 24 d1 2
  let c1'' ← ld c 1; let c3' ← ld c 3
  let d2 := c1'' ^^^ rotl64 c3' 1
  thetaRhoPiLane s b 2  20 d2 62
  thetaRhoPiLane s b 7  11 d2 6
  thetaRhoPiLane s b 12 2  d2 43
  thetaRhoPiLane s b 17 18 d2 15
  thetaRhoPiLane s b 22 9  d2 61
  let c2'' ← ld c 2; let c4'' ← ld c 4
  let d3 := c2'' ^^^ rotl64 c4'' 1
  thetaRhoPiLane s b 3  5  d3 28
  thetaRhoPiLane s b 8  21 d3 55
  thetaRhoPiLane s b 13 12 d3 25
  thetaRhoPiLane s b 18 3  d3 21
  thetaRhoPiLane s b 23 19 d3 56
  let c3'' ← ld c 3; let c0'' ← ld c 0
  let d4 := c3'' ^^^ rotl64 c0'' 1
  thetaRhoPiLane s b 4  15 d4 27
  thetaRhoPiLane s b 9  6  d4 20
  thetaRhoPiLane s b 14 22 d4 39
  thetaRhoPiLane s b 19 13 d4 8
  thetaRhoPiLane s b 24 4  d4 14
  -- === PHASE 3: LANE-COMPLEMENTED CHI + IOTA (only 5 NOTs across all 25 lanes) ===
  -- Row 0 (1 NOT: ~b2)
  let b0 ← ld b 0; let b1 ← ld b 1; let b2 ← ld b 2; let b3 ← ld b 3; let b4 ← ld b 4
  sv s 0 ((b0 ^^^ (b1 ||| b2)) ^^^ rcVal)
  sv s 2 (b2 ^^^ (b3 &&& b4))
  sv s 3 (b3 ^^^ (b4 ||| b0))
  sv s 4 (b4 ^^^ (b0 &&& b1))
  sv s 1 (b1 ^^^ ((b2 ^^^ 0xFFFFFFFFFFFFFFFF) ||| b3))
  -- Row 1 (1 NOT: ~b9)
  let b5 ← ld b 5; let b6 ← ld b 6; let b7 ← ld b 7; let b8 ← ld b 8; let b9 ← ld b 9
  sv s 5 (b5 ^^^ (b6 ||| b7))
  sv s 6 (b6 ^^^ (b7 &&& b8))
  sv s 8 (b8 ^^^ (b9 ||| b5))
  sv s 9 (b9 ^^^ (b5 &&& b6))
  sv s 7 (b7 ^^^ (b8 ||| (b9 ^^^ 0xFFFFFFFFFFFFFFFF)))
  -- Row 2 (1 shared NOT: ~b13 used in both s[12] and s[13])
  let b10 ← ld b 10; let b11 ← ld b 11; let b12 ← ld b 12; let b13 ← ld b 13; let b14 ← ld b 14
  sv s 10 (b10 ^^^ (b11 ||| b12))
  sv s 11 (b11 ^^^ (b12 &&& b13))
  sv s 14 (b14 ^^^ (b10 &&& b11))
  let nb13 := b13 ^^^ 0xFFFFFFFFFFFFFFFF
  sv s 12 (b12 ^^^ (nb13 &&& b14))
  sv s 13 (nb13 ^^^ (b14 ||| b10))
  -- Row 3 (1 shared NOT: ~b18 used in both s[17] and s[18])
  let b15 ← ld b 15; let b16 ← ld b 16; let b17 ← ld b 17; let b18 ← ld b 18; let b19 ← ld b 19
  sv s 15 (b15 ^^^ (b16 &&& b17))
  sv s 16 (b16 ^^^ (b17 ||| b18))
  sv s 19 (b19 ^^^ (b15 ||| b16))
  let nb18 := b18 ^^^ 0xFFFFFFFFFFFFFFFF
  sv s 17 (b17 ^^^ (nb18 ||| b19))
  sv s 18 (nb18 ^^^ (b19 &&& b15))
  -- Row 4 (1 shared NOT: ~b21 used in both s[20] and s[21])
  let b20 ← ld b 20; let b21 ← ld b 21; let b22 ← ld b 22; let b23 ← ld b 23; let b24 ← ld b 24
  sv s 22 (b22 ^^^ (b23 &&& b24))
  sv s 23 (b23 ^^^ (b24 ||| b20))
  sv s 24 (b24 ^^^ (b20 &&& b21))
  let nb21 := b21 ^^^ 0xFFFFFFFFFFFFFFFF
  sv s 20 (b20 ^^^ (nb21 &&& b22))
  sv s 21 (nb21 ^^^ (b22 ||| b23))

/-! ### Full permutation: 24 lane-complemented rounds -/

def keccakF1600 (s c b : Ptr) : SolanaM Unit := do
  toggleComplementMask s
  keccakRoundCompRc s c b 0x0000000000000001
  keccakRoundCompRc s c b 0x0000000000008082
  keccakRoundCompRc s c b 0x800000000000808A
  keccakRoundCompRc s c b 0x8000000080008000
  keccakRoundCompRc s c b 0x000000000000808B
  keccakRoundCompRc s c b 0x0000000080000001
  keccakRoundCompRc s c b 0x8000000080008081
  keccakRoundCompRc s c b 0x8000000000008009
  keccakRoundCompRc s c b 0x000000000000008A
  keccakRoundCompRc s c b 0x0000000000000088
  keccakRoundCompRc s c b 0x0000000080008009
  keccakRoundCompRc s c b 0x000000008000000A
  keccakRoundCompRc s c b 0x000000008000808B
  keccakRoundCompRc s c b 0x800000000000008B
  keccakRoundCompRc s c b 0x8000000000008089
  keccakRoundCompRc s c b 0x8000000000008003
  keccakRoundCompRc s c b 0x8000000000008002
  keccakRoundCompRc s c b 0x8000000000000080
  keccakRoundCompRc s c b 0x000000000000800A
  keccakRoundCompRc s c b 0x800000008000000A
  keccakRoundCompRc s c b 0x8000000080008081
  keccakRoundCompRc s c b 0x8000000000008080
  keccakRoundCompRc s c b 0x0000000080000001
  keccakRoundCompRc s c b 0x8000000080008008
  toggleComplementMask s

/-! ### SHAKE-256 helpers -/

def shakeRate : Nat := 136

@[inline] def xorByteIntoState (st : Ptr) (byteOff : Nat) (val : UInt8) : SolanaM Unit := do
  let laneIdx := byteOff / 8
  let byteInLane := byteOff % 8
  let lane ← ld st laneIdx
  let mask := val.toUInt64 <<< (byteInLane * 8).toUInt64
  sv st laneIdx (lane ^^^ mask)

end LeanPqc.Hash.KeccakSvm
