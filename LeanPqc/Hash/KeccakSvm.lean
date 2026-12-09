/-
  LeanPqc.Hash.KeccakSvm
  Stack-based Keccak-f[1600] permutation for lean-svm on-chain use.

  Fully unrolled (no List, no Array, no loops). Every step is explicit
  load/store/XOR on stack pointers. Compiles to sBPF via lean-svm.

  State: 25 x u64 = 200 bytes on stack.
  Temp: C (5 x u64 = 40 bytes), B (25 x u64 = 200 bytes).
  Total stack: 440 bytes.
-/
import LeanSVM

open LeanSVM

namespace LeanPqc.Hash.KeccakSvm

/-! ### Bitwise helpers -/

@[inline] def rotl64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x <<< n) ||| (x >>> (64 - n))

/-! ### Stack access helpers -/

@[inline] def st8 (_buf : Ptr) (idx : Nat) : UInt64 := (idx * 8).toUInt64
@[inline] def ld (buf : Ptr) (idx : Nat) : SolanaM UInt64 := loadU64 buf (st8 buf idx)
@[inline] def sv (buf : Ptr) (idx : Nat) (v : UInt64) : SolanaM Unit := storeU64 buf (st8 buf idx) v

/-! ### Round constants -/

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

/-! ### One full round (theta + rho + pi + chi + iota), fully unrolled -/

def keccakRound (s c b : Ptr) (round : Nat) : SolanaM Unit := do
  -- === THETA ===
  -- C[x] = s[x] ^ s[x+5] ^ s[x+10] ^ s[x+15] ^ s[x+20]
  let s0 ← ld s 0;  let s5 ← ld s 5;  let s10 ← ld s 10; let s15 ← ld s 15; let s20 ← ld s 20
  sv c 0 (s0 ^^^ s5 ^^^ s10 ^^^ s15 ^^^ s20)
  let s1 ← ld s 1;  let s6 ← ld s 6;  let s11 ← ld s 11; let s16 ← ld s 16; let s21 ← ld s 21
  sv c 1 (s1 ^^^ s6 ^^^ s11 ^^^ s16 ^^^ s21)
  let s2 ← ld s 2;  let s7 ← ld s 7;  let s12 ← ld s 12; let s17 ← ld s 17; let s22 ← ld s 22
  sv c 2 (s2 ^^^ s7 ^^^ s12 ^^^ s17 ^^^ s22)
  let s3 ← ld s 3;  let s8 ← ld s 8;  let s13 ← ld s 13; let s18 ← ld s 18; let s23 ← ld s 23
  sv c 3 (s3 ^^^ s8 ^^^ s13 ^^^ s18 ^^^ s23)
  let s4 ← ld s 4;  let s9 ← ld s 9;  let s14 ← ld s 14; let s19 ← ld s 19; let s24 ← ld s 24
  sv c 4 (s4 ^^^ s9 ^^^ s14 ^^^ s19 ^^^ s24)
  -- D[x] = C[(x+4)%5] ^ rotl(C[(x+1)%5], 1)
  let c0 ← ld c 0; let c1 ← ld c 1; let c2 ← ld c 2; let c3 ← ld c 3; let c4 ← ld c 4
  let d0 := c4 ^^^ rotl64 c1 1
  let d1 := c0 ^^^ rotl64 c2 1
  let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1
  let d4 := c3 ^^^ rotl64 c0 1
  -- s[i] ^= D[x] for each lane
  sv s 0  (s0  ^^^ d0); sv s 1  (s1  ^^^ d1); sv s 2  (s2  ^^^ d2); sv s 3  (s3  ^^^ d3); sv s 4  (s4  ^^^ d4)
  sv s 5  (s5  ^^^ d0); sv s 6  (s6  ^^^ d1); sv s 7  (s7  ^^^ d2); sv s 8  (s8  ^^^ d3); sv s 9  (s9  ^^^ d4)
  sv s 10 (s10 ^^^ d0); sv s 11 (s11 ^^^ d1); sv s 12 (s12 ^^^ d2); sv s 13 (s13 ^^^ d3); sv s 14 (s14 ^^^ d4)
  sv s 15 (s15 ^^^ d0); sv s 16 (s16 ^^^ d1); sv s 17 (s17 ^^^ d2); sv s 18 (s18 ^^^ d3); sv s 19 (s19 ^^^ d4)
  sv s 20 (s20 ^^^ d0); sv s 21 (s21 ^^^ d1); sv s 22 (s22 ^^^ d2); sv s 23 (s23 ^^^ d3); sv s 24 (s24 ^^^ d4)
  -- === RHO + PI ===
  -- b[pi[i]] = rotl(s[i], rho[i])
  -- Rho offsets:  0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14
  -- Pi indices:   0,10,20,5,15, 16,1,11,21,6,  7,17,2,12,22,  23,8,18,3,13, 14,24,9,19,4
  let t0 ← ld s 0;  sv b 0  t0  -- rotl 0 is identity
  let t1 ← ld s 1;  sv b 10 (rotl64 t1 1)
  let t2 ← ld s 2;  sv b 20 (rotl64 t2 62)
  let t3 ← ld s 3;  sv b 5  (rotl64 t3 28)
  let t4 ← ld s 4;  sv b 15 (rotl64 t4 27)
  let t5 ← ld s 5;  sv b 16 (rotl64 t5 36)
  let t6 ← ld s 6;  sv b 1  (rotl64 t6 44)
  let t7 ← ld s 7;  sv b 11 (rotl64 t7 6)
  let t8 ← ld s 8;  sv b 21 (rotl64 t8 55)
  let t9 ← ld s 9;  sv b 6  (rotl64 t9 20)
  let t10 ← ld s 10; sv b 7  (rotl64 t10 3)
  let t11 ← ld s 11; sv b 17 (rotl64 t11 10)
  let t12 ← ld s 12; sv b 2  (rotl64 t12 43)
  let t13 ← ld s 13; sv b 12 (rotl64 t13 25)
  let t14 ← ld s 14; sv b 22 (rotl64 t14 39)
  let t15 ← ld s 15; sv b 23 (rotl64 t15 41)
  let t16 ← ld s 16; sv b 8  (rotl64 t16 45)
  let t17 ← ld s 17; sv b 18 (rotl64 t17 15)
  let t18 ← ld s 18; sv b 3  (rotl64 t18 21)
  let t19 ← ld s 19; sv b 13 (rotl64 t19 8)
  let t20 ← ld s 20; sv b 14 (rotl64 t20 18)
  let t21 ← ld s 21; sv b 24 (rotl64 t21 2)
  let t22 ← ld s 22; sv b 9  (rotl64 t22 61)
  let t23 ← ld s 23; sv b 19 (rotl64 t23 56)
  let t24 ← ld s 24; sv b 4  (rotl64 t24 14)
  -- === CHI ===
  -- s[x + 5y] = b[x + 5y] ^ (~b[(x+1)%5 + 5y] & b[(x+2)%5 + 5y])
  let b0 ← ld b 0; let b1 ← ld b 1; let b2 ← ld b 2; let b3 ← ld b 3; let b4 ← ld b 4
  sv s 0 (b0 ^^^ ((b1 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b2))
  sv s 1 (b1 ^^^ ((b2 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b3))
  sv s 2 (b2 ^^^ ((b3 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b4))
  sv s 3 (b3 ^^^ ((b4 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b0))
  sv s 4 (b4 ^^^ ((b0 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b1))
  let b5 ← ld b 5; let b6 ← ld b 6; let b7 ← ld b 7; let b8 ← ld b 8; let b9 ← ld b 9
  sv s 5 (b5 ^^^ ((b6 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b7))
  sv s 6 (b6 ^^^ ((b7 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b8))
  sv s 7 (b7 ^^^ ((b8 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b9))
  sv s 8 (b8 ^^^ ((b9 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b5))
  sv s 9 (b9 ^^^ ((b5 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b6))
  let b10 ← ld b 10; let b11 ← ld b 11; let b12 ← ld b 12; let b13 ← ld b 13; let b14 ← ld b 14
  sv s 10 (b10 ^^^ ((b11 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b12))
  sv s 11 (b11 ^^^ ((b12 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b13))
  sv s 12 (b12 ^^^ ((b13 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b14))
  sv s 13 (b13 ^^^ ((b14 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b10))
  sv s 14 (b14 ^^^ ((b10 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b11))
  let b15 ← ld b 15; let b16 ← ld b 16; let b17 ← ld b 17; let b18 ← ld b 18; let b19 ← ld b 19
  sv s 15 (b15 ^^^ ((b16 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b17))
  sv s 16 (b16 ^^^ ((b17 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b18))
  sv s 17 (b17 ^^^ ((b18 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b19))
  sv s 18 (b18 ^^^ ((b19 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b15))
  sv s 19 (b19 ^^^ ((b15 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b16))
  let b20 ← ld b 20; let b21 ← ld b 21; let b22 ← ld b 22; let b23 ← ld b 23; let b24 ← ld b 24
  sv s 20 (b20 ^^^ ((b21 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b22))
  sv s 21 (b21 ^^^ ((b22 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b23))
  sv s 22 (b22 ^^^ ((b23 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b24))
  sv s 23 (b23 ^^^ ((b24 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b20))
  sv s 24 (b24 ^^^ ((b20 ^^^ 0xFFFFFFFFFFFFFFFF) &&& b21))
  -- === IOTA ===
  let v0 ← ld s 0
  sv s 0 (v0 ^^^ rc round)

/-! ### Full permutation: 24 rounds -/

def keccakF1600 (s c b : Ptr) : SolanaM Unit := do
  keccakRound s c b 0;  keccakRound s c b 1;  keccakRound s c b 2;  keccakRound s c b 3
  keccakRound s c b 4;  keccakRound s c b 5;  keccakRound s c b 6;  keccakRound s c b 7
  keccakRound s c b 8;  keccakRound s c b 9;  keccakRound s c b 10; keccakRound s c b 11
  keccakRound s c b 12; keccakRound s c b 13; keccakRound s c b 14; keccakRound s c b 15
  keccakRound s c b 16; keccakRound s c b 17; keccakRound s c b 18; keccakRound s c b 19
  keccakRound s c b 20; keccakRound s c b 21; keccakRound s c b 22; keccakRound s c b 23

/-! ### SHAKE-256 helpers -/

def shakeRate : Nat := 136

@[inline] def xorByteIntoState (st : Ptr) (byteOff : Nat) (val : UInt8) : SolanaM Unit := do
  let laneIdx := byteOff / 8
  let byteInLane := byteOff % 8
  let lane ← ld st laneIdx
  let mask := val.toUInt64 <<< (byteInLane * 8).toUInt64
  sv st laneIdx (lane ^^^ mask)

end LeanPqc.Hash.KeccakSvm
