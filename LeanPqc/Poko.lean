/-
  LeanPqc.Poko
  Programmable Owned Key Operations (Pokos) interface for Solana.

  Pokos are Solana's model for pluggable signature verification. Instead of
  hardcoding Ed25519, a transaction includes a signature + a u8/u16 pointing
  to the program pubkey of the sig-check program the fee payer wants to use.

  This module defines the universal interface that all PQC signature verifiers
  implement. Each scheme is a standalone verifier program that:
    1. Takes a message, signature, and public key as input
    2. Returns valid/invalid
    3. Can be called by the Solana runtime as part of transaction processing

  Supported schemes (matching Toly's target set):
    - Ed25519 (classical, baked in)
    - Falcon-512 (NIST FIPS 206, lattice-based, ~666 B sigs)
    - ML-DSA-65 (NIST FIPS 204, lattice-based, 3,309 B sigs)
    - SPHINCS+-SHA2-128f (NIST FIPS 205, hash-based, 17,088 B sigs)
    - Lamport (hash-based, 8,192 B sigs, one-time)
    - WOTS+ w=16 (hash-based, 2,144 B sigs, one-time)

  Reference: https://x.com/toly tweets Dec 3-5 2026 on PQC migration.
-/

namespace LeanPqc.Poko

/-- Signature schemes supported by the poko framework. -/
inductive Scheme where
  | falcon      -- Falcon-512, NIST FIPS 206, lattice-based
  | mlDsa       -- ML-DSA-65, NIST FIPS 204 (formerly CRYSTALS-Dilithium)
  | sphincs     -- SPHINCS+-SHA2-128f, NIST FIPS 205, hash-based stateless
  | lamport     -- Lamport one-time, hash-based
  | winternitz  -- WOTS+ w=16, hash-based, one-time
  deriving Repr, BEq, DecidableEq

/-- Metadata for each scheme. -/
structure SchemeInfo where
  name         : String
  standard     : String    -- FIPS number or "pre-standard"
  sigBytes     : Nat       -- signature size in bytes
  pkBytes      : Nat       -- public key size in bytes
  secClassical : Nat       -- classical security bits
  secQuantum   : Nat       -- quantum security bits
  stateless    : Bool      -- true = can reuse keys, false = one-time
  deriving Repr

/-- Get scheme metadata. -/
def Scheme.info : Scheme → SchemeInfo
  | .falcon => {
      name := "Falcon-512"
      standard := "FIPS 206"
      sigBytes := 666
      pkBytes := 897
      secClassical := 128
      secQuantum := 103
      stateless := true
    }
  | .mlDsa => {
      name := "ML-DSA-65"
      standard := "FIPS 204"
      sigBytes := 3309
      pkBytes := 1952
      secClassical := 192
      secQuantum := 128
      stateless := true
    }
  | .sphincs => {
      name := "SPHINCS+-SHA2-128f"
      standard := "FIPS 205"
      sigBytes := 17088
      pkBytes := 32
      secClassical := 128
      secQuantum := 128
      stateless := true
    }
  | .lamport => {
      name := "Lamport"
      standard := "pre-standard"
      sigBytes := 8192
      pkBytes := 16384
      secClassical := 256
      secQuantum := 128
      stateless := false
    }
  | .winternitz => {
      name := "WOTS+ w=16"
      standard := "pre-standard"
      sigBytes := 2144
      pkBytes := 2144
      secClassical := 256
      secQuantum := 128
      stateless := false
    }

/-- A poko verification request: the data a sig-check program receives. -/
structure VerifyRequest where
  scheme    : Scheme
  message   : Array UInt8
  signature : Array UInt8
  publicKey : Array UInt8
  deriving Repr

/-- A poko verification result. -/
inductive VerifyResult where
  | valid
  | invalid (reason : String)
  | unsupported (scheme : Scheme)
  deriving Repr, BEq

/-- Check if a result is valid. -/
def VerifyResult.isValid : VerifyResult → Bool
  | .valid => true
  | _ => false

/-- Estimated compute units for on-chain verification.
    These are rough estimates, not benchmarked. Blueshift's solana-falcon512
    measures ~175k CU for Falcon with SHAKE-256 in Rust. Lamport and WOTS+
    estimates are based on per-hash CU costs. ML-DSA and SPHINCS+ are guesses
    pending implementation. Do not use these for precise CU budgeting. -/
def Scheme.estimatedCU : Scheme → Nat
  | .falcon     => 175000   -- blueshift benchmark: ~175k with SHAKE-256 in Rust
  | .mlDsa      => 300000   -- estimate, not benchmarked (NTT + matrix ops)
  | .sphincs    => 500000   -- estimate, not benchmarked (hash-heavy hypertree)
  | .lamport    => 25600    -- 256 hash calls at ~100 CU each
  | .winternitz => 50200    -- ~500 hash calls worst case

/-- All schemes fit within Solana's 1.4M CU transaction budget (estimated). -/
theorem all_schemes_fit_budget : ∀ s : Scheme, s.estimatedCU ≤ 1400000 := by
  intro s; cases s <;> simp [Scheme.estimatedCU]

end LeanPqc.Poko
