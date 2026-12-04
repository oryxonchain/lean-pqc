# lean-pqc

> **Status: In Development** -- APIs may change. Use for testing and devnet experimentation.

Formally verified post-quantum cryptographic signature verification for Solana, written in Lean 4.

Imports [lean-svm](https://github.com/aeyakovenko/lean-svm) as a dependency. Zero `sorry`. Zero custom axioms.

## Why

On December 1, 2026, the NSA issued an emergency advisory urging immediate transition to post-quantum cryptography. AI companies disclosed classical attacks weakening 256-bit elliptic curves (P-256, Ed25519, secp256k1). Schneier confirmed P-256 is broken. Eight companies (Amazon, Anthropic, Apple, Cloudflare, Google, Microsoft, OpenAI, Oracle) published a joint statement.

Every Solana wallet uses Ed25519. Every EVM wallet uses secp256k1. Same math family.

Solana programs can verify post-quantum signatures today using PDAs, no protocol change needed. This project provides the verified building blocks.

## What's here

| Module | What | Sig Size | Status |
|---|---|---|---|
| `LeanPqc.Hash.Keccak256` | Pure Keccak-256 (FIPS 202) | - | Builds, used throughout |
| `LeanPqc.Lamport` | Lamport one-time signatures | 8,192 B | End-to-end correctness proved, round-trip tested |
| `LeanPqc.Winternitz` | WOTS+ w=16 | 2,144 B | 5 theorems, round-trip tested |
| `LeanPqc.Hash.Shake256` | SHAKE-256 XOF (FIPS 202) | - | NIST vectors verified |
| `LeanPqc.Falcon` | Falcon-512 (NIST Level I) | ~666 B | SHAKE-256 hashToPoint with rejection sampling, poly arithmetic |
| `LeanPqc.Keccak256` | `sol_keccak256` syscall model | - | Null-safety + determinism proved |
| `PqcExamples.PqcVault` | PQ-gated vault using lean-svm API | - | Conservation of lamports proved |



### Build-time tests

```
PASS: Keccak-256('') matches known vector
PASS: Keccak-256('abc') matches known vector
PASS: Lamport sign-then-verify succeeded
PASS: Wrong message correctly rejected
PASS: WOTS+ sign-then-verify succeeded
PASS: WOTS+ wrong message correctly rejected
PASS: SHAKE-256('', 32) matches NIST vector
PASS: SHAKE-256('abc', 32) matches NIST vector
```

### Theorems (20 kernel-checked, zero sorry, zero trivial rfl)

**Lamport:** `verify_sign_correct` (verify ∘ sign = true), `verify_element_correct`, `sign_length`, `derivePublicKey_zero_length`, `derivePublicKey_one_length`

**WOTS+:** `hashIter_compose` (hash^m(hash^n(x)) = hash^(n+m)(x)), `hashIter_split`, `derivePublicKey_length`, `sign_length`

**Falcon-512:** `q_mod_2n`, `poly_zero_size`, `poly_add_size`, `poly_sub_size`, `poly_neg_size`

**Multisig:** `no_sigs_no_approval`, `threshold_zero_always_met`, `falcon_signer_always_fails`, `verify_deterministic`

**Syscall:** `sysKeccak256_null_safe`

**PqcVault:** `pqcVault_transfer_conserves_lamports`

### On Solana

Both hash-based schemes can be verified on-chain today:
- Lamport: ~256 `sol_keccak256` calls = ~25,600 CU
- WOTS+: ~500 `sol_keccak256` calls = ~50,200 CU (worst case)
- Both fit in a single transaction (1.4M CU budget)

The pattern: a Solana program holds funds in a PDA. Withdrawals require a valid post-quantum signature verified on-chain. No protocol changes needed.

## JavaScript Library

```
npm install @oryxonchain/lean-pqc --registry=https://npm.pkg.github.com
```

```typescript
import { lamport, winternitz } from '@oryxonchain/lean-pqc'

// Generate keys (use generatePrivateKeyFromSeed for deterministic testing)
const sk = lamport.generatePrivateKey()
const pk = lamport.derivePublicKey(sk)

// Sign and verify
const msg = new Uint8Array([1, 2, 3])
const sig = lamport.sign(sk, msg)
lamport.verify(pk, sig, msg) // true

// Serialize for on-chain submission
const sigBytes = lamport.serializeSignature(sig) // 8192 bytes
```

WOTS+ works the same way with 3.8x smaller signatures (2,144 vs 8,192 bytes).

In development. Use for devnet testing and experimentation.

## Building

Requires Lean 4.36.0 (see `lean-toolchain`).

```
lake update
lake build
```

First build fetches lean-svm (~10 min on the compiler/verify modules). Subsequent builds are incremental.

## lean-svm

Built on [lean-svm](https://github.com/aeyakovenko/lean-svm) as a Lake dependency. Uses the `SolanaM` monad, `SvmState`, and `AccountView` APIs directly.

## Roadmap

- [x] Keccak-256 pure implementation
- [x] Lamport signatures with proofs + round-trip test
- [x] WOTS+ signatures with proofs + round-trip test
- [x] Falcon-512 verification with polynomial proofs
- [x] lean-svm dependency integration
- [x] PqcVault example using lean-svm API
- [x] Conservation of lamports proof for PqcVault
- [x] Falcon-512 SHAKE-256 XOF with rejection sampling hashToPoint
- [x] End-to-end correctness proof (`verify_sign_correct`)
- [x] On-chain Lamport verification via Keccak-256 in PqcVault
- [x] Multi-scheme multisig (Lamport + WOTS+ + Falcon)
- [x] JavaScript signing library (Lamport + WOTS+ key gen, sign, verify, serialize)
- [x] Devnet testing ([lean-pqc-devnet](https://github.com/oryxonchain/lean-pqc-devnet))

## Prior art

- [blueshift](https://x.com/blueshift): Falcon and Winternitz in Rust for Solana (no proofs)
- [SIMD-0461](https://github.com/solana-foundation/solana-improvement-documents/pull/461): Falcon syscall proposal (closed)
- [lean-svm](https://github.com/aeyakovenko/lean-svm): The Lean 4 to sBPF compiler and verification SDK
- [percolator-lean](https://github.com/aeyakovenko/percolator-lean): Formally verified perps DEX on lean-svm

## License

Apache-2.0

## Support

6UAfpWxmzmGqaFn6fswKKQtVua7PpCzZ9a9cAC8uwnKZ
