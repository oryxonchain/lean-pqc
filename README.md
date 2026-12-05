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
| `LeanPqc.Hash.Keccak256` | Pure Keccak-256 (FIPS 202) | - | 11 NIST vectors verified |
| `LeanPqc.Lamport` | Lamport one-time signatures | 8,192 B | End-to-end correctness proved, round-trip tested |
| `LeanPqc.Winternitz` | WOTS+ w=16 | 2,144 B | End-to-end correctness proved, round-trip tested |
| `LeanPqc.Hash.Shake256` | SHAKE-256 XOF (FIPS 202) | - | NIST vectors verified |
| `LeanPqc.Falcon` | Falcon-512 (NIST Level I) | ~666 B | Poly arithmetic, SHAKE-256 hashToPoint. No end-to-end verification yet. |
| `LeanPqc.Keccak256` | `sol_keccak256` syscall model | - | Null-safety proved, follows lean-svm sysSha256 pattern |
| `PqcExamples.PqcVault` | PQ-gated vault using lean-svm API | - | Conservation of lamports proved. See [deployment status](#deployment-status). |
| `LeanPqc.Multisig` | N-of-M threshold multisig | - | Lamport + WOTS+ verification wired in. Falcon returns false (not yet testable). |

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

### Theorems (22 kernel-checked, zero sorry)

**Lamport:** `verify_sign_correct` (verify . sign = true), `verify_element_correct`, `sign_length`, `derivePublicKey_zero_length`, `derivePublicKey_one_length`

**WOTS+:** `verify_sign_correct` (verify . sign = true), `hashIter_compose` (hash^m(hash^n(x)) = hash^(n+m)(x)), `hashIter_split`, `derivePublicKey_length`, `sign_length`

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

## Deployment status

PqcVault builds in Lean 4 and all proofs are kernel-checked. It uses the lean-svm `SolanaM` monad, `AccountView`, and `Input.parse3` APIs directly, following the same patterns as lean-svm's own Vault and AMM examples.

**PqcVault cannot compile to sBPF and deploy on Solana yet.** The program requires `sol_keccak256`, which lean-svm does not model. We filed [lean-svm issue #17](https://github.com/aeyakovenko/lean-svm/issues/17) requesting this syscall. Our `sysKeccak256` model follows the identical interface as lean-svm's `sysSha256` and will be a drop-in replacement when the syscall lands.

The PqcVault example currently uses `numElements = 8` for fast `#eval` testing. **Production deployments must use `numElements = 256`** (256-bit security) or at minimum 128 (128-bit quantum security via Grover's bound). 8 elements provides only 8 bits of security and is trivially brute-forceable.

## JavaScript library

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

### Cross-verification

The JS library implements the same algorithms as the formally verified Lean code. To confirm they produce identical outputs for the same inputs, run:

```
cd js && npm test
```

The cross-verification test uses a fixed seed (`0x42`), generates keys, signs a known message, and compares the resulting Keccak-256 hashes, public keys, and signatures against hardcoded values extracted from Lean `#eval` output. If the JS library ever diverges from the Lean implementation, this test fails.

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

- [x] Keccak-256 pure implementation (11 NIST vectors)
- [x] SHAKE-256 XOF (NIST vectors)
- [x] Lamport signatures with correctness proof (`verify_sign_correct`)
- [x] WOTS+ signatures with correctness proof (`verify_sign_correct`)
- [x] Falcon-512 poly arithmetic + SHAKE-256 hashToPoint
- [x] lean-svm dependency integration
- [x] PqcVault example using lean-svm API
- [x] Conservation of lamports proof for PqcVault
- [x] Multi-scheme multisig (Lamport + WOTS+ + Falcon)
- [x] JavaScript signing library (Lamport + WOTS+ key gen, sign, verify, serialize)
- [x] Devnet testing ([lean-pqc-devnet](https://github.com/oryxonchain/lean-pqc-devnet))
- [x] Cross-verification: JS outputs match Lean `#eval` outputs for same inputs
- [ ] Falcon-512 end-to-end signature verification (test vector needed)
- [ ] Multisig round-trip test
- [ ] `sol_keccak256` in lean-svm ([issue #17](https://github.com/aeyakovenko/lean-svm/issues/17))
- [ ] PqcVault sBPF deployment on devnet
- [ ] Publish JS library to npm

## Prior art

- [blueshift](https://x.com/blueshift): Falcon and Winternitz in Rust for Solana (no proofs)
- [SIMD-0461](https://github.com/solana-foundation/solana-improvement-documents/pull/461): Falcon syscall proposal (closed)
- [lean-svm](https://github.com/aeyakovenko/lean-svm): The Lean 4 to sBPF compiler and verification SDK
- [percolator-lean](https://github.com/aeyakovenko/percolator-lean): Formally verified perps DEX on lean-svm

## License

Apache-2.0

## Support

6UAfpWxmzmGqaFn6fswKKQtVua7PpCzZ9a9cAC8uwnKZ
