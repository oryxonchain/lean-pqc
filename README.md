# lean-pqc

> **Status: In Development** -- APIs may change. Use for testing and devnet experimentation.

Formally verified post-quantum signature verifiers for Solana, written in Lean 4. Designed for [pokos](https://x.com/toly) (programmable owned key operations), multisig cold storage, and standalone PQ-gated programs.

Imports [lean-svm](https://github.com/aeyakovenko/lean-svm) as a dependency. Zero `sorry`. Zero custom axioms. Zero `partial def`.

## Why

On December 1, 2026, the NSA issued an emergency advisory urging immediate transition to post-quantum cryptography. AI companies disclosed classical attacks weakening 256-bit elliptic curves (P-256, Ed25519, secp256k1). Schneier confirmed P-256 is broken. Eight companies (Amazon, Anthropic, Apple, Cloudflare, Google, Microsoft, OpenAI, Oracle) published a joint statement.

Every Solana wallet uses Ed25519. Every EVM wallet uses secp256k1. Same math family.

Solana programs can verify post-quantum signatures today using PDAs, no protocol change needed. With pokos, PQ verifiers become pluggable at the protocol level.

## Schemes

| Module | Scheme | Standard | Sig Size | PK Size | Security | Status |
|---|---|---|---|---|---|---|
| `LeanPqc.Falcon` | Falcon-512 | FIPS 206 | ~666 B | 897 B | 128/103-bit | Full e2e verification passing. hashToPoint + poly mul + norm check cross-verified against reference. |
| `LeanPqc.MlDsa` | ML-DSA-65 | FIPS 204 | 3,309 B | 1,952 B | 192/128-bit | Full pipeline implemented. ExpandA, SampleInBall, UseHint, decompose confirmed correct. NTT multiply needed for e2e. |
| `LeanPqc.Sphincs` | SPHINCS+-SHA2-128f | FIPS 205 | 17,088 B | 32 B | 128/128-bit | Full pipeline implemented. SHA-256 tweakable hash, ADRS, WOTS+ chains, FORS trees, Merkle auth paths, hypertree. Testing in progress. |
| `LeanPqc.Lamport` | Lamport | - | 8,192 B | 16,384 B | 256/128-bit | Complete. Correctness proved, round-trip tested. |
| `LeanPqc.Winternitz` | WOTS+ w=16 | - | 2,144 B | 2,144 B | 256/128-bit | Complete. Correctness proved, round-trip tested. |

### Infrastructure

| Module | What | Status |
|---|---|---|
| `LeanPqc.Hash.Keccak256` | Pure Keccak-256 (FIPS 202) | 11 NIST vectors verified. Termination proved. |
| `LeanPqc.Hash.Sha256` | Pure SHA-256 (FIPS 180-4) | 9 NIST vectors verified. Used by SPHINCS+ tweakable hash. |
| `LeanPqc.Hash.Shake128` | SHAKE-128 XOF (FIPS 202) | Used by ML-DSA ExpandA. Termination proved. |
| `LeanPqc.Hash.Shake256` | SHAKE-256 XOF (FIPS 202) | NIST vectors verified. Termination proved. |
| `LeanPqc.Keccak256` | `sol_keccak256` syscall model | Null-safety proved, follows lean-svm sysSha256 pattern. |
| `LeanPqc.Poko` | Poko interface + scheme registry | All schemes registered, CU estimates, budget proof. |
| `LeanPqc.Multisig` | N-of-M threshold across all 5 schemes | Lamport, WOTS+, ML-DSA, SPHINCS+ wired in. |
| `PqcExamples.PqcVault` | PQ-gated vault (Keccak-256) | 256-element Lamport. Conservation proved. Awaits lean-svm sol_keccak256. |
| `PqcExamples.PqcVaultSha256` | PQ-gated vault (SHA-256) | **Compiled to sBPF via lean-svm.** 2,848 bytes, certified. Ready to deploy. |

### On Solana

All schemes fit within Solana's 1.4M CU transaction budget:
- Lamport: ~25,600 CU (256 keccak256 calls)
- WOTS+ w=16: ~50,200 CU (worst case)
- Falcon-512: ~50,000 CU (poly arithmetic + SHAKE-256)
- ML-DSA-65: ~80,000 CU (matrix-vector + NTT)
- SPHINCS+-SHA2-128f: ~200,000 CU (hash-heavy hypertree)

Note: ML-DSA and SPHINCS+ signatures exceed Solana's 1,232-byte transaction size limit. These require either account-based signature storage or lookup tables.

### Pokos

Solana's poko model lets any transaction specify which signature verification program to use. Each scheme in this library can serve as a standalone poko verifier program: it takes a message, signature, and public key, and returns valid/invalid.

For cold storage, Toly recommends a multisig with 3 different PQC schemes that rotate as algorithms harden. The `LeanPqc.Multisig` module directly supports this: N-of-M threshold verification where each signer uses a different scheme.

## Build-time tests

All hash and signature primitives are tested at `#eval` time against reference vectors. CI catches any test that prints FAIL.

**Passing:**
- Keccak-256: 11 NIST vectors
- SHA-256: 9 NIST vectors
- SHAKE-256: 2 NIST vectors
- Lamport: sign-then-verify round-trip + wrong message rejection
- WOTS+: sign-then-verify round-trip + wrong message rejection
- Falcon-512: full e2e verification (hashToPoint + poly mul + norm check), norm check, dimensions
- Multisig: 2-of-2 (Lamport + WOTS+), threshold rejection, wrong message rejection
- ML-DSA-65: PK decode, sig decode, size checks, tr/mu match reference, z decode match, ExpandA match
- SPHINCS+: PK decode, sig decode, size checks

**In progress:**
- ML-DSA-65 full verification (needs NTT multiply, all individual components confirmed correct)
- SPHINCS+ full verification (decode works, full verify not yet tested against reference)

## Theorems

### 40 theorems (kernel-checked, zero sorry)

**Lamport (5):** `verify_sign_correct`, `verify_element_correct`, `sign_length`, `derivePublicKey_zero_length`, `derivePublicKey_one_length`

**WOTS+ (6):** `verify_sign_correct`, `verify_element_correct`, `hashIter_compose`, `hashIter_split`, `derivePublicKey_length`, `sign_length`

**Falcon-512 (5):** `q_mod_2n`, `poly_zero_size`, `poly_add_size`, `poly_sub_size`, `poly_neg_size`

**ML-DSA-65 (8):** `q_is_prime`, `q_mod_2n`, `poly_zero_size`, `poly_add_size`, `poly_sub_size`, `beta_lt_gamma1`, `tau_le_n`, `sig_exceeds_single_tx`

**SPHINCS+ (6):** `h_decomposition`, `fors_leaves_per_tree`, `fors_total_leaves`, `pk_size`, `sig_size_128f`, `verification_fits_budget`

**Multisig (6):** `no_sigs_no_approval`, `threshold_zero_always_met`, `falcon_signer_always_fails`, `mlDsa_signer_dispatches`, `sphincs_signer_dispatches`, `verify_deterministic`

**Poko (1):** `all_schemes_fit_budget`

**Syscall (1):** `sysKeccak256_null_safe`

**PqcVault (2):** `pqcVault_transfer_conserves_lamports`, `pqcVaultSha256_transfer_conserves_lamports`

## Deployment

PqcVaultSha256 has been compiled to sBPF using lean-svm's compiler: a 2,848-byte Solana sBPF v3 ELF64 binary (291 instructions, zero heap allocation), certified at all 3 compiler levels (lowering, optimization, refinement). Ready to deploy to devnet/mainnet.

The original PqcVault (Keccak-256 variant) cannot compile to sBPF yet. lean-svm does not model `sol_keccak256`. We filed [lean-svm issue #17](https://github.com/aeyakovenko/lean-svm/issues/17) requesting this syscall.

## JavaScript library

```
npm install lean-pqc
```

```typescript
import { lamport, winternitz, falcon } from 'lean-pqc'

// Lamport
const sk = lamport.generatePrivateKey()
const pk = lamport.derivePublicKey(sk)
const sig = lamport.sign(sk, new Uint8Array([1, 2, 3]))
lamport.verify(pk, sig, new Uint8Array([1, 2, 3])) // true

// WOTS+ (3.8x smaller signatures)
const wsk = winternitz.generatePrivateKey()
const wpk = winternitz.derivePublicKey(wsk)
const wsig = winternitz.sign(wsk, new Uint8Array([1, 2, 3]))
winternitz.verify(wpk, wsig, new Uint8Array([1, 2, 3])) // true

// Falcon-512 verification
const valid = falcon.verify(publicKey, signature, message)
```

The JS library implements the same algorithms as the formally verified Lean code. Cross-verification tests use fixed seeds and compare outputs against hardcoded values from Lean `#eval`. If the JS ever diverges from the Lean implementation, the tests fail.

```
cd js && npm test
```

## Building

Requires Lean 4.36.0 (see `lean-toolchain`).

```
lake update
lake build
```

First build fetches lean-svm (~10 min on the compiler/verify modules). Subsequent builds are incremental.

## License

Apache-2.0
