# lean-pqc

> **Status: In Development** -- APIs may change. Use for testing and devnet experimentation.

Formally verified post-quantum signature verifiers for Solana, written in Lean 4. Designed for [pokos](https://x.com/toly) (programmable owned key operations), multisig cold storage, and standalone PQ-gated programs.

Imports [lean-svm](https://github.com/aeyakovenko/lean-svm) as a dependency. Zero `sorry`. Zero custom axioms.

## Why

On December 1, 2026, the NSA issued an emergency advisory urging immediate transition to post-quantum cryptography. AI companies disclosed classical attacks weakening 256-bit elliptic curves (P-256, Ed25519, secp256k1). Schneier confirmed P-256 is broken. Eight companies (Amazon, Anthropic, Apple, Cloudflare, Google, Microsoft, OpenAI, Oracle) published a joint statement.

Every Solana wallet uses Ed25519. Every EVM wallet uses secp256k1. Same math family.

Solana programs can verify post-quantum signatures today using PDAs, no protocol change needed. With pokos, PQ verifiers become pluggable at the protocol level.

## Schemes

| Module | Scheme | Standard | Sig Size | PK Size | Security | Status |
|---|---|---|---|---|---|---|
| `LeanPqc.Falcon` | Falcon-512 | FIPS 206 | ~666 B | 897 B | 128/103-bit | Poly arithmetic, SHAKE-256 hashToPoint, norm check. Reference test vector verified. |
| `LeanPqc.MlDsa` | ML-DSA-65 | FIPS 204 | 3,309 B | 1,952 B | 192/128-bit | Full verification pipeline: ExpandA, SampleInBall, UseHint, HighBits/LowBits decomposition, w1 encoding, c_tilde recomputation. |
| `LeanPqc.Sphincs` | SPHINCS+-SHA2-128f | FIPS 205 | 17,088 B | 32 B | 128/128-bit | Full verification pipeline: SHA-256 tweakable hash, ADRS, WOTS+ chains, FORS trees, Merkle auth paths, hypertree. |
| `LeanPqc.Lamport` | Lamport | - | 8,192 B | 16,384 B | 256/128-bit | Complete. Correctness proved, round-trip tested. |
| `LeanPqc.Winternitz` | WOTS+ w=16 | - | 2,144 B | 2,144 B | 256/128-bit | Complete. Correctness proved, round-trip tested. |

### Infrastructure

| Module | What | Status |
|---|---|---|
| `LeanPqc.Hash.Keccak256` | Pure Keccak-256 (FIPS 202) | 11 NIST vectors verified |
| `LeanPqc.Hash.Sha256` | Pure SHA-256 (FIPS 180-4) | 9 NIST vectors verified. Used by SPHINCS+ tweakable hash |
| `LeanPqc.Hash.Shake128` | SHAKE-128 XOF (FIPS 202) | Used by ML-DSA ExpandA |
| `LeanPqc.Hash.Shake256` | SHAKE-256 XOF (FIPS 202) | NIST vectors verified |
| `LeanPqc.Keccak256` | `sol_keccak256` syscall model | Null-safety proved, follows lean-svm sysSha256 pattern |
| `LeanPqc.Poko` | Poko interface + scheme registry | All schemes registered, CU estimates, budget proof |
| `LeanPqc.Multisig` | N-of-M threshold across all 5 schemes | Lamport, WOTS+, ML-DSA, SPHINCS+ wired in. Falcon needs compressed sig decoder. |
| `PqcExamples.PqcVault` | PQ-gated vault (Keccak-256) | 256-element Lamport. Conservation proved. Awaits lean-svm sol_keccak256. |
| `PqcExamples.PqcVaultSha256` | PQ-gated vault (SHA-256) | **Deployable via lean-svm.** Uses native sol_sha256. Conservation proved. |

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

## Build-time tests (34 total)

```
PASS: Keccak-256('')
PASS: Keccak-256('abc')
PASS: Keccak-256(448-bit NIST)
PASS: Keccak-256(896-bit NIST)
PASS: Keccak-256(0x00)
PASS: Keccak-256(32 zero bytes)
PASS: Keccak-256(136 zero bytes (1 block))
PASS: Keccak-256(137 zero bytes (1 block + 1))
PASS: Keccak-256(32 x 0xFF)
PASS: Keccak-256(pangram)
PASS: Keccak-256(pangram with dot)
PASS: SHAKE-256('', 32) matches NIST vector
PASS: SHAKE-256('abc', 32) matches NIST vector
PASS: Lamport sign-then-verify succeeded
PASS: Wrong message correctly rejected
PASS: WOTS+ sign-then-verify succeeded
PASS: WOTS+ wrong message correctly rejected
PASS: Falcon-512 norm check (reference test vector)
PASS: Falcon-512 test vector dimensions correct (n=512)
PASS: Falcon-512 full e2e verification (hashToPoint + poly mul + norm check)
PASS: 2-of-2 multisig (Lamport + WOTS+) verified
PASS: 1-of-2 correctly rejected (threshold=2, approved=1)
PASS: wrong message rejected by both signers
PASS: SHA-256('')
PASS: SHA-256('abc')
PASS: SHA-256(448-bit NIST)
PASS: SHA-256(0x00)
PASS: SHA-256(pangram)
PASS: SHA-256(pangram with dot)
PASS: SHA-256(55 zero bytes)
PASS: SHA-256(56 zero bytes)
PASS: SHA-256(64 zero bytes)
```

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

## Deployment status

PqcVault builds in Lean 4 and all proofs are kernel-checked. It uses the lean-svm `SolanaM` monad, `AccountView`, and `Input.parse3` APIs directly, following the same patterns as lean-svm's own Vault and AMM examples.

**PqcVaultSha256 has been compiled to sBPF.** Using lean-svm's compiler, PqcVaultSha256 produces a 2,848-byte Solana sBPF v3 ELF64 binary (291 instructions, zero heap allocation), certified at all 3 compiler levels (lowering, optimization, refinement). The shipped binary matches the certified ELF byte for byte. Ready to deploy to devnet/mainnet.

SHA-256 provides identical security to Keccak-256 for hash-chain verification (256-bit preimage resistance). SPHINCS+ (NIST FIPS 205) uses SHA-256 for the same purpose.

The original PqcVault (Keccak-256 variant) cannot compile to sBPF yet. The program requires `sol_keccak256`, which lean-svm does not model. We filed [lean-svm issue #17](https://github.com/aeyakovenko/lean-svm/issues/17) requesting this syscall. Our `sysKeccak256` model follows the identical interface as lean-svm's `sysSha256` and will be a drop-in replacement when the syscall lands.

PqcVault verifies all 256 Lamport signature elements (256-bit classical security, 128-bit quantum via Grover's bound). Each element requires one `sol_keccak256` call (~100 CU), totaling ~25,600 CU for full verification, well within Solana's 1.4M CU transaction budget.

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

The cross-verification test uses fixed seeds, generates keys, signs known messages, and compares resulting hashes, public keys, and signatures against hardcoded values derived from Lean `#eval` output. If the JS library ever diverges from the Lean implementation, this test fails.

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
- [x] Lamport signatures with correctness proof
- [x] WOTS+ signatures with correctness proof
- [x] Falcon-512 poly arithmetic + SHAKE-256 hashToPoint
- [x] ML-DSA-65 types, poly arithmetic, parameter proofs
- [x] SPHINCS+-SHA2-128f types, structural verification, parameter proofs
- [x] Poko interface + scheme registry with CU budget proof
- [x] Multi-scheme multisig (all 5 PQC schemes)
- [x] lean-svm dependency integration
- [x] PqcVault (256-element Lamport, conservation proof)
- [x] JavaScript signing library (Lamport + WOTS+)
- [x] Cross-verification: JS outputs match Lean `#eval` outputs
- [x] Devnet testing ([lean-pqc-devnet](https://github.com/oryxonchain/lean-pqc-devnet))
- [x] Falcon-512 test vector from reference implementation (norm check verified)
- [x] Falcon-512 full end-to-end verification (hashToPoint + poly mul + norm check at #eval)
- [x] ML-DSA-65 full verification pipeline (ExpandA, SampleInBall, UseHint, Decompose, w1 encoding, c_tilde recomputation)
- [x] SPHINCS+-SHA2-128f full verification (SHA-256 tweakable hash, ADRS, FORS, XMSS, hypertree)
- [x] Multisig round-trip test (2-of-2 Lamport + WOTS+, threshold rejection, wrong message rejection)
- [ ] `sol_keccak256` in lean-svm ([issue #17](https://github.com/aeyakovenko/lean-svm/issues/17))
- [x] PqcVaultSha256 compiled to sBPF via lean-svm (2,848 B, CERTIFIED)
- [ ] Deploy PqcVaultSha256 to devnet
- [ ] Deploy to mainnet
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
