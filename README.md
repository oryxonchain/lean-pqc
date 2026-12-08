# lean-pqc

Formally verified post-quantum signature verification for Solana, written in Lean 4.

Imports [lean-svm](https://github.com/aeyakovenko/lean-svm) as a dependency. Zero `sorry`. Zero custom axioms. Zero `partial def`. Compiles to Solana sBPF through lean-svm with certified lowering, optimization, and refinement.

## The problem

Every Solana wallet uses Ed25519. Every EVM wallet uses secp256k1. Both are vulnerable to quantum attack on the same math (elliptic curve discrete log). Solana set March 31, 2027 as the target for post-quantum asset security on mainnet.

PQC signatures are big. ML-DSA-44 is 2,420 bytes per signature. Falcon-512 is ~666 bytes. Transaction v1 raised the limit to 4,096 bytes, but dropped address lookup tables. Every account address is now a full 32 bytes inline. Two ML-DSA signers exceed the TX limit. Even Falcon's 897-byte public key eats space that doesn't change between transactions.

## What we're building

Five PQC signature verification schemes, all formally verified in Lean 4, targeting Solana on-chain verification through lean-svm.

**Working today:**

| Scheme | Standard | Sig | PK | Status | Use case |
|---|---|---|---|---|---|
| Falcon-512 | FIPS 206 | ~666 B | 897 B | Full e2e verification passing | Routine transactions, pokos, best size/security for v1 TXs |
| Lamport | - | 8,192 B | 16,384 B | Complete, proved | Simplest hash-based, one-time, lowest CU |
| WOTS+ w=16 | - | 2,144 B | 2,144 B | Complete, proved | Compact hash-based, one-time |

**In progress:**

| Scheme | Standard | Sig | PK | Status | Use case |
|---|---|---|---|---|---|
| ML-DSA-65 | FIPS 204 | 3,309 B | 1,952 B | All components match FIPS 204 reference, needs NTT for e2e | Cold storage, multisig, strongest NIST security level |
| SPHINCS+-128f | FIPS 205 | 17,088 B | 32 B | Parameters corrected, full verify not yet tested | Hash-only fallback, no lattice assumptions, coldest storage |

ML-DSA-65 needs an incomplete 7-layer NTT ported from pq-crystals/dilithium. Every other component (ExpandA, SampleInBall, decompose, z decoding, t1 decoding) matches the Python pqcrypto reference. SPHINCS+ parameters match FIPS 205 Table 2. Full verify needs testing against a reference vector.

## Falcon Key Registry

The registry stores Falcon-512 public keys on-chain in PDA accounts. Transactions reference the PDA (32 bytes) instead of passing the full 897-byte key inline.

**Without registry:** 666 (sig) + 897 (pk) = 1,563 bytes per signer
**With registry:** 666 (sig) + 32 (pda ref) = 698 bytes per signer

Two Falcon signers in one v1 transaction with 2,700 bytes left for instructions.

The registry program compiles to a 12,104-byte sBPF binary via lean-svm, certified at all 3 compiler levels (lowering, optimization, refinement), zero heap allocation. Verified on OtterSec/Solscan via [lean-svm-verify](https://github.com/oryxonchain/lean-svm-verify).

The registry runs full Falcon-512 verification on-chain: SHAKE-256 hashToPoint (via stack-based keccak-f1600) + NTT-domain pointwise polynomial multiplication + norm bound check. No placeholders. The public key is stored in NTT form (prepared offchain) so verification does 512 pointwise muls instead of schoolbook O(n^2).

**Accounts layout:**

```
Registry PDA (1068 bytes):
  [0..4]       FALN magic (0x46414C4E)
  [4..36]      authority ed25519 pubkey
  [36..1060]   1024-byte prepared Falcon PK (NTT form, 512 x u16 LE)
  [1060..1068] nonce (u64, anti-replay)
```

**Instructions:**
- `0x00` InitRegistry: store authority pubkey, zero nonce
- `0x01` Verify: full Falcon-512 verification (hashToPoint + pointwise mul + norm check), increment nonce, transfer
- `0x02` WritePkChunk: write up to 512 bytes of prepared PK at an offset (call twice for full 1024-byte PK)

WritePkChunk exists because SIMD-0296 (4096-byte transactions) is active on mainnet but not all devnet validators. On mainnet, register can be done in a single v1 transaction. On devnet, use InitRegistry + WritePkChunk x2.

## On-chain programs

| Program | Binary | Status |
|---|---|---|
| PqcVaultSha256 | 3,520 B | Certified. Lamport SHA-256 hash-chain gated vault. Ready to deploy. |
| FalconRegistry | 12,104 B | Certified. Full Falcon-512 verification. Verified on mainnet (testing, real signatures): [`7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp`](https://solscan.io/account/7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp) ([OtterSec](https://verify.osec.io/status/7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp)) |
| PqcVault | - | Keccak-256 gated vault. Uses lean-svm native sol_keccak256 ([PR #27](https://github.com/aeyakovenko/lean-svm/pull/27)). Ready to compile. |

## Theorems

41 theorems, all kernel-checked, zero sorry.

**Conservation of lamports:** `pqcVault_transfer_conserves_lamports`, `pqcVaultSha256_transfer_conserves_lamports`, `falconRegistry_transfer_conserves_lamports`

**Signature correctness:** `verify_sign_correct` (Lamport), `verify_sign_correct` (WOTS+), `verify_element_correct` (both), `hashIter_compose`, `hashIter_split`

**Structural:** polynomial sizes, key sizes, signature sizes, scheme budget proofs, security parameter relationships

The conservation proofs are the ones that matter for on-chain safety. They prove that total lamports across source and destination accounts are preserved by every transfer, regardless of signature verification outcome.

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

// Registry TX builders
import {
  buildRegistryRegisterInstruction,
  buildRegistryVerifyInstruction
} from 'lean-pqc'
```

Cross-verification tests compare JS outputs against hardcoded values from Lean `#eval`. If the JS ever diverges from the Lean implementation, the tests fail at the exact point of divergence.

59 tests, 0 failures.

## Build-time tests

All hash and signature primitives tested at `#eval` time. CI catches any FAIL.

**Passing:** Keccak-256 (11 NIST vectors), SHA-256 (9 NIST vectors), SHAKE-256 (2 NIST vectors), Lamport round-trip, WOTS+ round-trip, Falcon-512 full e2e, Multisig 2-of-2, ML-DSA component tests, SPHINCS+ structural tests.

**Not yet passing:** ML-DSA-65 full verification (needs NTT), SPHINCS+ full verification (needs reference vector test).

## Verified builds

Every on-chain program goes through [solana-verify](https://github.com/Ellipsis-Labs/solana-verify) with a deterministic Docker build. The on-chain binary hash matches the reproducible build output. OtterSec confirms it.

Solana's verified build pipeline assumes Rust. lean-svm programs aren't Rust. [lean-svm-verify](https://github.com/oryxonchain/lean-svm-verify) bridges the gap with a `cargo-build-sbf` wrapper that intercepts the Rust build step and runs the Lean build instead. One Docker image, one config file, full solana-verify compatibility. Works for any lean-svm program.

## What's next

1. **End-to-end with real PQClean Falcon signature** on mainnet
3. **ML-DSA NTT** from pq-crystals/dilithium to unblock ML-DSA e2e
4. **SPHINCS+ reference vector test** to validate the full verify pipeline
5. **Multi-block SHAKE-256** for messages > 96 bytes

## Building

Requires Lean 4.36.0 (see `lean-toolchain`).

```
lake update
lake build
```

First build fetches lean-svm (~10 min). Subsequent builds are incremental.

## License

Apache-2.0
