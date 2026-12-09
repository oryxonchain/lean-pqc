# lean-pqc

Formally verified post-quantum signature verification for Solana, written in Lean 4.

Imports [lean-svm](https://github.com/aeyakovenko/lean-svm) as a pinned dependency (`de0effd`). Zero `sorry`. Zero `native_decide`. Zero `partial def`. Every theorem is verified strictly within `[propext, Classical.choice, Quot.sound]` via `Lean.collectAxioms`. Compiles to Solana sBPF v3 through `lean-svm --certify` with certified lowering, optimization, and refinement.

## The problem

Every Solana wallet uses Ed25519. Every EVM wallet uses secp256k1. Both are vulnerable to quantum attack via elliptic curve discrete log.

PQC signatures are larger than Ed25519's 64 bytes. ML-DSA-65 is 3,309 bytes. Falcon-512 is ~666 bytes compressed (1,024 bytes uncompressed `s1`). Solana Transaction v1 (SIMD-0385) raises the transaction limit to 4,096 bytes while removing address lookup tables. Storing Falcon's prepared public key on-chain in a registry account keeps verification transactions well inside the 4,096-byte v1 limit.

## What we're building

Five PQC signature verification schemes in Lean 4, targeting Solana on-chain verification through `lean-svm`.

**Working today:**

| Scheme | Standard | Sig | PK | Status | Use case |
|---|---|---|---|---|---|
| Falcon-512 | FIPS 206 | ~666 B compressed / 1,024 B on-chain `s1` | 897 B raw / 1,024 B prepared NTT | Full e2e verification live on mainnet | Routine v1 transactions, pokos, smallest lattice footprint |
| Lamport | - | 8,192 B | 16,384 B | Complete, proved (off-chain + reference vault) | Simplest hash-based, one-time (exceeds single-TX limit) |
| WOTS+ w=16 | - | 2,144 B | 2,144 B | Complete, proved (off-chain) | Compact hash-based, one-time |

**In progress:**

| Scheme | Standard | Sig | PK | Status | Use case |
|---|---|---|---|---|---|
| ML-DSA-65 | FIPS 204 | 3,309 B | 1,952 B | Component tests pass, needs 7-layer NTT for e2e | Cold storage, multisig, NIST level 3 |
| SPHINCS+-128f | FIPS 205 | 17,088 B | 32 B | SHA2 tweakable hash + MGF1 implemented, needs reference vector validation | Stateless hash-based fallback |

## Falcon Key Registry (`PqcExamples.FalconRegistry`)

The registry stores a prepared Falcon-512 public key (`NTT(h) * N_inv mod q`, 1,024 bytes) on-chain so verify transactions reference a 32-byte account pubkey instead of sending the public key inline.

The program compiles to a 27,272-byte sBPF v3 binary via `lean-svm --certify`, certified at all 3 compiler levels (lowering, optimization, refinement), with 0 heap allocation and 2,776 bytes peak stack (under Solana's 4 KB stack frame limit). Live mainnet verification consumes ~173k CU (172,841 - 182,422 CU depending on SHAKE-256 rejection sampling blocks; Register consumes 2,947 CU).

On-chain pipeline (`LeanPqc.Falcon.SvmVerify`):
1. Fused `s1` pass: rejects non-canonical `s1` coefficients `>= 12289`, accumulates `||s1||^2`, and applies forward NTT level `len=256` (`z = 10810`) directly into the stack work buffer
2. Word-aligned 144-byte SHAKE-256 `hashToPoint` over zero-spill 6-lane-complemented `keccak-f[1600]` (fail-closed)
3. Forward CT butterfly NTT (`len=128..1`): compile-time constants for `len=128, 64`, 4x-packed `UInt64` balanced depth-7 binary-tree twiddle lookups (`zetaPack4`), unrolled x4 pointer-stepped 1-CU `mod64` butterflies, and specialized zero-inner-loop `len=2, 1` kernels
4. Unrolled x4 pointer-stepped pointwise multiplication with pre-scaled `NTT(h) * N_inv`
5. Unscaled GS inverse butterfly NTT (`len=1..128`) with 4x-packed `invZetaPack4` and specialized `len=1, 2` kernels
6. Fused final inverse NTT level `len=256` (`z = 1479`) + `s0 = c - s1*h` + `||s0||^2` norm check against `beta^2 = 34034726`

**Account layout (1,068 bytes):**

```
Registry account (1068 bytes):
  [0..4]       FALN magic (0x46414C4E)
  [4..36]      authority ed25519 pubkey
  [36..1060]   prepared Falcon-512 PK: NTT(h) * N_inv mod q (512 x u16 LE, each < 12289)
  [1060..1068] nonce (u64 LE, incremented on each verified transfer)
```

**Instructions:**
- `0x00` Register (init-only, 1,025 bytes): `tag(1) + preparedPk(1024)`. Requires `magic == 0` and all 512 coefficients `< 12289`. Once initialized, Ed25519 alone cannot overwrite the registered Falcon key or reset the nonce.
- `0x01` Verify (1,073 bytes): `tag(1) + amount(8) + salt(40) + s1Coeff(1024)`. Computes the 144-byte domain-separated message on-chain (`progId(32) || registry(32) || nonce(8) || amount(8) || vault(32) || dest(32)`), verifies Falcon-512, increments nonce, and transfers lamports from vault to dest.

Current wire format sends uncompressed `s1` (1,073 B IX data, fitting comfortably inside a 4,096 B Solana v1 transaction). On-chain Golomb-Rice decompression (666 B compressed wire format) is next on the roadmap.

## On-chain program

| Program | Certified sBPF v3 Binary | Stack | Mainnet CU | Status |
|---|---|---|---|---|
| `FalconRegistry` | 27,272 B | 2,776 B | ~173k verify / 2,947 register | Certified (all 3 levels, 0 heap). Mainnet program: [`7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp`](https://solscan.io/account/7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp) |

Additional on-chain programs (ML-DSA-65, SPHINCS+-128f, multi-scheme cold-storage multisig) are on the roadmap; `FalconRegistry` is the single active Solana contract in this repository.

## Formal proofs

All theorems are checked purely in the Lean 4 kernel with zero `sorry`, zero `native_decide`, and zero custom axioms (enforced in CI via `Lean.collectAxioms`, strictly `[propext, Classical.choice, Quot.sound]`):

- **On-chain `FalconRegistry` handler safety:** `falconRegistry_transfer_conserves_lamports`, `falconRegistry_register_rejects_unsigned`, `falconRegistry_register_rejects_reinit`, `falconRegistry_verify_rejects_unsigned`, `falconRegistry_verify_rejects_bad_magic`
- **Signature completeness:** `verify_sign_correct` and `verify_element_correct` for Lamport and WOTS+, plus `hashIter_compose` and `hashIter_split`
- **Cryptographic parameters & structure:** pure-kernel primality proof `MlDsa.q_is_prime` (`q = 8380417`), `q % (2*n) = 1` for Falcon and ML-DSA, polynomial dimension preservation, and parameter bounds

Note on proof scope: `lean-svm --certify` certifies compiler lowering, optimization, and codegen refinement for the shipped `.so` binaries, while our Lean theorems currently cover handler authorization/immutability guards, lamport conservation, and pure Lamport/WOTS+ completeness. End-to-end equivalence between `SvmVerify` and `Falcon.verify` is ongoing work.

## JavaScript SDK

```
npm install lean-pqc
```

```typescript
import {
  falcon,
  preparePubkey,
  serializePreparedPk,
  serializeS1Coeff,
  buildRegistryMessage,
  buildRegistryRegisterInstruction,
  buildRegistryVerifyInstruction,
} from "lean-pqc";

const preparedPkBytes = serializePreparedPk(preparePubkey(hCoeffs));
const registerIx = buildRegistryRegisterInstruction(preparedPkBytes);

const msg = buildRegistryMessage({ programId, registry, nonce, amount, vault, dest });
const verifyIx = buildRegistryVerifyInstruction(amount, salt, serializeS1Coeff(s1Coeffs));
```

51 tests, 0 failures (including dense negacyclic NTT convolution against schoolbook multiplication, pre-folded `N_inv` unscaled inverse NTT, FIPS 206 Golomb-Rice round-trip, and Lean `#eval` cross-verification).

## Verified builds

Reproducible on-chain verification uses [lean-svm-verify](https://github.com/oryxonchain/lean-svm-verify), which wraps `cargo-build-sbf` inside Docker to run `lake exe lean-svm build ... --certify` so `solana-verify` and OtterSec can verify pure-Lean sBPF binaries on Solscan.

## Next milestones

1. On-chain FIPS 206 Golomb-Rice decompression (666 B compressed signatures)
2. Static `.rodata` byte-table intrinsic proposal to `lean-svm` for further binary size and CU reduction
3. End-to-end formal equivalence proof between `SvmVerify` and pure `Falcon.verify`
4. Port 7-layer NTT for ML-DSA-65 e2e verification and validate SPHINCS+-128f against NIST vectors

## Building

Requires Lean `v4.36.0` (see `lean-toolchain`).

```
lake update
lake build LeanPqc PqcExamples
lake exe lean-svm build PqcExamples.FalconRegistry PqcExamples.FalconRegistry.entrypoint -o build/falcon_registry.so --certify
```

## License

Apache-2.0
