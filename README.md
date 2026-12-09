# lean-pqc

Formally verified post-quantum signature verification for Solana, written in Lean 4 and compiled to certified sBPF v3 via [lean-svm](https://github.com/aeyakovenko/lean-svm) (pinned at `de0effd`).

Zero `sorry`. Zero `native_decide`. Zero `partial def`. Every theorem (`292` total) is checked strictly within `[propext, Classical.choice, Quot.sound]` via `Lean.collectAxioms`.

> Experimental research software. Not externally audited. Do not custody production funds without an independent security audit.

## Why Solana v1 + on-chain Falcon-512

Every Solana wallet today uses Ed25519, which is vulnerable to Shor's algorithm on a cryptographically relevant quantum computer. Post-quantum signatures are much larger than Ed25519's 64 bytes: ML-DSA-65 is 3,309 bytes, and Falcon-512 (FIPS 206) is ~666 bytes compressed (1,024 bytes uncompressed `s1`).

Solana Transaction v1 (SIMD-0385, live on mainnet since September 2026) raises the transaction ceiling from 1,232 bytes to 4,096 bytes and removes address lookup tables. `lean-pqc` targets both legacy/v0 transactions and v1 transactions by storing a prepared Falcon-512 public key (`NTT(h) * N_inv mod q`, 1,024 B) in an on-chain registry account and supporting dual wire formats:

- **`0x01 Verify` (1,073 B IX, uncompressed `s1`)**: Minimum-CU fast path for 4,096 B Solana v1 transactions (`164,239 - 173,576 CU`, `1,355 B` v1 TX).
- **`0x02 VerifyCompressed` (~675 B IX, FIPS 206 Golomb-Rice)**: On-chain 64-bit bit-buffer Golomb-Rice decompression (`194,392 - 203,848 CU`, fitting under Solana's default 200k CU budget on 8-block SHAKE-256). Fits inside a standard **legacy/v0 `1,232 B` transaction** (`~910-987 B` live on mainnet) AND allows **2-of-3 or 3-of-5 Falcon-512 multisig thresholds** (such as PQC bunker vaults) inside a single 4,096 B Solana v1 transaction (`957 B` per verify IX).

## Falcon Key Registry (`PqcExamples.FalconRegistry` v0.8.0)

`FalconRegistry` is a pure-Lean 4 Solana program implementing an immutable Falcon-512 key registry paired with a two-way bound PQ-gated vault.

- **Mainnet program**: [`7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp`](https://solscan.io/account/7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp)
- **Certified sBPF v3 ELF**: `37,624 bytes` (`4,628` instructions, `2,856 bytes` peak stack, `0 bytes` heap allocation)
- **Compiler certification**: `lean-svm --certify` (lowering certified, `204` SSA optimization steps certified, regalloc/codegen refinement certified; peephole pass skipped)
- **Live mainnet CU**:
  - `0x00 Register`: `3,031 CU` (`1,307 B` v1 TX)
  - `0x01 Verify` (uncompressed): `164,239 - 173,576 CU` (`1,355 B` v1 TX)
  - `0x02 VerifyCompressed` (FIPS 206 Golomb-Rice): `194,392 - 203,848 CU` (`~910-987 B` legacy/v0 TX / `957 B` v1 TX)

### Account layout and two-way vault isolation

```
Registry account (1,100 bytes):
  [0..4]       FALN magic (0x46414C4E)
  [4..36]      authority ed25519 pubkey
  [36..1060]   prepared Falcon-512 PK: NTT(h) * N_inv mod q (512 x u16 LE, each < 12289)
  [1060..1068] nonce (u64 LE, incremented on each verified transfer)
  [1068..1100] bound vault pubkey (32 bytes, immutable once initialized)

Vault account (36 bytes):
  [0..4]       VALT magic (0x544C4156)
  [4..36]      bound registry pubkey (32 bytes, immutable once initialized)
```

`0x00 Register` is init-only on **both** accounts (`registry.magic == 0` and `vault.magic == 0`) and atomically writes the mutual pubkey binding (`registry.vault = vault.key`, `vault.registry = registry.key`). Every `0x01 Verify` and `0x02 VerifyCompressed` call enforces both directions of the binding before verifying the signature, preventing an attacker-controlled registry from draining any foreign program-owned vault.

### Instructions

| Tag | Name | IX Data | Accounts | Behavior |
|---|---|---|---|---|
| `0x00` | `Register` | `1,025 B`: `tag(1) + preparedPk(1024)` | `[authority(s), registry(w), vault(w), _dest]` | Init-only on both accounts; validates all 512 PK coefficients `< 12289`; binds `registry <-> vault` two-way and sets `nonce = 0`. |
| `0x01` | `Verify` | `1,073 B`: `tag(1) + amount(8) + salt(40) + s1Coeff(1024)` | `[authority(s), registry(w), vault(w), dest(w)]` | Checks two-way binding and canonical `s1 < 12289`, computes 144 B domain message on-chain, verifies Falcon-512, increments `nonce`, transfers lamports. |
| `0x02` | `VerifyCompressed` | `51..1,074 B` (typical `675 B`): `tag(1) + amount(8) + header(0x39) + salt(40) + compS1` | `[authority(s), registry(w), vault(w), dest(w)]` | Same checks and transfer as `0x01`, decompressing standard FIPS 206 Golomb-Rice `s1` on-chain (rejects bad header, `-0`, `absVal > 6144`, truncated streams, and non-zero trailing padding bits/bytes). |

On-chain 144-byte domain-separated message signed by Falcon-512:
```
progId(32) || registry(32) || nonce(8 LE) || amount(8 LE) || vault(32) || dest(32)
```

### On-chain verification pipeline (`LeanPqc.Falcon.SvmVerify`)

1. Optional 64-bit MSB-aligned FIPS 206 Golomb-Rice decompression (`0x02` only): 6-byte `loadU64` bit-buffer refill, O(1) `clz64Fast` unary high decoding, strict `-0` and zero-padding checks directly into the reusable 1,024 B `workPoly` stack buffer.
2. Fused `s1` pass (`0x01`): rejects non-canonical `s1 >= 12289`, accumulates `||s1||^2`, and executes forward NTT level `len=256` (`z = 10810`).
3. Word-aligned 144-byte SHAKE-256 `hashToPoint` over zero-spill 6-lane-complemented `keccak-f[1600]` with 64-bit SWAR 4x-u16 rejection sampling (17 `loadU64` lanes/block, fail-closed).
4. Merged Radix-4 forward NTT (`len=128+64`, `32+16`, `8+4`) with compile-time immediate strides and kernel-proved lazy reduction.
5. 5-layer fused NTT core (`fusedNttCore4`): single 64-bit `loadU64`/`storeU64` pass executing forward `len=2` + forward `len=1` + pointwise multiply with pre-scaled `NTT(h) * N_inv` + inverse `len=1` + inverse `len=2` in registers.
6. Merged Radix-4 unscaled inverse NTT (`len=4+8`, `16+32`, `64+128`) with kernel-proved lazy `u0 + 2*q - u2` reduction.
7. Fused final inverse NTT level `len=256` (`z = 1479`) + `s0 = c - s1*h` + `||s0||^2` norm check against `beta^2 = 34034726`.

## Proof scope and TCB

We separate what is proved in the Lean 4 kernel from what sits in the Trusted Computing Base (TCB):

- **Proved in Lean 4 (`292` theorems, strictly `[propext, Classical.choice, Quot.sound]`)**:
  - `FalconRegistry` contract invariants (11 theorems): lamport conservation, signer enforcement, init-only immutability on both registry and vault, two-way cross-vault isolation (rejecting unbound vaults, foreign vaults on registry, and foreign registries on vault for both `0x01` and `0x02`), bad-magic rejection, zero-amount rejection, and invalid-signature rejection.
  - `SvmVerify` algebraic invariants (7 theorems): exact `centerSq` centered-norm equivalence, exact `UInt64` equivalence of lazy Radix-4 forward and inverse butterflies to two sequential canonical radix-2 NTT layers (proving zero overflow and zero underflow), exact lazy pointwise multiplication equivalence in `fusedCoreBlock`, canonical range preservation (`< 12289`), and Golomb-Rice canonical reconstruction.
  - Pure reference schemes: Lamport and WOTS+ `verify_sign_correct` / `verify_element_correct`, `hashIter_compose` / `hashIter_split`, pure-kernel primality proof `MlDsa.q_is_prime` (`q = 8380417`), and NTT modulus conditions `q % (2*n) = 1`.
- **Certified by `lean-svm --certify`**: lowering, all 204 SSA optimization steps, and regalloc/codegen refinement on the exact emitted sBPF v3 instructions (the unverified peephole pass is skipped).
- **TCB (not formally proved)**: `lean-svm`'s `SBPF.emitElf` serializer, `Lower.lean`'s LCNF extraction (same TCB as `percolator-lean`), the Lean 4 kernel, and Solana Agave's sBPF v3 runtime/verifier.
- **Ongoing work**: End-to-end refinement proof showing `SvmVerify.falconVerify144` / `falconVerifyCompressed144` are equivalent to the pure FIPS 206 specification `Falcon.verify`.

## Scheme status

| Scheme | Standard | Sig | PK | Status |
|---|---|---|---|---|
| Falcon-512 | FIPS 206 | ~666 B compressed / 1,024 B `s1` | 897 B raw / 1,024 B prepared NTT | Live on mainnet (`0x01` uncompressed + `0x02` Golomb-Rice compressed) |
| Lamport | - | 8,192 B | 16,384 B | Complete, proved (off-chain + reference vault) |
| WOTS+ w=16 | - | 2,144 B | 2,144 B | Complete, proved (off-chain) |
| ML-DSA-65 | FIPS 204 | 3,309 B | 1,952 B | Component tests pass, needs 7-layer NTT for e2e |
| SPHINCS+-128f | FIPS 205 | 17,088 B | 32 B | SHA2 tweakable hash + MGF1 implemented, needs NIST vector validation |

## JavaScript SDK

```
npm install lean-pqc
```

```typescript
import {
  preparePubkey,
  serializePreparedPk,
  serializeS1Coeff,
  buildRegistryMessage,
  buildRegistryRegisterIx,
  buildRegistryVerifyIx,
  buildRegistryVerifyCompressedIx,
  FALCON_REGISTRY_DATA_SIZE, // 1100
  FALCON_VAULT_DATA_SIZE,    // 36
} from "lean-pqc";

// 0x00 Register (atomically binds 1,100 B registry <-> 36 B vault)
const preparedPkBytes = serializePreparedPk(preparePubkey(hCoeffs));
const registerIx = buildRegistryRegisterIx({
  programId, authority, registryPda, vault, preparedPkBytes,
});

// 144-byte domain-separated message signed by Falcon-512
const msg = buildRegistryMessage({ programId, registry: registryPda, nonce, amount, vault, dest });

// 0x01 Verify (1,073 B IX, lowest CU for Solana v1 4KB TXs)
const verifyFastIx = buildRegistryVerifyIx({
  programId, authority, registryPda, vault, dest,
  amount, salt, s1CoeffBytes: serializeS1Coeff(s1Coeffs),
});

// 0x02 VerifyCompressed (~675 B IX, fits legacy 1,232 B TXs and v1 multisigs)
const verifyCompressedIx = buildRegistryVerifyCompressedIx({
  programId, authority, registryPda, vault, dest,
  amount, compressedSig, // raw FIPS 206 0x39 || salt(40) || compS1
});
```

55 tests, 0 failures (including dense negacyclic NTT convolution against schoolbook multiplication, pre-folded `N_inv` unscaled inverse NTT, FIPS 206 Golomb-Rice encoding/decoding, v0.8.0 two-way register & compressed verify builders, and Lean `#eval` cross-verification).

## Verified builds

Reproducible on-chain verification uses [lean-svm-verify](https://github.com/oryxonchain/lean-svm-verify), which wraps `cargo-build-sbf` inside Docker (`ghcr.io/oryxonchain/lean-svm-builder:v4.36.0-3`) to run `lake exe lean-svm build ... --certify` so `solana-verify` and OtterSec can verify pure-Lean sBPF binaries on Solscan.

## Roadmap

1. 2-of-3 / k-of-n Falcon-512 PQC bunker multisig and stake-lockup custodian over compressed v1 transactions
2. Full end-to-end refinement proof connecting `SvmVerify` to pure `Falcon.verify`
3. Static `.rodata` byte-table intrinsic for `lean-svm` to further reduce binary size and CU
4. ML-DSA-65 7-layer NTT e2e verification and SPHINCS+-128f NIST vector validation

## Building

Requires Lean `v4.36.0` (see `lean-toolchain`).

```
lake update
lake build LeanPqc PqcExamples
lake exe lean-svm build PqcExamples.FalconRegistry PqcExamples.FalconRegistry.entrypoint -o build/falcon_registry.so --certify
```

## License

Apache-2.0
