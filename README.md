# lean-pqc

Formally verified post-quantum signature verification for Solana, written in Lean 4 and compiled to certified sBPF v3 via [lean-svm](https://github.com/aeyakovenko/lean-svm) (pinned at `de0effd`).

Zero `sorry`. Zero `native_decide`. Zero `partial def`. Every theorem (`346` kernel-checked declarations) is verified strictly within `[propext, Classical.choice, Quot.sound]` via `Lean.collectAxioms`.

> Experimental research software. Not externally audited. Do not custody production funds without an independent security audit.

## Why on-chain Falcon-512 and scaled SPHINCS+/XMSS

Every Solana wallet today uses Ed25519, which is vulnerable to Shor's algorithm on a cryptographically relevant quantum computer. Post-quantum signatures are much larger than Ed25519's 64 bytes: ML-DSA-65 is 3,309 bytes, and Falcon-512 (FIPS 206) is ~666 bytes compressed (1,024 bytes uncompressed `s1`).

Solana Transaction v1 (SIMD-0385, live on mainnet since September 2026) raises the transaction ceiling from 1,232 bytes to 4,096 bytes and removes address lookup tables. `lean-pqc` targets both legacy/v0 transactions and v1 transactions by storing a prepared Falcon-512 public key (`NTT(h) * N_inv mod q`, 1,024 B) in an on-chain registry account and supporting two hash-to-point profiles across uncompressed and compressed wire formats:

- **Strict NIST FIPS 206 (SHAKE-256 XOF)**:
  - **`0x01 Verify` (1,073 B IX, uncompressed `s1`)**: Strict FIPS 206 fast path for 4,096 B Solana v1 transactions (`173,980 - 183,364 CU`, `1,355 B` v1 TX).
  - **`0x02 VerifyCompressed` (~675 B IX, FIPS 206 Golomb-Rice)**: On-chain 64-bit bit-buffer Golomb-Rice decompression fused with forward NTT level 256 (`202,598 CU`, `987 B` legacy/v0 TX). Fits inside standard legacy/v0 `1,232 B` transactions and 2-of-3 / 3-of-5 Falcon-512 multisigs in a single 4,096 B v1 TX.
- **Solana-native `SolFalcon` (`sol_keccak256` CTR XOF, sub-100k CU)**:
  - Solana has no `sol_shake256` syscall, so strict FIPS 206 spends ~87k CU emulating `keccak-f[1600]` in sBPF. Following Ethereum's `ETHFALCON` model, `SolFalcon` replaces SHAKE-256 with Solana's native `sol_keccak256` syscall in counter mode (`seed = Keccak256(salt || msg)`, `blk[ctr] = Keccak256(seed || ctr_u16_le)`), keeping the exact same 128-bit Falcon-512 NTRU lattice, rejection-sampling distribution (`< 61445`, `% 12289`), and norm bound (`beta^2 = 34034726`).
  - **`0x03 VerifySolFalcon` (1,073 B IX)**: **`95,199 - 95,279 CU`** live on mainnet (`1,355 B` v1 TX) in 100% pure certified Lean 4.
  - **`0x04 VerifySolFalconCompressed` (~675 B IX)**: **`123,965 CU`** live on mainnet in a **`947 B` single-instruction legacy/v0 TX with zero `ComputeBudget` instruction** (62% of Solana's default 200k CU cap).

## Falcon Key Registry (`PqcExamples.FalconRegistry` v0.9.0)

`FalconRegistry` is a pure-Lean 4 Solana program implementing an immutable Falcon-512 key registry paired with a two-way bound PQ-gated vault.

- **Mainnet program**: [`7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp`](https://solscan.io/account/7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp)
- **Certified sBPF v3 ELF**: `42,376 bytes` (`5,210` instructions, `2,856 bytes` peak stack, `0 bytes` heap allocation)
- **Compiler certification**: `lean-svm --certify` (lowering certified, `242` SSA optimization steps certified, regalloc/codegen refinement certified; peephole pass skipped)
- **Live mainnet CU**:
  - `0x00 Register`: `3,032 CU` (`1,307 B` v1 TX)
  - `0x01 Verify` (strict FIPS 206): `173,980 - 183,364 CU` (`1,355 B` v1 TX)
  - `0x02 VerifyCompressed` (strict FIPS 206): `202,598 CU` (`987 B` legacy/v0 TX)
  - `0x03 VerifySolFalcon` (`sol_keccak256` CTR): `95,199 - 95,279 CU` (`1,355 B` v1 TX)
  - `0x04 VerifySolFalconCompressed` (`sol_keccak256` CTR + Golomb-Rice): `123,965 CU` (`947 B` single-IX legacy/v0 TX, no `ComputeBudget`)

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

`0x00 Register` is init-only on **both** accounts (`registry.magic == 0` and `vault.magic == 0`) and atomically writes the mutual pubkey binding (`registry.vault = vault.key`, `vault.registry = registry.key`). Every verify instruction (`0x01`..`0x04`) enforces both directions of the binding before verifying the signature, preventing an attacker-controlled registry from draining any foreign program-owned vault.

### Instructions

| Tag | Name | IX Data | Accounts | Behavior |
|---|---|---|---|---|
| `0x00` | `Register` | `1,025 B`: `tag(1) + preparedPk(1024)` | `[authority(s), registry(w), vault(w), _dest]` | Init-only on both accounts; validates all 512 PK coefficients `< 12289`; binds `registry <-> vault` two-way and sets `nonce = 0`. |
| `0x01` | `Verify` | `1,073 B`: `tag(1) + amount(8) + salt(40) + s1Coeff(1024)` | `[authority(s), registry(w), vault(w), dest(w)]` | Checks two-way binding and canonical `s1 < 12289`, computes 144 B domain message on-chain, verifies strict FIPS 206 Falcon-512 (SHAKE-256), increments `nonce`, transfers lamports. |
| `0x02` | `VerifyCompressed` | `51..1,074 B` (typical `675 B`): `tag(1) + amount(8) + header(0x39) + salt(40) + compS1` | `[authority(s), registry(w), vault(w), dest(w)]` | Strict FIPS 206 verification with on-chain Golomb-Rice decompression fused into forward NTT level 256 (rejects bad header, `-0`, `absVal > 6144`, truncated streams, and non-zero trailing padding bits/bytes). |
| `0x03` | `VerifySolFalcon` | `1,073 B`: `tag(1) + amount(8) + salt(40) + s1Coeff(1024)` | `[authority(s), registry(w), vault(w), dest(w)]` | Same checks and 128-bit Falcon-512 lattice verification as `0x01`, using `sol_keccak256` CTR XOF (`95,199 CU` live on mainnet). |
| `0x04` | `VerifySolFalconCompressed` | `51..1,074 B` (typical `675 B`): `tag(1) + amount(8) + header(0x39) + salt(40) + compS1` | `[authority(s), registry(w), vault(w), dest(w)]` | Same `sol_keccak256` CTR XOF as `0x03` with on-chain fused Golomb-Rice decompression (`123,965 CU`, `947 B` single-IX legacy/v0 TX with no `ComputeBudget`). |

On-chain 144-byte domain-separated message signed by Falcon-512:
```
progId(32) || registry(32) || nonce(8 LE) || amount(8 LE) || vault(32) || dest(32)
```

### On-chain verification pipeline (`LeanPqc.Falcon.SvmVerify`)

1. Fused 64-bit MSB-aligned FIPS 206 Golomb-Rice decompression + forward NTT level 256 (`0x02` and `0x04`): 6-byte `loadU64` bit-buffer refill, O(1) `clz64Fast` unary high decoding, strict `-0` and zero-padding checks; second half (`s1[256..511]`) applies forward NTT level 256 immediately against `s1[0..255]`, eliminating the standalone level-256 pass.
2. 64-bit vectorized `s1` pass (`0x01` and `0x03`): loads 4 low + 4 high `u16`s in 2 `loadU64`s, rejects non-canonical `s1 >= 12289`, accumulates `||s1||^2`, executes forward NTT level `len=256` (`z = 10810`), and writes back in 2 `storeU64`s.
3. Hash-to-point (144-byte domain message):
   - Strict FIPS 206 (`0x01`, `0x02`): word-aligned SHAKE-256 over zero-spill 6-lane-complemented `keccak-f[1600]` with 64-bit SWAR 4x-u16 rejection sampling (17 `loadU64` lanes/block, fail-closed).
   - Solana-native `SolFalcon` (`0x03`, `0x04`): native `sol_keccak256` syscall (`LeanSVM.keccak256`) in counter mode (`seed = Keccak256(salt || msg)`, `blk[ctr] = Keccak256(seed || ctr_u16_le)`) with the exact same 64-bit SWAR rejection sampler (`< 61445`, `% 12289`).
4. Merged Radix-4 forward NTT (`len=128+64`, `32+16`, `8+4`) with compile-time immediate strides and kernel-proved lazy reduction.
5. 5-layer fused NTT core (`fusedNttCore4`): single 64-bit `loadU64`/`storeU64` pass executing forward `len=2` + forward `len=1` + pointwise multiply with pre-scaled `NTT(h) * N_inv` + inverse `len=1` + inverse `len=2` in registers.
6. Merged Radix-4 unscaled inverse NTT (`len=4+8`, `16+32`, `64+128`) with kernel-proved lazy `u0 + 2*q - u2` reduction.
7. 64-bit vectorized final inverse NTT level `len=256` (`z = 1479`) + kernel-proved lazy `(c0 + 2*q - (uu + vu)) % q` subtraction + `||s0||^2` norm check against `beta^2 = 34034726`.

## Two-Tier Hash-Based Vault (`PqcExamples.SphincsRegistry` v0.1.0)

`SphincsRegistry` is a pure-Lean 4, zero-lattice-assumption hash-based post-quantum key registry and two-way bound vault using Solana's native `sol_sha256` syscall (`LeanSVM.sha256`) with FIPS 205 SHA2 tweakable hashing (`T_l` + `ADRS^c`):

- **Mainnet program**: [`GoraGqyuFAqDQaYbFrXALSK3Drw9M9ZdSrejau13VzNV`](https://solscan.io/account/GoraGqyuFAqDQaYbFrXALSK3Drw9M9ZdSrejau13VzNV) ([OtterSec `is_verified: true`](https://verify.osec.io/status/GoraGqyuFAqDQaYbFrXALSK3Drw9M9ZdSrejau13VzNV), Anchor v0.30 IDL + `security.json` on-chain)
- **Certified sBPF v3 ELF**: `19,920 bytes` (`2,400` instructions, `1,040 bytes` peak stack, `0 bytes` heap allocation, `lean-svm --certify` 101 verified opt steps)
- **Tier 1 (Hot Spend Key, Nonce-Bound XMSS, `h` in `{8, 12, 16}`)**:
  - `h=16` (`65,536` leaves = 64k spends): **`816 B` sig**, **`50,904 CU`** live on mainnet in a **`1,095 B` single legacy TX** (no `ComputeBudget`).
  - Final leaf (`2^h - 1`, e.g. `65,535`) is strictly reserved on-chain for **`0x02 RotateByLeaf`** (`58,019 CU`, `1,057 B` legacy TX) so automated bots can never exhaust their last leaf on a spend and lose single-TX self-rotation.
- **Tier 2 (Cold Recovery & Asset Storage Key, Stateless `SLH-DSA-128-q64`)**:
  - Scaled FIPS 205 SPHINCS+ (`n=16, w=16, d=1, h=8, k=11, a=13`, `3,168 B` sig, 132.7-bit PQ up to `64` stateless uses strictly enforced on-chain via `recovery_nonce < 64`).
  - Permissionless relayable (no hot Ed25519 signer required): **`0x04 RotateByRecoveryStaged`** (`79,075 CU` live on mainnet) rotates both `spend_pk` and `authority`; **`0x06 RecoverTransferStaged`** (`79,195 CU` live on mainnet) authorizes direct cold vault transfers. Single-TX Solana v1 inline paths (`0x05` at `78.9k CU`, `0x07` at `91.3k CU`) are compiled into the same `19.9 KB` binary.

| Tag | Name | Sig / Mode | Live Mainnet CU |
|---|---|---|---|
| `0x00` | `Register` | Init-only two-way bind `SPHX (160 B) <-> VALT (36 B)` | `378 CU` (`305 B` TX) |
| `0x01` | `SpendXmss` | `688 B` (`h=8`), `752 B` (`h=12`), `816 B` (`h=16`, 64k spends) | `46,727 - 55,799 CU` (`967 - 1,095 B` legacy TX) |
| `0x02` | `RotateByLeaf` | Next unused XMSS leaf (including reserved leaf `2^h - 1`) | `58,019 CU` (`1,057 B` legacy TX) |
| `0x03` | `StageSig` | Contiguous chunks into bound `3,240 B` `SBUF` account | `~1,513 CU` total (4 chunks) |
| `0x04` / `0x05` | `RotateByRecovery` | Stateless `SLH-DSA-128-q64` (`3,168 B` staged / v1 inline) | `79,075 CU` (permissionless) |
| `0x06` / `0x07` | `RecoverTransfer` | Stateless `SLH-DSA-128-q64` (`3,168 B` staged / v1 inline) | `79,195 CU` (permissionless) |

## Proof scope and TCB

We separate what is proved in the Lean 4 kernel from what sits in the Trusted Computing Base (TCB):

- **Proved in Lean 4 (`346` kernel theorems, strictly `[propext, Classical.choice, Quot.sound]`)**:
  - `FalconRegistry` contract invariants (15 theorems): lamport conservation, signer enforcement, init-only immutability on both registry and vault, two-way cross-vault isolation across `0x01`..`0x04`, bad-magic rejection, zero-amount rejection, and invalid-signature rejection.
  - `SphincsRegistry` contract invariants (12 theorems): lamport conservation, init-only anti-hijack on registry and vault, invalid spend-height rejection, reserved final rotation leaf lock (`spend_nonce < 2^h - 1`), exhausted-tree rejection, `recovery_nonce < 64` stateless FORS cap enforcement on both `0x04` and `0x06`, zero-amount rejection, and out-of-bounds `StageSig` rejection.
  - `Falcon.SvmVerify` algebraic invariants (8 theorems): exact `centerSq` centered-norm equivalence, exact `UInt64` equivalence of lazy Radix-4 forward/inverse butterflies, exact lazy pointwise multiplication in `fusedCoreBlock`, exact lazy `fusedInv256Lane` subtraction, canonical range preservation (`< 12289`), and Golomb-Rice canonical reconstruction.
  - Pure reference schemes: `Sphincs.Proofs` (21 theorems including `wotsChain_add` composition, `wotsChain_sign_verify_complete`, `adrs_compress_size`, `wotsBaseW_size`, and XMSS/`SLH-DSA-128-q64` size/cap bounds), Lamport and WOTS+ `verify_sign_correct`, `MlDsa.q_is_prime`, and NTT modulus conditions.
- **Certified by `lean-svm --certify`**: lowering, all SSA optimization steps (`242` on `FalconRegistry`, `101` on `SphincsRegistry`), and regalloc/codegen refinement on the exact emitted sBPF v3 instructions (the unverified peephole pass is skipped).
- **TCB (not formally proved)**: `lean-svm`'s `SBPF.emitElf` serializer, `Lower.lean`'s LCNF extraction (same TCB as `percolator-lean`), the Lean 4 kernel, and Solana Agave's sBPF v3 runtime/verifier.
- **Ongoing work**: End-to-end refinement proofs connecting `Falcon.SvmVerify` and `Sphincs.SvmVerify` directly to pure `Falcon.verify` and `Sphincs.verify`.

## Scheme status

| Scheme | Standard | Sig | PK | Status |
|---|---|---|---|---|
| Falcon-512 | FIPS 206 / SolFalcon | ~666 B compressed / 1,024 B `s1` | 897 B raw / 1,024 B prepared NTT | Live on mainnet (`0x01`/`0x02` FIPS 206 + `0x03`/`0x04` SolFalcon `< 100k CU`) |
| XMSS + `SLH-DSA-128-q64` | FIPS 205 SHA2 (`sol_sha256`) | `688-816 B` hot / `3,168 B` cold | `32 B` each | Live on mainnet (`GoraGqyu...VzNV`, `46k-58k CU` 64k-spend XMSS, `79k CU` stateless cold recovery) |
| SPHINCS+-128f | FIPS 205 | 17,088 B | 32 B | Complete off-chain FIPS 205 verifier, passes official `pqcrypto` vector |
| Lamport | - | 8,192 B | 16,384 B | Complete, proved (off-chain + reference vault) |
| WOTS+ w=16 | - | 2,144 B | 2,144 B | Complete, proved (off-chain) |
| ML-DSA-65 | FIPS 204 | 3,309 B | 1,952 B | Component tests pass, needs 7-layer NTT for e2e |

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
  buildRegistryVerifySolFalconIx,
  buildRegistryVerifySolFalconCompressedIx,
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

// 0x01 Verify (1,073 B IX, strict NIST FIPS 206)
const verifyFastIx = buildRegistryVerifyIx({
  programId, authority, registryPda, vault, dest,
  amount, salt, s1CoeffBytes: serializeS1Coeff(s1Coeffs),
});

// 0x02 VerifyCompressed (~675 B IX, strict FIPS 206 Golomb-Rice)
const verifyCompressedIx = buildRegistryVerifyCompressedIx({
  programId, authority, registryPda, vault, dest,
  amount, compressedSig, // raw FIPS 206 0x39 || salt(40) || compS1
});

// 0x03 VerifySolFalcon (1,073 B IX, 95k CU via sol_keccak256 CTR XOF)
const verifySolIx = buildRegistryVerifySolFalconIx({
  programId, authority, registryPda, vault, dest,
  amount, salt, s1CoeffBytes: serializeS1Coeff(solS1Coeffs),
});

// 0x04 VerifySolFalconCompressed (~675 B IX, 124k CU single-IX legacy/v0 TX)
const verifySolCompressedIx = buildRegistryVerifySolFalconCompressedIx({
  programId, authority, registryPda, vault, dest,
  amount, compressedSig: solCompressedSig,
});

// SphincsRegistry: hot XMSS spend + cold stateless SLH-DSA-128-q64 recovery
import { sphincs } from "lean-pqc";
const spendKp = sphincs.xmssKeygen(8);           // 8, 12, or 16 (64k spends)
const recoveryKp = sphincs.sphincsQ64Keygen();   // 132.7-bit stateless recovery
const spendSig = sphincs.xmssSign(spendKp, 0, transferMsg);
const spendData = sphincs.encodeSpendXmssIx(amount, spendSig);
```

61 tests, 0 failures (including dense negacyclic NTT convolution against schoolbook multiplication, pre-folded `N_inv` unscaled inverse NTT, FIPS 206 Golomb-Rice encoding/decoding, `hashToPointKeccakCtr` SolFalcon XOF, `FalconRegistry` `0x00`..`0x04` builders, `SphincsRegistry` XMSS `h=8`/`h=12`/`h=16` + stateless `SLH-DSA-128-q64` sign/verify/instruction builders, and Lean `#eval` cross-verification).

## Verified builds

Reproducible on-chain verification uses [lean-svm-verify](https://github.com/oryxonchain/lean-svm-verify) (`v0.3.1` / `ghcr.io/oryxonchain/lean-svm-builder:v4.36.0-5`), wrapping `cargo-build-sbf` inside Docker to run `lake exe lean-svm build ... --certify` across this multi-program workspace:

- `falcon_registry` (`7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp`): OtterSec [`is_verified: true`](https://verify.osec.io/status/7LfaVMstjiTGPePBSQqN2v4jnmXV9TqanigQkhmYeYsp) (`6699ed80...`)
- `sphincs_registry` (`GoraGqyuFAqDQaYbFrXALSK3Drw9M9ZdSrejau13VzNV`): OtterSec [`is_verified: true`](https://verify.osec.io/status/GoraGqyuFAqDQaYbFrXALSK3Drw9M9ZdSrejau13VzNV) (`364cdacc...`)

## Roadmap

1. 2-of-3 / k-of-n Falcon-512 PQC bunker multisig and stake-lockup custodian over compressed v1 transactions
2. Full end-to-end refinement proofs connecting `Falcon.SvmVerify` and `Sphincs.SvmVerify` to pure specs
3. Upstream `lean-svm` register allocation (`#46`) and static `.rodata` table (`#47`) optimizations to cut Falcon CU further
4. ML-DSA-65 7-layer NTT e2e verification

## Building

Requires Lean `v4.36.0` (see `lean-toolchain`).

```
lake update
lake build LeanPqc PqcExamples
lake exe lean-svm build PqcExamples.FalconRegistry PqcExamples.FalconRegistry.entrypoint -o build/falcon_registry.so --certify
lake exe lean-svm build PqcExamples.SphincsRegistry PqcExamples.SphincsRegistry.entrypoint -o build/sphincs_registry.so --certify
```

## License

Apache-2.0
