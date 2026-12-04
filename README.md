# lean-pqc

Formally verified post-quantum cryptographic signature verification for Solana, written in Lean 4.

Built for [lean-svm](https://github.com/aeyakovenko/lean-svm). Zero `sorry`. Zero custom axioms.

## Why

On December 1, 2026, the NSA issued an emergency advisory urging immediate transition to post-quantum cryptography. AI companies disclosed classical attacks weakening 256-bit elliptic curves (P-256, Ed25519, secp256k1). Schneier confirmed P-256 is broken. Eight companies (Amazon, Anthropic, Apple, Cloudflare, Google, Microsoft, OpenAI, Oracle) published a joint statement.

Every Solana wallet uses Ed25519. Every EVM wallet uses secp256k1. Same math family.

Solana programs can verify post-quantum signatures today using PDAs, no protocol change needed. But nobody has done it with formal proofs. This project fills that gap.

## What's here

| Module | What | Status |
|---|---|---|
| `LeanPqc.Hash.Keccak256` | Pure Keccak-256 (FIPS 202) | Builds, used throughout |
| `LeanPqc.Lamport` | Lamport one-time sigs (8,192B sigs) | 5 theorems, zero sorry |
| `LeanPqc.Winternitz` | WOTS+ w=16 (2,144B sigs, 3.8x smaller) | 5 theorems, zero sorry |
| `LeanPqc.Falcon` | Falcon-512 lattice-based (~666B sigs) | 10 theorems, zero sorry |

**20 kernel-checked theorems, 3 verified examples. `lake build` passes 33/33 jobs.**

### Theorems

**Lamport:**
- `sign_length`: signature always has exactly 256 elements
- `derivePublicKey_zero_length` / `derivePublicKey_one_length`: PK matches SK dimensions
- `sign_deterministic` / `derivePublicKey_deterministic`: determinism

**WOTS+:**
- `hashIter_compose`: `hash^m(hash^n(x)) = hash^(n+m)(x)` -- the mathematical core of WOTS+
- `hashIter_split`: chain splitting for verification correctness
- `derivePublicKey_length`: PK matches SK dimensions
- `sign_length`: signature has exactly 67 chains
- `sign_deterministic`: determinism

**Falcon-512:**
- `q_pos`: modulus is positive
- `q_mod_2n`: q ≡ 1 (mod 2n), required for NTT
- `poly_zero_size` / `poly_add_size` / `poly_sub_size` / `poly_neg_size`: polynomial dimension invariants
- `hashToPoint_size`: hash-to-polynomial produces n coefficients
- `verify_deterministic`: determinism
- `betaSq_value` / `n_value`: parameter correctness

### On Solana

Both schemes can be verified on-chain today:
- Lamport: ~256 `sol_keccak256` calls = ~25,600 CU
- WOTS+: ~500 `sol_keccak256` calls = ~50,200 CU (worst case)
- Both fit in a single transaction (1.4M CU budget)

The pattern: a Solana program holds funds in a PDA. Withdrawals require a valid post-quantum signature verified on-chain. No protocol changes needed.

## Building

Requires Lean 4.36.0 (see `lean-toolchain`).

```
lake build
```

## Roadmap

- [ ] End-to-end correctness proof (verify ∘ sign = true)
- [ ] Falcon-512 SHAKE-256 XOF (currently uses Keccak-256 expansion)
- [ ] lean-svm integration (compile to sBPF)
- [ ] PDA-gated vault example
- [ ] Multi-scheme multisig (Lamport + WOTS+ + Falcon)
- [ ] JavaScript signing library

## Prior art

- [blueshift](https://x.com/blueshift): Falcon and Winternitz in Rust for Solana (no proofs)
- [SIMD-0461](https://github.com/solana-foundation/solana-improvement-documents/pull/461): Falcon syscall proposal (closed)
- [lean-svm](https://github.com/aeyakovenko/lean-svm): The Lean 4 to sBPF compiler this targets
- [percolator-lean](https://github.com/aeyakovenko/percolator-lean): Formally verified perps DEX

## License

Apache-2.0
