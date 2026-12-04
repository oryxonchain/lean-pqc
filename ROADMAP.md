# Roadmap

## Phase 1: Hash-Based Signatures (current)

- [x] Keccak-256 pure implementation with NIST test vector
- [x] Lamport one-time signatures: types, sign, verify
- [x] Lamport correctness proof: `verify_sign_correct`
- [x] Lamport structural proofs: lengths, determinism, all-bits check
- [x] WOTS+ (w=16): types, sign, verify
- [x] WOTS+ core proof: `hashIter_compose` (chain composition)
- [x] WOTS+ per-chain correctness: `sign_chain_matches_pk`
- [ ] WOTS+ checksum bound proof
- [ ] WOTS+ checksum monotonicity proof (anti-forgery)
- [ ] Additional Keccak-256 NIST test vectors

## Phase 2: lean-svm Integration

- [ ] Import lean-svm as a Lake dependency
- [ ] Map `keccak256` to `sol_keccak256` syscall
- [ ] Lamport verifier as sBPF program
- [ ] WOTS+ verifier as sBPF program
- [ ] CU benchmarks vs Rust implementations
- [ ] PDA-gated vault: deposit any SPL token, withdraw with PQ sig
- [ ] Nonce tracking for one-time key enforcement

## Phase 3: Falcon-512

- [ ] SHAKE-256 implementation (Falcon's hash)
- [ ] NTR lattice arithmetic in Lean 4
- [ ] Falcon-512 verification algorithm
- [ ] Formal proofs of verification correctness
- [ ] sBPF compilation via lean-svm
- [ ] CU benchmarks

## Phase 4: Multi-Scheme Multisig

- [ ] N-of-M multisig with heterogeneous PQC schemes
- [ ] Example: 2-of-3 with Lamport + WOTS+ + Falcon
- [ ] Key rotation protocol with proofs
- [ ] Cold storage pattern for treasury protection

## Phase 5: Ecosystem

- [ ] JavaScript/TypeScript signing library
- [ ] Key management SDK (generate, store, rotate)
- [ ] CLI tool for PQ key operations
- [ ] Devnet deployment with example frontend
- [ ] Integration guide for existing programs
