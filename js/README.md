# lean-pqc

Post-quantum signature verification and Solana transaction builders for Lamport, WOTS+, and Falcon-512.

Built alongside the formally verified Lean 4 implementation ([oryxonchain/lean-pqc](https://github.com/oryxonchain/lean-pqc)). Zero sorry, zero native_decide, strictly `[propext, Classical.choice, Quot.sound]`. JS outputs are cross-verified against Lean `#eval` values.

The on-chain `FalconRegistry` program compiles to a 40,000-byte Solana sBPF v3 binary via [lean-svm](https://github.com/aeyakovenko/lean-svm), certified at all 3 compiler levels (lowering, optimization, refinement), with zero heap allocation.

## Install

```
npm install lean-pqc
```

## Schemes

| Scheme | Sig size | PK size | Security (classical/quantum) | JS support |
|---|---|---|---|---|
| Lamport | 8,192 B | 16,384 B | 256 / 128-bit | keygen, sign, verify |
| WOTS+ w=16 | 2,144 B | 2,144 B | 256 / 128-bit | keygen, sign, verify |
| Falcon-512 | ~666 B (compressed) / 1,024 B (uncompressed s1) | 897 B (raw) / 1,024 B (prepared NTT) | 128 / 103-bit | verify, hashToPoint, CT/GS butterfly NTT |

## Falcon-512

```ts
import {
  falcon,
  preparePubkey,
  serializePreparedPk,
  serializeS1Coeff,
  buildRegistryMessage,
  buildRegistryRegisterInstruction,
  buildRegistryVerifyInstruction,
} from "lean-pqc";

// Verify a Falcon-512 signature off-chain
const valid = falcon.verify(publicKey, signature, message);

// Prepare a public key for on-chain FalconRegistry storage:
// Computes NTT(h) * N_INV mod q (512 x u16 LE = 1024 bytes)
const prepared = preparePubkey(hCoeffs);
const preparedPkBytes = serializePreparedPk(prepared);

// Register instruction (init-only, tag 0x00 + 1024 bytes)
const registerIxData = buildRegistryRegisterInstruction(preparedPkBytes);

// Construct the exact 144-byte domain-separated message signed off-chain:
// progId(32) || registry(32) || nonce(8) || amount(8) || vault(32) || dest(32)
const msg = buildRegistryMessage({ programId, registry, nonce, amount, vault, dest });

// Serialize s1 in coefficient form (512 x u16 LE = 1024 bytes, each < 12289)
const s1CoeffBytes = serializeS1Coeff(s1Coeffs);

// Verify instruction (tag 0x01 + amount(8) + salt(40) + s1Coeff(1024) = 1073 bytes)
const verifyIxData = buildRegistryVerifyInstruction(amount, salt, s1CoeffBytes);
```

## Lamport & WOTS+

```ts
import { lamport, winternitz } from "lean-pqc";

const sk = lamport.generatePrivateKey();
const pk = lamport.derivePublicKey(sk);
const sig = lamport.sign(sk, new Uint8Array([1, 2, 3]));
lamport.verify(pk, sig, new Uint8Array([1, 2, 3])); // true

const wsk = winternitz.generatePrivateKey();
const wpk = winternitz.derivePublicKey(wsk);
const wsig = winternitz.sign(wsk, new Uint8Array([1, 2, 3]));
winternitz.verify(wpk, wsig, new Uint8Array([1, 2, 3])); // true
```

## Tests

51 tests, 0 failures (including dense negacyclic NTT convolution vs schoolbook multiplication, pre-folded N_INV unscaled inverse NTT, FIPS 206 Golomb-Rice round-trip, and Lean cross-verification).

```
cd js && npm test
```

## License

Apache-2.0
