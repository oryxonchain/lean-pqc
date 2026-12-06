# lean-pqc

Post-quantum signature verification for Solana. Lamport, WOTS+, Falcon-512, and NTT transforms.

Built from formally verified Lean 4 source ([oryxonchain/lean-pqc](https://github.com/oryxonchain/lean-pqc)). Zero sorry, zero custom axioms. JS outputs cross-verified against Lean kernel-checked `#eval` values.

The on-chain Falcon-512 verifier compiles to an 11,840-byte Solana sBPF binary via [lean-svm](https://github.com/aeyakovenko/lean-svm), certified at all 3 compiler levels, zero heap allocation.

## Install

```
npm install lean-pqc
```

## What's in the box

| Scheme | Sig size | PK size | Security | JS support |
|---|---|---|---|---|
| Lamport | 8,192 B | 16,384 B | 256/128-bit | keygen, sign, verify |
| WOTS+ w=16 | 2,144 B | 2,144 B | 256/128-bit | keygen, sign, verify |
| Falcon-512 | ~666 B | 897 B | 128/103-bit | verify, hashToPoint, NTT |

## Falcon-512

```ts
import { falcon, falconNtt } from 'lean-pqc'

// Verify a Falcon-512 signature
const valid = falcon.verify(publicKey, signature, message)

// Prepare a public key for on-chain storage (NTT transform)
const hCoeffs = [/* 512 u16 coefficients from decoded PK */]
const prepared = falconNtt.preparePubkey(hCoeffs)
const preparedBytes = falconNtt.serializePreparedPk(prepared)
// preparedBytes is 1024 bytes, stored in the registry PDA

// Prepare s1 for on-chain verification
const s1NttBytes = falconNtt.serializeS1Ntt(s1Coeffs)
```

## Falcon Key Registry (on-chain)

The FalconRegistry program stores prepared Falcon PKs on-chain so transactions reference a 32-byte PDA instead of the full key.

```ts
import {
  buildRegistryRegisterInstruction,
  buildRegistryVerifyInstruction,
} from 'lean-pqc'

// Register: store prepared PK in PDA
const registerIx = buildRegistryRegisterInstruction(preparedPkBytes)

// Verify: full Falcon-512 verification + transfer
const verifyIx = buildRegistryVerifyInstruction(
  amount,     // bigint, lamports to transfer
  salt,       // Uint8Array, 40 bytes
  message,    // Uint8Array, < 96 bytes
  s1NttBytes  // Uint8Array, 1024 bytes (NTT form)
)
```

## Lamport

```ts
import { lamport } from 'lean-pqc'

const sk = lamport.generatePrivateKey()
const pk = lamport.derivePublicKey(sk)
const sig = lamport.sign(sk, new Uint8Array([1, 2, 3]))
lamport.verify(pk, sig, new Uint8Array([1, 2, 3])) // true
```

## WOTS+

```ts
import { winternitz } from 'lean-pqc'

const sk = winternitz.generatePrivateKey()
const pk = winternitz.derivePublicKey(sk)
const sig = winternitz.sign(sk, new Uint8Array([1, 2, 3]))
winternitz.verify(pk, sig, new Uint8Array([1, 2, 3])) // true
```

3.8x smaller signatures than Lamport, same security level.

## Cross-verification

JS implementations produce identical outputs to Lean `#eval` for the same inputs. 59 tests, 0 failures.

```
cd js && npm test
```

## License

Apache-2.0
