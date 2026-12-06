# @lean-pqc/core

Post-quantum signature verification for Solana. Lamport, WOTS+, and Falcon-512.

Built from formally verified Lean 4 source ([oryxonchain/lean-pqc](https://github.com/oryxonchain/lean-pqc)). Zero sorry, zero custom axioms. JS outputs cross-verified against Lean kernel-checked `#eval` values.

## Install

```
npm install @lean-pqc/core
```

## What's in the box

| Scheme | Sig size | PK size | Security | Status |
|---|---|---|---|---|
| Lamport | 8,192 B | 16,384 B | 256/128-bit | keygen, sign, verify |
| WOTS+ w=16 | 2,144 B | 2,144 B | 256/128-bit | keygen, sign, verify |
| Falcon-512 | ~666 B | 897 B | 128/103-bit | verify (hashToPoint + poly mul + norm check) |

Lamport and WOTS+ include full key generation and signing. Falcon-512 is verification only (signature creation requires the secret key trapdoor, which is not implemented here).

## Usage

### Lamport

```ts
import { lamport } from '@lean-pqc/core'

const sk = lamport.generatePrivateKey()
const pk = lamport.derivePublicKey(sk)

const msg = new Uint8Array([1, 2, 3])
const sig = lamport.sign(sk, msg)

lamport.verify(pk, sig, msg) // true
```

### WOTS+

```ts
import { winternitz } from '@lean-pqc/core'

const sk = winternitz.generatePrivateKey()
const pk = winternitz.derivePublicKey(sk)

const msg = new Uint8Array([1, 2, 3])
const sig = winternitz.sign(sk, msg)

winternitz.verify(pk, sig, msg) // true
```

3.8x smaller signatures than Lamport. Same security level.

### Falcon-512

```ts
import { falcon } from '@lean-pqc/core'

// hashToPoint: SHAKE-256 rejection sampling per Falcon spec
const c = falcon.hashToPoint(salt, message)

// Full verification: hashToPoint + schoolbook poly mul + norm check
const valid = falcon.verify(publicKey, signature, message)
```

### Solana TX builders

```ts
import { generateOnChainKey, buildPqVerifyInstruction } from '@lean-pqc/core'

// Generate a Lamport keypair for on-chain use
const key = generateOnChainKey('sha256')

// Build a withdraw instruction for the PqcVault program
const ix = buildPqVerifyInstruction({
  programId,
  vault: vaultPubkey,
  signer: signerPubkey,
  destination: destPubkey,
  lamportKey: key,
  amount: 1_000_000,
  nonce: 0,
})
```

## Cross-verification

The JS implementations produce identical outputs to the Lean `#eval` proofs for the same inputs. Run:

```
cd js && npm test
```

Fixed seeds, known messages, hardcoded reference values from Lean. If the JS ever diverges from the formally verified code, the tests fail.

## Schemes in progress

ML-DSA-65 (FIPS 204) and SPHINCS+-SHA2-128f (FIPS 205) are implemented in the Lean source but not yet ported to JS. They'll ship as v0.4.0 and v0.5.0 once the Lean verification pipelines are fully confirmed against NIST reference vectors.

## License

Apache-2.0
