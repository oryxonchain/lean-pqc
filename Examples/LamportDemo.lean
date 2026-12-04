/-
  Examples.LamportDemo
  Lamport signature round-trip demonstration.
-/

import LeanPqc.Lamport.Types
import LeanPqc.Lamport.Verify
import LeanPqc.Lamport.Proofs
import LeanPqc.Hash.Keccak256

namespace Examples.LamportDemo

open LeanPqc.Hash
open LeanPqc.Lamport

/-- Generate a deterministic test private key from a seed.
    In production, each element MUST be cryptographically random. -/
def testPrivateKey (seed : Array UInt8) : PrivateKey :=
  let gen := fun (pfx : UInt8) =>
    Array.range 256 |>.map fun i =>
      keccak256 (#[pfx] ++ seed ++ #[i.toUInt8 &&& 0xFF])
  { zero := gen 0, one := gen 1 }

/-- Signature length is always 256 elements. -/
example : (sign (testPrivateKey #[42]) #[1,2,3]).elements.size = 256 :=
  sign_length _ _

end Examples.LamportDemo
