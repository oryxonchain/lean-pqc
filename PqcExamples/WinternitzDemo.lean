/-
  Examples.WinternitzDemo
  WOTS+ hash chain composition demonstration.
-/

import LeanPqc.Winternitz.Types
import LeanPqc.Winternitz.Verify
import LeanPqc.Winternitz.Proofs
import LeanPqc.Hash.Keccak256

namespace Examples.WinternitzDemo

open LeanPqc.Hash
open LeanPqc.Winternitz

/-- Hash chain composition: hash^3(hash^5(x)) = hash^8(x). -/
example : ∀ x : Array UInt8,
    hashIter (hashIter x 5) 3 = hashIter x 8 :=
  fun x => hashIter_compose x 3 5

/-- If d + r = 15 (w-1), verification reconstructs the public key. -/
example : ∀ x : Array UInt8,
    hashIter (hashIter x 7) 8 = hashIter x 15 :=
  fun x => hashIter_split x 7 8 (by decide)

end Examples.WinternitzDemo
