/-
  PqcExamples.FalconSvmTest
  Full Falcon-512 on-chain verification entrypoint.
  Uses NTT-domain prepared pubkey for efficient polynomial multiplication.
-/
import LeanSVM
import LeanPqc.Falcon.SvmVerify

open LeanSVM
open LeanPqc.Falcon.SvmVerify

namespace PqcExamples.FalconSvmTest

/-- Falcon-512 on-chain signature verification entrypoint.

    Accounts:
      0. [signer]   Authority
      1. [readable]  Registry PDA (holds prepared h in NTT form at data[0..1024])

    IX data layout:
      [0..40]              salt (40 bytes)
      [40..48]             msgLen (u64 LE)
      [48..48+msgLen]      message bytes
      [48+msgLen..+1024]   s1 in NTT form (512 x u16, 1024 bytes)
-/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (authority, registry, ix, _progId) ← Input.parse2 input
  let signed ← AccountView.isSigner authority
  SolanaM.require signed Err.missingRequiredSignature
  -- Registry holds prepared Falcon PK (NTT form, 1024 bytes)
  let hNtt := AccountView.dataPtr registry
  -- Parse IX data
  SolanaM.require (ix.len >= 1072) Err.invalidInstructionData
  let saltPtr := ix.ptr
  let msgLen ← loadU64 ix.ptr 40
  SolanaM.require (msgLen < 96) Err.invalidInstructionData  -- single-block SHAKE limit
  let msgPtr := ix.ptr + 48
  let s1Ntt := ix.ptr + 48 + msgLen
  -- Full Falcon-512 verification
  let valid ← falconVerifyNtt hNtt s1Ntt saltPtr msgPtr msgLen
  SolanaM.require valid Err.invalidArgument
  log "lean-pqc: falcon-512 verified on-chain"

end PqcExamples.FalconSvmTest
