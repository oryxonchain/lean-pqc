/-
  LeanPqc.Hash.Shake256
  SHAKE-256 extendable output function (XOF) from FIPS 202.

  Uses the same Keccak-f[1600] permutation as Keccak-256 but with:
    - Domain separator: 0x1F (vs 0x01 for Keccak, 0x06 for SHA-3)
    - Arbitrary output length (XOF, not fixed 32 bytes)
    - Same rate = 136 bytes (1088 bits) for 256-bit security

  Falcon-512 uses SHAKE-256 to hash (nonce || message) into a
  polynomial in Z_q[x]/(x^512+1) via rejection sampling.
-/

import LeanPqc.Hash.Keccak256

namespace LeanPqc.Hash

/-- Absorb with SHAKE-256 padding (domain separator 0x1F instead of 0x01). -/
def absorbAllShake (st : Array UInt64) (msg : Array UInt8) (offset : Nat) : Array UInt64 :=
  if h : offset + 136 ≤ msg.size then
    let block := msg.extract offset (offset + 136)
    let st' := keccakF (absorbBlock st block)
    absorbAllShake st' msg (offset + 136)
  else
    let lastBlock := msg.extract offset msg.size
    let padLen := 136 - lastBlock.size
    -- SHAKE padding: domain = 0x1F, end = 0x80
    let padded := if padLen == 1 then
      lastBlock.push (0x1F ||| 0x80)  -- 0x9F: domain + end in one byte
    else
      let mid := Array.replicate (padLen - 2) (0 : UInt8)
      lastBlock.push 0x1F |>.append mid |>.push 0x80
    keccakF (absorbBlock st padded)
termination_by msg.size - offset
decreasing_by omega

/-- Squeeze N bytes from the sponge state.
    For output longer than rate (136 bytes), applies keccak-f between squeezes. -/
def squeezeN (st : Array UInt64) (remaining : Nat) (acc : Array UInt8) : Array UInt8 :=
  if remaining == 0 then acc
  else
    -- Extract up to 136 bytes from current state
    let available := min remaining 136
    let bytes := List.range available |>.foldl (fun a i =>
      let laneIdx := i / 8
      let byteInLane := i % 8
      let w := st.getD laneIdx 0
      a.push (w >>> (byteInLane * 8).toUInt64).toUInt8
    ) #[]
    let acc' := acc.append bytes
    if remaining ≤ 136 then acc'
    else squeezeN (keccakF st) (remaining - 136) acc'
termination_by remaining
decreasing_by omega

/-- SHAKE-256 XOF: absorb input, squeeze outputLen bytes. -/
def shake256 (msg : Array UInt8) (outputLen : Nat) : Array UInt8 :=
  let initState : Array UInt64 := Array.replicate 25 0
  let absorbed := absorbAllShake initState msg 0
  squeezeN absorbed outputLen #[]

end LeanPqc.Hash
