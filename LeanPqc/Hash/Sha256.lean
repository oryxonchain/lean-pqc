/-
  LeanPqc.Hash.Sha256
  Pure, zero-dependency SHA-256 (FIPS 180-4) implementation in Lean 4.

  Used by SPHINCS+-SHA2-128f for the tweakable hash function.
  lean-svm has its own SHA-256 in LeanSVM.Sha256; this is a standalone
  implementation so SPHINCS+ types and verification can build without
  importing the full lean-svm runtime.
-/

namespace LeanPqc.Hash

/-- SHA-256 round constants (first 32 bits of fractional parts of cube roots of first 64 primes). -/
private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Initial hash values (first 32 bits of fractional parts of square roots of first 8 primes). -/
private def sha256H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] private def rotr32 (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)

@[inline] private def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
@[inline] private def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
@[inline] private def bigSigma0 (x : UInt32) : UInt32 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
@[inline] private def bigSigma1 (x : UInt32) : UInt32 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
@[inline] private def smallSigma0 (x : UInt32) : UInt32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
@[inline] private def smallSigma1 (x : UInt32) : UInt32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- Process one 64-byte block. -/
private def sha256Block (hash : Array UInt32) (block : Array UInt8) : Array UInt32 :=
  -- Prepare message schedule W[0..63]
  let w0 := Array.range 16 |>.map fun i =>
    let b0 := (block.getD (i * 4) 0).toUInt32
    let b1 := (block.getD (i * 4 + 1) 0).toUInt32
    let b2 := (block.getD (i * 4 + 2) 0).toUInt32
    let b3 := (block.getD (i * 4 + 3) 0).toUInt32
    (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
  let w := List.range 48 |>.foldl (fun ws i =>
    let idx := ws.size
    let s0 := smallSigma0 (ws.getD (idx - 15) 0)
    let s1 := smallSigma1 (ws.getD (idx - 2) 0)
    ws.push (ws.getD (idx - 16) 0 + s0 + ws.getD (idx - 7) 0 + s1)
  ) w0
  -- Initialize working variables
  let a := hash.getD 0 0
  let b := hash.getD 1 0
  let c := hash.getD 2 0
  let d := hash.getD 3 0
  let e := hash.getD 4 0
  let f := hash.getD 5 0
  let g := hash.getD 6 0
  let h := hash.getD 7 0
  -- 64 rounds
  let (a, b, c, d, e, f, g, h) := List.range 64 |>.foldl (fun (a, b, c, d, e, f, g, h) i =>
    let t1 := h + bigSigma1 e + ch e f g + sha256K.getD i 0 + w.getD i 0
    let t2 := bigSigma0 a + maj a b c
    (t1 + t2, a, b, c, d + t1, e, f, g)
  ) (a, b, c, d, e, f, g, h)
  -- Add compressed chunk to hash
  #[hash.getD 0 0 + a, hash.getD 1 0 + b, hash.getD 2 0 + c, hash.getD 3 0 + d,
    hash.getD 4 0 + e, hash.getD 5 0 + f, hash.getD 6 0 + g, hash.getD 7 0 + h]

/-- Pad message per FIPS 180-4: append 1 bit, zeros, then 64-bit big-endian length. -/
private def sha256Pad (msg : Array UInt8) : Array UInt8 :=
  let bitLen := msg.size * 8
  let padded := msg.push 0x80
  -- Pad with zeros until length mod 64 = 56
  let targetLen := ((padded.size + 63) / 64) * 64 - 8
  let targetLen := if targetLen < padded.size then targetLen + 64 else targetLen
  let padded := List.range (targetLen - padded.size) |>.foldl (fun acc _ => acc.push 0) padded
  -- Append 64-bit big-endian length
  let padded := padded.push (bitLen >>> 56).toUInt8
  let padded := padded.push (bitLen >>> 48).toUInt8
  let padded := padded.push (bitLen >>> 40).toUInt8
  let padded := padded.push (bitLen >>> 32).toUInt8
  let padded := padded.push (bitLen >>> 24).toUInt8
  let padded := padded.push (bitLen >>> 16).toUInt8
  let padded := padded.push (bitLen >>> 8).toUInt8
  let padded := padded.push bitLen.toUInt8
  padded

/-- SHA-256 hash function. Returns 32 bytes. -/
def sha256 (msg : Array UInt8) : Array UInt8 :=
  let padded := sha256Pad msg
  let numBlocks := padded.size / 64
  let hash := List.range numBlocks |>.foldl (fun h i =>
    let block := padded.extract (i * 64) ((i + 1) * 64)
    sha256Block h block
  ) sha256H0
  -- Serialize hash to big-endian bytes
  hash.foldl (fun (acc : Array UInt8) (w : UInt32) =>
    acc.push (w >>> 24).toUInt8
      |>.push (w >>> 16).toUInt8
      |>.push (w >>> 8).toUInt8
      |>.push w.toUInt8
  ) #[]

end LeanPqc.Hash
