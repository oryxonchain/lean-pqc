/-
  LeanPqc.Sphincs.Types
  Core data types for SPHINCS+-SHA2-128f (NIST FIPS 205) signature verification.

  SPHINCS+ is a hash-based, stateless digital signature scheme standardized
  by NIST in FIPS 205 (August 2024). Based on hash trees (XMSS, FORS, hypertrees).

  Unlike Lamport and WOTS+ which are one-time, SPHINCS+ keys can be reused
  indefinitely. This is the hash-based scheme Toly listed alongside Falcon
  and ML-DSA for Solana's PQC migration.

  Parameters (SPHINCS+-SHA2-128f, fast variant):
    - Security: 128-bit classical, 128-bit quantum (NIST Level 1)
    - Public key: 32 bytes
    - Secret key: 64 bytes
    - Signature: 17,088 bytes
    - Hash: SHA-256
    - Tree height: h = 66 (3 layers of 22)
    - FORS trees: k = 14, a = 12

  Trade-off: "f" (fast) variant prioritizes signing speed over signature size.
  The "s" (small) variant has 7,856-byte signatures but is ~6x slower to sign.
  For Solana, signing speed matters less than verification CU cost.

  Verification algorithm:
    1. Parse signature into FORS signature + HT (hypertree) signature
    2. Compute FORS public key from FORS signature and message digest
    3. Verify hypertree signature on FORS public key
    4. Each HT layer: verify one XMSS signature, extract next-layer root
    5. Final root must match the public key

  SPHINCS+ verification is hash-heavy: each FORS tree verification requires
  multiple SHA-256 calls, and the hypertree has d layers of WOTS+/Merkle.
  Estimated ~200,000 CU on Solana, still within the 1.4M budget.
-/

namespace LeanPqc.Sphincs

/-- Security parameter (bytes). -/
def n : Nat := 16

/-- Full tree height. -/
def h : Nat := 66

/-- Number of hypertree layers. -/
def d : Nat := 22

/-- Height of each subtree. -/
def hPrime : Nat := h / d  -- = 3

/-- FORS: number of trees. -/
def forsK : Nat := 14

/-- FORS: tree height (leaves per tree = 2^a). -/
def forsA : Nat := 12

/-- Winternitz parameter for internal WOTS+. -/
def w : Nat := 16

/-- SPHINCS+ public key: root (n bytes) + seed (n bytes). -/
structure PublicKey where
  root : Array UInt8      -- n bytes, hypertree root
  seed : Array UInt8      -- n bytes, public seed
  deriving Repr, BEq

/-- SPHINCS+ secret key (not needed for verification, included for completeness). -/
structure SecretKey where
  skSeed : Array UInt8    -- n bytes
  skPrf  : Array UInt8    -- n bytes
  pk     : PublicKey
  deriving Repr

/-- A FORS signature: k trees, each with a leaf value + auth path of a nodes. -/
structure ForsSig where
  trees : Array (Array UInt8 × Array (Array UInt8))
  -- Each entry: (leaf_secret, auth_path) where auth_path has `forsA` nodes
  deriving Repr

/-- A single XMSS signature: WOTS+ signature + Merkle auth path. -/
structure XmssSig where
  wotsSig  : Array (Array UInt8)   -- WOTS+ chain values
  authPath : Array (Array UInt8)   -- Merkle tree auth path
  deriving Repr

/-- Hypertree signature: d layers of XMSS signatures. -/
structure HtSig where
  layers : Array XmssSig  -- d XMSS signatures
  deriving Repr

/-- Full SPHINCS+ signature. -/
structure Signature where
  randomizer : Array UInt8  -- n bytes, R (randomizer/nonce)
  forsSig    : ForsSig
  htSig      : HtSig
  deriving Repr

end LeanPqc.Sphincs
