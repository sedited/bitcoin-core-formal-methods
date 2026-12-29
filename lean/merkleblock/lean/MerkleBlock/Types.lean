import ConsensusSer.Types
import ConsensusSer.BlockSer

namespace MerkleBlock

/-- 32-byte little-endian hash representation (matching `uint256` / `BlockCheck.Hash256`). -/
abbrev Hash256 := List UInt8

/-- All-zero 32-byte hash (`uint256()`). -/
abbrev zeroHash : Hash256 := Bytes.zero32

/-- BIP 141 witness scale factor (`WITNESS_SCALE_FACTOR` in `src/consensus/consensus.h:21`). -/
def WITNESS_SCALE_FACTOR : Nat := 4

/-- Maximum allowed block weight (`MAX_BLOCK_WEIGHT` in `src/consensus/consensus.h:15`). -/
def MAX_BLOCK_WEIGHT : Nat := 4000000

/-- Minimum transaction weight (`MIN_TRANSACTION_WEIGHT = WITNESS_SCALE_FACTOR * 60` in
    `src/consensus/consensus.h:23`). -/
def MIN_TRANSACTION_WEIGHT : Nat := WITNESS_SCALE_FACTOR * 60

/-- Maximum transaction count accepted by `CPartialMerkleTree::ExtractMatches`
    (`MAX_BLOCK_WEIGHT / MIN_TRANSACTION_WEIGHT = 16666`, `src/merkleblock.cpp:161`). -/
def MAX_PMT_TXS : Nat := MAX_BLOCK_WEIGHT / MIN_TRANSACTION_WEIGHT

/-- CompactSize deserialization cap (`MAX_SIZE = 0x02000000` in `src/serialize.h`). -/
def MAX_SIZE : Nat := ConsensusSer.MAX_SIZE

/-- Integer ceiling division by 8, matching `CeilDiv(n, 8u)` in `src/util/overflow.h:70-74`. -/
def ceilDiv8 (n : Nat) : Nat := (n + 7) / 8

theorem MIN_TRANSACTION_WEIGHT_eq : MIN_TRANSACTION_WEIGHT = 240 := rfl

theorem MAX_PMT_TXS_eq : MAX_PMT_TXS = 16666 := rfl

theorem zeroHash_length : zeroHash.length = 32 := rfl

theorem ceilDiv8_eq_core (n : Nat) :
    ceilDiv8 n = n / 8 + if n % 8 ≠ 0 then 1 else 0 := by
  unfold ceilDiv8
  split <;> omega

/-- Bitcoin Core's BIP 37 `CPartialMerkleTree` (`src/merkleblock.h:58-119`). -/
structure PartialMerkleTree where
  nTransactions : UInt32
  vHash : List (List UInt8)
  vBits : List Bool
  deriving DecidableEq, Repr

/-- Bitcoin Core's BIP 37 `CMerkleBlock` (`src/merkleblock.h:128-160`). -/
structure MerkleBlock where
  header : ConsensusSer.BlockHeader
  txn : PartialMerkleTree
  deriving DecidableEq, Repr

/-- Serialization well-formedness for `PartialMerkleTree`: hash count and packed-bit byte
    length fit within `MAX_SIZE`, and every stored hash is 32 bytes. -/
def PartialMerkleTree.WellFormed (pmt : PartialMerkleTree) : Prop :=
  pmt.vHash.length ≤ MAX_SIZE ∧
  (∀ h ∈ pmt.vHash, h.length = 32) ∧
  ceilDiv8 pmt.vBits.length ≤ MAX_SIZE

/-- Serialization well-formedness for `MerkleBlock`. -/
def MerkleBlock.WellFormed (mb : MerkleBlock) : Prop :=
  mb.header.WellFormed ∧ mb.txn.WellFormed

end MerkleBlock
