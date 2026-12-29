import MerkleBlock.Types
import MerkleBlock.Bits
import MerkleBlock.Tree
import MerkleBlock.Proofs
import MerkleBlock.CostBounds
import ConsensusSer
import Bloom.Core
import Bloom.Proof
import Bloom.WireSer
import Bloom.WireSerProofs
import Merkle

namespace MerkleBlock

/-! # Cross-Package BIP 37 Bloom Filter + `CMerkleBlock` Composition

Composes four Lean packages (`lean/filters`, `lean/merkleblock`, `lean/blockcheck`, and
`lean/consensus_ser`) to establish:

1. **End-to-End BIP 37 No-False-Negatives-Across-Wire**
   (`bip37_bloom_merkleblock_no_false_negatives_across_wire`):
   Inserting a block transaction's hash `txids[i]` into a size-constrained `CBloomFilter`,
   sending the filter over the P2P wire (`filterload`), building a filtered `CMerkleBlock`
   from a valid non-mutated block, and sending the `CMerkleBlock` over the P2P wire
   (`merkleblock`) guarantees that `CPartialMerkleTree::ExtractMatches` succeeds, recovers
   the exact `BlockCheck.computeMerkleRoot` matching the block header, and includes
   `txids[i]` at index `i`.
2. **Combined BIP 37 Wire-Size Ceiling**
   (`bip37_combined_wire_bytes_le`, `bip37_filtered_merkleBlock_combined_wire_bytes_le`):
   A valid `CBloomFilter` (`≤ 36012` bytes) plus a valid `CMerkleBlock` (`≤ 537570` bytes)
   total at most `573582` wire bytes (`< 4000000 = MAX_BLOCK_WEIGHT`).
-/

/-! ### Combined BIP 37 Wire-Size Constants -/

/-- Maximum serialized wire size of a BIP 37 `CBloomFilter` satisfying
    `BloomWireSer.isWithinSizeConstraintsWire` (`3 + 36000 + 4 + 4 + 1 = 36012` bytes). -/
def BLOOM_MAX_WIRE_BYTES : Nat := 36012

/-- Combined BIP 37 wire-size ceiling for a `filterload` (`CBloomFilter`) plus
    `merkleblock` (`CMerkleBlock`): `36012 + 537570 = 573582` bytes. -/
def BIP37_COMBINED_MAX_WIRE_BYTES : Nat := BLOOM_MAX_WIRE_BYTES + MERKLE_BLOCK_MAX_WIRE_BYTES

theorem BLOOM_MAX_WIRE_BYTES_eq : BLOOM_MAX_WIRE_BYTES = 36012 := rfl

theorem BIP37_COMBINED_MAX_WIRE_BYTES_eq : BIP37_COMBINED_MAX_WIRE_BYTES = 573582 := rfl

theorem BIP37_COMBINED_MAX_WIRE_BYTES_lt_MAX_BLOCK_WEIGHT :
    BIP37_COMBINED_MAX_WIRE_BYTES < MAX_BLOCK_WEIGHT := by decide

/-! ### Filtered `CMerkleBlock` Construction (`src/merkleblock.cpp:41-55`) -/

/-- Filter a block's transaction hashes against a BIP 37 `CBloomFilter`, yielding the boolean
    match vector `vMatch` passed to `CPartialMerkleTree` (`src/merkleblock.cpp:41-55`). -/
def filterBlockMatches (bf : BloomCore.CBloomFilter) (txids : List Hash256) : List Bool :=
  txids.map (fun txid => bf.contains txid)

/-- Construct a BIP 37 `CMerkleBlock` by filtering `txids` with `bf` and building the
    corresponding `CPartialMerkleTree` (`src/merkleblock.cpp:41-55`). -/
def buildFilteredMerkleBlock (hdr : ConsensusSer.BlockHeader)
    (txids : List Hash256) (bf : BloomCore.CBloomFilter) : MerkleBlock :=
  { header := hdr, txn := buildPartialMerkleTree txids (filterBlockMatches bf txids) }

theorem filterBlockMatches_length (bf : BloomCore.CBloomFilter) (txids : List Hash256) :
    (filterBlockMatches bf txids).length = txids.length := by
  simp [filterBlockMatches]

theorem filterBlockMatches_getD (bf : BloomCore.CBloomFilter) (txids : List Hash256)
    (i : Nat) (hi : i < txids.length) :
    (filterBlockMatches bf txids).getD i false = bf.contains txids[i] := by
  have hlen : i < (filterBlockMatches bf txids).length := by
    rw [filterBlockMatches_length]
    exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp [filterBlockMatches]

/-! ### End-to-End 4-Package BIP 37 No-False-Negatives-Across-Wire Theorem -/

/-- **End-to-End 4-Package BIP 37 No-False-Negatives-Across-Wire Theorem**
    (`lean/filters` + `lean/merkleblock` + `lean/blockcheck` + `lean/consensus_ser`):
    Given a size-constrained BIP 37 `CBloomFilter` `bf0` into which `txids[i]` is inserted
    (followed by any list `later` of additional keys), after:
    1. serializing and unserializing the Bloom filter over the P2P wire (`BloomWireSer`),
    2. building `mb := buildFilteredMerkleBlock hdr txids bf'` on a valid, non-mutated block
       (`txids.length ≤ MAX_PMT_TXS`, all 32-byte txids, `hdr.WellFormed`,
       `hdr.merkleRoot = (BlockCheck.computeMerkleRoot txids).1`,
       `(BlockCheck.computeMerkleRoot txids).2 = false`), and
    3. serializing and unserializing `mb` over the P2P wire (`MerkleBlock` + `ConsensusSer`),
    `extractMatches mb'.txn` is guaranteed to succeed, recover the exact Merkle root
    `(BlockCheck.computeMerkleRoot txids).1 = mb'.header.merkleRoot`, and include `txids[i]`
    paired with index `i` in the extracted `(matchedTxids, matchedIndices)`. -/
theorem bip37_bloom_merkleblock_no_false_negatives_across_wire
    (bf0 : BloomCore.CBloomFilter) (later : List (List UInt8))
    (restBloom restMb : List UInt8)
    (hdr : ConsensusSer.BlockHeader) (txids : List Hash256)
    (i : Nat) (hi : i < txids.length)
    (hbfWithin : BloomWireSer.isWithinSizeConstraintsWire bf0 = true)
    (hhwf : hdr.WellFormed)
    (hrootHdr : hdr.merkleRoot = (BlockCheck.computeMerkleRoot txids).1)
    (hmax : txids.length ≤ MAX_PMT_TXS)
    (h32 : ∀ h ∈ txids, h.length = 32)
    (hnoMut : (BlockCheck.computeMerkleRoot txids).2 = false) :
    let bfSent := later.foldl BloomCore.CBloomFilter.insert (bf0.insert txids[i])
    ∃ bf',
      BloomWireSer.unserializeBloomFilter
        (BloomWireSer.serializeBloomFilter bfSent ++ restBloom) = some (bf', restBloom) ∧
      BloomWireSer.isWithinSizeConstraintsWire bf' = true ∧
      bf'.contains txids[i] = true ∧
      let mb := buildFilteredMerkleBlock hdr txids bf'
      ∃ mb' root matchedTxids matchedIndices,
        unserializeMerkleBlock (serializeMerkleBlock mb ++ restMb) = some (mb', restMb) ∧
        mb'.header = hdr ∧
        extractMatches mb'.txn = some (root, matchedTxids, matchedIndices) ∧
        root = (BlockCheck.computeMerkleRoot txids).1 ∧
        root = mb'.header.merkleRoot ∧
        matchedIndices.Pairwise (· < ·) ∧
        i ∈ matchedIndices ∧
        txids[i] ∈ matchedTxids ∧
        ∃ (k : Nat) (hkI : k < matchedIndices.length) (hkM : k < matchedTxids.length),
          matchedIndices[k] = i ∧ matchedTxids[k] = txids[i] := by
  dsimp only
  let bfSent := later.foldl BloomCore.CBloomFilter.insert (bf0.insert txids[i])
  have hbfSentWithin : BloomWireSer.isWithinSizeConstraintsWire bfSent = true :=
    BloomWireSer.bloomFilter_foldl_insert_within_constraints (bf0.insert txids[i]) later
      (BloomWireSer.bloomFilter_insert_within_constraints bf0 txids[i] hbfWithin)
  rcases BloomWireSer.bloomFilter_no_false_negatives_across_wire_within
      bf0 txids[i] later restBloom hbfWithin with ⟨bf', hbloomWire, hbfContains⟩
  have hbfEq : bf' = bfSent := by
    have hrt := BloomWireSer.bloomFilter_roundtrip_within_constraints bfSent restBloom hbfSentWithin
    dsimp only [bfSent] at hrt
    rw [hrt] at hbloomWire
    injection hbloomWire with hpair
    injection hpair with hbf
    exact hbf.symm
  have hbf'Within : BloomWireSer.isWithinSizeConstraintsWire bf' = true := by
    rw [hbfEq]
    exact hbfSentWithin
  have hne : 1 ≤ txids.length := by omega
  have hnodup : NoDupSiblings merkleCompress zeroHash txids :=
    (blockCheck_not_mutated_iff_noDupSiblings txids).mp hnoMut
  let vMatch := filterBlockMatches bf' txids
  rcases merkleBlock_extractMatches_unserialize_serialize hdr txids vMatch restMb
      hhwf hne hmax h32 hnodup with ⟨mb', hmbWire, hmbHdr, hmbExtract⟩
  let root := calcHash (calcTreeHeight txids.length) 0 txids
  let matchedTxids := expectedMatchedTxids zeroHash txids vMatch
  let matchedIndices := expectedMatchedIndices txids.length vMatch
  have hrootEq : root = (BlockCheck.computeMerkleRoot txids).1 :=
    calcHash_root_eq_blockCheck_merkleRoot txids
  have hrootMbHdr : root = mb'.header.merkleRoot := by
    rw [hmbHdr, hrootHdr, hrootEq]
  have hiMem : i ∈ matchedIndices := by
    rw [expectedMatchedIndices_mem_iff]
    refine ⟨hi, ?_⟩
    dsimp only [vMatch]
    rw [filterBlockMatches_getD bf' txids i hi]
    exact hbfContains
  rcases List.mem_iff_getElem.mp hiMem with ⟨k, hkI, hkIdx⟩
  have hlenEq : matchedTxids.length = matchedIndices.length := by
    simp [matchedTxids, matchedIndices, expectedMatchedTxids]
  have hkM : k < matchedTxids.length := by omega
  have hkTx : matchedTxids[k] = txids[i] := by
    simp only [matchedTxids, expectedMatchedTxids, List.getElem_map]
    change txids.getD matchedIndices[k] zeroHash = txids[i]
    rw [hkIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have htxMem : txids[i] ∈ matchedTxids := by
    rw [← hkTx]
    exact List.getElem_mem hkM
  refine ⟨bf', hbloomWire, hbf'Within, hbfContains, mb', root, matchedTxids, matchedIndices,
    hmbWire, hmbHdr, hmbExtract, hrootEq, hrootMbHdr,
    expectedMatchedIndices_pairwise txids.length vMatch, hiMem, htxMem,
    k, hkI, hkM, hkIdx, hkTx⟩

/-! ### Combined BIP 37 Wire-Size Ceiling Theorems -/

/-- **Combined BIP 37 Wire-Size Ceiling** (`lean/filters` + `lean/merkleblock` + `lean/consensus_ser`):
    For any size-constrained `CBloomFilter` and any well-formed `CMerkleBlock` whose
    `CPartialMerkleTree` has 32-byte hashes and passes `ExtractMatches`, the combined
    wire length of `filterload` + `merkleblock` is at most
    `36012 + 537570 = 573582` bytes (`< 4000000 = MAX_BLOCK_WEIGHT`). -/
theorem bip37_combined_wire_bytes_le
    (bf : BloomCore.CBloomFilter) (mb : MerkleBlock)
    (res : Hash256 × List Hash256 × List Nat)
    (hbf : BloomWireSer.isWithinSizeConstraintsWire bf = true)
    (hhdr : mb.header.WellFormed)
    (hok : extractMatches mb.txn = some res)
    (hh32 : ∀ h ∈ mb.txn.vHash, h.length = 32) :
    (BloomWireSer.serializeBloomFilter bf).length + (serializeMerkleBlock mb).length ≤
      BIP37_COMBINED_MAX_WIRE_BYTES ∧
    BIP37_COMBINED_MAX_WIRE_BYTES < MAX_BLOCK_WEIGHT := by
  have hbloom := BloomWireSer.bloomFilter_wire_len_bound bf hbf
  have hmb := merkleBlock_extractMatches_wire_bytes_bound mb res hhdr hok hh32
  refine ⟨?_, BIP37_COMBINED_MAX_WIRE_BYTES_lt_MAX_BLOCK_WEIGHT⟩
  unfold BIP37_COMBINED_MAX_WIRE_BYTES BLOOM_MAX_WIRE_BYTES
  omega

/-- Combined BIP 37 wire-size ceiling directly for `buildFilteredMerkleBlock`:
    for any size-constrained `CBloomFilter`, well-formed block header, and block with
    `txids.length ≤ MAX_PMT_TXS` 32-byte txids, `serializeBloomFilter bf` +
    `serializeMerkleBlock (buildFilteredMerkleBlock hdr txids bf)` is at most
    `573582` bytes (`< 4000000 = MAX_BLOCK_WEIGHT`). -/
theorem bip37_filtered_merkleBlock_combined_wire_bytes_le
    (bf : BloomCore.CBloomFilter) (hdr : ConsensusSer.BlockHeader) (txids : List Hash256)
    (hbf : BloomWireSer.isWithinSizeConstraintsWire bf = true)
    (hhdr : hdr.WellFormed)
    (hmax : txids.length ≤ MAX_PMT_TXS)
    (h32 : ∀ h ∈ txids, h.length = 32) :
    let mb := buildFilteredMerkleBlock hdr txids bf
    (BloomWireSer.serializeBloomFilter bf).length + (serializeMerkleBlock mb).length ≤
      BIP37_COMBINED_MAX_WIRE_BYTES ∧
    BIP37_COMBINED_MAX_WIRE_BYTES < MAX_BLOCK_WEIGHT := by
  have hbloom := BloomWireSer.bloomFilter_wire_len_bound bf hbf
  have hpmt := (buildPartialMerkleTree_wire_bytes_bound txids (filterBlockMatches bf txids) hmax h32).2
  have hmb : (serializeMerkleBlock (buildFilteredMerkleBlock hdr txids bf)).length ≤
      MERKLE_BLOCK_MAX_WIRE_BYTES := by
    unfold serializeMerkleBlock buildFilteredMerkleBlock
    dsimp only
    rw [List.length_append, ConsensusSer.blockHeader_len_80 hdr hhdr.1 hhdr.2]
    rw [PMT_MAX_WIRE_BYTES_eq] at hpmt
    rw [MERKLE_BLOCK_MAX_WIRE_BYTES_eq]
    omega
  refine ⟨?_, BIP37_COMBINED_MAX_WIRE_BYTES_lt_MAX_BLOCK_WEIGHT⟩
  unfold BIP37_COMBINED_MAX_WIRE_BYTES BLOOM_MAX_WIRE_BYTES
  omega

theorem bloom_max_wire_bytes_le (bf : BloomCore.CBloomFilter)
    (hbf : BloomWireSer.isWithinSizeConstraintsWire bf = true) :
    (BloomWireSer.serializeBloomFilter bf).length ≤ BLOOM_MAX_WIRE_BYTES :=
  BloomWireSer.bloomFilter_wire_len_bound bf hbf

theorem bloom_max_wire_bytes_tight :
    ∃ bf : BloomCore.CBloomFilter,
      BloomWireSer.isWithinSizeConstraintsWire bf = true ∧
      (BloomWireSer.serializeBloomFilter bf).length = BLOOM_MAX_WIRE_BYTES :=
  BloomWireSer.bloomFilter_wire_len_tight

theorem bip37_combined_wire_bytes_bound
    (bf : BloomCore.CBloomFilter) (mb : MerkleBlock)
    (res : Hash256 × List Hash256 × List Nat)
    (h : BloomWireSer.isWithinSizeConstraintsWire bf = true ∧ mb.header.WellFormed ∧
      extractMatches mb.txn = some res ∧ ∀ y ∈ mb.txn.vHash, y.length = 32) :
    (BloomWireSer.serializeBloomFilter bf).length + (serializeMerkleBlock mb).length ≤
      BIP37_COMBINED_MAX_WIRE_BYTES :=
  (bip37_combined_wire_bytes_le bf mb res h.1 h.2.1 h.2.2.1 h.2.2.2).1

end MerkleBlock
