import MerkleBlock
import MerkleBlock.Ffi
import Common.BoundEmit

open MerkleBlock
open BoundEmit

abbrev CPartialMerkleTree := PartialMerkleTree
abbrev CMerkleBlock := MerkleBlock.MerkleBlock
abbrev BitsToBytes (bits : List Bool) : List UInt8 := packBits bits
abbrev BytesToBits (bytes : List UInt8) : List Bool := unpackBits bytes
abbrev CPartialMerkleTree.CalcTreeWidth (nTransactions height : Nat) : Nat :=
  calcTreeWidth nTransactions height
abbrev CPartialMerkleTree.CalcHash (height pos : Nat) (vTxid : List Hash256) : Hash256 :=
  calcHash height pos vTxid
abbrev CPartialMerkleTree.TraverseAndBuild
    (nTransactions height pos : Nat) (vTxid : List Hash256) (vMatch : List Bool) :
    List Hash256 × List Bool :=
  traverseAndBuildGeneric merkleCompress zeroHash nTransactions height pos vTxid vMatch
abbrev CPartialMerkleTree.TraverseAndExtract
    (nTransactions : Nat) (vHash : List Hash256) (vBits : List Bool)
    (height pos : Nat) (st : ExtractState Hash256) :
    Hash256 × ExtractState Hash256 :=
  traverseAndExtractGeneric merkleCompress zeroHash nTransactions vHash vBits height pos st
abbrev CPartialMerkleTree.ExtractMatches (pmt : CPartialMerkleTree) :
    Option (Hash256 × List Hash256 × List Nat) :=
  extractMatches pmt

theorem bitsToBytes_bytesToBits_roundtrip (bytes : List UInt8) :
    BitsToBytes (BytesToBits bytes) = bytes :=
  packBits_unpackBits bytes

theorem cPartialMerkleTree_roundtrip (pmt : CPartialMerkleTree) (rest : List UInt8)
    (hwf : pmt.WellFormed) :
    unserializePartialMerkleTree (serializePartialMerkleTree pmt ++ rest) =
      some ({ pmt with vBits := BytesToBits (BitsToBytes pmt.vBits) }, rest) :=
  partialMerkleTree_roundtrip pmt rest hwf

theorem cMerkleBlock_roundtrip (mb : CMerkleBlock) (rest : List UInt8)
    (hwf : mb.WellFormed) :
    unserializeMerkleBlock (serializeMerkleBlock mb ++ rest) =
      some ({ mb with txn := { mb.txn with vBits := BytesToBits (BitsToBytes mb.txn.vBits) } }, rest) :=
  merkleBlock_roundtrip mb rest hwf

theorem cPartialMerkleTree_calcTreeWidth_le_15 (n : Nat) (hn : n ≤ PMT_MAX_TXS) :
    CPartialMerkleTree.CalcTreeWidth n (calcTreeHeight n) ≤ 1 ∧
    calcTreeHeight n ≤ PMT_MAX_TREE_HEIGHT :=
  ⟨calcTreeHeight_spec n, pmt_tree_height_le_15 n hn⟩

theorem cPartialMerkleTree_calcHash_root (txids : List Hash256) :
    CPartialMerkleTree.CalcHash (calcTreeHeight txids.length) 0 txids =
      (BlockCheck.computeMerkleRoot txids).1 :=
  calcHash_root_eq_blockCheck_merkleRoot txids

theorem cPartialMerkleTree_traverse_roundtrip
    (txids : List Hash256) (vMatch : List Bool) (h pos : Nat)
    (hpos : pos < CPartialMerkleTree.CalcTreeWidth txids.length h)
    (hnd : NoDupSiblings merkleCompress zeroHash txids) :
    let built := CPartialMerkleTree.TraverseAndBuild txids.length h pos txids vMatch
    let exp := subtreeMatches zeroHash txids.length h pos txids vMatch
    CPartialMerkleTree.TraverseAndExtract txids.length built.1 built.2 h pos ⟨0, 0, [], [], false⟩ =
      (CPartialMerkleTree.CalcHash h pos txids,
        { nBitsUsed := built.2.length
          nHashUsed := built.1.length
          matched := exp.1
          indices := exp.2
          bad := false }) := by
  have hres := traverseAndExtract_traverseAndBuild merkleCompress zeroHash txids vMatch
    hnd h pos [] [] [] [] ⟨0, 0, [], [], false⟩ hpos rfl rfl rfl
  simpa [CPartialMerkleTree.TraverseAndBuild, CPartialMerkleTree.TraverseAndExtract,
    CPartialMerkleTree.CalcHash, calcHash] using hres

theorem cPartialMerkleTree_extractMatches_wire_bound (pmt : CPartialMerkleTree)
    (res : Hash256 × List Hash256 × List Nat)
    (hok : CPartialMerkleTree.ExtractMatches pmt = some res)
    (hh32 : ∀ h ∈ pmt.vHash, h.length = 32) :
    (serializePartialMerkleTree pmt).length ≤ PMT_MAX_WIRE_BYTES :=
  pmt_extractMatches_wire_bytes_bound pmt res hok hh32

private def exportedTheorems : List Lean.Name := [
  ``MIN_TRANSACTION_WEIGHT_eq,
  ``MAX_PMT_TXS_eq,
  ``ceilDiv8_eq_core,
  ``unpackBits_length,
  ``packBits_length,
  ``packByte_unpackByte,
  ``packBits_unpackBits,
  ``unpackBits_packBits,
  ``unpackBits_packBits_exact,
  ``partialMerkleTree_roundtrip,
  ``partialMerkleTree_roundtrip_aligned,
  ``merkleBlock_roundtrip,
  ``calcTreeWidth_eq_div,
  ``calcTreeWidth_succ,
  ``calcTreeHeight_spec,
  ``calcTreeHeight_minimal,
  ``calcTreeHeight_le_15,
  ``merkleCompress_eq_blockCheck,
  ``extractMatches_rejects_zero,
  ``extractMatches_rejects_gt_max,
  ``extractMatches_rejects_too_many_hashes,
  ``extractMatches_rejects_too_few_bits,
  ``calcHash_root_eq_blockCheck_merkleRoot,
  ``computeMerkleRoot_not_mutated_iff_noDupSiblings,
  ``traverseAndExtract_traverseAndBuild,
  ``buildPartialMerkleTree_wellFormed,
  ``extractMatches_buildPartialMerkleTree,
  ``extractMatches_some_bounds,
  ``extractMatches_unserialize_serialize,
  ``extractMatches_unserialize_serialize_build,
  ``merkleBlock_extractMatches_unserialize_serialize,
  ``extractMatches_rejects_unconsumed_hashes,
  ``extractMatches_rejects_unconsumed_bit_bytes,
  ``extractMatches_rejects_dup_siblings,
  ``extractMatches_build_rejects_dup_siblings,
  ``extractMatches_rejects_mutated_all_matched,
  ``extractMatches_rejects_cve_2012_2459_six_tx,
  ``PMT_MAX_TXS_eq,
  ``PMT_MAX_TREE_HEIGHT_eq,
  ``PMT_MAX_TREE_NODES_eq,
  ``PMT_MAX_BIT_BYTES_eq,
  ``PMT_MAX_COMPRESSIONS_eq,
  ``PMT_MAX_WIRE_BYTES_eq,
  ``MERKLE_BLOCK_MAX_WIRE_BYTES_eq,
  ``pmt_tree_height_le_15,
  ``calcTreeHeight_max_pmt_txs,
  ``totalTreeNodes_max_pmt_txs,
  ``totalTreeNodes_bitBytes_max_pmt_txs,
  ``internalTreeNodes_max_pmt_txs,
  ``totalTreeNodes_mainnet_le,
  ``totalTreeNodes_bitBytes_mainnet_le,
  ``internalTreeNodes_mainnet_le,
  ``buildPartialMerkleTree_bounds,
  ``pmt_traversal_nodes_bound,
  ``pmt_extractMatches_bounds,
  ``pmt_max_txs_tight,
  ``pmt_vHash_le_nTransactions,
  ``pmt_hash_compressions_le,
  ``pmt_hash_compressions_tight,
  ``merkleBlock_header_exact_80,
  ``serializePartialMerkleTree_length,
  ``pmt_valid_wire_bytes_bound,
  ``pmt_valid_wire_bytes_tight,
  ``pmt_extractMatches_wire_bytes_bound,
  ``merkleBlock_valid_wire_bytes_bound,
  ``merkleBlock_valid_wire_bytes_tight,
  ``merkleBlock_extractMatches_wire_bytes_bound,
  ``buildPartialMerkleTree_wire_bytes_bound,
  ``bitsToBytes_bytesToBits_roundtrip,
  ``cPartialMerkleTree_roundtrip,
  ``cMerkleBlock_roundtrip,
  ``cPartialMerkleTree_calcTreeWidth_le_15,
  ``cPartialMerkleTree_calcHash_root,
  ``cPartialMerkleTree_traverse_roundtrip,
  ``cPartialMerkleTree_extractMatches_wire_bound,
  ``BLOOM_MAX_WIRE_BYTES_eq,
  ``BIP37_COMBINED_MAX_WIRE_BYTES_eq,
  ``bloom_max_wire_bytes_le,
  ``bloom_max_wire_bytes_tight,
  ``bip37_bloom_merkleblock_no_false_negatives_across_wire,
  ``bip37_combined_wire_bytes_le,
  ``bip37_filtered_merkleBlock_combined_wire_bytes_le,
  ``pmt_max_txs_bound,
  ``pmt_tree_height_tight,
  ``pmt_max_tree_nodes_tight,
  ``pmt_max_bit_bytes_tight,
  ``pmt_max_compressions_bound,
  ``pmt_max_wire_bytes_bound,
  ``merkleBlock_max_wire_bytes_bound,
  ``bip37_combined_wire_bytes_bound
]

private def exportedBounds : List BoundSpec := [
  boundCondLe1Tight "pmt_max_txs" pmt_max_txs_bound pmt_max_txs_tight,
  boundCondLe1Tight "pmt_max_tree_height" pmt_tree_height_le_15 pmt_tree_height_tight,
  boundCondLe1Tight "pmt_max_tree_nodes" totalTreeNodes_mainnet_le pmt_max_tree_nodes_tight,
  boundCondLe1Tight "pmt_max_bit_bytes" totalTreeNodes_bitBytes_mainnet_le pmt_max_bit_bytes_tight,
  boundLe1Tight "pmt_max_compressions" pmt_max_compressions_bound pmt_hash_compressions_tight,
  boundCondLe1Tight "pmt_max_wire_bytes" pmt_max_wire_bytes_bound pmt_valid_wire_bytes_tight,
  boundCondLe1Tight "merkle_block_max_wire_bytes" merkleBlock_max_wire_bytes_bound merkleBlock_valid_wire_bytes_tight,
  boundCondLe1Tight "bloom_max_wire_bytes" bloom_max_wire_bytes_le bloom_max_wire_bytes_tight,
  boundCondLe3 "bip37_combined_max_wire_bytes" bip37_combined_wire_bytes_bound
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "merkleblocklink" {
    pkg := "lean/merkleblock"
    soundnessViolations := some 0
    theorems := exportedTheorems
    constants := [
      ("witness_scale_factor", WITNESS_SCALE_FACTOR),
      ("max_block_weight", MAX_BLOCK_WEIGHT),
      ("min_transaction_weight", MIN_TRANSACTION_WEIGHT),
      ("max_pmt_txs", MAX_PMT_TXS),
      ("max_size", MAX_SIZE)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_merkleblock_txs:pmt_max_txs" "txs" "txs" "bounds.pmt_max_txs" "core_div.max_block_weight.240"
        "Live Core MAX_BLOCK_WEIGHT//240 == Lean merkleblock pmt_max_txs",
      .sum "lean_merkleblock_compressions:pmt_max_tree_nodes_sum" "nodes" "nodes" "bounds.pmt_max_tree_nodes" ["bounds.pmt_max_compressions", "bounds.pmt_max_txs"]
        "Lean merkleblock pmt_max_tree_nodes == pmt_max_compressions + pmt_max_txs",
      .prod "lean_merkleblock_compressions:pmt_max_compressions" "compressions" "ops" "bounds.pmt_max_compressions" ["lit.2", "core_div.max_block_weight.240"]
        "Lean merkleblock pmt_max_compressions <= 2*(MAX_BLOCK_WEIGHT//240)" (cmp := some "le"),
      .sum "lean_merkleblock_wire:merkle_block_max_wire_bytes" "bytes" "bytes" "bounds.merkle_block_max_wire_bytes" ["bounds.pmt_max_wire_bytes", "core.block_header_bytes"]
        "Lean merkleblock merkle_block_max_wire_bytes == pmt_max_wire_bytes + Live Core block_header_bytes",
      .le "lean_merkleblock_wire:merkle_block_le_proto" "bytes" "bytes" "bounds.merkle_block_max_wire_bytes" "core.max_protocol_message_length"
        "Lean merkleblock merkle_block_max_wire_bytes <= Live Core MAX_PROTOCOL_MESSAGE_LENGTH",
      .sum "lean_merkleblock_bip37:bloom_max_wire_bytes" "bytes" "bytes" "bounds.bloom_max_wire_bytes" ["core.max_bloom_filter_size", "lit.12"]
        "Lean merkleblock bloom_max_wire_bytes == Live Core MAX_BLOOM_FILTER_SIZE + 12",
      .sum "lean_merkleblock_bip37:bip37_combined_max_wire_bytes" "bytes" "bytes" "bounds.bip37_combined_max_wire_bytes" ["bounds.bloom_max_wire_bytes", "bounds.merkle_block_max_wire_bytes"]
        "Lean merkleblock bip37_combined_max_wire_bytes == bloom_max_wire_bytes + merkle_block_max_wire_bytes and bip37_bloom_merkleblock_no_false_negatives_across_wire present"
        (requiredTheorems := ["bip37_bloom_merkleblock_no_false_negatives_across_wire"]),
      .le "lean_merkleblock_bip37:bip37_combined_le_proto" "bytes" "bytes" "bounds.bip37_combined_max_wire_bytes" "core.max_protocol_message_length"
        "Lean merkleblock bip37_combined_max_wire_bytes <= Live Core MAX_PROTOCOL_MESSAGE_LENGTH",
      .eq "lean_merkleblock_core:witness_scale_factor" "factor" "wu_per_byte" "constants.witness_scale_factor" "core.witness_scale_factor"
        "Lean merkleblock witness_scale_factor == Live Core WITNESS_SCALE_FACTOR",
      .eq "lean_merkleblock_core:max_block_weight" "weight_wu" "wu" "constants.max_block_weight" "core.max_block_weight"
        "Lean merkleblock max_block_weight == Live Core MAX_BLOCK_WEIGHT",
      .eq "lean_merkleblock_core:min_transaction_weight" "weight_wu" "wu" "constants.min_transaction_weight" "core.min_transaction_weight"
        "Lean merkleblock min_transaction_weight == Live Core MIN_TRANSACTION_WEIGHT"
    ]
  } args ["bounds", "--cost-bounds", "--info", "--summary"]
