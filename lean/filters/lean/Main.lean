import Ffi
import CostBounds
import Bloom
import Common.BoundEmit

open FiltersFfi
open RollingCore RollingGuarantee RollingDistinct
open GcsCore GcsDecode
open FilterCostBounds
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``CRollingBloomFilter_insert_data_size,
  ``CRollingBloomFilter_reset_data_size,
  ``CRollingBloomFilter_foldl_insert_data_size,
  ``CRollingBloomFilter_new_footprint,
  ``CRollingBloomFilter_mainnet_footprints,
  ``CRollingBloomFilter_recent_rejects_words,
  ``CRollingBloomFilter_recent_rejects_bytes,
  ``CRollingBloomFilter_recent_rejects_reconsiderable_words,
  ``CRollingBloomFilter_recent_rejects_reconsiderable_bytes,
  ``CRollingBloomFilter_recent_confirmed_words,
  ``CRollingBloomFilter_recent_confirmed_bytes,
  ``CRollingBloomFilter_tx_inv_known_words,
  ``CRollingBloomFilter_tx_inv_known_bytes,
  ``CRollingBloomFilter_containsWithCost_spec,
  ``CRollingBloomFilter_insertWithCost_spec,
  ``CRollingBloomFilter_resetWithCost_spec,
  ``CRollingBloomFilter_window,
  ``CRollingBloomFilter_new_window,
  ``CRollingBloomFilter_repeat_evicts,
  ``CRollingBloomFilter_mainnet_contains_bounds,
  ``CRollingBloomFilter_mainnet_contains_hashes_bound,
  ``CRollingBloomFilter_mainnet_contains_word_reads_bound,
  ``CRollingBloomFilter_mainnet_insert_no_rollover_bound,
  ``CRollingBloomFilter_mainnet_insert_no_rollover_bound_packed,
  ``CRollingBloomFilter_mainnet_insert_no_rollover_witness,
  ``CRollingBloomFilter_recent_rejects_rollover_bound,
  ``CRollingBloomFilter_recent_rejects_rollover_bound_packed,
  ``CRollingBloomFilter_recent_rejects_rollover_witness,
  ``CRollingBloomFilter_recent_confirmed_rollover_bound,
  ``CRollingBloomFilter_recent_confirmed_rollover_bound_packed,
  ``CRollingBloomFilter_recent_confirmed_rollover_witness,
  ``CRollingBloomFilter_tx_inv_known_rollover_bound,
  ``CRollingBloomFilter_tx_inv_known_rollover_bound_packed,
  ``CRollingBloomFilter_tx_inv_known_rollover_witness,
  ``BasicFilterElements_length_le,
  ``BasicFilterElements_length_le_filtered,
  ``BasicFilterElements_4mwu_cap,
  ``BasicFilterElements_4mwu_cap_serialized,
  ``GCSFilter_buildHashedSetWithCost_spec,
  ``GCSFilter_build_size_bound,
  ``GCSFilter_encodeLoop_steps_bound,
  ``BlockFilter_4mwu_bounds,
  ``BlockFilter_4mwu_code_bits_bound,
  ``BlockFilter_4mwu_encoded_bytes_bound,
  ``BlockFilter_4mwu_encode_write_calls_bound,
  ``BlockFilter_4mwu_sort_comparisons_bound,
  ``GCSFilter_decode_step_bound,
  ``GCSFilter_matchInternal_step_bound,
  ``GCSFilter_match_step_bound,
  ``GCSFilter_matchAny_step_bound,
  ``GCSFilter_4mwu_decode_read_bound,
  ``GCSFilter_4mwu_decode_read_bound_conj,
  ``GCSFilter_4mwu_match_single_bound,
  ``GCSFilter_4mwu_match_single_bound_conj
]

private def exportedBounds : List BoundSpec := [
  boundEq2Tight "recent_rejects_words" CRollingBloomFilter_recent_rejects_words 0 [],
  boundEq2Tight "recent_rejects_bytes" CRollingBloomFilter_recent_rejects_bytes 0 [],
  boundEq2Tight "recent_rejects_reconsiderable_words" CRollingBloomFilter_recent_rejects_reconsiderable_words 0 [],
  boundEq2Tight "recent_rejects_reconsiderable_bytes" CRollingBloomFilter_recent_rejects_reconsiderable_bytes 0 [],
  boundEq2Tight "recent_confirmed_words" CRollingBloomFilter_recent_confirmed_words 0 [],
  boundEq2Tight "recent_confirmed_bytes" CRollingBloomFilter_recent_confirmed_bytes 0 [],
  boundEq2Tight "tx_inventory_known_words" CRollingBloomFilter_tx_inv_known_words 0 [],
  boundEq2Tight "tx_inventory_known_bytes" CRollingBloomFilter_tx_inv_known_bytes 0 [],
  boundCondLe2 "rolling_mainnet_contains_max_hashes" CRollingBloomFilter_mainnet_contains_hashes_bound,
  boundCondLe2 "rolling_mainnet_contains_max_word_reads" CRollingBloomFilter_mainnet_contains_word_reads_bound,
  boundCondLe1Tight "rolling_mainnet_insert_no_rollover_word_writes"
    CRollingBloomFilter_mainnet_insert_no_rollover_bound_packed
    CRollingBloomFilter_mainnet_insert_no_rollover_witness,
  boundCondLe1Tight "recent_rejects_rollover_word_writes"
    CRollingBloomFilter_recent_rejects_rollover_bound_packed
    CRollingBloomFilter_recent_rejects_rollover_witness,
  boundCondLe1Tight "recent_confirmed_rollover_word_writes"
    CRollingBloomFilter_recent_confirmed_rollover_bound_packed
    CRollingBloomFilter_recent_confirmed_rollover_witness,
  boundCondLe1Tight "tx_inventory_known_rollover_word_writes"
    CRollingBloomFilter_tx_inv_known_rollover_bound_packed
    CRollingBloomFilter_tx_inv_known_rollover_witness,
  boundCondLe2 "gcs_basic_4mwu_max_elements" BasicFilterElements_4mwu_cap,
  boundCondExistsLe1 "gcs_basic_4mwu_max_code_bits" BlockFilter_4mwu_code_bits_bound,
  boundCondExistsLe1 "gcs_basic_4mwu_max_encoded_bytes" BlockFilter_4mwu_encoded_bytes_bound,
  boundCondLe3 "gcs_basic_4mwu_max_encode_write_calls" BlockFilter_4mwu_encode_write_calls_bound,
  boundCondExistsLe1 "gcs_basic_4mwu_max_sort_comparisons" BlockFilter_4mwu_sort_comparisons_bound,
  boundCondLe3 "gcs_basic_4mwu_max_decode_read_calls" GCSFilter_4mwu_decode_read_bound_conj,
  boundCondLe3 "gcs_basic_4mwu_match_single_max_comparisons" GCSFilter_4mwu_match_single_bound_conj
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "filterslink" {
    pkg := "lean/filters"
    theorems := exportedTheorems
    constants := [
      ("word_bytes", WORD_BYTES),
      ("rolling_max_hash_funcs", ROLLING_MAX_HASH_FUNCS),
      ("recent_rejects_elements", RECENT_REJECTS_ELEMENTS.toNat),
      ("recent_rejects_hash_funcs", RECENT_REJECTS_HASH_FUNCS.toNat),
      ("recent_rejects_filter_bits", RECENT_REJECTS_FILTER_BITS.toNat),
      ("recent_rejects_entries_per_generation", CeilDiv RECENT_REJECTS_ELEMENTS.toNat 2),
      ("recent_rejects_reconsiderable_elements", RECENT_REJECTS_RECONSIDERABLE_ELEMENTS.toNat),
      ("recent_rejects_reconsiderable_hash_funcs", RECENT_REJECTS_RECONSIDERABLE_HASH_FUNCS.toNat),
      ("recent_rejects_reconsiderable_filter_bits", RECENT_REJECTS_RECONSIDERABLE_FILTER_BITS.toNat),
      ("recent_rejects_reconsiderable_entries_per_generation", CeilDiv RECENT_REJECTS_RECONSIDERABLE_ELEMENTS.toNat 2),
      ("recent_confirmed_elements", RECENT_CONFIRMED_ELEMENTS.toNat),
      ("recent_confirmed_hash_funcs", RECENT_CONFIRMED_HASH_FUNCS.toNat),
      ("recent_confirmed_filter_bits", RECENT_CONFIRMED_FILTER_BITS.toNat),
      ("recent_confirmed_entries_per_generation", CeilDiv RECENT_CONFIRMED_ELEMENTS.toNat 2),
      ("tx_inventory_known_elements", TX_INV_KNOWN_ELEMENTS.toNat),
      ("tx_inventory_known_hash_funcs", TX_INV_KNOWN_HASH_FUNCS.toNat),
      ("tx_inventory_known_filter_bits", TX_INV_KNOWN_FILTER_BITS.toNat),
      ("tx_inventory_known_entries_per_generation", CeilDiv TX_INV_KNOWN_ELEMENTS.toNat 2),
      ("gcs_basic_filter_p", BASIC_FILTER_P.toNat),
      ("gcs_basic_filter_m", BASIC_FILTER_M.toNat),
      ("gcs_max_compact_size", Common.CompactSize.MAX_SIZE.toNat),
      ("max_block_weight", MAX_BLOCK_WEIGHT),
      ("min_empty_output_weight", MIN_EMPTY_OUTPUT_WEIGHT),
      ("min_nonempty_output_weight", MIN_NONEMPTY_OUTPUT_WEIGHT),
      ("min_input_weight", MIN_INPUT_WEIGHT)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_filters_bloom:rolling_max_hash_funcs" "hashes" "hashes" "constants.rolling_max_hash_funcs" "core.max_hash_funcs"
        "Live Core MAX_HASH_FUNCS == Lean filters rolling_max_hash_funcs",
      .eq "lean_filters_bloom:recent_rejects_elements" "elements" "elements" "constants.recent_rejects_elements" "core.recent_rejects_elements"
        "Live Core recent_rejects_elements == Lean filters recent_rejects_elements",
      .eq "lean_filters_bloom:recent_confirmed_elements" "elements" "elements" "constants.recent_confirmed_elements" "core.recent_confirmed_elements"
        "Live Core recent_confirmed_elements == Lean filters recent_confirmed_elements",
      .eq "lean_filters_bloom:tx_inventory_known_elements" "elements" "elements" "constants.tx_inventory_known_elements" "core.tx_inv_known_elements"
        "Live Core tx_inv_known_elements == Lean filters tx_inventory_known_elements",
      .eq "lean_filters_gcs:max_block_weight" "weight_wu" "wu" "constants.max_block_weight" "core.max_block_weight"
        "Live Core MAX_BLOCK_WEIGHT == Lean filters max_block_weight"
    ]
  } args
