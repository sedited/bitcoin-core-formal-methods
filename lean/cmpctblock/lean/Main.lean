import CmpctBlock
import Proofs
import CostBounds
import SerCompose
import WireSer
import WireSerProofs
import Common.BoundEmit

open CmpctBlock
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``header_serialize_length,
  ``getShortID_lt_pow48,
  ``makeCmpctBlock_spec,
  ``diffDecode_strictly_increasing,
  ``diffDecode_diffEncode,
  ``decodePrefilledIndices_spec,
  ``initData_ok_implies_nodup_shortids,
  ``initData_ok_implies_bucket_bounded,
  ``initData_shortid_collision_fails,
  ``initData_bucket_overflow_fails,
  ``initData_mempool_collision_never_substitutes,
  ``scanExtraStep_collision_clears_slot,
  ``scanExtraStep_same_wtxid_preserves,
  ``initData_prefilled_preserved,
  ``fillBlock_ok_completeness,
  ``fillBlock_single_use,
  ``fillBlock_count_mismatch_invalid,
  ``initDataWithSteps_spec,
  ``fillBlockWithSteps_spec,
  ``fillBlockWithSteps_4mwu_bound,
  ``fillBlockWithSteps_wire_bound,
  ``initData_memory_bounds,
  ``initDataHashProbeBound_spec,
  ``mempoolScanFootprint_spec,
  ``shortID_roundtrip,
  ``shortID_canonical,
  ``diffIndexes_roundtrip,
  ``diffPrefilled_roundtrip,
  ``blockTxReq_roundtrip,
  ``blockTx_roundtrip,
  ``wireCmpctBlock_roundtrip,
  ``wireCmpctBlock_unserialize_txcount_le_65535,
  ``wireCmpctBlock_min_wire_len,
  ``initData_working_bytes_4mwu_bound,
  ``initData_working_bytes_wire_bound,
  ``initDataHashProbeBound_4mwu_bound
]

private def exportedBounds : List BoundSpec := [
  boundCondLe1 "max_block_working_bytes_4mwu" initData_working_bytes_4mwu_bound,
  boundCondLe1 "max_wire_working_bytes_u16" initData_working_bytes_wire_bound,
  boundCondLe4 "max_fill_block_steps_4mwu" fillBlockWithSteps_4mwu_bound,
  boundCondLe4 "max_fill_block_steps_wire" fillBlockWithSteps_wire_bound,
  boundCondLe1 "max_shortid_map_insert_probes_4mwu" initDataHashProbeBound_4mwu_bound
]

#guard validateSpecs exportedBounds exportedTheorems

private def benchMemCheck : BenchMemSpec := {
  id := "lean_cmpctblock_mem:initdata_fillblock"
  model := "cmpctblock"
  prefixes := ["initdata_", "fillblock_"]
  bound := "max_block_working_bytes_4mwu"
  desc := "Live InitData/FillBlock peak_mib vs Lean max_block_working_bytes_4mwu"
}

#guard validateBenchMemSpec benchMemCheck exportedBounds

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "cmpctblocklink" {
    pkg := "lean/cmpctblock"
    theorems := exportedTheorems
    constants := [
      ("shorttxids_length", SHORTTXIDS_LENGTH),
      ("max_block_weight", MAX_BLOCK_WEIGHT),
      ("witness_scale_factor", WITNESS_SCALE_FACTOR),
      ("min_serializable_transaction_weight", MIN_SERIALIZABLE_TRANSACTION_WEIGHT),
      ("max_block_tx_count", MAX_BLOCK_TX_COUNT),
      ("max_uint16", MAX_UINT16),
      ("max_shorttxid_bucket_size", MAX_SHORTTXID_BUCKET_SIZE),
      ("tx_ref_bytes", TX_REF_BYTES),
      ("tx_source_bytes", TX_SOURCE_BYTES),
      ("shorttxid_map_entry_bytes", SHORTTXID_MAP_ENTRY_BYTES),
      ("mempool_scan_entry_bytes", MEMPOOL_SCAN_ENTRY_BYTES),
      ("init_data_prefilled_slope", INIT_DATA_PREFILLED_SLOPE),
      ("init_data_shortid_slope", INIT_DATA_SHORTID_SLOPE),
      ("init_data_mempool_slope", INIT_DATA_MEMPOOL_SLOPE),
      ("init_data_extra_slope", INIT_DATA_EXTRA_SLOPE),
      ("init_data_const_steps", INIT_DATA_CONST_STEPS),
      ("fill_block_tx_slope", FILL_BLOCK_TX_SLOPE),
      ("fill_block_const_steps", FILL_BLOCK_CONST_STEPS)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_cmpctblock_core:max_block_weight" "weight_wu" "wu" "core.max_block_weight" "constants.max_block_weight"
        "Live Core MAX_BLOCK_WEIGHT == Lean cmpctblock max_block_weight"
    ]
    benchMemCheck := some benchMemCheck
  } args
