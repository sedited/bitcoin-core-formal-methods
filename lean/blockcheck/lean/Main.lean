import BlockTypes
import Subsidy
import Mtp
import Merkle
import WitnessCommit
import HeaderCheck
import BlockCheck
import Compose
import BlockCostBounds
import BlockCheckFfi
import Common.BoundEmit

open BlockCheck
open BoundEmit

theorem blockMerkleRoot_eq_computeMerkleRoot (txids : List Hash256) :
    blockMerkleRoot txids = computeMerkleRoot txids :=
  rfl

private def exportedTheorems : List Lean.Name := [
  ``subsidy_zero_after_64_halvings,
  ``subsidy_monotone_antitone,
  ``subsidy_le_50_btc,
  ``subsidy_zero_at_halving_33,
  ``subsidy_const_halving_bound,
  ``subsidy_nonzero_halvings_le_max,
  ``total_supply_exact,
  ``total_supply_cap_21M,
  ``mainnet_cumulative_supply_stabilizes,
  ``mainnet_cumulative_supply_le_max_money,
  ``mtp_window_bounded_11,
  ``mtp_window_le_11,
  ``mtp_window_le_11_witness,
  ``mtp_sorted_window_le_11,
  ``mtp_single,
  ``mtp_mem_of_nonempty,
  ``mtp_bounds,
  ``mtp_strict_time_check,
  ``merkle_duplicate_tail_mutated,
  ``merkle_cve_2012_2459_six_tx,
  ``computeMerkleRootGeneric_injective_of_no_mutation,
  ``blockMerkleRoot_eq_computeMerkleRoot,
  ``merkleStepWithCount_spec,
  ``computeMerkleRootGenericWithCount_spec,
  ``merkle_compressions_lt_2n,
  ``merkle_compressions_le_2n_sub_1,
  ``merkle_compressions_le_2n,
  ``merkle_compressions_slope_bound,
  ``merkle_compressions_mainnet_block_bound,
  ``merkle_compressions_4m_wu_bound,
  ``fullBlock_merkle_compressions_le_2n,
  ``witnessMerkleRoot_coinbase_independent,
  ``witnessCommit_none_iff,
  ``witnessCommit_last_wins,
  ``witnessCommit_in_bounds,
  ``witnessCommit_ignores_short,
  ``witnessCommit_scan_le_vouts,
  ``getWitnessCommitmentIndexWithSteps_spec,
  ``extractCommitmentHash_length,
  ``checkBlockHeader_pow_required,
  ``contextualHeader_requires_expected_bits,
  ``contextualHeader_requires_strict_mtp,
  ``contextualHeader_bounded_future_time,
  ``contextualHeader_bip94_timewarp,
  ``contextualHeader_version_gates,
  ``contextualBlock_weight_bounded,
  ``contextualBlock_weight_bounded_witness,
  ``contextualBlock_requires_all_final,
  ``contextualBlock_bip34_prefix,
  ``contextualBlock_segwit_requires_commit_if_witness,
  ``contextualBlock_no_witness_without_segwit,
  ``blockTxid_witness_independent,
  ``fullBlock_txid_witness_independent,
  ``fullBlock_contextual_weight_bound,
  ``fullBlock_no_segwit_weight_exact,
  ``fullBlock_header_80_bytes,
  ``fullBlock_header_check_fields,
  ``fullBlock_valid_nonempty_coinbase,
  ``fullBlock_witness_merkle_coinbase_independent,
  ``unserializeBlockHeader_wellFormed,
  ``wireHeader_checkBlockHeader_requires_pow,
  ``wireHeader_contextualCheck_with_pow,
  ``softForkDeployments_ofBuriedHeights_activeAfter,
  ``contextualBlock_versionBits_segwit_requires_commit,
  ``contextualBlock_versionBits_bip9_segwit_inactive_rejects_witness,
  ``contextualBlock_versionBits_bip34_height,
  ``headerCheck_pow_and_versionBits_gates,
  ``unserializeBlock_header_and_tx_hashes_32,
  ``wireTx_checkTransaction_base_weight_bound,
  ``wireBlock_txcheck_contextual_weight_bounds,
  ``wireBlock_txcheck_weight_and_merkle_bounds
]

private def exportedBounds : List BoundSpec := [
  boundCondLe1 "merkle_compressions_max_slope" merkle_compressions_slope_bound,
  boundCondLe1 "merkle_compressions_4m_wu_max" merkle_compressions_4m_wu_bound,
  boundLe1Tight "mtp_max_ancestors" mtp_window_le_11 mtp_window_le_11_witness,
  boundCondLe2 "subsidy_max_halvings" subsidy_nonzero_halvings_le_max,
  boundCondLe1Tight "max_block_weight" contextualBlock_weight_bounded contextualBlock_weight_bounded_witness
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "blockchecklink" {
    pkg := "lean/blockcheck"
    soundnessViolations := some 0
    theorems := exportedTheorems
    constants := [
      ("coin", COIN),
      ("max_money", MAX_MONEY),
      ("mainnet_halving_interval", MAINNET_HALVING_INTERVAL),
      ("total_supply_64_eras", totalSubsidy 64 MAINNET_HALVING_INTERVAL),
      ("n_median_time_span", nMedianTimeSpan),
      ("max_block_weight", MAX_BLOCK_WEIGHT),
      ("min_tx_weight", MIN_TX_WEIGHT),
      ("max_block_txs", MAX_BLOCK_TXS),
      ("max_future_block_time", MAX_FUTURE_BLOCK_TIME),
      ("max_timewarp", MAX_TIMEWARP),
      ("minimum_witness_commitment", MINIMUM_WITNESS_COMMITMENT),
      ("no_witness_commitment", NO_WITNESS_COMMITMENT)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_blockcheck_weight:max_block_weight" "weight_wu" "wu" "core.max_block_weight" "bounds.max_block_weight"
        "Live Core MAX_BLOCK_WEIGHT == Lean blockcheck max_block_weight",
      .eq "lean_blockcheck_mtp:mtp_max_ancestors" "ancestors" "blocks" "bounds.mtp_max_ancestors" "core.n_median_time_span"
        "Lean blockcheck mtp_max_ancestors == Live Core nMedianTimeSpan",
      .prod "lean_blockcheck_merkle:merkle_compressions_4m_wu_max" "compressions" "ops" "bounds.merkle_compressions_4m_wu_max" ["lit.2", "core_div.max_block_weight.240"]
        "Lean blockcheck merkle_compressions_4m_wu_max <= 2*(MAX_BLOCK_WEIGHT//240)" (cmp := some "le")
    ]
  } args ["--cost-bounds", "bounds", "--summary"]
