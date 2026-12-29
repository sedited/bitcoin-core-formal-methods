import VersionBits
import Common.BoundEmit

open VersionBits
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``stats_elapsed_le_period_bound,
  ``mainnet_stats_max_blocks,
  ``mainnet_stats_max_blocks_tight,
  ``cache_hit_constant_lookup,
  ``cache_hit_constant_lookup_exists,
  ``cache_miss_period_walk_bound,
  ``periodBoundaryCount_eq,
  ``period_boundary_count_bound,
  ``evalBoundaryCachedWalks_spec,
  ``getStateForCachedWalks_spec,
  ``countSignalling_le,
  ``versionbits_num_bits_le_max_signalling,
  ``available_signalling_bits_eq_max,
  ``always_active_is_active,
  ``never_active_is_failed,
  ``always_active_sinceHeight_zero,
  ``never_active_sinceHeight_zero,
  ``genesis_defined,
  ``stepAt_monotone,
  ``step_monotone,
  ``stepState_active,
  ``stepState_failed,
  ``fold_stepState_active,
  ``fold_stepState_failed,
  ``speedy_trial_min_act_gate,
  ``speedy_trial_min_act_gate_step,
  ``speedy_trial_active_requires_min_act_height,
  ``periodBoundary_aligned,
  ``periodBoundary_idempotent,
  ``prevPeriodBoundary_aligned,
  ``same_period_same_state,
  ``sinceHeight_period_aligned,
  ``active_absorbing,
  ``failed_absorbing,
  ``emptyCache_valid,
  ``cacheClear_valid,
  ``cached_eq_uncached,
  ``stats_count_le_elapsed,
  ``stats_elapsed_le_period,
  ``mtp_optimization_sound,
  ``buried_activeAt_eq_activeAfter_prev,
  ``buried_activeAt_genesis,
  ``buried_activeAt_succ,
  ``bip9_activeAt_eq_activeAfter_prev,
  ``buried_monotone,
  ``buried_not_active_before_height,
  ``buried_active_at_exact_height,
  ``buried_genesis_active_iff,
  ``never_active_disabled,
  ``always_active_enabled,
  ``buried_int_max_disabled,
  ``buried_enabled_iff_ne_int_max,
  ``validBuriedDeployment_neg,
  ``invalid_buried_height_disabled,
  ``validBip9Deployment_max_false,
  ``mainnet_stats_max_blocks_spec,
  ``cache_hit_period_walks_eq
]

private def exportedBounds : List BoundSpec := [
  boundCondLe1Tight "mainnet_stats_max_blocks"
    mainnet_stats_max_blocks_spec mainnet_stats_max_blocks_tight,
  boundCondEq1Tight "cache_hit_period_walks"
    cache_hit_period_walks_eq cache_hit_constant_lookup_exists,
  boundExact "max_signalling_bits" available_signalling_bits_eq_max
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "versionbitslink" {
    pkg := "lean/versionbits"
    theorems := exportedTheorems
    constants := [
      ("mainnet_period", MAINNET_PERIOD),
      ("always_active", ALWAYS_ACTIVE),
      ("never_active", NEVER_ACTIVE),
      ("versionbits_num_bits", MAX_SIGNALLING_BITS),
      ("versionbits_bip323_num_bits", VERSIONBITS_NUM_BITS),
      ("versionbits_last_old_block_version", VERSIONBITS_LAST_OLD_BLOCK_VERSION),
      ("versionbits_top_bits", VERSIONBITS_TOP_BITS.toNat),
      ("versionbits_top_mask", VERSIONBITS_TOP_MASK.toNat),
      ("int16_min", INT16_MIN),
      ("int_max", INT_MAX),
      ("deployment_heightincb", DEPLOYMENT_HEIGHTINCB),
      ("deployment_cltv", DEPLOYMENT_CLTV),
      ("deployment_dersig", DEPLOYMENT_DERSIG),
      ("deployment_csv", DEPLOYMENT_CSV),
      ("deployment_segwit", DEPLOYMENT_SEGWIT),
      ("sample_chain_len", (mkLinearChain [(1000, false), (1600, true)]).size),
      ("state_active_name", stateName .active)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_versionbits_stats:mainnet_stats_max_blocks" "blocks" "blocks" "bounds.mainnet_stats_max_blocks" "core.mainnet_difficulty_adjustment_interval"
        "Lean versionbits mainnet_stats_max_blocks == Live Core mainnet_difficulty_adjustment_interval"
    ]
  } args ["--cost-bounds", "bounds", "--summary"]
