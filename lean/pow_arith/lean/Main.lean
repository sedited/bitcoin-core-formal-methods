import PowArith
import Common.BoundEmit

open Arith256 Pow PowCost BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``setCompact_val_lt,
  ``setCompact_not_overflow_lt_max,
  ``blockProofTarget_eq_div_pos,
  ``blockProofTarget_pos,
  ``blockProofTarget_antitone,
  ``getBitsProof_pos,
  ``clampTimespan_ge_lo,
  ``clampTimespan_le_hi,
  ``retargetTarget_le_powLimit,
  ``checkProofOfWorkImpl_true_le_powLimit,
  ``permittedDifficultyTransition_nonRetarget_eq,
  ``calculateNextWorkRequired_noRetarget,
  ``arith_limb_geometry,
  ``bits256_le_256,
  ``mul256TriangularSteps_eq,
  ``add256WithSteps_spec,
  ``sub256WithSteps_spec,
  ``not256WithSteps_spec,
  ``mul32WithSteps_spec,
  ``mul256WithSteps_spec,
  ``shl256WithSteps_spec,
  ``shr256WithSteps_spec,
  ``bits256WithSteps_spec,
  ``div256WithSteps_spec,
  ``setCompactWithSteps_spec,
  ``getCompactWithSteps_spec,
  ``deriveTargetWithSteps_spec,
  ``checkProofOfWorkWithSteps_spec,
  ``retargetTargetWithSteps_spec,
  ``calculateNextWorkRequiredWithSteps_spec,
  ``mainnet_retarget_params_spec,
  ``walkNonMinDiffWithSteps_spec,
  ``walkNonMinDiffWithSteps_bounded_by_interval,
  ``getNextWorkRequiredWithSteps_spec,
  ``getNextWorkRequiredWithSteps_mainnet_nonRetarget,
  ``retargetCompactBoundWithSteps_spec,
  ``permittedDifficultyTransitionWithSteps_spec,
  ``blockProofTargetWithSteps_spec,
  ``getBitsProofWithSteps_spec,
  ``mainnet_single_header_pow_diff_bound,
  ``mainnet_single_header_full_bound,
  ``contiguous_headers_at_most_one_retarget,
  ``mainnet_headers_batch_2000_bound,
  ``worst_headers_batch_2000_bound,
  ``concrete_mainnet_cost_values,
  ``permittedDifficultyTransitionWithSteps_nonRetarget_witness,
  ``contiguous_headers_at_most_one_retarget_witness,
  ``permittedDifficultyTransitionWithSteps_stack_witness,
  ``arith_heap_bytes_eq_zero,
  ``deriveTargetWithSteps_limbSteps_le,
  ``checkProofOfWorkWithSteps_limbSteps_le,
  ``retargetTargetWithSteps_limbSteps_le,
  ``calculateNextWorkRequiredWithSteps_limbSteps_le,
  ``getNextWorkRequiredWithSteps_mainnet_nonRetarget_limbSteps_le,
  ``getNextWorkRequiredWithSteps_limbSteps_le,
  ``permittedDifficultyTransitionWithSteps_nonRetarget_limbSteps_le,
  ``permittedDifficultyTransitionWithSteps_limbSteps_le,
  ``blockProofTargetWithSteps_limbSteps_le,
  ``getBitsProofWithSteps_limbSteps_le,
  ``mainnet_single_header_pow_diff_nonRetarget_limbSteps_le,
  ``mainnet_single_header_pow_diff_retarget_limbSteps_le,
  ``mainnet_single_header_full_nonRetarget_limbSteps_le,
  ``mainnet_single_header_full_retarget_limbSteps_le,
  ``mainnet_headers_batch_2000_pow_diff_limbSteps_le,
  ``mainnet_headers_batch_2000_pow_diff_divShifts_le,
  ``mainnet_headers_batch_2000_full_limbSteps_le,
  ``mainnet_headers_batch_2000_full_divShifts_le,
  ``worst_headers_batch_2000_pow_diff_limbSteps_le,
  ``worst_headers_batch_2000_full_limbSteps_le,
  ``permittedDifficultyTransitionWithSteps_stackBytes_le
]

private def exportedBounds : List BoundSpec := [
  boundExact "arith_heap_allocation_bytes" arith_heap_bytes_eq_zero,
  boundLe2 "derive_target_max_steps" deriveTargetWithSteps_limbSteps_le,
  boundLe3 "check_pow_max_steps" checkProofOfWorkWithSteps_limbSteps_le,
  boundLe4 "retarget_target_max_steps" retargetTargetWithSteps_limbSteps_le,
  boundLe1 "calc_next_work_max_steps" calculateNextWorkRequiredWithSteps_limbSteps_le,
  boundCondLe4 "get_next_work_non_retarget_steps" getNextWorkRequiredWithSteps_mainnet_nonRetarget_limbSteps_le,
  boundLe3 "get_next_work_retarget_steps" getNextWorkRequiredWithSteps_limbSteps_le,
  boundCondLe1Tight "permitted_diff_non_retarget_steps"
    permittedDifficultyTransitionWithSteps_nonRetarget_limbSteps_le
    permittedDifficultyTransitionWithSteps_nonRetarget_witness,
  boundLe4 "permitted_diff_retarget_steps" permittedDifficultyTransitionWithSteps_limbSteps_le,
  boundLe1 "block_proof_target_max_steps" blockProofTargetWithSteps_limbSteps_le,
  boundLe1 "get_block_proof_max_steps" getBitsProofWithSteps_limbSteps_le,
  boundCondLe2 "single_header_pow_diff_non_retarget_steps"
    mainnet_single_header_pow_diff_nonRetarget_limbSteps_le,
  boundLe2 "single_header_pow_diff_retarget_steps"
    mainnet_single_header_pow_diff_retarget_limbSteps_le,
  boundCondLe2 "single_header_full_non_retarget_steps"
    mainnet_single_header_full_nonRetarget_limbSteps_le,
  boundLe2 "single_header_full_retarget_steps"
    mainnet_single_header_full_retarget_limbSteps_le,
  boundCondLe2Tight "mainnet_batch_2000_max_retargets"
    contiguous_headers_at_most_one_retarget
    contiguous_headers_at_most_one_retarget_witness,
  boundCondLe3 "mainnet_batch_2000_pow_diff_steps"
    mainnet_headers_batch_2000_pow_diff_limbSteps_le,
  boundCondLe3 "mainnet_batch_2000_pow_diff_div_shifts"
    mainnet_headers_batch_2000_pow_diff_divShifts_le,
  boundCondLe3 "mainnet_batch_2000_full_steps"
    mainnet_headers_batch_2000_full_limbSteps_le,
  boundCondLe3 "mainnet_batch_2000_full_div_shifts"
    mainnet_headers_batch_2000_full_divShifts_le,
  boundCondLe2 "worst_batch_2000_pow_diff_steps"
    worst_headers_batch_2000_pow_diff_limbSteps_le,
  boundCondLe2 "worst_batch_2000_full_steps"
    worst_headers_batch_2000_full_limbSteps_le,
  boundLe1Tight "peak_pow_stack_bytes"
    permittedDifficultyTransitionWithSteps_stackBytes_le
    permittedDifficultyTransitionWithSteps_stack_witness
]

#guard validateSpecs exportedBounds exportedTheorems

private def zeroHeapCheck : ZeroHeapSpec :=
  zeroHeapSpec
    "lean_pow_arith_heap:zero_heap"
    "arith_heap_allocation_bytes"
    "arith_heap_bytes"
    arith_heap_bytes_eq_zero
    "peak_pow_stack_bytes"
    "Lean pow_arith proves zero heap allocation"

#guard validateZeroHeapSpec zeroHeapCheck exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "powlink" {
    pkg := "lean/pow_arith"
    theorems := exportedTheorems
    constants := ([
      ("arith_bits", ARITH_BITS),
      ("arith_limb_bits", ARITH_LIMB_BITS),
      ("arith_width", ARITH_WIDTH),
      ("arith_limb_bytes", ARITH_LIMB_BYTES),
      ("arith_bytes", ARITH_BYTES),
      ("arith_heap_bytes", ARITH_HEAP_BYTES),
      ("mainnet_pow_target_timespan", MAINNET_POW_TARGET_TIMESPAN),
      ("mainnet_pow_target_spacing", MAINNET_POW_TARGET_SPACING),
      ("mainnet_difficulty_adjustment_interval", MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL),
      ("difficulty_clamp_factor", DIFFICULTY_CLAMP_FACTOR),
      ("max_headers_results", MAX_HEADERS_RESULTS),
      ("add256_steps", ADD256_STEPS),
      ("not256_steps", NOT256_STEPS),
      ("sub256_steps", SUB256_STEPS),
      ("cmp256_steps", CMP256_STEPS),
      ("shl256_steps", SHL256_STEPS),
      ("shr256_steps", SHR256_STEPS),
      ("mul32_steps", MUL32_STEPS),
      ("mul256_mac_steps", MUL256_MAC_STEPS),
      ("mul256_steps", MUL256_STEPS),
      ("bits256_max_steps", BITS256_MAX_STEPS),
      ("div256_setup_steps", DIV256_SETUP_STEPS),
      ("div256_iter_steps", DIV256_ITER_STEPS),
      ("div256_max_shifts", DIV256_MAX_SHIFTS),
      ("div256_max_steps", DIV256_MAX_STEPS),
      ("setcompact_max_steps", SETCOMPACT_MAX_STEPS),
      ("getcompact_max_steps", GETCOMPACT_MAX_STEPS),
      ("bytes_conv_steps", BYTES_CONV_STEPS),
      ("arith_op_max_stack_bytes", ARITH_OP_MAX_STACK_BYTES),
      ("check_pow_stack_bytes", CHECK_POW_STACK_BYTES),
      ("get_block_proof_stack_bytes", GET_BLOCK_PROOF_STACK_BYTES),
      ("calc_next_work_stack_bytes", CALC_NEXT_WORK_STACK_BYTES),
      ("permitted_diff_stack_bytes", PERMITTED_DIFF_STACK_BYTES)
    ] : List (String × Nat))
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_pow_arith_core:max_headers_results" "headers" "headers" "constants.max_headers_results" "core.max_headers_results"
        "Live Core MAX_HEADERS_RESULTS == Lean pow_arith max_headers_results"
    ]
    zeroHeapCheck := some zeroHeapCheck
  } args
