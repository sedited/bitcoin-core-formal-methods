#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=feeestimator
TLAC_DEFAULT_CFG=block_lifecycle_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"

IS_PR=0
if grep -q '^EXTENDS FeePersistRounder$' "$SPEC_DIR/$SPEC_MOD.tla"; then
  IS_PR=1
fi

PRESET="empty"
if [ "$IS_PR" = 0 ]; then
  MODE_VAL=$(sed -nE 's/^MC_Mode == "([^"]+)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  case "$MODE_VAL" in
    cons_vs_econ|link_cons_econ) PRESET="cons_econ" ;;
    monotone|link_monotone) PRESET="monotone" ;;
    bucket_combine|link_combine) PRESET="combine" ;;
    fail_reason) PRESET="fail_reason" ;;
    reasons_all|link_reasons|persist_reload) PRESET="reasons" ;;
    *) PRESET="empty" ;;
  esac
fi

[ "$IS_PR" = 1 ] && HARNESS_SRC="$L/fuzz_tlac_pr.cpp"
TLAC_SAN_EXTRA_SRCS=(policy/fees/block_policy_estimator.cpp policy/fees/estimator_args.cpp)
TLAC_HARNESS_CFLAGS=("-DFEE_PRESET=\"$PRESET\"" "-I$L")
tlac_use_node_libs --no-test-util

tlac_fuzz_build
