#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=pow
TLAC_DEFAULT_CFG=retarget_periods_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
MC_FILE="$SPEC_DIR/$SPEC_MOD.tla"

get_val() {
  awk -v k="MC_$1" '$1 == k && $2 == "==" {print $3; exit}' "$MC_FILE"
}
to_bool() {
  if [ "$1" = "TRUE" ]; then echo 1; else echo 0; fi
}

POW_INTERVAL=$(get_val Interval)
POW_TARGET_SPACING=$(get_val TargetSpacing)
POW_LIMIT=$(get_val PowLimit)
POW_INIT_BITS=$(get_val InitBits)
POW_ALLOW_MIN_DIFF=$(to_bool "$(get_val AllowMinDiff)")
POW_NO_RETARGET=$(to_bool "$(get_val NoRetarget)")
POW_ENFORCE_BIP94=$(to_bool "$(get_val EnforceBIP94)")
POW_VB_PERIOD=$(get_val VBPeriod)
POW_VB_THRESHOLD=$(get_val VBThreshold)
POW_VB_START=$(get_val VBStart)
POW_VB_TIMEOUT=$(get_val VBTimeout)
POW_VB_MINACT=$(get_val VBMinAct)

TLAC_CFLAGS=(
  "-DPOW_INTERVAL=$POW_INTERVAL"
  "-DPOW_TARGET_SPACING=$POW_TARGET_SPACING"
  "-DPOW_LIMIT=$POW_LIMIT"
  "-DPOW_INIT_BITS=$POW_INIT_BITS"
  "-DPOW_ALLOW_MIN_DIFF=$POW_ALLOW_MIN_DIFF"
  "-DPOW_NO_RETARGET=$POW_NO_RETARGET"
  "-DPOW_ENFORCE_BIP94=$POW_ENFORCE_BIP94"
  "-DPOW_VB_PERIOD=$POW_VB_PERIOD"
  "-DPOW_VB_THRESHOLD=$POW_VB_THRESHOLD"
  "-DPOW_VB_START=$POW_VB_START"
  "-DPOW_VB_TIMEOUT=$POW_VB_TIMEOUT"
  "-DPOW_VB_MINACT=$POW_VB_MINACT"
)
TLAC_SAN_EXTRA_SRCS=(pow.cpp versionbits.cpp)
tlac_use_node_libs

tlac_fuzz_build
