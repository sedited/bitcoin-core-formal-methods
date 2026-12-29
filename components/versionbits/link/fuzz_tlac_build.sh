#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=versionbits
TLAC_DEFAULT_CFG=fork_bip9_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
MC_FILE="$SPEC_DIR/$SPEC_MOD.tla"

get_val() {
  awk -v k="MC_$1" '$1 == k && $2 == "==" {print $3; exit}' "$MC_FILE"
}

get_seq() {
  sed -nE "s/^MC_$1 == .*<<([^>]+)>>.*/\1/p" "$MC_FILE" | tr -d ' '
}

VB_MAX_B=$(sed -nE 's/^MC_Blocks == 0\.\.([0-9]+)$/\1/p' "$MC_FILE")
VB_NBLOCKS=$((VB_MAX_B + 1))
VB_PARS=$(get_seq Par)
VB_HEIGHTS=$(get_seq Height)
VB_PERIOD=$(get_val Period)
VB_THRESHOLD=$(get_val Threshold)
VB_START=$(get_val StartTime)
VB_TIMEOUT=$(get_val Timeout)
VB_MINACT=$(get_val MinAct)
VB_BURIED_H=$(get_val BuriedH)

TLAC_HARNESS_CFLAGS=(
  "-DVB_NBLOCKS=$VB_NBLOCKS"
  "-DVB_PARS={$VB_PARS}"
  "-DVB_HEIGHTS={$VB_HEIGHTS}"
  "-DVB_PERIOD=$VB_PERIOD"
  "-DVB_THRESHOLD=$VB_THRESHOLD"
  "-DVB_START=$VB_START"
  "-DVB_TIMEOUT=$VB_TIMEOUT"
  "-DVB_MINACT=$VB_MINACT"
  "-DVB_BURIED_H=$VB_BURIED_H"
)
TLAC_SAN_EXTRA_SRCS=(versionbits.cpp)
tlac_use_node_libs

tlac_fuzz_build
