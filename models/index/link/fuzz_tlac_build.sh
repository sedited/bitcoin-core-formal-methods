#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=index
TLAC_DEFAULT_CFG=fork_reorg_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
MC_FILE="$SPEC_DIR/$SPEC_MOD.tla"

MAX_B=$(awk '/^MC_MaxB == / {print $3; exit}' "$MC_FILE")
PARENTS=$(sed -nE 's/^MC_Parent == <<(.*)>>$/\1/p' "$MC_FILE")
INIT_TIP=$(awk '/^MC_InitTip == / {print $3; exit}' "$MC_FILE")
INIT_FLUSHED=$(awk '/^MC_InitFlushed == / {print $3; exit}' "$MC_FILE")
MODE=$(sed -nE 's/^MC_Mode == "(.*)"$/\1/p' "$MC_FILE")
ASYNC_MODE=0
case "$MODE" in
  vs_*) ASYNC_MODE=1 ;;
esac
RESTART_MODE=0
if [ "$MODE" = "vs_restart" ]; then
  RESTART_MODE=1
fi
PRUNE_MODE=0
if [ "$MODE" = "vs_prune" ]; then
  PRUNE_MODE=1
fi
LOCATOR_MODE=0
if [ "$MODE" = "vs_locator" ]; then
  LOCATOR_MODE=1
fi
DUP_GENESIS_MODE=0
if [ "$MODE" = "vs_dup_genesis" ]; then
  DUP_GENESIS_MODE=1
fi

TLAC_CFLAGS=(
  "-DINDEX_MAX_B=$MAX_B"
  "-DINDEX_INIT_TIP=$INIT_TIP"
  "-DINDEX_INIT_FLUSHED=$INIT_FLUSHED"
  "-DINDEX_ASYNC=$ASYNC_MODE"
  "-DINDEX_MODE_RESTART=$RESTART_MODE"
  "-DINDEX_MODE_PRUNE=$PRUNE_MODE"
  "-DINDEX_MODE_LOCATOR=$LOCATOR_MODE"
  "-DINDEX_MODE_DUP_GENESIS=$DUP_GENESIS_MODE"
)
TLAC_HARNESS_CFLAGS=("-DINDEX_PARENTS=$PARENTS")
TLAC_SAN_EXTRA_SRCS=(index/base.cpp validationinterface.cpp)
tlac_use_node_libs

tlac_fuzz_build
