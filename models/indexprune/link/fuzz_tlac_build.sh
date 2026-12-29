#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=indexprune
TLAC_DEFAULT_CFG=prune_locks_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
MC_FILE="$SPEC_DIR/$SPEC_MOD.tla"

IP_PRUNE_VAL=$(awk '/^MC_PruneMode == / {print $3; exit}' "$MC_FILE")
IP_PRUNE=0
[ "$IP_PRUNE_VAL" = "TRUE" ] && IP_PRUNE=1

IP_BASE_H=$(awk '/^MC_BaseHeight == / {print $3; exit}' "$MC_FILE")

IP_CKPT_VAL=$(awk '/^MC_InitBfiCkpt == / {print $3; exit}' "$MC_FILE")
IP_CKPT=0
[ "$IP_CKPT_VAL" = "TRUE" ] && IP_CKPT=1

TLAC_HARNESS_CFLAGS=(
  "-DIP_PRUNE_MODE=${IP_PRUNE}"
  "-DIP_BASE_H=${IP_BASE_H:-300}"
  "-DIP_INIT_CKPT=${IP_CKPT}"
)
TLAC_SAN_EXTRA_SRCS=(
  index/base.cpp
  index/blockfilterindex.cpp
  index/coinstatsindex.cpp
  index/txindex.cpp
  index/txospenderindex.cpp
  node/blockstorage.cpp
  validationinterface.cpp
)
tlac_use_node_libs

tlac_fuzz_build
