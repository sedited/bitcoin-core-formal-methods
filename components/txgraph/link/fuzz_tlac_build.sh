#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=txgraph
TLAC_DEFAULT_CFG=staging_core
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs "$CFG"
TLAC_EAGER_FCN=1

IS_RELIN=0
[ "$(python3 -I "$ROOT/tools/check/cfgmeta.py" "$SPEC_DIR" "$CFG" module)" = TxGraphRelinearize ] && IS_RELIN=1

TLAC_SAN_EXTRA_SRCS=(txgraph.cpp util/feefrac.cpp)

if [ "$IS_RELIN" = 1 ]; then
  HARNESS_SRC="$L/fuzz_tlac_relinearize.cpp"
else
  MAX_TX=$(sed -nE 's/^MC_MaxTx == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  MAX_CNT=$(sed -nE 's/^MC_MaxClusterCount == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  MAX_SZ=$(sed -nE 's/^MC_MaxClusterSize == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  TLAC_HARNESS_CFLAGS=(
    "-DTXGRAPH_MAX_TX=${MAX_TX:-3}"
    "-DTXGRAPH_MAX_CLUSTER_COUNT=${MAX_CNT:-2}"
    "-DTXGRAPH_MAX_CLUSTER_SIZE=${MAX_SZ:-20}"
  )
  HARNESS_SRC="$L/fuzz_tlac.cpp"
fi

tlac_use_node_libs --no-test-util

tlac_fuzz_build
