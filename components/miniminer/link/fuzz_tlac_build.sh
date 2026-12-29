#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=miniminer
TLAC_DEFAULT_CFG=dag_bump_core
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs

TLAC_SAN_EXTRA_SRCS=(node/mini_miner.cpp)
tlac_use_node_libs
TLAC_SYS_LIBS=(-levent_pthreads -levent -lsqlite3 -pthread)

tlac_fuzz_build
