#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=mining
TLAC_DEFAULT_CFG=get_checkblock_calls
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs
SPEC_MOD="MiningLink"

TLAC_SAN_EXTRA_SRCS=(node/interfaces.cpp node/miner.cpp node/block_template_manager.cpp)
tlac_use_node_libs
TLAC_SYS_LIBS=(-levent_pthreads -levent -lsqlite3 -pthread)

tlac_fuzz_build
