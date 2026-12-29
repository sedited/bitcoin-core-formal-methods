#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=txorphanage
TLAC_DEFAULT_CFG=shared_parents
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init
TLAC_EAGER_FCN=1

tlac_run_cfgs "$CFG"

TLAC_EXTRA_SRCS_SKIP=(node/txorphanage.cpp)
TLAC_HARNESS_DEPS=("$(tlac_src node/txorphanage.cpp)" "$(tlac_src node/txorphanage.h)")
tlac_use_node_libs --no-test-util

tlac_fuzz_build
