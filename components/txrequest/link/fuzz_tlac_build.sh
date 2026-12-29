#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=txrequest
TLAC_DEFAULT_CFG=clock_back_core
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs "$CFG"

TLAC_HARNESS_DEPS=("$(tlac_src txrequest.h)")
TLAC_SAN_EXTRA_SRCS=(txrequest.cpp)
TLAC_CORE_LIBS=(
  lib/libbitcoin_node.a
  lib/libbitcoin_common.a
  lib/libbitcoin_consensus.a
  lib/libbitcoin_util.a
  lib/libbitcoin_crypto.a
  lib/libbitcoin_clientversion.a
)

tlac_fuzz_build
