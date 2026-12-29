#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=v1transport
TLAC_DEFAULT_CFG=recv_framing
tlac_fuzz_init

tlac_run_cfgs "$CFG"
SPEC_MOD=$(python3 -I "$ROOT/tools/check/cfgmeta.py" "$L/../specs" "$CFG" module)
tlac_init_obj

TLAC_SAN_EXTRA_SRCS=(net.cpp protocol.cpp)
tlac_use_node_libs --no-test-util

tlac_fuzz_build
