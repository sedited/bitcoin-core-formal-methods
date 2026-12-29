#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=privatebroadcast
TLAC_DEFAULT_CFG=stale_rebroadcast_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/pb_cfg.h"
import re, sys

vals = {}
for line in open(sys.argv[1]):
    m = re.match(r'^MC_(\w+) == (.*)$', line)
    if m:
        v = m.group(2).strip()
        if v.startswith('"'):
            vals[m.group(1)] = v.strip('"')
        else:
            vals[m.group(1)] = int(v)
out = sys.stdout
out.write('\x23pragma once\n')
out.write(f'\x23define PB_NUM_TXS {vals["NumTxs"]}\n')
out.write(f'\x23define PB_MAX_TXS {vals["MaxTxs"]}\n')
out.write(f'\x23define PB_MAX_ATTEMPTS {vals["MaxAttempts"]}\n')
out.write(f'\x23define PB_MAX_NODES {vals["MaxNodes"]}\n')
PY

TLAC_SAN_EXTRA_SRCS=(private_broadcast.cpp)
tlac_use_node_libs

tlac_fuzz_build
