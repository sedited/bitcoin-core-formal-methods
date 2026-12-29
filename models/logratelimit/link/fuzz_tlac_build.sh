#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=logratelimit
TLAC_DEFAULT_CFG=two_sites_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/lr_cfg.h"
import re, sys

s = open(sys.argv[1]).read()
vals = {}
for line in s.splitlines():
    m = re.match(r'^MC_(\w+) == (\d+)$', line)
    if m:
        vals[m.group(1)] = int(m.group(2))
out = sys.stdout
out.write('\x23pragma once\n')
out.write(f'\x23define LR_NUM_SITES {vals["NumSites"]}\n')
out.write(f'\x23define LR_MAX_BYTES {vals["MaxBytes"]}\n')
out.write(f'\x23define LR_WIN_TICKS {vals["WindowTicks"]}\n')
PY

TLAC_SAN_EXTRA_SRCS=(logging.cpp)
TLAC_EXTRA_SRCS=(scheduler.cpp)
TLAC_CORE_LIBS=(
  lib/libbitcoin_util.a
  lib/libbitcoin_crypto.a
  lib/libbitcoin_clientversion.a
)

tlac_fuzz_build
