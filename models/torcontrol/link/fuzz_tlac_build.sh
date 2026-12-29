#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=torcontrol
TLAC_DEFAULT_CFG=auth_negotiation
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/tc_cfg.h"
import re, sys

s = open(sys.argv[1]).read()
mod = None
vals = {}
for line in s.splitlines():
    mm = re.match(r'EXTENDS\s+(\w+)', line)
    if mm:
        mod = mm.group(1)
    m = re.match(r'^MC_(\w+) == (.*)$', line)
    if m:
        vals[m.group(1)] = m.group(2).strip()

is_ctrl = 1 if mod == 'TorController' else 0
mode = vals.get('Mode', '').strip('"')
is_parse = 1 if mode == 'link_parse' else 0
max_lines = int(vals.get('MaxLines', '2'))

out = sys.stdout
out.write('\x23pragma once\n')
out.write(f'\x23define TC_IS_CTRL {is_ctrl}\n')
out.write(f'\x23define TC_IS_PARSE {is_parse}\n')
out.write(f'\x23define TC_MAX_LINES {max_lines}\n')
PY

TLAC_SAN_EXTRA_SRCS=(torcontrol.cpp)
tlac_use_node_libs

tlac_fuzz_build
