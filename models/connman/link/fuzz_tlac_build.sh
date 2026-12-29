#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=connman
TLAC_DEFAULT_CFG=stale_stalling_peers
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/cm_cfg.h"
import re, sys

s = open(sys.argv[1]).read()
vals = {}
for line in s.splitlines():
    m = re.match(r'^MC_(\w+) == (.*)$', line)
    if m:
        vals[m.group(1)] = m.group(2).strip()

typs = re.findall(r'"([^"]+)"', vals['Typ'])
grps = [int(x) for x in re.findall(r'-?\d+', vals['Grp'])]
anc0 = [int(x) for x in re.findall(r'-?\d+', vals['Anc0'])]

out = sys.stdout
out.write('\x23pragma once\n\x23include <string>\n\x23include <vector>\n')
out.write(f'\x23define CM_N {int(vals["N"])}\n')
out.write(f'\x23define CM_MAX_FULL {int(vals["MaxFull"])}\n')
out.write(f'\x23define CM_MAX_BLOCK {int(vals["MaxBlock"])}\n')
out.write(f'\x23define CM_R {int(vals["R"])}\n')
out.write(f'\x23define CM_OPT {1 if vals["OptOn"] == "TRUE" else 0}\n')
tlist = ', '.join(f'"{t}"' for t in typs)
glist = ', '.join(str(g) for g in grps)
alist = ', '.join(str(a) for a in anc0)
out.write(f'static inline std::vector<std::string> cm_typ() {{ return {{{tlist}}}; }}\n')
out.write(f'static inline std::vector<int> cm_grp() {{ return {{{glist}}}; }}\n')
out.write(f'static inline std::vector<int> cm_anc0() {{ return {{{alist}}}; }}\n')
PY

TLAC_SAN_EXTRA_SRCS=(net_processing.cpp net.cpp addrman.cpp addrdb.cpp)
tlac_use_node_libs

tlac_fuzz_build
