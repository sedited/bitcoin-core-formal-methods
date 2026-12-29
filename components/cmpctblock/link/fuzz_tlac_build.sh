#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=cmpctblock
TLAC_PREFIX=CMPCT
TLAC_DEFAULT_CFG=outbound_slot_reserved
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/cmpctblock_cfg.h"
import re, sys
s = open(sys.argv[1]).read()
def grab_set(k):
    m = re.search(rf'^MC_{k}\s*==\s*\{{([^}}]*)\}}', s, re.M)
    return re.findall(r'"([^"]+)"', m.group(1)) if m else []
peers = grab_set('Peers')
honest = grab_set('Honest')
hb = grab_set('HB')
outb = grab_set('Outbound')
me = int(re.search(r'^MC_MaxExtra\s*==\s*(\d+)', s, re.M).group(1))
eqm = re.search(r'^MC_EqualWork\s*==\s*(TRUE|FALSE)', s, re.M)
eqw = 1 if (eqm and eqm.group(1) == 'TRUE') else 0
out = sys.stdout
out.write('\x23pragma once\n\x23include <set>\n\x23include <string>\n\x23include <vector>\n')
out.write(f'\x23define CB_MAX_EXTRA {me}\n')
out.write(f'\x23define CB_EQUAL_WORK {eqw}\n')
out.write('static inline std::vector<std::string> cb_peers() { return {' + ', '.join('"%s"' % x for x in peers) + '}; }\n')
out.write('static inline std::set<std::string> cb_honest() { return {' + ', '.join('"%s"' % x for x in honest) + '}; }\n')
out.write('static inline std::set<std::string> cb_hb() { return {' + ', '.join('"%s"' % x for x in hb) + '}; }\n')
out.write('static inline std::set<std::string> cb_outbound() { return {' + ', '.join('"%s"' % x for x in outb) + '}; }\n')
PY

TLAC_SAN_EXTRA_SRCS=(blockencodings.cpp)
tlac_use_node_libs

tlac_fuzz_build
