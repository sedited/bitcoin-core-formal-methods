#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=blockcheck
TLAC_PREFIX=BLOCKCHECK
TLAC_DEFAULT_CFG=core_merkle_witness
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/blockcheck_cfg.h"
import re, sys
s = open(sys.argv[1]).read()
n = int(re.search(r'^MC_Blocks\s*==\s*0\.\.(\d+)', s, re.M).group(1))
bh = int(re.search(r'^MC_BaseHeight\s*==\s*(\d+)', s, re.M).group(1))
hi = int(re.search(r'^MC_HalvingInterval\s*==\s*(\d+)', s, re.M).group(1))
mf = int(re.search(r'^MC_MaxFuture\s*==\s*(\d+)', s, re.M).group(1))
def grab_tup(k):
    m = re.search(rf'^MC_{k}\s*==.*<<([^>]+)>>', s, re.M)
    return [int(x.strip()) for x in m.group(1).split(',')] if m else []
def grab_set(k):
    m = re.search(rf'^MC_{k}\s*==\s*\{{([^}}]*)\}}', s, re.M)
    return [int(x.strip()) for x in m.group(1).split(',') if x.strip()] if m else []
bt = grab_tup('BaseTimes')
par = grab_tup('Par')
btime = grab_tup('BlkTime')
bver = grab_tup('BlkVer')
pow_ok = grab_set('PowOk')
cb_ok = grab_set('CbHeightOk')
wit_ok = grab_set('WitnessOk')
wt_ok = grab_set('WeightOk')
out = sys.stdout
out.write('\x23pragma once\n\x23include <cstdint>\n\x23include <set>\n\x23include <vector>\n')
out.write(f'\x23define BC_N {n}\n')
out.write(f'\x23define BC_BASE_HEIGHT {bh}\n')
out.write(f'\x23define BC_HALVING_INTERVAL {hi}\n')
out.write(f'\x23define BC_MAX_FUTURE {mf}\n')
out.write('static inline std::vector<int64_t> bc_base_times() { return {' + ', '.join(str(x) for x in bt) + '}; }\n')
out.write('static inline std::vector<int> bc_par() { return {' + ', '.join(str(x) for x in par) + '}; }\n')
out.write('static inline std::vector<int64_t> bc_blk_time() { return {' + ', '.join(str(x) for x in btime) + '}; }\n')
out.write('static inline std::vector<int32_t> bc_blk_ver() { return {' + ', '.join(str(x) for x in bver) + '}; }\n')
out.write('static inline std::set<int> bc_pow_ok() { return {' + ', '.join(str(x) for x in pow_ok) + '}; }\n')
out.write('static inline std::set<int> bc_cb_ok() { return {' + ', '.join(str(x) for x in cb_ok) + '}; }\n')
out.write('static inline std::set<int> bc_wit_ok() { return {' + ', '.join(str(x) for x in wit_ok) + '}; }\n')
out.write('static inline std::set<int> bc_wt_ok() { return {' + ', '.join(str(x) for x in wt_ok) + '}; }\n')
PY

TLAC_SAN_EXTRA_SRCS=(validation.cpp consensus/merkle.cpp)
tlac_use_node_libs

tlac_fuzz_build
