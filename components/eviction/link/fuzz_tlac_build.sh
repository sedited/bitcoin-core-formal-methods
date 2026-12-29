#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=eviction
TLAC_DEFAULT_CFG=netgroup_ping_n5
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs "$CFG"

IS_OUTBOUND=0
[ "$(python3 -I "$ROOT/tools/check/cfgmeta.py" "$SPEC_DIR" "$CFG" module)" = Outbound ] && IS_OUTBOUND=1

if [ "$IS_OUTBOUND" = 0 ]; then
  TLAC_SAN_EXTRA_SRCS=(node/eviction.cpp)
  TLAC_EXTRA_SRCS_ONLY=(node/eviction.cpp)
  KNET=$(sed -nE 's/^MC_KNet == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  KPING=$(sed -nE 's/^MC_KPing == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  KTX=$(sed -nE 's/^MC_KTx == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  KBRO=$(sed -nE 's/^MC_KBro == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  KBLK=$(sed -nE 's/^MC_KBlk == ([0-9]+)$/\1/p' "$L/../specs/MC_$CFG.tla")
  TLAC_HARNESS_CFLAGS=(
    "-DINB_KNET=${KNET:-0}"
    "-DINB_KPING=${KPING:-0}"
    "-DINB_KTX=${KTX:-0}"
    "-DINB_KBRO=${KBRO:-0}"
    "-DINB_KBLK=${KBLK:-0}"
  )
  HARNESS_SRC="$L/fuzz_tlac_inbound.cpp"
  TLAC_CORE_LIBS=(
    lib/libbitcoin_node.a
    lib/libbitcoin_common.a
    lib/libbitcoin_util.a
  )
else
  tlac_init_obj
  python3 -I - "$L/../specs/MC_$CFG.tla" << 'PY' | tlac_write_if_changed "$OBJ/outbound_cfg.h"
import re, sys
s = open(sys.argv[1]).read()
mp = int(re.search(r'^MC_MaxProtect == (\d+)', s, re.M).group(1))
mw = int(re.search(r'^MC_MaxWork == (\d+)', s, re.M).group(1))
m_kind = re.search(r'^MC_Kind == \(([^)]*)\)', s, re.M)
kinds = re.findall(r'"([^"]+)"\s*:>\s*"([^"]+)"', m_kind.group(1))
sys.stdout.write('\x23pragma once\n\x23include <map>\n\x23include <string>\n')
sys.stdout.write(f'\x23define OUT_MAX_PROTECT {mp}\n')
sys.stdout.write(f'\x23define OUT_MAX_WORK {mw}\n')
sys.stdout.write('static inline std::map<std::string, std::string> out_peer_kinds() {\n    return {' +
                 ', '.join('{"%s", "%s"}' % (p, k) for p, k in kinds) + '};\n}\n')
PY
  HARNESS_SRC="$L/fuzz_tlac_outbound.cpp"
  TLAC_EXTRA_SRCS_SKIP=(net_processing.cpp)
  TLAC_CUSTOM_SRCS=("$L/fuzz_tlac_np.cpp")
  TLAC_CUSTOM_DEPS=("$L/fuzz_tlac_np.h" "$(tlac_src net_processing.cpp)")
  TLAC_HARNESS_DEPS=("$L/fuzz_tlac_np.h")
  tlac_use_node_libs
fi

tlac_fuzz_build
