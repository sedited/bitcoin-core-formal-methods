#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=headerssync
TLAC_DEFAULT_CFG=adv_presync_core
TLAC_MAIN_DEFINE="-DTLAC_BFS_MAIN=1"
tlac_fuzz_init

tlac_run_cfgs

SPEC_MOD=$(python3 -I "$ROOT/tools/check/cfgmeta.py" "$SPEC_DIR" "$CFG" module)
case "$SPEC_MOD" in
  HeadersSyncPeer)
    HARNESS_SRC="$L/fuzz_tlac_peer.cpp"
    IS_PEER=1
    ;;
  *)
    SPEC_MOD="HeadersSyncLink"
    HARNESS_SRC="$L/fuzz_tlac.cpp"
    IS_PEER=0
    ;;
esac

TLAC_SAN_EXTRA_SRCS=(headerssync.cpp)
TLAC_EXTRA_SRCS_SKIP=(net_processing.cpp)
TLAC_CUSTOM_SRCS=("$L/fuzz_tlac_np.cpp")
TLAC_CUSTOM_DEPS=("$L/fuzz_tlac_np.h" "$(tlac_src net_processing.cpp)" "$(tlac_src headerssync.h)")
TLAC_HARNESS_DEPS=("$L/fuzz_tlac_np.h")
tlac_use_node_libs
TLAC_SYS_LIBS=(-levent_pthreads -levent -lsqlite3 -pthread)

tlac_init_obj
python3 -I - "$SPEC_DIR/$CFG.cfg" "$IS_PEER" << 'PY' | tlac_write_if_changed "$OBJ/hs_cfg.h"
import re, sys
cfg_path, is_peer = sys.argv[1], int(sys.argv[2])
c = {}
for m in re.finditer(r'^\s+(\w+)\s*=\s*(.+)$', open(cfg_path).read(), re.M):
    v = m.group(2).strip()
    if v.startswith('"') and v.endswith('"'):
        c[m.group(1)] = v[1:-1]
    elif v in ('TRUE', 'FALSE'):
        c[m.group(1)] = 1 if v == 'TRUE' else 0
    else:
        c[m.group(1)] = int(v)
out = sys.stdout
if is_peer:
    out.write(f'\x23define HS_PEER_TIPH {c["TipH"]}\n')
    out.write(f'\x23define HS_PEER_SYNCED {c["Synced"]}\n')
    out.write(f'\x23define HS_PEER_WMINH {c["WminH"]}\n')
    out.write(f'\x23define HS_PEER_NOUT {c["NOut"]}\n')
else:
    out.write(f'\x23define HS_CFG_P {c["P"]}\n')
    out.write(f'\x23define HS_CFG_B {c["B"]}\n')
    out.write(f'\x23define HS_CFG_M {c["M"]}\n')
    out.write(f'\x23define HS_CFG_CMAX {c["Cmax"]}\n')
    out.write(f'\x23define HS_CFG_WMIN {c["Wmin"]}\n')
    out.write(f'\x23define HS_CFG_NHMAX {c["NHmax"]}\n')
    out.write(f'\x23define HS_CFG_NL {c["NL"]}\n')
    out.write(f'\x23define HS_CFG_FH {c["FH"]}\n')
    out.write(f'\x23define HS_CFG_NF {c["NF"]}\n')
    out.write(f'\x23define HS_CFG_TIPH {c["TipH"]}\n')
    out.write(f'\x23define HS_CFG_NH0 {c["NH0"]}\n')
    out.write(f'\x23define HS_CFG_MINCW {c["MinCW"]}\n')
    out.write(f'\x23define HS_CFG_HONEST {1 if c["Mode"] == "honest" else 0}\n')
    out.write(f'\x23define HS_CFG_ANN {["none", "inv", "headers"].index(c["AnnMode"])}\n')
PY

tlac_fuzz_build
