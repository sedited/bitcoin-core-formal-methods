#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=reindex
TLAC_DEFAULT_CFG=every_restart_kind
tlac_fuzz_init

tlac_run_cfgs link linkcal
SPEC_MOD="MCReindex"
[ "$CFG" = "every_restart_kind" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

DEFS_OUT=$(python3 -I - "$SPEC_DIR/$CFG.cfg" << 'PY'
import re, sys
cfg = open(sys.argv[1]).read()
LAYOUTS = {
    'LIn': 'R0,R1,R2;R3,R4',
    'LOoo': 'R0,R3,R4;R2,R1',
    'LDup': 'R0,M2,J,R1;R2,R3,R2',
    'LBad': 'R0,R1,R3;R2,R4',
    'LBadDesc': 'R0,R1,M2;R3,R2',
    'LGen': 'M0,R1,R2;R3,R4',
    'LGen2': 'M0,R1,R0;R2,R3',
    'LQueue': 'R0,M2,R3,R1;R4',
    'L3': 'R0,R4,J;R2,M1;R1,R3',
    'LScan': 'R0,R1,R2;R3',
    'LOver': 'R0,O,R1,R2;R3,R4',
    'LNone': '-',
    'LNoGen': ';R1,R2',
}
EXTS = {
    'ENone': '-',
    'EFrom1': 'R1,R2',
    'EFrom0': 'R0,R1,R2',
}
def parse_set(name):
    m = re.search(r'\b' + name + r'\s*=\s*\{([^}]*)\}', cfg)
    xs = [int(t.strip()) for t in m.group(1).split(',') if t.strip()]
    mask = 0
    for x in xs:
        mask |= 1 << x
    return mask, (xs[0] if len(xs) == 1 else -1)
bad_mask, _ = parse_set('Bad')
start = re.search(r'\bStart\s*=\s*"([^"]+)"', cfg).group(1)
lay = LAYOUTS[re.search(r'\bLayout\s*<-\s*(\w+)', cfg).group(1)]
ext = EXTS[re.search(r'\bExt\s*<-\s*(\w+)', cfg).group(1)]
print(f'-DREINDEX_START="{start}"')
print(f'-DREINDEX_BAD_MASK={bad_mask}')
print(f'-DREINDEX_LAY="{lay}"')
print(f'-DREINDEX_EXT="{ext}"')
print(f'-DREINDEX_BUF={re.search(r"\bBuf\s*=\s*(\d+)", cfg).group(1)}')
PY
)
mapfile -t TLAC_CFLAGS <<< "$DEFS_OUT"

TLAC_WRAP_FLAGS=(-Wl,--export-dynamic,--wrap=_ZNK4util15SignalInterruptcvbEv,--wrap=_ZNK4node12BlockManager9ReadBlockER6CBlockRK11FlatFilePosRKSt8optionalI7uint256E,--wrap=_ZN17ChainstateManager16LoadGenesisBlockEv,--wrap=_ZN17ChainstateManager18ActivateBestChainsEv)
TLAC_SYS_LIBS+=(-ldl)
TLAC_SAN_EXTRA_SRCS=(node/blockstorage.cpp node/chainstate.cpp validation.cpp)
tlac_use_node_libs

tlac_fuzz_build
