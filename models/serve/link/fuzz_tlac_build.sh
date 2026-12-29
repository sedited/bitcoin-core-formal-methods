#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=serve
TLAC_DEFAULT_CFG=mixed_messages
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/serve_cfg.h"
import re, sys

s = open(sys.argv[1]).read()
raw = {}
for line in s.splitlines():
    m = re.match(r'^MC_(\w+) == (.*)$', line)
    if m:
        raw[m.group(1)] = m.group(2).strip()

def strset(k):
    return sorted(re.findall(r'"([^"]+)"', raw[k]))

def bval(k):
    return 1 if raw[k] == 'TRUE' else 0

def ival(k):
    return int(raw[k])

peers = strset('P')
dl = set(strset('Dl'))
nb = set(strset('NB'))
mp = set(strset('Mp'))
m_cf = re.search(r'\bcf\s*\|->\s*(\d+)', raw['Cap'])
cf_cap = int(m_cf.group(1))
m_cfh = re.search(r'\bcfh\s*\|->\s*(\d+)', raw['Cap'])
cfh_cap = int(m_cfh.group(1))

out = sys.stdout
out.write('\x23pragma once\n\x23include <cstdint>\n\x23include <string>\n\x23include <utility>\n\x23include <vector>\n')
out.write(f'\x23define SV_T {ival("T")}ULL\n')
out.write(f'\x23define SV_C {ival("C")}\n')
out.write(f'\x23define SV_BU {ival("BU")}ULL\n')
out.write(f'\x23define SV_BGU {ival("BgU")}ULL\n')
out.write(f'\x23define SV_LIM {bval("Lim")}\n')
out.write(f'\x23define SV_BLOOM {bval("Bloom")}\n')
out.write(f'\x23define SV_FILT {bval("Filt")}\n')
out.write(f'\x23define SV_IDX {bval("Idx")}\n')
out.write(f'\x23define SV_LAZY {bval("Lazy")}\n')
out.write(f'\x23define SV_SB {ival("SB")}ULL\n')
out.write(f'\x23define SV_CFCAP {cf_cap}U\n')
out.write(f'\x23define SV_CFHCAP {cfh_cap}U\n')
out.write(f'\x23define SV_TRACK_REP {bval("TrackRep")}\n')
items = []
for p in peers:
    perms = ('d' if p in dl else '') + ('n' if p in nb else '') + ('m' if p in mp else '')
    items.append(f'{{"{p}", "{perms}"}}')
out.write('static inline std::vector<std::pair<std::string, std::string>> serve_peers() { return {' + ', '.join(items) + '}; }\n')
PY

TLAC_HARNESS_DEPS=("$ROOT/tools/probe.h")
TLAC_SAN_EXTRA_SRCS=(net_processing.cpp net.cpp node/blockstorage.cpp)
TLAC_WRAP_FLAGS=(
  -Wl,--wrap=_ZN8CConnman11PushMessageEP5CNodeO17CSerializedNetMsg
  -Wl,--wrap=_ZNK4node12BlockManager9ReadBlockER6CBlockRK11FlatFilePosRKSt8optionalI7uint256E
  -Wl,--wrap=_ZNK4node12BlockManager9ReadBlockER6CBlockRK11CBlockIndex
  -Wl,--wrap=_ZNK4node12BlockManager12ReadRawBlockERK11FlatFilePosSt8optionalISt4pairImmEE
  -Wl,--wrap=_ZNK11FlatFileSeq4OpenERK11FlatFilePosb
  -Wl,--wrap=_ZN4node17TxDownloadManager16ReceivedNotFoundElRKSt6vectorI7GenTxidSaIS2_EE
)
tlac_use_node_libs

tlac_fuzz_build
