#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=v2transport
TLAC_DEFAULT_CFG=v2_responder_reset
tlac_fuzz_init

tlac_run_cfgs "$CFG"
SPEC_MOD=$(python3 -I "$ROOT/tools/check/cfgmeta.py" "$L/../specs" "$CFG" module)
tlac_init_obj

python3 -I - "$SPEC_DIR/$CFG.cfg" << 'PY' | tlac_write_if_changed "$OBJ/v2_cfg.h"
import re, sys

vals = {}
for line in open(sys.argv[1]):
    m = re.match(r'\s+(\w+)\s*=\s*(.*)$', line)
    if m:
        v = m.group(2).strip()
        if v.startswith('"'):
            vals[m.group(1)] = v.strip('"')
        elif v in ('TRUE', 'FALSE'):
            vals[m.group(1)] = (v == 'TRUE')
        else:
            vals[m.group(1)] = int(v)
out = sys.stdout
out.write('\x23pragma once\n')
if 'MaxMsgs' in vals:
    out.write('\x23define V2_MODE_FRAMING 1\n')
    out.write(f'\x23define V2_MAX_MSGS {vals["MaxMsgs"]}\n')
    out.write(f'\x23define V2_ALLOW_DECOY {1 if vals.get("AllowDecoy", False) else 0}\n')
    out.write(f'\x23define V2_ALLOW_FAULTS {1 if vals.get("AllowFaults", False) else 0}\n')
    out.write(f'\x23define V2_CHUNK_BYTES {vals.get("ChunkBytes", 0)}\n')
    out.write(f'\x23define V2_REKEY_STEP {1 if vals.get("RekeyStep", False) else 0}\n')
else:
    out.write('\x23define V2_MODE_FRAMING 0\n')
    out.write(f'\x23define V2_RT "{vals["RT"]}"\n')
    out.write(f'\x23define V2_RETRY {1 if vals["V1RetryOn"] else 0}\n')
    out.write(f'\x23define V2_MAX_RST {vals["MaxRst"]}\n')
    out.write(f'\x23define V2_RECV_CHECK {1 if vals["RecvEmptyCheckOn"] else 0}\n')
PY

TLAC_SAN_EXTRA_SRCS=(bip324.cpp)
tlac_use_node_libs --no-test-util

tlac_fuzz_build
