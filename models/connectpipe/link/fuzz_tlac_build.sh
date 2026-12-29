#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=connectpipe
TLAC_DEFAULT_CFG=basic_flush_f2c1
tlac_fuzz_init

tlac_run_cfgs link linkcal
SPEC_MOD="ConnectPipe"
CFG_FILE="$SPEC_DIR/$CFG.cfg"

SC=$(awk '$1 == "Scenario" && $2 == "=" {gsub(/"/, "", $3); print $3; exit}' "$CFG_FILE")
FW=$(awk '$1 == "FW" && $2 == "=" {print $3; exit}' "$CFG_FILE")
CW=$(awk '$1 == "CW" && $2 == "=" {print $3; exit}' "$CFG_FILE")

TLAC_CFLAGS=(
  "-DCONNECTPIPE_SCENARIO=\"$SC\""
  "-DCONNECTPIPE_FW=$FW"
  "-DCONNECTPIPE_CW=$CW"
)
TLAC_SAN_EXTRA_SRCS=(coins.cpp validation.cpp)
tlac_use_node_libs
TLAC_SYS_LIBS=(-levent_pthreads -levent -lsqlite3 -pthread)

tlac_fuzz_build
