#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=msgflow
TLAC_DEFAULT_CFG=Fuzz_MsgFlow
tlac_fuzz_init

SPEC_MOD="MsgFlow"
if [ "$CFG" = "Fuzz_MsgFlow" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/MsgFlow.tla" "$O/fuzz_spec/MsgFlow.tla"
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_MsgFlow.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
    N = 2
    Adv = {2}
    RB = 1
    SB = 1
    Chunk = 2
    Room = 1
    AB = 3
    AMsgs = {"gnb", "gbb", "p", "L"}
    HS = "gp"
    CorePeer = FALSE
    RBP = 1
    SBP = 1
    Big = 2
    WB = 2
    WN = 0
    OMax = 1
    TO = FALSE
    Mut = "none"
    TM = FALSE
    TT = 0
    PI = 0
    HC = 0
    K = 0
    FA = FALSE
    QW = 0
    FN = FALSE
    FM = FALSE
    FS = FALSE
    TS = 0
    Q = FALSE
    HD = 0
    SW = 0
    SN = 0
    ER = "none"
    RC = 0
    ML = 0
INVARIANTS
    TypeOK
    RecvBound
    SendBoundS
    RecvPauseExact
    SendPauseExact
    OnePerRound
    GdBound
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  MF_N=2
  MF_RB=1
  MF_SB=1
  MF_ROOM=1
  MF_BIG=2
  MF_WB=2
  MF_TT=0
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  MF_N=$(sed -nE 's/^[[:space:]]*N = ([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_RB=$(sed -nE 's/^[[:space:]]*RB = ([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_SB=$(sed -nE 's/^[[:space:]]*SB = ([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_ROOM=$(sed -nE 's/^[[:space:]]*Room = ([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_BIG=$(sed -nE 's/^[[:space:]]*Big = ([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_WB=$(sed -nE 's/^[[:space:]]*WB = ([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_TM=$(sed -nE 's/^[[:space:]]*TM = (TRUE|FALSE)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_TT_RAW=$(sed -nE 's/^[[:space:]]*TT = ([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg")
  MF_TT=0
  [ "$MF_TM" = "TRUE" ] && MF_TT="$MF_TT_RAW"
fi

TLAC_HARNESS_CFLAGS=(
  "-DMSGFLOW_N=$MF_N"
  "-DMSGFLOW_RB=$MF_RB"
  "-DMSGFLOW_SB=$MF_SB"
  "-DMSGFLOW_ROOM=$MF_ROOM"
  "-DMSGFLOW_BIG=$MF_BIG"
  "-DMSGFLOW_WB=$MF_WB"
  "-DMSGFLOW_TT=$MF_TT"
)
TLAC_SAN_EXTRA_SRCS=(net.cpp net_processing.cpp)
tlac_use_node_libs

tlac_fuzz_build
