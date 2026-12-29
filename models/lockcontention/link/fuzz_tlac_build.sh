#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=lockcontention
TLAC_PREFIX=LOCKCONT
TLAC_DEFAULT_CFG=Fuzz_LockContention
tlac_fuzz_init

if [ "$CFG" = "Fuzz_LockContention" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/LockContention.tla" "$O/fuzz_spec/LockContention.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_LockContention.tla" << 'EOF'
---- MODULE MC_Fuzz_LockContention ----
EXTENDS LockContention, TLC
MC_MaxSteps == 20
MC_Mut == "none"
MC_DiskLen == 2
MC_PublishLen == 1
MC_FixDiskOffLock == FALSE
MC_CostPing == 0
MC_CostTx == 1
MC_CostOrph == 1
MC_CostHdr == 1
MC_CostGbt == 1
MC_WirePing == 1
MC_WireTx == 1
MC_WireOrph == 1
MC_WireHdr == 1
MC_WireGbt == 1
MC_MemPing == 1
MC_MemTxPersist == 1
MC_MemTxTrans == 1
MC_MemOrphPersist == 1
MC_MemOrphTrans == 1
MC_MemHdrTrans == 1
MC_MemGbtPersist == 1
MC_MemGbtTrans == 1
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_LockContention.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  MaxSteps <- MC_MaxSteps
  Mut <- MC_Mut
  DiskLen <- MC_DiskLen
  PublishLen <- MC_PublishLen
  FixDiskOffLock <- MC_FixDiskOffLock
  CostPing <- MC_CostPing
  CostTx <- MC_CostTx
  CostOrph <- MC_CostOrph
  CostHdr <- MC_CostHdr
  CostGbt <- MC_CostGbt
  WirePing <- MC_WirePing
  WireTx <- MC_WireTx
  WireOrph <- MC_WireOrph
  WireHdr <- MC_WireHdr
  WireGbt <- MC_WireGbt
  MemPing <- MC_MemPing
  MemTxPersist <- MC_MemTxPersist
  MemTxTrans <- MC_MemTxTrans
  MemOrphPersist <- MC_MemOrphPersist
  MemOrphTrans <- MC_MemOrphTrans
  MemHdrTrans <- MC_MemHdrTrans
  MemGbtPersist <- MC_MemGbtPersist
  MemGbtTrans <- MC_MemGbtTrans
INVARIANTS
  TypeOK
  LockOrderOK
  LockOwnershipOK
  BoundedEntries
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_LockContention"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

TLAC_SAN_EXTRA_SRCS=(net_processing.cpp net.cpp txmempool.cpp validation.cpp)
TLAC_WRAP_FLAGS=(-Wl,--wrap=pthread_mutex_lock -Wl,--wrap=pthread_mutex_unlock)
tlac_use_node_libs

tlac_fuzz_build
