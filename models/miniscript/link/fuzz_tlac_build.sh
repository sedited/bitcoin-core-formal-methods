#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=miniscript
TLAC_DEFAULT_CFG=Fuzz_Miniscript
tlac_fuzz_init

if [ "$CFG" = "Fuzz_Miniscript" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/Miniscript.tla" "$O/fuzz_spec/Miniscript.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_Miniscript.tla" << 'EOF'
---- MODULE MC_Fuzz_Miniscript ----
EXTENDS Miniscript
MC_Mode == "comb"
MC_CtxSet == {"P2WSH", "TAPSCRIPT"}
MC_MaxNodes == 4
MC_Mut == "none"
MC_FixIllTypedStack == FALSE
MC_FixThreshSat == FALSE
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_Miniscript.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  CtxSet <- MC_CtxSet
  MaxNodes <- MC_MaxNodes
  Mut <- MC_Mut
  FixIllTypedStack <- MC_FixIllTypedStack
  FixThreshSat <- MC_FixThreshSat
INVARIANTS
  TypeOK
  TypeSanityInv
  TimeLockMixSound
  SanityImpliesAll
  StackSemiringBounds
  SatTypeConsistency
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_Miniscript"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

TLAC_SAN_EXTRA_SRCS=(script/miniscript.cpp)
TLAC_CORE_LIBS=(
  lib/libbitcoin_common.a
  lib/libbitcoin_consensus.a
  src/secp256k1/lib/libsecp256k1.a
  lib/libbitcoin_util.a
  lib/libbitcoin_crypto.a
  lib/libbitcoin_clientversion.a
)

tlac_fuzz_build
