#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=banman
TLAC_DEFAULT_CFG=Fuzz_BanMan
tlac_fuzz_init

if [ "$CFG" = "Fuzz_BanMan" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/BanMan.tla" "$O/fuzz_spec/BanMan.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_BanMan.tla" << 'EOF'
---- MODULE MC_Fuzz_BanMan ----
EXTENDS BanMan
MC_N == 2
MC_HasSubnet == 1
MC_DefaultBan == 2
MC_MaxT == 10
MC_GenCap == 0
MC_BloomOnly == FALSE
MC_Mut == "none"
BanDefault_1 == TRUE /\ BanDefault(1)
BanRel_1_1 == ~BloomOnly /\ BanAction(1, 1, FALSE)
BanRel_1_2 == ~BloomOnly /\ BanAction(1, 2, FALSE)
BanAbs_1_1 == ~BloomOnly /\ BanAction(1, 1, TRUE)
BanAbs_1_2 == ~BloomOnly /\ BanAction(1, 2, TRUE)
UnbanSub_1 == TRUE /\ UnbanSub(1)
BanDefault_2 == TRUE /\ BanDefault(2)
BanRel_2_1 == ~BloomOnly /\ BanAction(2, 1, FALSE)
BanRel_2_2 == ~BloomOnly /\ BanAction(2, 2, FALSE)
BanAbs_2_1 == ~BloomOnly /\ BanAction(2, 1, TRUE)
BanAbs_2_2 == ~BloomOnly /\ BanAction(2, 2, TRUE)
UnbanSub_2 == TRUE /\ UnbanSub(2)
BanDefault_3 == TRUE /\ BanDefault(3)
BanRel_3_1 == ~BloomOnly /\ BanAction(3, 1, FALSE)
BanRel_3_2 == ~BloomOnly /\ BanAction(3, 2, FALSE)
BanAbs_3_1 == ~BloomOnly /\ BanAction(3, 1, TRUE)
BanAbs_3_2 == ~BloomOnly /\ BanAction(3, 2, TRUE)
UnbanSub_3 == TRUE /\ UnbanSub(3)
Discourage_1 == TRUE /\ Discourage(1)
Discourage_2 == TRUE /\ Discourage(2)
LinkNext == ClearBanned \/ GetBanned \/ DumpBanlist \/ Reload \/ ReloadAfterTick \/ Tick \/ BanDefault_1 \/ BanRel_1_1 \/ BanRel_1_2 \/ BanAbs_1_1 \/ BanAbs_1_2 \/ UnbanSub_1 \/ BanDefault_2 \/ BanRel_2_1 \/ BanRel_2_2 \/ BanAbs_2_1 \/ BanAbs_2_2 \/ UnbanSub_2 \/ BanDefault_3 \/ BanRel_3_1 \/ BanRel_3_2 \/ BanAbs_3_1 \/ BanAbs_3_2 \/ UnbanSub_3 \/ Discourage_1 \/ Discourage_2
LinkSpec == Init /\ [][LinkNext]_vars
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_BanMan.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  N <- MC_N
  HasSubnet <- MC_HasSubnet
  DefaultBan <- MC_DefaultBan
  MaxT <- MC_MaxT
  GenCap <- MC_GenCap
  BloomOnly <- MC_BloomOnly
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  DiskMatchesClean
  ActiveBanOnDisk
  DirtyHasExpiredOnDisk
  BannedViewConsistent
  BloomEmptyAtZero
  ExpiryMonotone
  UnbanExact
  ClearPreservesDisc
  ReloadResetsDisc
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_BanMan"
  BM_N=2
  BM_HS=1
  BM_DB=2
  BM_GC=0
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  BM_N=$(sed -nE 's/^MC_N == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  BM_HS=$(sed -nE 's/^MC_HasSubnet == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  BM_DB=$(sed -nE 's/^MC_DefaultBan == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  BM_GC=$(sed -nE 's/^MC_GenCap == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
fi

TLAC_HARNESS_CFLAGS=(
  "-DBANMAN_N=$BM_N"
  "-DBANMAN_HAS_SUBNET=$BM_HS"
  "-DBANMAN_DEFAULT_BAN=$BM_DB"
  "-DBANMAN_GEN_CAP=$BM_GC"
)
TLAC_SAN_EXTRA_SRCS=(banman.cpp common/bloom.cpp)
tlac_use_node_libs

tlac_fuzz_build
