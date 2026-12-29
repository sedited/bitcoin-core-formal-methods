#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=addrman
TLAC_DEFAULT_CFG=Fuzz_AddrMan
tlac_fuzz_init

if [ "$CFG" = "Fuzz_AddrMan" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/AddrMan.tla" "$O/fuzz_spec/AddrMan.tla"
  python3 -I - << 'PY' | tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_AddrMan.tla"
defs = dict(N=4, NSlots=2, TSlots=2, NSlot='<<1, 1, 2, 2>>', TSlot='<<1, 1, 1, 2>>', MaxT=800, MaxAtt=8, Retries=3,
            ReplaceWin=4, MaxColl=10, Mut='"none"', Mode='"all"', Jumps='{1, 721}', AddOffs='{-25, 0, 1}',
            AddSvc='{FALSE, TRUE}')
out = ['---- MODULE MC_Fuzz_AddrMan ----', 'EXTENDS AddrMan']
out += ['MC_%s == %s' % (k, v) for k, v in defs.items()]
acts = ['Resolve']
for j in (1, 721):
    out.append('Tick_%d == TRUE /\\ Tick(%d)' % (j, j))
    acts.append('Tick_%d' % j)
for i in range(1, 5):
    for d in (-25, 0, 1):
        for v in (0, 1):
            an = 'Add_%d_%s%d_%d' % (i, 'm' if d < 0 else 'p', abs(d), v)
            out.append('%s == TRUE /\\ Add(%d, %d, %s)' % (an, i, d, 'TRUE' if v else 'FALSE'))
            acts.append(an)
    for op, body in (('Good', 'Good(%d)'), ('AttemptCount', 'Attempt(%d, TRUE)'), ('AttemptNoCount', 'Attempt(%d, FALSE)'),
                     ('Connected', 'Connected(%d)')):
        out.append('%s_%d == TRUE /\\ %s' % (op, i, body % i))
        acts.append('%s_%d' % (op, i))
out.append('LinkNext == ' + ' \\/ '.join(acts))
out.append('LinkSpec == Init /\\ [][LinkNext]_vars')
out.append('====')
print('\n'.join(out))
PY
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_AddrMan.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  N <- MC_N
  NSlots <- MC_NSlots
  TSlots <- MC_TSlots
  NSlot <- MC_NSlot
  TSlot <- MC_TSlot
  MaxT <- MC_MaxT
  MaxAtt <- MC_MaxAtt
  Retries <- MC_Retries
  ReplaceWin <- MC_ReplaceWin
  MaxColl <- MC_MaxColl
  Mut <- MC_Mut
  Mode <- MC_Mode
  Jumps <- MC_Jumps
  AddOffs <- MC_AddOffs
  AddSvc <- MC_AddSvc
INVARIANTS
  TypeOK
  DisjointTables
  CountsMatch
  TriedHasSuccess
  CollisionBounds
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_AddrMan"
  NSLOT_CSV="1,1,2,2"
  TSLOT_CSV="1,1,1,2"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  NSLOT_CSV=$(sed -nE 's/^MC_NSlot == <<(.*)>>$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla" | tr -d ' ')
  TSLOT_CSV=$(sed -nE 's/^MC_TSlot == <<(.*)>>$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla" | tr -d ' ')
fi

TLAC_HARNESS_CFLAGS=(
  "-DADDRMAN_NSLOT_INIT=$NSLOT_CSV"
  "-DADDRMAN_TSLOT_INIT=$TSLOT_CSV"
)
TLAC_SAN_EXTRA_SRCS=(addrman.cpp)
tlac_use_node_libs

tlac_fuzz_build
