#!/bin/bash
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/env.sh"
MODEL=$1
if [ -f "$ROOT/$MODEL/link/configs.txt" ]; then
  MDIR=$ROOT/$MODEL
elif [ -f "$ROOT/components/$MODEL/link/configs.txt" ]; then
  MDIR=$ROOT/components/$MODEL
elif [ -f "$ROOT/models/$MODEL/link/configs.txt" ]; then
  MDIR=$ROOT/models/$MODEL
elif [ -f "$ROOT/lean/$MODEL/link/configs.txt" ]; then
  MDIR=$ROOT/lean/$MODEL
else
  MDIR=$ROOT/models/$MODEL
fi
OUT_MODEL=${MODEL##*/}
L=$MDIR/link
DATA=$L/configs.txt
CAP=${LINK_CAP:-300}
KINDS=" ${LINK_KINDS:-link cal} "
OUT_ROOT=$(realpath -m "${TLA_OUT:-$ROOT/out}")
LOGS=$OUT_ROOT/$MODEL/link-logs
[ -n "$MODEL" ] && [ -f "$DATA" ] || { echo "usage: tools/link.sh <model> [config...], with {lean,components,models}/<model>/link/configs.txt"; exit 2; }
shift
check_core_rev
if [ -n "${LINK_ROW:-}" ] && [[ ! $LINK_ROW =~ ^[1-9][0-9]*$ ]]; then
  echo "invalid LINK_ROW: $LINK_ROW" >&2
  exit 2
fi
if [ -f "$L/fuzz_tlac_build.sh" ]; then
  BACKEND=tlac
elif [ -f "$L/fuzz_build.sh" ]; then
  BACKEND=lean
else
  echo "$MODEL: no link harness (link/fuzz_tlac_build.sh or link/fuzz_build.sh)"
  exit 2
fi
CFG_JOBS=
if [ -n "${LINK_CFG_JOBS:-}" ]; then
  case "$LINK_CFG_JOBS" in
    *[!0-9]*) echo "invalid LINK_CFG_JOBS: $LINK_CFG_JOBS" >&2; exit 2 ;;
  esac
  CFG_JOBS=$((10#$LINK_CFG_JOBS))
  [ "$CFG_JOBS" -ge 1 ] || { echo "invalid LINK_CFG_JOBS: $LINK_CFG_JOBS" >&2; exit 2; }
fi
FAILED=0
for C in "$@"; do
  awk -v c="$C" 'NF > 0 && $1 == c {f = 1} END {exit !f}' "$DATA" || { echo "FAIL $C | not in $MODEL/link/configs.txt"; FAILED=1; }
done
ROW=0
ROWS=()
NS=()
KS=()
ES=()
RESTS=()
declare -A SELECTORS=()
while read -r N K E REST || [ -n "$N" ]; do
  ROW=$((ROW + 1))
  if [ "$K" = cal ]; then
    for SETTING in $REST; do
      [[ $SETTING == *=* && $SETTING != TLAC_* ]] && SELECTORS[${SETTING%%=*}]=1
    done
  fi
  [ -z "${LINK_ROW:-}" ] || [ "$LINK_ROW" = "$ROW" ] || continue
  [ -n "$N" ] && [ -n "$K" ] || continue
  [[ $KINDS == *" $K "* ]] || continue
  if [ $# -gt 0 ]; then
    W=0
    for C in "$@"; do [ "$C" = "$N" ] && W=1; done
    [ $W = 1 ] || continue
  fi
  ROWS+=("$ROW")
  NS+=("$N")
  KS+=("$K")
  ES+=("$E")
  RESTS+=("$REST")
done < "$DATA"
TOTAL=${#NS[@]}
if [ "$TOTAL" -eq 0 ]; then
  if [ -n "${LINK_ROW:-}" ]; then
    echo "FAIL $MODEL | no selected configuration at row $LINK_ROW"
  else
    echo "FAIL $MODEL | no configurations matched LINK_KINDS=${LINK_KINDS:-link cal}"
  fi
  exit 1
fi
FUZZ_BIN=
if [ "$BACKEND" = lean ]; then
  if [ -z "${LINK_NO_REBUILD:-}" ]; then
    if ! FUZZ_BUILD_OUT=$(bash "$L/fuzz_build.sh"); then
      [ -n "$FUZZ_BUILD_OUT" ] && printf '%s\n' "$FUZZ_BUILD_OUT" >&2
      echo "$MODEL: fuzz_lean build failed"
      exit 2
    fi
    FUZZ_BIN=$(printf '%s\n' "$FUZZ_BUILD_OUT" | tail -n 1)
  fi
  if [ -z "$FUZZ_BIN" ] || [ ! -x "$FUZZ_BIN" ]; then
    FUZZ_BIN=$(find "$OUT_ROOT/$OUT_MODEL" -maxdepth 1 -type f -perm -u+x -name '*_fuzz_lean' 2> /dev/null | sort | head -n 1)
  fi
  if [ -z "$FUZZ_BIN" ] || [ ! -x "$FUZZ_BIN" ]; then
    echo "$MODEL: fuzz_lean binary not found in $OUT_ROOT/$OUT_MODEL"
    exit 2
  fi
fi
mkdir -p "$LOGS"
NPROC=$(nproc 2> /dev/null || echo 1)
[[ $NPROC =~ ^[1-9][0-9]*$ ]] || NPROC=1
if [ -n "$CFG_JOBS" ]; then
  JOBS=$CFG_JOBS
elif [ -r /proc/meminfo ]; then
  MEM_CAP=$(awk -v n="$NPROC" '/^MemAvailable:/ {m = int($2 / 2097152); print (m < 1 ? 1 : m < n ? m : n); exit}' /proc/meminfo)
  JOBS=${MEM_CAP:-1}
else
  JOBS=1
fi
[ "$JOBS" -lt 1 ] && JOBS=1
[ "$JOBS" -gt "$TOTAL" ] && JOBS=$TOTAL
if [ "$JOBS" -gt 1 ] && [ -f "$MDIR/cfgs.py" ]; then
  python3 -I "$MDIR/cfgs.py" > /dev/null || { echo "$MODEL: cfgs.py failed"; exit 2; }
  export LINK_CFGS_READY=1
fi
BASE_ENV=()
for NAME in "${!SELECTORS[@]}"; do BASE_ENV+=(-u "$NAME"); done
if [ "$JOBS" -gt 1 ]; then
  PER_J=$(( (NPROC + JOBS - 1) / JOBS ))
  [ "$PER_J" -lt 2 ] && PER_J=2
  BFS_J=$PER_J
  [ "$BFS_J" -gt 16 ] && BFS_J=16
  [ -z "${TLAC_BFS_JOBS:-}" ] && BASE_ENV+=("TLAC_BFS_JOBS=$BFS_J")
elif [ -z "${TLAC_BFS_JOBS:-}" ]; then
  BFS_J=${LINK_JOBS:-$NPROC}
  [ "$BFS_J" -gt 16 ] && BFS_J=16
  [ "$BFS_J" -lt 1 ] && BFS_J=1
  BASE_ENV+=("TLAC_BFS_JOBS=$BFS_J")
fi
run_one() {
  local I=$1 N=$2 K=$3 E=$4 REST=$5
  local VARS=()
  read -ra VARS <<< "$REST"
  local LOG=$LOGS/$I-$N.log
  local RC S M U R
  if [ "$BACKEND" = tlac ]; then
    env ${BASE_ENV[@]+"${BASE_ENV[@]}"} ${VARS[@]+"${VARS[@]}"} timeout "$CAP" bash "$ROOT/tools/fuzz_tlac.sh" bfs "$MODEL" "$N" < /dev/null > "$LOG" 2>&1
    RC=$?
    local B SK TR
    local SL
    SL=$(grep '^tlac-bfs-link: .*behaviours=' "$LOG" | tail -n 1)
    B=$(sed -nE 's/.* behaviours=([0-9]+).*/\1/p' <<< "$SL")
    M=$(sed -nE 's/.* mismatches=([0-9]+).*/\1/p' <<< "$SL")
    SK=$(sed -nE 's/.* skipped=([0-9]+).*/\1/p' <<< "$SL")
    TR=$(sed -nE 's/.* truncated=([0-9]+).*/\1/p' <<< "$SL")
    if [ -n "$B" ] && [ -n "$M" ]; then
      S="$N | behaviours $B | skipped ${SK:-?} | truncated ${TR:-?} | mismatches $M"
      U="behaviours $B"
    else
      S=""
      U=""
    fi
  else
    local FDIR RUNS ROW_SECS=${FUZZ_LINK_SECS:-10} V
    for V in ${VARS[@]+"${VARS[@]}"}; do
      case "$V" in FUZZ_LINK_SECS=*) ROW_SECS=${V#FUZZ_LINK_SECS=} ;; esac
    done
    FDIR=$(mktemp -d)
    env ${BASE_ENV[@]+"${BASE_ENV[@]}"} ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 ${VARS[@]+"${VARS[@]}"} \
      timeout "$CAP" "$FUZZ_BIN" -seed=1 -len_control=0 -reduce_inputs=0 -rss_limit_mb=0 \
      -max_total_time="$ROW_SECS" -artifact_prefix="$FDIR/" < /dev/null > "$LOG" 2>&1
    RC=$?
    rm -rf "$FDIR"
    RUNS=$(sed -nE 's/^Done ([0-9]+) runs.*/\1/p' "$LOG" | tail -n 1)
    if [ -z "$RUNS" ]; then
      RUNS=$(sed -nE 's/^stat::number_of_executed_units:[[:space:]]*([0-9]+).*/\1/p' "$LOG" | tail -n 1)
    fi
    if [ -z "$RUNS" ] && [ "$RC" != 0 ]; then
      RUNS=$(sed -nE 's/^#([0-9]+)[[:space:]].*/\1/p' "$LOG" | tail -n 1)
    fi
    if [ "$RC" = 0 ]; then
      M=0
    elif grep -qiE '(^|[^-[:alnum:]_])mismatch([^-[:alnum:]_]|$)' "$LOG"; then
      M=1
    else
      M=0
    fi
    if [ -n "$RUNS" ]; then
      if [ "$RC" != 0 ] && [ "$M" = 0 ]; then
        S="$N | runs $RUNS | crash exit $RC (no mismatch marker), see $LOG"
      else
        S="$N | runs $RUNS | mismatches $M"
      fi
      U="runs $RUNS"
    else
      S=""
      U=""
    fi
  fi
  [ $RC = 124 ] && S="capped at ${CAP}s"
  R=FAIL
  if [ $RC != 124 ] && [[ $M =~ ^[0-9]+$ ]] && [[ ${U##* } =~ ^[1-9][0-9]*$ ]]; then
    [ "$E" = match ] && [ "$RC" = 0 ] && [ "$M" = 0 ] && R=PASS
    [ "$E" = mismatch ] && [ "$M" != 0 ] && R=PASS
  fi
  printf '%s\n' "$R $N $K $E${REST:+ $REST} | ${S:-no summary, see $LOG}"
  [ "$R" = PASS ]
}
if [ "$JOBS" -eq 1 ]; then
  for (( idx = 0; idx < TOTAL; idx++ )); do
    run_one "${ROWS[$idx]}" "${NS[$idx]}" "${KS[$idx]}" "${ES[$idx]}" "${RESTS[$idx]}" || FAILED=1
  done
  exit "$FAILED"
fi
declare -A SEEN=()
WAVES=()
MAX_WAVE=0
for (( idx = 0; idx < TOTAL; idx++ )); do
  W=${SEEN[${NS[$idx]}]:-0}
  WAVES+=("$W")
  SEEN[${NS[$idx]}]=$((W + 1))
  [ "$W" -gt "$MAX_WAVE" ] && MAX_WAVE=$W
done
for (( wave = 0; wave <= MAX_WAVE; wave++ )); do
  ACTIVE=0
  for (( idx = 0; idx < TOTAL; idx++ )); do
    [ "${WAVES[$idx]}" -eq "$wave" ] || continue
    while [ "$ACTIVE" -ge "$JOBS" ]; do
      wait -n || FAILED=1
      ACTIVE=$((ACTIVE - 1))
    done
    run_one "${ROWS[$idx]}" "${NS[$idx]}" "${KS[$idx]}" "${ES[$idx]}" "${RESTS[$idx]}" &
    ACTIVE=$((ACTIVE + 1))
  done
  while [ "$ACTIVE" -gt 0 ]; do
    wait -n || FAILED=1
    ACTIVE=$((ACTIVE - 1))
  done
done
exit "$FAILED"
