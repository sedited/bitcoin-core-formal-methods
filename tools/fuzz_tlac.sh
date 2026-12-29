#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/env.sh"
CMD=${1:-}
MODEL=${2:-}
[ -n "$CMD" ] && [ -n "$MODEL" ] || { echo "usage: tools/fuzz_tlac.sh <bfs|fuzz> <model> [args...]"; exit 2; }
shift 2

if [ -f "$ROOT/$MODEL/link/fuzz_tlac_build.sh" ]; then
  BUILD_SH="$ROOT/$MODEL/link/fuzz_tlac_build.sh"
elif [ -f "$ROOT/components/$MODEL/link/fuzz_tlac_build.sh" ]; then
  BUILD_SH="$ROOT/components/$MODEL/link/fuzz_tlac_build.sh"
else
  BUILD_SH="$ROOT/models/$MODEL/link/fuzz_tlac_build.sh"
fi
[ -f "$BUILD_SH" ] || { echo "no $BUILD_SH"; exit 2; }

check_core_rev

resolve_toolchain() {
  local want_fuzzer=$1
  local cxx=${CXX:-clang++}
  local cc=${CC:-clang}
  local probe_flags="-x c++ -"
  if [ "$want_fuzzer" = 1 ]; then
    if ! printf 'extern "C" int LLVMFuzzerTestOneInput(const unsigned char*, unsigned long){return 0;}\n' \
        | "$cxx" -fsanitize=fuzzer $probe_flags -o /dev/null 2>/dev/null; then
      if [ -x /usr/bin/clang++ ]; then
        cxx=/usr/bin/clang++
        cc=/usr/bin/clang
      fi
    fi
  fi
  export CXX="$cxx"
  export CC="$cc"
  local extra_flags="${CXXFLAGS:-}"
  if [ "$cxx" = "/usr/bin/clang++" ] || ! "$cxx" -v 2>&1 | grep -q '/nix/store/'; then
    local gcc_lib=""
    if [ -x "$BITCOIN_BUILD/bin/test_bitcoin" ]; then
      gcc_lib=$(ldd "$BITCOIN_BUILD/bin/test_bitcoin" 2>/dev/null | awk '/libstdc\+\+\.so/ && /\/nix\/store\// {sub(/\/[^\/]+$/, "", $3); print $3; exit}')
    fi
    if [ -z "$gcc_lib" ]; then
      gcc_lib=$(find /nix/store -maxdepth 3 -name 'libstdc++.so.6' 2>/dev/null | head -n 1 | xargs -r dirname)
    fi
    if [ -n "$gcc_lib" ] && [[ " $extra_flags " != *" -Wl,-rpath,$gcc_lib "* ]]; then
      extra_flags="$extra_flags -Wno-unused-command-line-argument -L$gcc_lib -Wl,-rpath,$gcc_lib"
    fi
    if [ -x "$BITCOIN_BUILD/bin/test_bitcoin" ]; then
      local nix_ld
      nix_ld=$(readelf -l "$BITCOIN_BUILD/bin/test_bitcoin" 2>/dev/null | sed -nE 's/.*interpreter: (\/nix\/store\/[^]]+)\].*/\1/p' | head -n 1)
      if [ -n "$nix_ld" ] && [ -x "$nix_ld" ] && [[ " $extra_flags " != *"--dynamic-linker"* ]]; then
        extra_flags="$extra_flags -Wl,--dynamic-linker,$nix_ld"
      fi
    fi
    if [ ! -d /usr/include/boost ]; then
      local boost_inc
      boost_inc=$(find /nix/store -maxdepth 2 -type d -name '*-boost-*-dev' 2>/dev/null | head -n 1)
      if [ -n "$boost_inc" ] && [ -d "$boost_inc/include" ] && [[ " $extra_flags " != *" -isystem $boost_inc/include "* ]]; then
        extra_flags="$extra_flags -isystem $boost_inc/include"
      fi
    fi
  fi
  export CXXFLAGS="${extra_flags# }"
}

run_build() {
  local tmp_base="${TMPDIR:-$ROOT/out}"
  mkdir -p "$tmp_base"
  local out_file
  out_file=$(mktemp -p "$tmp_base" "fuzz_tlac_build.XXXXXX")
  if ! bash "$BUILD_SH" > "$out_file"; then
    cat "$out_file" >&2
    rm -f "$out_file"
    exit 1
  fi
  cat "$out_file" >&2
  local bin
  bin=$(tail -n 1 "$out_file")
  rm -f "$out_file"
  [ -x "$bin" ] || { echo "build did not produce executable: $bin" >&2; exit 1; }
  printf '%s\n' "$bin"
}

mkdir -p "$ROOT/out/$MODEL"
UPPER=$(basename "$MODEL" | tr '[:lower:]' '[:upper:]')

case "$CMD" in
  bfs)
    CFG=${1:-}
    [ $# -gt 0 ] && shift
    resolve_toolchain 0
    export TLAC_FUZZ_MODE=bfs
    if [ -n "$CFG" ] && [ "$CFG" != "-" ]; then
      export TLAC_BFS_CFG="$CFG"
      export "${UPPER}_CFG=$CFG"
    fi
    BIN=$(run_build)
    if [ "${FUZZ_TLAC_BUILD_ONLY:-0}" = 1 ]; then
      printf '%s\n' "$BIN"
      exit 0
    fi
    exec env TLAC_MODE=bfs "$BIN" "$@"
    ;;
  fuzz)
    SECS=${1:-60}
    JOBS=${2:-1}
    [ $# -gt 0 ] && shift
    [ $# -gt 0 ] && shift
    resolve_toolchain 1
    export TLAC_FUZZ_MODE=${TLAC_FUZZ_MODE:-san}
    BIN=$(run_build)
    CORPUS="$ROOT/out/$MODEL/fuzz_corpus"
    WORK="$ROOT/out/$MODEL/fuzz_work"
    mkdir -p "$CORPUS" "$WORK"
    JOB_ARGS=()
    if [ "$JOBS" -gt 1 ]; then
      JOB_ARGS=(-jobs="$JOBS" -workers="$JOBS")
    fi
    cd "$WORK"
    exec env \
      ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}" \
      UBSAN_OPTIONS="${UBSAN_OPTIONS:-print_stacktrace=1:halt_on_error=1}" \
      "$BIN" "$CORPUS" -max_total_time="$SECS" "${JOB_ARGS[@]}" "$@"
    ;;
  *)
    echo "unknown command: $CMD (expected bfs or fuzz)" >&2
    exit 2
    ;;
esac
