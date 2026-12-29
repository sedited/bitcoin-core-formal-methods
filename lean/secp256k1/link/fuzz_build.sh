#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
: "${SECP_SAN_FLAGS:=-fsanitize=fuzzer,undefined,signed-integer-overflow,shift,bounds -fno-sanitize-recover=all -fno-omit-frame-pointer}"
FUZZ_ENV_PREFIX=SECP
FUZZ_NAME=secp256k1
FUZZ_FFI_NAME=secp
SECP_LEAN_LIBS=$(awk '/^\[\[lean_lib\]\]/{l=1;next} l&&/^name *=/{gsub(/[" ]/,"");sub(/name=/,"");printf "%s:static ",$0;l=0}' "$L/../lean/lakefile.toml")
FUZZ_LAKE_CMDS=("lake build $SECP_LEAN_LIBS")
FUZZ_IR_FIND_EXCLUDE=('*Main.c.o.export' 'Main.c.o.export')
FUZZ_CORE_SRCS=(pubkey.cpp key.cpp)
FUZZ_HARNESS_CFLAGS=(-Wno-unused-result)
FUZZ_HARNESS_DEPS=("$L/fuzz/areas.def" "$L/fuzz/secp_fuzz.h")
FUZZ_CORE_LIBS=(lib/libbitcoin_common.a lib/libbitcoin_consensus.a lib/libbitcoin_crypto.a lib/libbitcoin_util.a lib/libbitcoin_clientversion.a)
SECP_DEFS=(-DENABLE_MODULE_EXTRAKEYS=1 -DENABLE_MODULE_SCHNORRSIG=1 -DENABLE_MODULE_RECOVERY=1 -DENABLE_MODULE_ECDH=1 -DENABLE_MODULE_ELLSWIFT=1 -DENABLE_MODULE_MUSIG=1 -DCOMB_BLOCKS=43 -DCOMB_TEETH=6 -DECMULT_WINDOW_SIZE=15)
SECP_CWARN=(-Wno-unused-function -Wno-unused-result)
SECP_LD=${SECP_LD:-ld.lld}
SECP_OBJCOPY=${SECP_OBJCOPY:-llvm-objcopy}

secp_dir() {
  if [ -f "$T/secp256k1/src/secp256k1.c" ]; then
    echo "$T/secp256k1"
  else
    echo "$S/secp256k1"
  fi
}

secp_selected() {
  [ -z "${SECP_AREAS:-}" ] && return 0
  local a
  for a in ${SECP_AREAS//,/ }; do
    [ "$a" = "$1" ] && return 0
  done
  return 1
}

secp_stamp() {
  local stamp=$1 t
  shift
  t=$(find "$@" -type f \( -name '*.c' -o -name '*.h' -o -name '*.cpp' \) -printf '%T@\n' 2>/dev/null | sort -n | tail -1)
  touch -d "@${t:-0}" "$stamp"
}

secp_stale() {
  local obj=$1
  shift
  [ "$LEAN_FUZZ_FORCE_COMPILE" -eq 1 ] || [ ! -f "$obj" ] && return 0
  [ "$FUZZ_BUILD_SCRIPT" -nt "$obj" ] || [ "$COMMON_SH" -nt "$obj" ] && return 0
  [ "$OBJ/.secp_src" -nt "$obj" ] && return 0
  local f
  for f in "$L"/fuzz/*.h "$L/fuzz/secp_lib.c" "$@"; do
    [ -f "$f" ] && [ "$f" -nt "$obj" ] && return 0
  done
  return 1
}

secp_cflags() {
  local grp=$1 sd=$2
  local v=()
  [ "$grp" = verify ] && v=(-DVERIFY)
  printf '%s\n' -DSECP_GRP="$grp" "${v[@]}" "${SECP_DEFS[@]}" -I"$sd/src" -I"$sd" -I"$sd/include" -I"$L/fuzz"
}

secp_keep() {
  local grp=$1 id=$2 in=$3 out=$4
  local args=(--wildcard) fn
  for fn in '__asan*' '___asan*' '__sancov*' '__ubsan*'; do
    args+=(--keep-global-symbol="$fn")
  done
  for fn in init nsubs subs gen run; do
    args+=(--keep-global-symbol="secp_${grp}_${id}_${fn}")
  done
  "$SECP_OBJCOPY" "${args[@]}" "$in" "$out"
}

secp_build_c_area() {
  local grp=$1 id=$2 obj=$3 sd
  sd=$(secp_dir)
  local fl=()
  mapfile -t fl <<< "$(secp_cflags "$grp" "$sd")"
  ${LEAN_FUZZ_CCACHE[@]+"${LEAN_FUZZ_CCACHE[@]}"} $CC -O2 -g $SAN_FLAGS "${SECP_CWARN[@]}" "${fl[@]}" -c "$L/fuzz/$id.c" -o "$obj.tmp.o"
  secp_keep "$grp" "$id" "$obj.tmp.o" "$obj"
  rm -f "$obj.tmp.o"
}

secp_build_cpp_area() {
  local grp=$1 id=$2 obj=$3 sd
  sd=$(secp_dir)
  local fl=()
  mapfile -t fl <<< "$(secp_cflags "$grp" "$sd")"
  local w="$obj.d"
  rm -rf "$w"
  mkdir -p "$w"
  ${LEAN_FUZZ_CCACHE[@]+"${LEAN_FUZZ_CCACHE[@]}"} $CC -O2 -g $SAN_FLAGS -fexceptions -DSECP_LIB_THROW "${SECP_CWARN[@]}" "${fl[@]}" -c "$L/fuzz/secp_lib.c" -o "$w/secp_lib.o"
  lean_fuzz_detect_crt_inc
  ${LEAN_FUZZ_CCACHE[@]+"${LEAN_FUZZ_CCACHE[@]}"} $CXX ${CXXFLAGS:-} -std=c++20 -O2 -g $SAN_FLAGS ${LEAN_FUZZ_CRT_FLAGS[@]+"${LEAN_FUZZ_CRT_FLAGS[@]}"} -I"$L/fuzz/cpp_assert" -I"$sd/include" "${LEAN_FUZZ_INC_FLAGS[@]}" -I"$L/fuzz" -DSECP_GRP="$grp" -c "$L/fuzz/$id.cpp" -o "$w/area.o"
  local src n=0 srcs=(pubkey.cpp key.cpp)
  if [ -f "$L/fuzz/$id.srcs" ]; then
    mapfile -t srcs <<< "$(grep -v '^[[:space:]]*$' "$L/fuzz/$id.srcs")"
  fi
  for src in "${srcs[@]}"; do
    ${LEAN_FUZZ_CCACHE[@]+"${LEAN_FUZZ_CCACHE[@]}"} $CXX ${CXXFLAGS:-} -std=c++20 -O2 -g $SAN_FLAGS ${LEAN_FUZZ_CRT_FLAGS[@]+"${LEAN_FUZZ_CRT_FLAGS[@]}"} -I"$L/fuzz/cpp_assert" -I"$sd/include" "${LEAN_FUZZ_INC_FLAGS[@]}" -c "$(lean_fuzz_src "$src")" -o "$w/core$n.o"
    n=$((n + 1))
  done
  "$SECP_LD" -r -o "$w/all.o" "$w"/*.o
  secp_keep "$grp" "$id" "$w/all.o" "$obj"
  rm -rf "$w"
}

fuzz_extra_compile() {
  local sd
  sd=$(secp_dir)
  local fl=()
  mapfile -t fl <<< "$(secp_cflags plain "$sd")"
  lean_fuzz_compile_c "$L/fuzz/secp_lib.c" "$OBJ/secp_lib_global.o" "${SECP_CWARN[@]}" "${fl[@]}"
  local row id grp obj rows
  secp_stamp "$OBJ/.secp_src" "$sd/src" "$sd/include"
  secp_stamp "$OBJ/.core_src" "$S"
  if [ ! -f "$OBJ/.areas" ] || [ "$(cat "$OBJ/.areas")" != "${SECP_AREAS:-}" ]; then
    LEAN_FUZZ_DID_COMPILE=1
    printf '%s' "${SECP_AREAS:-}" > "$OBJ/.areas"
  fi
  rows=$(sed -nE 's/^SECP_AREA\(([A-Za-z0-9_]+), ([a-z0-9_]+)\)$/\1 \2/p' "$L/fuzz/areas.def")
  while read -r row id; do
    secp_selected "$row" || continue
    for grp in plain verify; do
      obj=$OBJ/area_${id}_${grp}.o
      if [ -f "$L/fuzz/$id.c" ]; then
        LEAN_FUZZ_LINK_OBJS+=("$obj")
        if secp_stale "$obj" "$L/fuzz/$id.c"; then
          LEAN_FUZZ_DID_COMPILE=1
          lean_fuzz_spawn secp_build_c_area "$grp" "$id" "$obj"
        fi
      elif [ -f "$L/fuzz/$id.cpp" ]; then
        LEAN_FUZZ_LINK_OBJS+=("$obj")
        if secp_stale "$obj" "$L/fuzz/$id.cpp" "$L/fuzz/$id.srcs" "$L/fuzz/cpp_assert/assert.h" || [ "$OBJ/.core_src" -nt "$obj" ]; then
          LEAN_FUZZ_DID_COMPILE=1
          lean_fuzz_spawn secp_build_cpp_area "$grp" "$id" "$obj"
        fi
      fi
    done
  done <<< "$rows"
}

lean_fuzz_build
