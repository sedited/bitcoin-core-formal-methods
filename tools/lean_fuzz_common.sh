#!/bin/bash

source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
S=$BITCOIN_SRC
B=$BITCOIN_BUILD
COMMON_SH=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/$(basename "${BASH_SOURCE[0]}")
COMMON_H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/lean_fuzz_common.h
FUZZ_BUILD_SCRIPT=$L/fuzz_build.sh
LEAN_DIR=$(cd "$L/../lean" && pwd)

FUZZ_ENV_PREFIX=""
FUZZ_NAME=""
FUZZ_OUT_SUBDIR=""
FUZZ_FFI_NAME=""
FUZZ_LAKE_CMDS=()
FUZZ_COMMON_OBJS=()
FUZZ_IR_OBJS=()
FUZZ_IR_FIND_EXCLUDE=()
FUZZ_CORE_SRCS=()
FUZZ_EXTRA_CFLAGS=()
FUZZ_HARNESS_CFLAGS=()
FUZZ_ALLOW_MULTIDEF=0
FUZZ_CORE_LIB_SET=""
FUZZ_CORE_LIBS=()

LEAN_FUZZ_JOBS=${LEAN_FUZZ_JOBS:-$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
if [ "$LEAN_FUZZ_JOBS" -gt 8 ]; then
  LEAN_FUZZ_JOBS=8
fi
if [ "$LEAN_FUZZ_JOBS" -lt 1 ]; then
  LEAN_FUZZ_JOBS=1
fi
LEAN_FUZZ_ACTIVE=0
LEAN_FUZZ_PIDS=()
LEAN_FUZZ_FAIL=0
LEAN_FUZZ_FORCE_COMPILE=0
LEAN_FUZZ_DID_COMPILE=0
LEAN_FUZZ_CRT_CHECKED=0
LEAN_FUZZ_CRT_FLAGS=()
LEAN_FUZZ_LINK_OBJS=()
LEAN_FUZZ_CCACHE=()
LEAN_FUZZ_INC_FLAGS=()

lean_fuzz_src() {
  if [ -f "$T/$1" ]; then
    echo "$T/$1"
  else
    echo "$S/$1"
  fi
}

lean_fuzz_dep_ir() {
  local pkg="$1" rel mod
  shift
  rel=$(realpath -m --relative-to="$LEAN_DIR/.lake/build/ir" "$ROOT/lean/$pkg/lean/.lake/build/ir")
  for mod in "$@"; do
    FUZZ_IR_OBJS+=("$rel/$mod")
  done
}

lean_fuzz_wait_one() {
  local done_pid="" rc=0 p keep=()
  wait -n -p done_pid "${LEAN_FUZZ_PIDS[@]}" || rc=$?
  for p in "${LEAN_FUZZ_PIDS[@]}"; do
    [ "$p" = "$done_pid" ] || keep+=("$p")
  done
  [ -n "$done_pid" ] || keep=()
  LEAN_FUZZ_PIDS=(${keep[@]+"${keep[@]}"})
  LEAN_FUZZ_ACTIVE=${#LEAN_FUZZ_PIDS[@]}
  return "$rc"
}

lean_fuzz_spawn() {
  if [ "$LEAN_FUZZ_ACTIVE" -ge "$LEAN_FUZZ_JOBS" ]; then
    if ! lean_fuzz_wait_one; then
      LEAN_FUZZ_FAIL=1
    fi
  fi
  if [ "$LEAN_FUZZ_FAIL" -ne 0 ]; then
    return 0
  fi
  "$@" &
  LEAN_FUZZ_PIDS+=("$!")
  LEAN_FUZZ_ACTIVE=${#LEAN_FUZZ_PIDS[@]}
}

lean_fuzz_wait_all() {
  local rc="$LEAN_FUZZ_FAIL"
  while [ "$LEAN_FUZZ_ACTIVE" -gt 0 ]; do
    if ! lean_fuzz_wait_one; then
      rc=1
    fi
  done
  LEAN_FUZZ_FAIL=0
  return "$rc"
}

lean_fuzz_depfile_stale() {
  local obj_file="$1"
  local dep_file="${obj_file}.d"
  [ -f "$dep_file" ] || return 0
  local dep line first=1
  while IFS= read -r line || [ -n "$line" ]; do
    line="${line%\\}"
    if [ "$first" -eq 1 ]; then
      line="${line#*:}"
      first=0
    fi
    for dep in $line; do
      if [ ! -f "$dep" ] || [ "$dep" -nt "$obj_file" ]; then
        return 0
      fi
    done
  done < "$dep_file"
  return 1
}

lean_fuzz_need_compile() {
  local src_file="$1"
  local obj_file="$2"
  if [ "$LEAN_FUZZ_FORCE_COMPILE" -eq 1 ] || [ ! -f "$obj_file" ]; then
    return 0
  fi
  if [ "$src_file" -nt "$obj_file" ] || [ "$FUZZ_BUILD_SCRIPT" -nt "$obj_file" ] || [ "$COMMON_SH" -nt "$obj_file" ] || [ "$COMMON_H" -nt "$obj_file" ]; then
    return 0
  fi
  if lean_fuzz_depfile_stale "$obj_file"; then
    return 0
  fi
  return 1
}

lean_fuzz_detect_crt_inc() {
  if [ "$LEAN_FUZZ_CRT_CHECKED" -eq 1 ]; then
    return 0
  fi
  LEAN_FUZZ_CRT_CHECKED=1
  if printf '\043include <sanitizer/asan_interface.h>\n' | $CXX ${CXXFLAGS:-} -x c++ -E - >/dev/null 2>&1; then
    return 0
  fi
  local cxx_bin cxx_top d
  cxx_bin=$(command -v "$CXX" 2>/dev/null || echo "$CXX")
  cxx_top=$(dirname "$(dirname "$cxx_bin")")
  if [ -f "$cxx_top/nix-support/propagated-target-target-deps" ]; then
    for d in $(cat "$cxx_top/nix-support/propagated-target-target-deps"); do
      if [ -d "$d/include" ]; then
        LEAN_FUZZ_CRT_FLAGS+=(-isystem "$d/include")
      fi
    done
    if printf '\043include <sanitizer/asan_interface.h>\n' | $CXX ${CXXFLAGS:-} ${LEAN_FUZZ_CRT_FLAGS[@]+"${LEAN_FUZZ_CRT_FLAGS[@]}"} -x c++ -E - >/dev/null 2>&1; then
      return 0
    fi
  fi
  for d in /nix/store/*compiler-rt*-dev/include; do
    if [ -f "$d/sanitizer/asan_interface.h" ]; then
      LEAN_FUZZ_CRT_FLAGS+=(-isystem "$d")
      return 0
    fi
  done
}

lean_fuzz_compile_c() {
  local src_file="$1"
  local obj_file="$2"
  shift 2
  LEAN_FUZZ_LINK_OBJS+=("$obj_file")
  if lean_fuzz_need_compile "$src_file" "$obj_file"; then
    LEAN_FUZZ_DID_COMPILE=1
    lean_fuzz_spawn ${LEAN_FUZZ_CCACHE[@]+"${LEAN_FUZZ_CCACHE[@]}"} $CC -O2 -g $SAN_FLAGS -MMD -MF "${obj_file}.d" -MT "$obj_file" "$@" -c "$src_file" -o "$obj_file"
  fi
}

lean_fuzz_compile_cpp() {
  local src_file="$1"
  local obj_file="$2"
  shift 2
  LEAN_FUZZ_LINK_OBJS+=("$obj_file")
  if lean_fuzz_need_compile "$src_file" "$obj_file"; then
    lean_fuzz_detect_crt_inc
    LEAN_FUZZ_DID_COMPILE=1
    lean_fuzz_spawn ${LEAN_FUZZ_CCACHE[@]+"${LEAN_FUZZ_CCACHE[@]}"} $CXX ${CXXFLAGS:-} -std=c++20 -O2 -g $SAN_FLAGS -MMD -MF "${obj_file}.d" -MT "$obj_file" ${LEAN_FUZZ_CRT_FLAGS[@]+"${LEAN_FUZZ_CRT_FLAGS[@]}"} "${LEAN_FUZZ_INC_FLAGS[@]}" ${FUZZ_EXTRA_CFLAGS[@]+"${FUZZ_EXTRA_CFLAGS[@]}"} "$@" -c "$src_file" -o "$obj_file"
  fi
}

lean_fuzz_build() {
  local out_var="${FUZZ_ENV_PREFIX}_FUZZ_OUT"
  local tree_var="${FUZZ_ENV_PREFIX}_TREE"
  local skip_var="${FUZZ_ENV_PREFIX}_SKIP_LEAN"
  local san_var="${FUZZ_ENV_PREFIX}_SAN_FLAGS"
  local default_tree=$S
  local default_san="-fsanitize=fuzzer,address,undefined,signed-integer-overflow,shift,bounds -fno-sanitize-recover=all -fno-omit-frame-pointer"

  O=${!out_var:-$ROOT/out/${FUZZ_OUT_SUBDIR:-$FUZZ_NAME}}
  T=${!tree_var:-$default_tree}
  SKIP_LEAN=${!skip_var:-}
  SAN_FLAGS=${!san_var:-$default_san}
  CC=${CC:-clang}
  CXX=${CXX:-clang++}

  LEAN_FUZZ_CCACHE=()
  if command -v ccache >/dev/null 2>&1 && [ "${NO_CCACHE:-0}" != "1" ]; then
    case "$CXX" in
      ccache\ *|*/ccache\ *) ;;
      *) LEAN_FUZZ_CCACHE=(ccache) ;;
    esac
  fi

  local ld_extra=()
  if command -v ld.lld >/dev/null 2>&1 && [ "${NO_LLD:-0}" != "1" ]; then
    ld_extra+=(-fuse-ld=lld)
    local cxx_bin cxx_top f tok dir libc_dir
    cxx_bin=$(command -v "$CXX" 2>/dev/null || echo "$CXX")
    cxx_top=$(dirname "$(dirname "$cxx_bin")")
    if [ -f "$cxx_top/nix-support/dynamic-linker" ]; then
      if [ -f "$cxx_top/nix-support/orig-libc" ]; then
        libc_dir=$(cat "$cxx_top/nix-support/orig-libc")
        if [ -d "$libc_dir/lib" ]; then
          ld_extra+=(-Wl,-rpath,"$libc_dir/lib")
        fi
      fi
      for f in cc-ldflags libcxx-ldflags libc-ldflags; do
        if [ -f "$cxx_top/nix-support/$f" ]; then
          for tok in $(cat "$cxx_top/nix-support/$f"); do
            case "$tok" in
              -L*)
                dir="${tok:2}"
                if [ -d "$dir" ]; then
                  ld_extra+=(-Wl,-rpath,"$dir")
                fi
                ;;
            esac
          done
        fi
      done
    fi
  fi
  if [ "$FUZZ_ALLOW_MULTIDEF" -eq 1 ]; then
    ld_extra+=(-Wl,--allow-multiple-definition)
  fi

  if [ -z "$SKIP_LEAN" ]; then
    local cmd
    for cmd in ${FUZZ_LAKE_CMDS[@]+"${FUZZ_LAKE_CMDS[@]}"}; do
      (cd "$LEAN_DIR" && $cmd)
    done
  fi

  LP=$(cd "$LEAN_DIR" && lean --print-prefix)
  IR=$LEAN_DIR/.lake/build/ir
  COMMON_IR=$LEAN_DIR/../../common/.lake/build/ir

  LEAN_FUZZ_INC_FLAGS=(-I"$T" -I"$S" -I"$B/src" -I"$S/secp256k1/include" -I"$LP/include" -I"$ROOT/tools")

  OBJ=$O/fuzz-objs
  mkdir -p "$O" "$OBJ"

  local core_rev core_dirty
  core_rev=$(git -C "$BITCOIN_CORE" rev-parse HEAD 2>/dev/null || echo unknown)
  core_dirty=$(git -C "$BITCOIN_CORE" status --porcelain -- src 2>/dev/null | sha256sum | cut -d' ' -f1)
  local flags_stamp="$CC|$CXX|${CXXFLAGS:-}|$SAN_FLAGS|${FUZZ_EXTRA_CFLAGS[*]:-}|${FUZZ_HARNESS_CFLAGS[*]:-}|$T|$S|$B|$LP|$core_rev|$core_dirty"
  LEAN_FUZZ_FORCE_COMPILE=0
  if [ "$T" != "$default_tree" ]; then
    LEAN_FUZZ_FORCE_COMPILE=1
  elif [ ! -f "$OBJ/.flags" ] || [ "$(cat "$OBJ/.flags")" != "$flags_stamp" ]; then
    LEAN_FUZZ_FORCE_COMPILE=1
  fi

  local ffi_objs=()
  local item matches m
  if [ -n "${FUZZ_IR_FIND_EXCLUDE[*]:-}" ]; then
    local find_args=("$IR" -name '*.c.o.export')
    local pat
    for pat in "${FUZZ_IR_FIND_EXCLUDE[@]}"; do
      find_args+=(! -name "$pat")
    done
    while IFS= read -r m; do
      [ -n "$m" ] && ffi_objs+=("$m")
    done < <(find "${find_args[@]}" | sort)
  fi
  for item in ${FUZZ_COMMON_OBJS[@]+"${FUZZ_COMMON_OBJS[@]}"}; do
    ffi_objs+=("$COMMON_IR/$item.c.o.export")
  done
  for item in ${FUZZ_IR_OBJS[@]+"${FUZZ_IR_OBJS[@]}"}; do
    case "$item" in
      *\**)
        matches=$(shopt -s nullglob; printf '%s\n' "$IR"/$item.c.o.export | sort)
        if [ -z "$matches" ]; then
          echo "missing Lean IR objects matching $IR/$item.c.o.export" >&2
          return 1
        fi
        while IFS= read -r m; do
          [ -n "$m" ] && ffi_objs+=("$m")
        done <<< "$matches"
        ;;
      *)
        ffi_objs+=("$IR/$item.c.o.export")
        ;;
    esac
  done

  local ffi_lib="$OBJ/lib${FUZZ_FFI_NAME:-$FUZZ_NAME}_ffi.a"
  local ffi_manifest="${ffi_objs[*]}"
  local need_ar=0
  if [ ! -f "$ffi_lib" ] || [ ! -f "$OBJ/.ffi_list" ] || [ "$(cat "$OBJ/.ffi_list")" != "$ffi_manifest" ]; then
    need_ar=1
  elif [ "$FUZZ_BUILD_SCRIPT" -nt "$ffi_lib" ] || [ "$COMMON_SH" -nt "$ffi_lib" ]; then
    need_ar=1
  else
    for m in "${ffi_objs[@]}"; do
      if [ "$m" -nt "$ffi_lib" ]; then
        need_ar=1
        break
      fi
    done
  fi
  if [ "$need_ar" -eq 1 ]; then
    rm -f "$ffi_lib"
    ar rcs "$ffi_lib" "${ffi_objs[@]}"
    printf '%s' "$ffi_manifest" > "$OBJ/.ffi_list"
  fi

  LEAN_FUZZ_LINK_OBJS=()
  LEAN_FUZZ_DID_COMPILE=0
  local f oname
  for f in ${FUZZ_CORE_SRCS[@]+"${FUZZ_CORE_SRCS[@]}"}; do
    oname="${f//\//_}.o"
    lean_fuzz_compile_cpp "$(lean_fuzz_src "$f")" "$OBJ/$oname"
  done
  local hdep
  for hdep in ${FUZZ_HARNESS_DEPS[@]+"${FUZZ_HARNESS_DEPS[@]}"}; do
    if [ "$hdep" -nt "$OBJ/fuzz_lean.o" ]; then
      rm -f "$OBJ/fuzz_lean.o"
    fi
  done
  lean_fuzz_compile_cpp "$L/fuzz_lean.cpp" "$OBJ/fuzz_lean.o" ${FUZZ_HARNESS_CFLAGS[@]+"${FUZZ_HARNESS_CFLAGS[@]}"}
  if declare -F fuzz_extra_compile >/dev/null 2>&1; then
    fuzz_extra_compile
  fi
  lean_fuzz_wait_all
  printf '%s' "$flags_stamp" > "$OBJ/.flags"

  local preset_libs=()
  case "${FUZZ_CORE_LIB_SET:-}" in
    "") ;;
    crypto)
      preset_libs=(lib/libbitcoin_crypto.a lib/libbitcoin_util.a)
      ;;
    util)
      preset_libs=(lib/libbitcoin_common.a lib/libbitcoin_crypto.a lib/libbitcoin_util.a lib/libbitcoin_clientversion.a)
      ;;
    common)
      preset_libs=(lib/libbitcoin_common.a lib/libbitcoin_consensus.a lib/libbitcoin_crypto.a lib/libbitcoin_util.a lib/libbitcoin_clientversion.a src/secp256k1/lib/libsecp256k1.a)
      ;;
    node)
      preset_libs=(lib/libbitcoin_node.a lib/libbitcoin_common.a lib/libbitcoin_consensus.a lib/libbitcoin_crypto.a lib/libbitcoin_util.a lib/libbitcoin_clientversion.a src/univalue/libunivalue.a src/secp256k1/lib/libsecp256k1.a)
      ;;
    node_full)
      preset_libs=(lib/libbitcoin_node.a lib/libbitcoin_common.a lib/libbitcoin_consensus.a lib/libbitcoin_crypto.a lib/libbitcoin_util.a lib/libbitcoin_clientversion.a src/univalue/libunivalue.a src/secp256k1/lib/libsecp256k1.a src/libminisketch.a src/libleveldb.a src/libcrc32c.a)
      ;;
    *)
      echo "unknown FUZZ_CORE_LIB_SET: $FUZZ_CORE_LIB_SET" >&2
      return 1
      ;;
  esac

  local core_lib_paths=()
  local lib
  for lib in ${preset_libs[@]+"${preset_libs[@]}"} ${FUZZ_CORE_LIBS[@]+"${FUZZ_CORE_LIBS[@]}"}; do
    core_lib_paths+=("$B/$lib")
  done

  local out_bin="$O/${FUZZ_NAME}_fuzz_lean"
  local link_stamp="$CXX|${CXXFLAGS:-}|$SAN_FLAGS|${ld_extra[*]:-}|${EXTRA_LDFLAGS:-}|${core_lib_paths[*]:-}|$LP"
  local need_link=0
  if [ ! -f "$out_bin" ] || [ "$LEAN_FUZZ_DID_COMPILE" -eq 1 ] || [ "$need_ar" -eq 1 ]; then
    need_link=1
  elif [ ! -f "$OBJ/.linkflags" ] || [ "$(cat "$OBJ/.linkflags")" != "$link_stamp" ]; then
    need_link=1
  elif [ "$FUZZ_BUILD_SCRIPT" -nt "$out_bin" ] || [ "$COMMON_SH" -nt "$out_bin" ] || [ "$ffi_lib" -nt "$out_bin" ]; then
    need_link=1
  else
    for m in "${LEAN_FUZZ_LINK_OBJS[@]}" "${core_lib_paths[@]}"; do
      if [ "$m" -nt "$out_bin" ]; then
        need_link=1
        break
      fi
    done
  fi

  if [ "$need_link" -eq 1 ]; then
    $CXX ${CXXFLAGS:-} -O2 -g $SAN_FLAGS \
      ${ld_extra[@]+"${ld_extra[@]}"} \
      "${LEAN_FUZZ_LINK_OBJS[@]}" \
      "$ffi_lib" \
      -Wl,--start-group \
      "${core_lib_paths[@]}" \
      -Wl,--end-group \
      -Wl,--no-as-needed -lgcc_s -Wl,--as-needed \
      -L"$LP/lib/lean" -Wl,-rpath,"$LP/lib/lean" \
      ${EXTRA_LDFLAGS:-} \
      -lInit_shared -lleanshared -lpthread -ldl -lm \
      -o "$out_bin.tmp.$$"
    mv -f "$out_bin.tmp.$$" "$out_bin"
    printf '%s' "$link_stamp" > "$OBJ/.linkflags"
  fi
  echo "$out_bin"
}
