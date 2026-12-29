#!/usr/bin/env bash

TLAC_COMMON_SH=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/$(basename "${BASH_SOURCE[0]}")
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)

TLAC_JOBS=${TLAC_JOBS:-$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
if [ "$TLAC_JOBS" -gt 8 ]; then
  TLAC_JOBS=8
fi
if [ "$TLAC_JOBS" -lt 1 ]; then
  TLAC_JOBS=1
fi

TLAC_ACTIVE=0
TLAC_PIDS=()
TLAC_FAIL=0
TLAC_FORCE_COMPILE=0
TLAC_DID_COMPILE=0
TLAC_CCACHE=()
TLAC_LD_EXTRA=()

tlac_fuzz_wait_one() {
  local done_pid="" rc=0 p keep=()
  wait -n -p done_pid "${TLAC_PIDS[@]}" || rc=$?
  for p in "${TLAC_PIDS[@]}"; do
    [ "$p" = "$done_pid" ] || keep+=("$p")
  done
  [ -n "$done_pid" ] || keep=()
  TLAC_PIDS=(${keep[@]+"${keep[@]}"})
  TLAC_ACTIVE=${#TLAC_PIDS[@]}
  return "$rc"
}

tlac_fuzz_spawn() {
  if [ "$TLAC_ACTIVE" -ge "$TLAC_JOBS" ]; then
    if ! tlac_fuzz_wait_one; then
      TLAC_FAIL=1
    fi
  fi
  if [ "$TLAC_FAIL" -ne 0 ]; then
    return 0
  fi
  "$@" &
  TLAC_PIDS+=("$!")
  TLAC_ACTIVE=${#TLAC_PIDS[@]}
}

tlac_fuzz_wait_all() {
  local rc="$TLAC_FAIL"
  while [ "$TLAC_ACTIVE" -gt 0 ]; do
    if ! tlac_fuzz_wait_one; then
      rc=1
    fi
  done
  TLAC_FAIL=0
  return "$rc"
}

tlac_src() {
  if [ -f "$T/$1" ]; then
    printf '%s\n' "$T/$1"
  else
    printf '%s\n' "$S/$1"
  fi
}

tlac_run_cfgs() {
  [ -n "${LINK_CFGS_READY:-}" ] || python3 -I "$L/../cfgs.py" "$@" > /dev/null
}

tlac_write_if_changed() {
  local dest="$1"
  local tmp="${2:-}"
  mkdir -p "$(dirname "$dest")"
  if [ -z "$tmp" ]; then
    tmp="$dest.tmp.$$"
    cat > "$tmp"
  fi
  if [ -f "$dest" ] && cmp -s "$tmp" "$dest"; then
    rm -f "$tmp"
  else
    mv -f "$tmp" "$dest"
  fi
}

tlac_fuzz_init() {
  B=${BITCOIN_BUILD:?set BITCOIN_BUILD to a configured Bitcoin Core build tree with tests}
  S=${BITCOIN_SRC:?set BITCOIN_SRC to the matching src directory}
  if [ -z "${L:-}" ]; then
    L=$(cd "$(dirname "${BASH_SOURCE[1]}")" && pwd)
  fi
  TLAC_BUILD_SCRIPT=$(cd "$(dirname "${BASH_SOURCE[1]}")" && pwd)/$(basename "${BASH_SOURCE[1]}")
  UPPER=$(printf '%s' "$TLAC_NAME" | tr '[:lower:]' '[:upper:]')
  PREFIX=${TLAC_PREFIX:-$UPPER}
  CXX=${CXX:-clang++}
  CC=${CC:-clang}
  FUZZ_MODE=${TLAC_FUZZ_MODE:-san}

  local out_p="${PREFIX}_FUZZ_OUT"
  local out_u="${UPPER}_FUZZ_OUT"
  O="${TLAC_FUZZ_OUT:-${!out_p:-${!out_u:-$ROOT/out/$TLAC_NAME}}}"

  local tree_p="${PREFIX}_TREE"
  local tree_u="${UPPER}_TREE"
  T="${!tree_p:-${!tree_u:-${CORE_TREE:-$S}}}"

  local cfg_u="${UPPER}_CFG"
  local cfg_p="${PREFIX}_CFG"
  local def_cfg="$TLAC_DEFAULT_CFG"
  if [ "$FUZZ_MODE" = bfs ] && [ -n "${TLAC_BFS_DEFAULT_CFG:-}" ]; then
    def_cfg="$TLAC_BFS_DEFAULT_CFG"
  fi
  CFG="${!cfg_u:-${!cfg_p:-${TLAC_CFG:-${TLAC_BFS_CFG:-$def_cfg}}}}"

  BIN_TAG="_$CFG"
  SPEC_DIR="$L/../specs"
  SPEC_MOD="MC_$CFG"
  CFG_NAME="$CFG"
  HARNESS_SRC="$L/fuzz_tlac.cpp"
  OBJ=""
  BIN=""

  local main_def="${TLAC_MAIN_DEFINE:--DTLAC_STANDALONE_MAIN=1}"
  if [ "$FUZZ_MODE" = cov ]; then
    SAN_FLAGS="-fsanitize=fuzzer -fprofile-instr-generate -fcoverage-mapping -mllvm -runtime-counter-relocation"
    TLAC_CF="-O2 -g"
    MODE_DEFS=""
  elif [ "$FUZZ_MODE" = bfs ]; then
    SAN_FLAGS=""
    TLAC_CF="-O3"
    MODE_DEFS="$main_def"
  else
    SAN_FLAGS="-fsanitize=fuzzer,address,undefined,signed-integer-overflow,shift,bounds -fno-sanitize-recover=all -fno-omit-frame-pointer"
    TLAC_CF="-fsanitize=address,undefined -fno-sanitize-recover=all -O2 -g"
    MODE_DEFS=""
  fi

  TLAC_CCACHE=()
  if command -v ccache >/dev/null 2>&1 && [ "${CCACHE_DISABLE:-0}" != "1" ] && [ "${NO_CCACHE:-0}" != "1" ] && [ "${TLAC_NO_CCACHE:-0}" != "1" ]; then
    case "$CXX" in
      ccache\ *|*/ccache\ *|*cxx-wrap) ;;
      *) TLAC_CCACHE=(ccache) ;;
    esac
  fi

  TLAC_EAGER_FCN=""
  TLAC_SAN_EXTRA_SRCS=()
  TLAC_EXTRA_SRCS=()
  TLAC_EXTRA_SRCS_SKIP=()
  TLAC_EXTRA_SRCS_ONLY=()
  TLAC_EXTRA_SRCS_ENV_VARS=()
  TLAC_CUSTOM_SRCS=()
  TLAC_CUSTOM_DEPS=()
  TLAC_NO_DEFAULT_CFLAGS=0
  TLAC_CFLAGS=()
  TLAC_EXTRA_SRC_CFLAGS=()
  TLAC_HARNESS_CFLAGS=()
  TLAC_HARNESS_DEPS=()
  TLAC_WRAP_FLAGS=()
  TLAC_ALLOW_MULTIDEF=0
  TLAC_CORE_LIBS=()
  TLAC_SYS_LIBS=(-pthread)

  mkdir -p "$O"
}

tlac_use_node_libs() {
  local with_test_util=1
  local -a extra=()
  local arg
  for arg in "$@"; do
    case "$arg" in
      --no-test-util) with_test_util=0 ;;
      --test-util) with_test_util=1 ;;
      *) extra+=("$arg") ;;
    esac
  done
  TLAC_CORE_LIBS=(${extra[@]+"${extra[@]}"})
  if [ "$with_test_util" -eq 1 ]; then
    TLAC_CORE_LIBS+=(lib/libtest_util.a)
  fi
  TLAC_CORE_LIBS+=(
    lib/libbitcoin_node.a
    lib/libbitcoin_common.a
    lib/libbitcoin_consensus.a
    src/libminisketch.a
    src/libleveldb.a
    src/libcrc32c.a
    lib/libbitcoin_util.a
    lib/libbitcoin_crypto.a
    lib/libbitcoin_clientversion.a
    src/secp256k1/lib/libsecp256k1.a
    src/univalue/libunivalue.a
  )
}

tlac_ensure_wallet_lib() {
  local sqlite_cflags_str sqlite_libs_str
  sqlite_cflags_str=$(pkg-config --cflags sqlite3 2>/dev/null || true)
  sqlite_libs_str=$(pkg-config --libs sqlite3 2>/dev/null || echo "-lsqlite3")
  SQLITE_CFLAGS=()
  SQLITE_LIBS=()
  [ -n "$sqlite_cflags_str" ] && read -ra SQLITE_CFLAGS <<< "$sqlite_cflags_str"
  [ -n "$sqlite_libs_str" ] && read -ra SQLITE_LIBS <<< "$sqlite_libs_str"

  TLAC_CFLAGS+=(-DENABLE_WALLET=1 ${SQLITE_CFLAGS[@]+"${SQLITE_CFLAGS[@]}"})
  TLAC_ALLOW_MULTIDEF=1
  TLAC_SYS_LIBS=(${SQLITE_LIBS[@]+"${SQLITE_LIBS[@]}"} ${TLAC_SYS_LIBS[@]+"${TLAC_SYS_LIBS[@]}"})

  WALLET_LIB="$B/lib/libbitcoin_wallet.a"
  if [ -f "$WALLET_LIB" ]; then
    return 0
  fi

  local -a wallet_base_f=(
    -O2 -g -std=c++20 -DENABLE_WALLET=1
    -DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION
    -DBOOST_NO_CXX98_FUNCTION_BASE
    -DENABLE_EMBEDDED_ASMAP=1
    ${SQLITE_CFLAGS[@]+"${SQLITE_CFLAGS[@]}"}
    "-I$T" "-I$B/src" "-I$S"
    "-I$S/univalue/include" "-I$S/leveldb/include"
    "-I$S/minisketch/include" "-I$S/secp256k1/include"
  )
  local -a wallet_srcs=(
    wallet/coincontrol.cpp
    wallet/coinselection.cpp
    wallet/context.cpp
    wallet/crypter.cpp
    wallet/db.cpp
    wallet/dump.cpp
    wallet/export.cpp
    wallet/external_signer_scriptpubkeyman.cpp
    wallet/feebumper.cpp
    wallet/fees.cpp
    wallet/imports.cpp
    wallet/interfaces.cpp
    wallet/legacybdb.cpp
    wallet/load.cpp
    wallet/migration.cpp
    wallet/receive.cpp
    wallet/rpc/addresses.cpp
    wallet/rpc/backup.cpp
    wallet/rpc/coins.cpp
    wallet/rpc/encrypt.cpp
    wallet/rpc/signmessage.cpp
    wallet/rpc/spend.cpp
    wallet/rpc/transactions.cpp
    wallet/rpc/util.cpp
    wallet/rpc/wallet.cpp
    wallet/scan.cpp
    wallet/scriptpubkeyman.cpp
    wallet/spend.cpp
    wallet/sqlite.cpp
    wallet/transaction.cpp
    wallet/wallet.cpp
    wallet/walletdb.cpp
    wallet/walletutil.cpp
  )

  local cache_dir lock_file cxx_real cxx_ver core_rev core_dirty wallet_stamp wallet_key
  local -a wallet_cxx_compile_flags=()
  local fl
  for fl in ${CXXFLAGS:-}; do
    case "$fl" in
      -L*|-Wl,*|-fuse-ld=*|-Wno-unused-command-line-argument) ;;
      *) wallet_cxx_compile_flags+=("$fl") ;;
    esac
  done
  cxx_real=$(command -v "$CXX" 2>/dev/null || echo "$CXX")
  cxx_ver=$($CXX --version 2>/dev/null | head -n 1 || true)
  if [ "$T" != "$S" ]; then
    cache_dir="$O"
    local tree_sig
    tree_sig=$(find "$T" -type f -exec stat -c '%n:%s:%Y' {} + 2>/dev/null | LC_ALL=C sort | sha256sum | cut -c1-16)
    wallet_stamp="$CXX|$cxx_real|$cxx_ver|${wallet_cxx_compile_flags[*]:-}|${wallet_base_f[*]}|$tree_sig|${wallet_srcs[*]}"
    wallet_key=$(printf '%s' "$wallet_stamp" | sha256sum | cut -c1-16)
    WALLET_LIB="$cache_dir/libbitcoin_wallet_${wallet_key}.a"
    lock_file="$cache_dir/wallet_lib_${wallet_key}.lock"
  else
    cache_dir="${TLAC_WALLET_LIB_CACHE:-$ROOT/out/_wallet_lib}"
    mkdir -p "$cache_dir"
    core_rev=$(git -C "$S" rev-parse HEAD 2>/dev/null || echo "unknown")
    core_dirty=$(git -C "$S" diff HEAD 2>/dev/null | sha256sum | cut -c1-16)
    wallet_stamp="$CXX|$cxx_real|$cxx_ver|${wallet_cxx_compile_flags[*]:-}|${wallet_base_f[*]}|$core_rev|$core_dirty|${wallet_srcs[*]}"
    wallet_key=$(printf '%s' "$wallet_stamp" | sha256sum | cut -c1-16)
    WALLET_LIB="$cache_dir/libbitcoin_wallet_${wallet_key}.a"
    lock_file="$cache_dir/wallet_lib_${wallet_key}.lock"
  fi

  if [ -f "$WALLET_LIB" ]; then
    return 0
  fi

  (
    flock -x 9
    if [ ! -f "$WALLET_LIB" ]; then
      if [ -n "${TLAC_BUILD_JOBS:-}" ] && [ "$TLAC_BUILD_JOBS" -lt "$TLAC_JOBS" ]; then
        TLAC_JOBS="$TLAC_BUILD_JOBS"
      fi
      local wobj="$cache_dir/wallet_lib_objs_${BASHPID}"
      local wtmp="$WALLET_LIB.tmp.${BASHPID}"
      rm -rf "$wobj"
      mkdir -p "$wobj"
      trap "rm -rf $(printf '%q' "$wobj") $(printf '%q' "$wtmp")" EXIT
      local -a wobjs=()
      TLAC_ACTIVE=0
      TLAC_PIDS=()
      TLAC_FAIL=0
      local wf wo
      for wf in "${wallet_srcs[@]}"; do
        wo="$wobj/${wf//\//_}.o"
        tlac_fuzz_spawn tlac_compile_job "$(tlac_src "$wf")" "$wo" "${wallet_base_f[@]}"
        wobjs+=("$wo")
      done
      tlac_fuzz_wait_all
      ar rcs "$wtmp" "${wobjs[@]}"
      mv -f "$wtmp" "$WALLET_LIB"
      rm -rf "$wobj"
    fi
  ) 9>"$lock_file"
}

tlac_init_obj() {
  if [ "$FUZZ_MODE" = cov ]; then
    BIN="$O/${TLAC_NAME}_fuzz_tlac${BIN_TAG}_cov"
  elif [ "$FUZZ_MODE" = bfs ]; then
    BIN="$O/${TLAC_NAME}_bfs_tlac${BIN_TAG}"
  else
    BIN="$O/${TLAC_NAME}_fuzz_tlac${BIN_TAG}"
  fi
  OBJ="$O/obj_${FUZZ_MODE}${BIN_TAG}"
  mkdir -p "$OBJ"
  trap 'rm -f "${BIN:-}.tmp.$$"' EXIT
}

tlac_depfile_stale() {
  local obj_file="$1"
  local dep_file="${obj_file}.d"
  [ -f "$dep_file" ] || return 0
  local line tok first=1
  while IFS= read -r line || [ -n "$line" ]; do
    line="${line%\\}"
    if [ "$first" -eq 1 ]; then
      first=0
      case "$line" in
        *": "*) line="${line#*: }" ;;
        *":") line="" ;;
      esac
    fi
    for tok in $line; do
      [ -n "$tok" ] || continue
      if [ ! -e "$tok" ] || [ "$tok" -nt "$obj_file" ]; then
        return 0
      fi
    done
  done < "$dep_file"
  return 1
}

tlac_need_compile() {
  local src_file="$1"
  local obj_file="$2"
  shift 2
  if [ "$TLAC_FORCE_COMPILE" -eq 1 ] || [ ! -f "$obj_file" ]; then
    return 0
  fi
  if [ "$src_file" -nt "$obj_file" ] || [ "$TLAC_BUILD_SCRIPT" -nt "$obj_file" ] || [ "$TLAC_COMMON_SH" -nt "$obj_file" ]; then
    return 0
  fi
  local dep
  for dep in "$@"; do
    if [ -f "$dep" ] && [ "$dep" -nt "$obj_file" ]; then
      return 0
    fi
  done
  if tlac_depfile_stale "$obj_file"; then
    return 0
  fi
  return 1
}

tlac_compile_job() {
  local src_file="$1"
  local obj_file="$2"
  shift 2
  local tmp_obj="$obj_file.tmp.$BASHPID"
  local dep_file="${obj_file}.d"
  local tmp_dep="${dep_file}.tmp.$BASHPID"
  if ${TLAC_CCACHE[@]+"${TLAC_CCACHE[@]}"} $CXX ${CXXFLAGS:-} "$@" -MMD -MF "$tmp_dep" -MT "$obj_file" -c "$src_file" -o "$tmp_obj"; then
    mv -f "$tmp_obj" "$obj_file"
    if [ -f "$tmp_dep" ]; then
      mv -f "$tmp_dep" "$dep_file"
    else
      rm -f "$dep_file"
    fi
  else
    local rc=$?
    rm -f "$tmp_obj" "$tmp_dep"
    return "$rc"
  fi
}

tlac_detect_lld() {
  TLAC_LD_EXTRA=()
  if [ "${NO_LLD:-0}" = "1" ]; then
    return 0
  fi
  case " ${CXXFLAGS:-} ${LDFLAGS:-} " in
    *" -fuse-ld="*) return 0 ;;
  esac
  if ! command -v ld.lld >/dev/null 2>&1; then
    return 0
  fi

  local probe_file="$O/.lld_probe"
  local lld_ok=""
  if [ -f "$probe_file" ]; then
    local cached
    cached=$(cat "$probe_file" 2>/dev/null || true)
    if [ "$cached" = "$CXX|1" ]; then
      lld_ok=1
    elif [ "$cached" = "$CXX|0" ]; then
      lld_ok=0
    fi
  fi
  if [ -z "$lld_ok" ]; then
    local test_bin="$O/.lld_test.$$"
    if printf 'int main(){return 0;}\n' | $CXX ${CXXFLAGS:-} ${LDFLAGS:-} -x c++ - -fuse-ld=lld -o "$test_bin" >/dev/null 2>&1; then
      lld_ok=1
    else
      lld_ok=0
    fi
    rm -f "$test_bin"
    printf '%s|%s' "$CXX" "$lld_ok" > "$probe_file.tmp.$$" && mv -f "$probe_file.tmp.$$" "$probe_file"
  fi
  if [ "$lld_ok" != "1" ]; then
    return 0
  fi

  TLAC_LD_EXTRA=(-fuse-ld=lld)
  local cxx_bin cxx_top f tok dir libc_dir
  cxx_bin=$(command -v "$CXX" 2>/dev/null || echo "$CXX")
  cxx_top=$(dirname "$(dirname "$cxx_bin")")
  if [ -f "$cxx_top/nix-support/dynamic-linker" ]; then
    local -A seen_rpath=()
    if [ -f "$cxx_top/nix-support/orig-libc" ]; then
      libc_dir=$(cat "$cxx_top/nix-support/orig-libc")
      if [ -d "$libc_dir/lib" ] && [ -z "${seen_rpath[$libc_dir/lib]:-}" ]; then
        seen_rpath[$libc_dir/lib]=1
        TLAC_LD_EXTRA+=(-Wl,-rpath,"$libc_dir/lib")
      fi
    fi
    for f in cc-ldflags libcxx-ldflags libc-ldflags; do
      if [ -f "$cxx_top/nix-support/$f" ]; then
        for tok in $(cat "$cxx_top/nix-support/$f"); do
          case "$tok" in
            -L*)
              dir="${tok:2}"
              if [ -d "$dir" ] && [ -z "${seen_rpath[$dir]:-}" ]; then
                seen_rpath[$dir]=1
                TLAC_LD_EXTRA+=(-Wl,-rpath,"$dir")
              fi
              ;;
          esac
        done
      fi
    done
    for tok in ${NIX_LDFLAGS:-}; do
      case "$tok" in
        -L*)
          dir="${tok:2}"
          if [ -d "$dir" ] && [ -z "${seen_rpath[$dir]:-}" ]; then
            seen_rpath[$dir]=1
            TLAC_LD_EXTRA+=(-Wl,-rpath,"$dir")
          fi
          ;;
      esac
    done
  fi
}

tlac_fuzz_build() {
  if [ -z "${OBJ:-}" ] || [ -z "${BIN:-}" ]; then
    tlac_init_obj
  fi

  local tlac_tla_out="${TLAC_FUZZ_TLA_OUT:-$O/tlac_out_${FUZZ_MODE}}"
  local tlac_out=""
  local -a tlac_env=(
    "TLA_OUT=$tlac_tla_out"
    "TLAC_FUZZ_LIB=1"
    "TLAC_FUZZ_CFLAGS=$TLAC_CF"
    "CC=$CC"
  )
  if [ -n "${TLAC_EAGER_FCN:-}" ]; then
    tlac_env+=("TLAC_EAGER_FCN=$TLAC_EAGER_FCN")
  fi
  if ! tlac_out=$(env "${tlac_env[@]}" "$ROOT/tools/tlac/tlac.sh" "$SPEC_DIR" "$SPEC_MOD" "$CFG_NAME"); then
    [ -n "$tlac_out" ] && printf '%s\n' "$tlac_out" >&2
    return 1
  fi
  printf '%s\n' "$tlac_out"
  local tlac_lib
  tlac_lib=$(printf '%s\n' "$tlac_out" | awk -F ' \\| ' '/\| fuzz-lib \|/ {print $3; exit}')
  if [ -n "$tlac_lib" ] && [ -f "$tlac_lib" ]; then
    TLAC_DIR=$(dirname "$tlac_lib")
  else
    TLAC_DIR=$(find "$tlac_tla_out/tlac" -type d -name "$CFG_NAME" | head -1)
  fi

  local -a extra_srcs=()
  local -A seen_src=()
  local ef
  for ef in ${TLAC_EXTRA_SRCS[@]+"${TLAC_EXTRA_SRCS[@]}"}; do
    if [ -n "$ef" ] && [ -z "${seen_src[$ef]:-}" ]; then
      seen_src[$ef]=1
      extra_srcs+=("$ef")
    fi
  done
  if [ "$FUZZ_MODE" != bfs ]; then
    for ef in ${TLAC_SAN_EXTRA_SRCS[@]+"${TLAC_SAN_EXTRA_SRCS[@]}"}; do
      if [ -n "$ef" ] && [ -z "${seen_src[$ef]:-}" ]; then
        seen_src[$ef]=1
        extra_srcs+=("$ef")
      fi
    done
  fi

  local -a env_var_names=("${PREFIX}_EXTRA_SRCS")
  if [ "$UPPER" != "$PREFIX" ]; then
    env_var_names+=("${UPPER}_EXTRA_SRCS")
  fi
  for ef in ${TLAC_EXTRA_SRCS_ENV_VARS[@]+"${TLAC_EXTRA_SRCS_ENV_VARS[@]}"}; do
    env_var_names+=("$ef")
  done
  env_var_names+=("TLAC_FUZZ_EXTRA_SRCS")

  local vn raw_env skip_it allow_it cand
  for vn in "${env_var_names[@]}"; do
    raw_env="${!vn:-}"
    [ -n "$raw_env" ] || continue
    for ef in $raw_env; do
      if [ ${#TLAC_EXTRA_SRCS_ONLY[@]} -gt 0 ]; then
        allow_it=0
        for cand in "${TLAC_EXTRA_SRCS_ONLY[@]}"; do
          [ "$cand" = "$ef" ] && { allow_it=1; break; }
        done
        [ "$allow_it" -eq 1 ] || continue
      fi
      skip_it=0
      for cand in ${TLAC_EXTRA_SRCS_SKIP[@]+"${TLAC_EXTRA_SRCS_SKIP[@]}"}; do
        [ "$cand" = "$ef" ] && { skip_it=1; break; }
      done
      [ "$skip_it" -eq 0 ] || continue
      if [ -z "${seen_src[$ef]:-}" ]; then
        seen_src[$ef]=1
        extra_srcs+=("$ef")
      fi
    done
  done

  local -a san_arr=()
  local -a mode_arr=()
  if [ -n "$SAN_FLAGS" ]; then
    read -ra san_arr <<< "$SAN_FLAGS"
  fi
  if [ -n "$MODE_DEFS" ]; then
    read -ra mode_arr <<< "$MODE_DEFS"
  fi

  local -a base_flags=(-O2 -g -std=c++20 ${san_arr[@]+"${san_arr[@]}"})
  local -a default_inc=()
  if [ "${TLAC_NO_DEFAULT_CFLAGS:-0}" -ne 1 ]; then
    default_inc=(
      -DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION
      -DBOOST_NO_CXX98_FUNCTION_BASE
      -DENABLE_EMBEDDED_ASMAP=1
      "-I$T"
      "-I$B/src"
      "-I$S"
      "-I$S/univalue/include"
      "-I$S/leveldb/include"
      "-I$S/minisketch/include"
      "-I$S/secp256k1/include"
    )
  fi

  local -a extra_flags=(
    "${base_flags[@]}"
    ${default_inc[@]+"${default_inc[@]}"}
    ${TLAC_CFLAGS[@]+"${TLAC_CFLAGS[@]}"}
    ${TLAC_EXTRA_SRC_CFLAGS[@]+"${TLAC_EXTRA_SRC_CFLAGS[@]}"}
  )
  local -a custom_flags=(
    "${base_flags[@]}"
    ${default_inc[@]+"${default_inc[@]}"}
    "-I$OBJ"
    "-I$TLAC_DIR"
    ${TLAC_CFLAGS[@]+"${TLAC_CFLAGS[@]}"}
  )
  local -a harness_flags=(
    "${base_flags[@]}"
    ${mode_arr[@]+"${mode_arr[@]}"}
    ${default_inc[@]+"${default_inc[@]}"}
    "-I$OBJ"
    "-I$TLAC_DIR"
    ${TLAC_CFLAGS[@]+"${TLAC_CFLAGS[@]}"}
    ${TLAC_HARNESS_CFLAGS[@]+"${TLAC_HARNESS_CFLAGS[@]}"}
  )

  local core_rev core_dirty
  core_rev=$(git -C "$S" rev-parse HEAD 2>/dev/null || echo "unknown")
  core_dirty=$(git -C "$S" diff HEAD 2>/dev/null | sha256sum | cut -c1-16)
  local flags_stamp="$CXX|${CXXFLAGS:-}|${extra_flags[*]}|${harness_flags[*]}|$T|$S|$B|$HARNESS_SRC|$TLAC_DIR|$core_rev|$core_dirty"
  TLAC_FORCE_COMPILE=0
  if [ "$T" != "$S" ]; then
    TLAC_FORCE_COMPILE=1
  elif [ ! -f "$OBJ/.flags" ] || [ "$(cat "$OBJ/.flags")" != "$flags_stamp" ]; then
    TLAC_FORCE_COMPILE=1
  fi

  local -a obj_hdrs=()
  local -a local_hdrs=()
  local h
  for h in "$OBJ"/*.h; do
    [ -f "$h" ] && obj_hdrs+=("$h")
  done
  for h in "$L"/*.h; do
    [ -f "$h" ] && local_hdrs+=("$h")
  done

  local -a link_objs=()
  TLAC_DID_COMPILE=0
  TLAC_ACTIVE=0
  TLAC_PIDS=()
  TLAC_FAIL=0

  local harness_obj="$OBJ/fuzz_tlac.o"
  link_objs+=("$harness_obj")
  local -a harness_deps=(
    "$ROOT/tools/fuzz_tlac_common.h"
    "$TLAC_DIR/fuzz_rt.h"
    ${obj_hdrs[@]+"${obj_hdrs[@]}"}
    ${local_hdrs[@]+"${local_hdrs[@]}"}
    ${TLAC_HARNESS_DEPS[@]+"${TLAC_HARNESS_DEPS[@]}"}
  )
  if tlac_need_compile "$HARNESS_SRC" "$harness_obj" "${harness_deps[@]}"; then
    TLAC_DID_COMPILE=1
    tlac_fuzz_spawn tlac_compile_job "$HARNESS_SRC" "$harness_obj" "${harness_flags[@]}"
  fi

  local csrc cobj
  for csrc in ${TLAC_CUSTOM_SRCS[@]+"${TLAC_CUSTOM_SRCS[@]}"}; do
    cobj="$OBJ/custom_$(basename "${csrc%.*}").o"
    link_objs+=("$cobj")
    if tlac_need_compile "$csrc" "$cobj" ${obj_hdrs[@]+"${obj_hdrs[@]}"} ${TLAC_CUSTOM_DEPS[@]+"${TLAC_CUSTOM_DEPS[@]}"}; then
      TLAC_DID_COMPILE=1
      tlac_fuzz_spawn tlac_compile_job "$csrc" "$cobj" "${custom_flags[@]}"
    fi
  done

  local core_obj="" extra_flags_stamp=""
  if [ ${#extra_srcs[@]} -gt 0 ]; then
    extra_flags_stamp="$CXX|${CXXFLAGS:-}|${extra_flags[*]}|$T|$S|$B|$core_rev|$core_dirty"
    local core_key
    core_key=$(printf '%s' "$extra_flags_stamp" | sha256sum | cut -c1-12)
    core_obj="$O/obj_${FUZZ_MODE}_core_${core_key}"
    mkdir -p "$core_obj"
    local core_force=0
    if [ ! -f "$core_obj/.flags" ] || [ "$(cat "$core_obj/.flags")" != "$extra_flags_stamp" ]; then
      core_force=1
    fi
    local srcp eo need_extra
    for ef in "${extra_srcs[@]}"; do
      eo="$core_obj/${ef//\//_}.o"
      srcp=$(tlac_src "$ef")
      link_objs+=("$eo")
      need_extra=0
      if [ "$core_force" -eq 1 ] || [ ! -f "$eo" ]; then
        need_extra=1
      elif [ "$srcp" -nt "$eo" ] || [ "$TLAC_BUILD_SCRIPT" -nt "$eo" ] || [ "$TLAC_COMMON_SH" -nt "$eo" ]; then
        need_extra=1
      elif [ "$T" != "$S" ] && [ -n "$(find "$T" -type f -newer "$eo" -print -quit 2>/dev/null)" ]; then
        need_extra=1
      elif tlac_depfile_stale "$eo"; then
        need_extra=1
      fi
      if [ "$need_extra" -eq 1 ]; then
        TLAC_DID_COMPILE=1
        tlac_fuzz_spawn tlac_compile_job "$srcp" "$eo" "${extra_flags[@]}"
      fi
    done
  fi

  tlac_fuzz_wait_all
  if [ -n "$core_obj" ]; then
    printf '%s' "$extra_flags_stamp" > "$core_obj/.flags.tmp.$$" && mv -f "$core_obj/.flags.tmp.$$" "$core_obj/.flags"
  fi
  printf '%s' "$flags_stamp" > "$OBJ/.flags.tmp.$$" && mv -f "$OBJ/.flags.tmp.$$" "$OBJ/.flags"

  tlac_detect_lld

  local -a multidef_flag=()
  if [ "${TLAC_ALLOW_MULTIDEF:-0}" -eq 1 ] || [ ${#extra_srcs[@]} -gt 0 ] || [ ${#TLAC_CUSTOM_SRCS[@]} -gt 0 ]; then
    multidef_flag=(-Wl,--allow-multiple-definition)
  fi

  local -a core_lib_paths=()
  local lib
  for lib in ${TLAC_CORE_LIBS[@]+"${TLAC_CORE_LIBS[@]}"}; do
    case "$lib" in
      /*) core_lib_paths+=("$lib") ;;
      *) core_lib_paths+=("$B/$lib") ;;
    esac
  done

  local link_stamp="$CXX|${CXXFLAGS:-}|${LDFLAGS:-}|$SAN_FLAGS|${TLAC_LD_EXTRA[*]:-}|${multidef_flag[*]:-}|${TLAC_WRAP_FLAGS[*]:-}|${link_objs[*]:-}|$TLAC_DIR/libtlac_model.a|${core_lib_paths[*]:-}|${TLAC_SYS_LIBS[*]:-}|$BIN"
  local need_link=0
  if [ ! -f "$BIN" ] || [ "$TLAC_DID_COMPILE" -eq 1 ]; then
    need_link=1
  elif [ ! -f "$OBJ/.link_stamp" ] || [ "$(cat "$OBJ/.link_stamp")" != "$link_stamp" ]; then
    need_link=1
  elif [ "$TLAC_BUILD_SCRIPT" -nt "$BIN" ] || [ "$TLAC_COMMON_SH" -nt "$BIN" ] || [ "$TLAC_DIR/libtlac_model.a" -nt "$BIN" ]; then
    need_link=1
  else
    local m
    for m in "${link_objs[@]}" ${core_lib_paths[@]+"${core_lib_paths[@]}"}; do
      if [ "$m" -nt "$BIN" ]; then
        need_link=1
        break
      fi
    done
  fi

  if [ "$need_link" -eq 1 ]; then
    local -a lib_group=()
    if [ ${#core_lib_paths[@]} -gt 0 ]; then
      lib_group=(-Wl,--start-group "${core_lib_paths[@]}" -Wl,--end-group)
    fi
    $CXX ${CXXFLAGS:-} -O2 -g ${san_arr[@]+"${san_arr[@]}"} \
      ${TLAC_LD_EXTRA[@]+"${TLAC_LD_EXTRA[@]}"} \
      ${LDFLAGS:-} \
      ${multidef_flag[@]+"${multidef_flag[@]}"} \
      -o "$BIN.tmp.$$" \
      "${link_objs[@]}" \
      "$TLAC_DIR/libtlac_model.a" \
      ${TLAC_WRAP_FLAGS[@]+"${TLAC_WRAP_FLAGS[@]}"} \
      ${lib_group[@]+"${lib_group[@]}"} \
      ${TLAC_SYS_LIBS[@]+"${TLAC_SYS_LIBS[@]}"}
    mv -f "$BIN.tmp.$$" "$BIN"
    printf '%s' "$link_stamp" > "$OBJ/.link_stamp"
  fi
  echo "$BIN"
}
