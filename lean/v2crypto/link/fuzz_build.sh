#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
SECP_LEAN=$ROOT/lean/secp256k1/lean
SECP_ROOT_MOD=Ffi.Area.EllCore
FUZZ_ENV_PREFIX=V2CRYPTO
FUZZ_NAME=v2crypto
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Sha256 Common/ChaCha20 Common/Wire)
FUZZ_IR_OBJS=(Hkdf Poly1305 Bip324 Ffi)
FUZZ_CORE_SRCS=(bip324.cpp crypto/chacha20.cpp crypto/poly1305.cpp crypto/chacha20poly1305.cpp crypto/hkdf_sha256_32.cpp key.cpp pubkey.cpp)
FUZZ_CORE_LIB_SET=node

secp_closure() {
  local -A seen=()
  local todo=("$1") m f dep
  while [ ${#todo[@]} -gt 0 ]; do
    m=${todo[-1]}
    unset 'todo[-1]'
    [ -n "${seen[$m]:-}" ] && continue
    f=$SECP_LEAN/${m//.//}.lean
    [ -f "$f" ] || continue
    seen[$m]=1
    echo "$m"
    while read -r dep; do
      todo+=("$dep")
    done < <(sed -nE 's/^import[[:space:]]+([A-Za-z0-9_.]+).*/\1/p' "$f")
  done
}

mapfile -t SECP_MOD_NAMES < <(secp_closure "$SECP_ROOT_MOD" | sort)
if [ -z "${V2CRYPTO_SKIP_LEAN:-}" ]; then
  SECP_TARGETS=()
  for m in "${SECP_MOD_NAMES[@]}"; do
    SECP_TARGETS+=("+$m:o.export")
  done
  (cd "$SECP_LEAN" && lake build "${SECP_TARGETS[@]}" >&2)
fi
SECP_MODS=("${SECP_MOD_NAMES[@]//.//}")
lean_fuzz_dep_ir secp256k1 "${SECP_MODS[@]}"

lean_fuzz_build
