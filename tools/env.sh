ROOT=${ROOT:-$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)}
_TL_NEW="$ROOT/lib"
while IFS= read -r _CD; do
  _TL_NEW="$_TL_NEW:$_CD"
done < <(find "$ROOT/components" -mindepth 2 -maxdepth 2 -type d -name specs 2>/dev/null | LC_ALL=C sort)
IFS=: read -ra _TL_OLD <<< "${TLA_LIBRARY:-}"
for _D in ${_TL_OLD[@]+"${_TL_OLD[@]}"}; do
  [ -z "$_D" ] || [[ ":$_TL_NEW:" == *":$_D:"* ]] || _TL_NEW="$_TL_NEW:$_D"
done
export TLA_LIBRARY="$_TL_NEW"
unset _TL_NEW _TL_OLD _CD _D
if [ -z "${BITCOIN_CORE:-}" ]; then
  if [ -n "${BITCOIN_SRC:-}" ]; then
    BITCOIN_CORE=$(dirname "$BITCOIN_SRC")
  else
    BITCOIN_CORE=$ROOT/../bitcoin
  fi
fi
export BITCOIN_CORE
export BITCOIN_SRC=${BITCOIN_SRC:-$BITCOIN_CORE/src}
export BITCOIN_BUILD=${BITCOIN_BUILD:-$BITCOIN_CORE/build-links}

check_core_rev() {
  [ "${ALLOW_CORE_REV_MISMATCH:-0}" != 1 ] && [ -f "$ROOT/tools/core-rev" ] || return 0
  local expected actual build_info build_rev
  expected=$(tr -d '[:space:]' < "$ROOT/tools/core-rev")
  actual=$(git -C "$BITCOIN_CORE" rev-parse HEAD 2>/dev/null || true)
  if [ "$actual" != "$expected" ]; then
    echo "Bitcoin Core revision mismatch in $BITCOIN_CORE: got ${actual:-<unknown>}, expected $expected (set ALLOW_CORE_REV_MISMATCH=1 to override)" >&2
    exit 2
  fi
  if ! git -C "$BITCOIN_CORE" diff --quiet HEAD -- src 2>/dev/null; then
    echo "Bitcoin Core working tree has uncommitted changes under $BITCOIN_CORE/src (set ALLOW_CORE_REV_MISMATCH=1 to override)" >&2
    exit 2
  fi
  build_info="$BITCOIN_BUILD/src/bitcoin-build-info.h"
  if [ -f "$build_info" ]; then
    build_rev=$(sed -nE 's/^#define[[:space:]]+BUILD_GIT_COMMIT[[:space:]]+"([^"]+)".*/\1/p' "$build_info" | head -n 1)
    if [[ ! "$build_rev" =~ ^[0-9a-f]{7,40}$ ]] || [[ "$expected" != "$build_rev"* ]]; then
      echo "Bitcoin Core build revision mismatch in $BITCOIN_BUILD: got ${build_rev:-<unknown>}, expected $expected (rebuild with 'just core' or set ALLOW_CORE_REV_MISMATCH=1 to override)" >&2
      exit 2
    fi
  fi
}
