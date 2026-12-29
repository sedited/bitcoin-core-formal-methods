#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=leveldb
TLAC_DEFAULT_CFG=two_perfile_crash1
tlac_fuzz_init

tlac_run_cfgs "$CFG"
SPEC_MOD="MCLevelDB"
CFG_FILE="$SPEC_DIR/$CFG.cfg"

DATA=$(awk '$1 == "DataMode" && $2 == "=" {gsub(/"/, "", $3); print $3; exit}' "$CFG_FILE")
DIR=$(awk '$1 == "DirMode" && $2 == "=" {gsub(/"/, "", $3); print $3; exit}' "$CFG_FILE")
GARB_RAW=$(awk '$1 == "Garbage" && $2 == "=" {print $3; exit}' "$CFG_FILE")
GARB=0
[ "$GARB_RAW" = "TRUE" ] && GARB=1
FAULT_RAW=$(awk '$1 == "ManFault" && $2 == "=" {print $3; exit}' "$CFG_FILE")
FAULT=0
[ "$FAULT_RAW" = "TRUE" ] && FAULT=1
DEPTH=$(awk '$1 == "MaxCrash" && $2 == "=" {print $3; exit}' "$CFG_FILE")
MEMCAP=$(awk '$1 == "MemCap" && $2 == "=" {print $3; exit}' "$CFG_FILE")
SYNC=$(sed -nE 's/^[[:space:]]*SyncB[[:space:]]*=[[:space:]]*\{(.*)\}$/\1/p' "$CFG_FILE" | tr -d ' ')
BIG=$(sed -nE 's/^[[:space:]]*BigB[[:space:]]*=[[:space:]]*\{(.*)\}$/\1/p' "$CFG_FILE" | tr -d ' ')
SCRIPT_NAME=$(awk '$1 == "Script" && $2 == "<-" {print $3; exit}' "$CFG_FILE")
case "$SCRIPT_NAME" in
  SSwitch) SCRIPT_STR="w1 w2" ;;
  SBg) SCRIPT_STR="w1 w2 bg w3" ;;
  SGroup) SCRIPT_STR="g1,2,3 w4" ;;
  SCompact) SCRIPT_STR="w1 w2 bg c w3" ;;
  SCore1) SCRIPT_STR="P1 M2 E3 F4" ;;
  SCore2) SCRIPT_STR="P1 M2 E3 E4 bg F5" ;;
  SCore3) SCRIPT_STR="P1 M2 E3 E4 bg E5 E6 bg F7" ;;
  *) echo "unknown Script: $SCRIPT_NAME" >&2; exit 2 ;;
esac

TLAC_SAN_EXTRA_SRCS=(leveldb/db/db_impl.cc)
TLAC_NO_DEFAULT_CFLAGS=1
TLAC_EXTRA_SRC_CFLAGS=(
  -fPIC
  -DHAVE_CRC32C=1
  -DHAVE_FDATASYNC=1
  -DHAVE_FULLFSYNC=0
  -DHAVE_O_CLOEXEC=1
  -DHAVE_SNAPPY=0
  -DLEVELDB_PLATFORM_POSIX
  "-I$T/leveldb"
  "-I$T/leveldb/include"
  "-I$S/leveldb"
  "-I$S/leveldb/include"
  "-I$B/src"
  "-I$S"
  "-I$S/crc32c/include"
)
TLAC_HARNESS_CFLAGS=(
  "-I$T/leveldb/include"
  "-I$S/leveldb/include"
  "-DLDB_DATA=\"$DATA\""
  "-DLDB_DIR=\"$DIR\""
  "-DLDB_GARBAGE=$GARB"
  "-DLDB_MANFAULT=$FAULT"
  "-DLDB_DEPTH=$DEPTH"
  "-DLDB_MEMCAP=$MEMCAP"
  "-DLDB_SYNC=\"$SYNC\""
  "-DLDB_BIG=\"$BIG\""
  "-DLDB_SCRIPT=\"$SCRIPT_STR\""
)
TLAC_WRAP_FLAGS=(-Wl,--wrap=open,--wrap=__open_2,--wrap=write,--wrap=fdatasync,--wrap=rename,--wrap=unlink,--wrap=close)
TLAC_CORE_LIBS=(
  src/libleveldb.a
  src/libcrc32c.a
)

tlac_fuzz_build
