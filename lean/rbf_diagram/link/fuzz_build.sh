#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=MEMPOOL
FUZZ_NAME=rbf_diagram
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/FeeFrac Common/Wire)
FUZZ_IR_OBJS=(RbfPolicy Proofs Ffi)
FUZZ_EXTRA_CFLAGS=(-DABORT_ON_FAILED_ASSUME -DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION)
FUZZ_HARNESS_CFLAGS=(-Wno-return-type-c-linkage)
FUZZ_CORE_SRCS=(util/feefrac.cpp policy/feerate.cpp policy/rbf.cpp policy/packages.cpp txgraph.cpp validation.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node_full
FUZZ_CORE_LIBS=(lib/libtest_util.a)
EXTRA_LDFLAGS="${EXTRA_LDFLAGS:-} -Wl,--wrap=_Z22ImprovesFeerateDiagramB5cxx11RN10CTxMemPool9ChangeSetE"
lean_fuzz_build
