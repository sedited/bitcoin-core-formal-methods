#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=httpipc
TLAC_DEFAULT_CFG=Fuzz_HttpIpc
TLAC_BFS_DEFAULT_CFG=whitelist_lifecycle_core
tlac_fuzz_init

EN_CLOSE=FALSE
EN_WL=FALSE
EN_LIFE=FALSE
EN_LP=FALSE

if [ "$CFG" = "Fuzz_HttpIpc" ]; then
  MODE_VAL=${HTTPIPC_MODE:-all}
  case "$MODE_VAL" in
    all) EN_CLOSE=TRUE; EN_WL=TRUE; EN_LIFE=TRUE; EN_LP=TRUE ;;
    httpclose) EN_CLOSE=TRUE ;;
    whitelist) EN_WL=TRUE ;;
    lifecycle) EN_LIFE=TRUE ;;
    longpoll) EN_LP=TRUE ;;
    seam_http_wl) EN_CLOSE=TRUE; EN_WL=TRUE ;;
    seam_wl_lifecycle) EN_WL=TRUE; EN_LIFE=TRUE ;;
    seam_http_lifecycle) EN_CLOSE=TRUE; EN_LIFE=TRUE ;;
    seam_lifecycle_longpoll) EN_LIFE=TRUE; EN_LP=TRUE ;;
    *) echo "unknown HTTPIPC_MODE: $MODE_VAL" >&2; exit 2 ;;
  esac
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/HttpIpc.tla" "$O/fuzz_spec/HttpIpc.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_HttpIpc.tla" << EOF
---- MODULE MC_Fuzz_HttpIpc ----
EXTENDS HttpIpc
MC_EnableHttpClose == $EN_CLOSE
MC_EnableWhitelist == $EN_WL
MC_EnableLifecycle == $EN_LIFE
MC_EnableLongpoll == $EN_LP
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_HttpIpc.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  EnableHttpClose <- MC_EnableHttpClose
  EnableWhitelist <- MC_EnableWhitelist
  EnableLifecycle <- MC_EnableLifecycle
  EnableLongpoll <- MC_EnableLongpoll
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ReqCloseDisconnects
  BatchForbiddenRejectsAll
  NotifReturnsNoContent
  SingleV2ForbiddenReturnsJsonError
  SingleV1ForbiddenReturns403Error
  WhitelistBatchMalformedNot500
  WhitelistBatchNonObjKeepsBatch
  IpcForbiddenNotSilentNull
  WarmupBlocksV1With500
  WarmupBlocksV2With200
  PostInterruptRejectsNew
  ShutdownWakesAllWaiters
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_HttpIpc"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  EN_CLOSE=$(sed -nE 's/^MC_EnableHttpClose == (TRUE|FALSE)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  EN_WL=$(sed -nE 's/^MC_EnableWhitelist == (TRUE|FALSE)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  EN_LIFE=$(sed -nE 's/^MC_EnableLifecycle == (TRUE|FALSE)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  EN_LP=$(sed -nE 's/^MC_EnableLongpoll == (TRUE|FALSE)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
fi

b2i() { if [ "$1" = "TRUE" ]; then echo 1; else echo 0; fi; }
EN_CLOSE_INT=$(b2i "$EN_CLOSE")
EN_WL_INT=$(b2i "$EN_WL")
EN_LIFE_INT=$(b2i "$EN_LIFE")
EN_LP_INT=$(b2i "$EN_LP")

tlac_init_obj

HTTPRPC_SRC=$(tlac_src httprpc.cpp)
{
  printf '\043include "%s"\n' "$HTTPRPC_SRC"
  cat << 'EOF'
extern "C" void httpipc_reset_httprpc()
{
    g_rpcauth.clear();
    g_rpc_whitelist.clear();
    g_rpc_whitelist_default = false;
}
EOF
} | tlac_write_if_changed "$OBJ/wrap_httprpc.cpp"

HTTPSERVER_SRC=$(tlac_src httpserver.cpp)
{
  printf '\043include <%s>\n' sync.h tinyformat.h util/check.h util/expected.h util/thread.h algorithm condition_variable functional future queue ranges thread type_traits utility vector memory
  printf '\043define private public\n\043include <util/threadpool.h>\n\043undef private\n'
  printf '\043include "%s"\n' "$HTTPSERVER_SRC"
  cat << 'EOF'
extern "C" void httpipc_reset_httpserver()
{
    g_http_server.reset();
    LOCK(g_httppathhandlers_mutex);
    pathHandlers.clear();
}
extern "C" bool httpipc_has_root_handler()
{
    LOCK(g_httppathhandlers_mutex);
    for (const auto& h : pathHandlers) {
        if (h.prefix == "/" && h.exactMatch) return true;
    }
    return false;
}
void httpipc_dispatch(std::shared_ptr<HTTPRequest> req)
{
    MaybeDispatchRequestToWorker(std::move(req));
}
extern "C" void httpipc_pool_start(int n)
{
    g_threadpool_http.Start(n);
}
extern "C" void httpipc_pool_stop()
{
    g_threadpool_http.Stop();
}
extern "C" int httpipc_http_pool_state()
{
    LOCK(g_threadpool_http.m_mutex);
    if (g_threadpool_http.m_interrupt) return 1;
    return g_threadpool_http.m_workers.empty() ? 2 : 0;
}
EOF
} | tlac_write_if_changed "$OBJ/wrap_httpserver.cpp"

RPCSERVER_SRC=$(tlac_src rpc/server.cpp)
{
  printf '\043include <cstddef>\n\043include <mutex>\n\043include <new>\n\043include <utility>\n'
  cat << 'EOF'
namespace httpipc_once {
inline std::once_flag* g_flags[16];
inline size_t g_nflags = 0;
struct once_flag {
    std::once_flag inner;
    once_flag()
    {
        if (g_nflags < 16) g_flags[g_nflags++] = &inner;
    }
};
template <typename F>
void call_once(once_flag& f, F&& fn)
{
    std::call_once(f.inner, std::forward<F>(fn));
}
}
EOF
  sed -e 's/std::once_flag/httpipc_once::once_flag/g' -e 's/std::call_once/httpipc_once::call_once/g' "$RPCSERVER_SRC"
  cat << 'EOF'
extern "C" void httpipc_reset_rpc_server()
{
    g_rpc_running = false;
    {
        LOCK(g_rpc_warmup_mutex);
        fRPCInWarmup = true;
        rpcWarmupStatus = "RPC server started";
    }
    for (size_t i = 0; i < httpipc_once::g_nflags; ++i) {
        httpipc_once::g_flags[i]->~once_flag();
        ::new (httpipc_once::g_flags[i]) std::once_flag();
    }
}
EOF
} | tlac_write_if_changed "$OBJ/wrap_rpc_server.cpp"

TLAC_CFLAGS=(
  "-DHTTPIPC_EN_CLOSE=$EN_CLOSE_INT"
  "-DHTTPIPC_EN_WL=$EN_WL_INT"
  "-DHTTPIPC_EN_LIFE=$EN_LIFE_INT"
  "-DHTTPIPC_EN_LP=$EN_LP_INT"
)
TLAC_SAN_EXTRA_SRCS=(node/block_template_manager.cpp node/interfaces.cpp rpc/request.cpp)
TLAC_EXTRA_SRCS_SKIP=(httprpc.cpp httpserver.cpp rpc/server.cpp)
TLAC_CUSTOM_SRCS=("$OBJ/wrap_httprpc.cpp" "$OBJ/wrap_httpserver.cpp" "$OBJ/wrap_rpc_server.cpp")
TLAC_CUSTOM_DEPS=("$HTTPRPC_SRC" "$HTTPSERVER_SRC" "$RPCSERVER_SRC")
TLAC_ALLOW_MULTIDEF=1
tlac_use_node_libs

tlac_fuzz_build
