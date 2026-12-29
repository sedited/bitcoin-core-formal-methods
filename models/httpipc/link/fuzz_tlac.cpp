#include "../../../tools/fuzz_tlac_common.h"

#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/merkle.h>
#include <httprpc.h>
#include <init.h>
#include <interfaces/mining.h>
#include <interfaces/rpc.h>
#include <netaddress.h>
#include <node/block_template_manager.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/miner.h>
#include <pow.h>
#include <rpc/protocol.h>
#include <rpc/server.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <univalue.h>
#include <util/signalinterrupt.h>
#include <util/sock.h>
#include <util/strencodings.h>
#include <util/time.h>
#include <validation.h>

#define private public
#define protected public
#include <httpserver.h>
#undef protected
#undef private

#include <arpa/inet.h>
#include <netinet/in.h>
#include <poll.h>
#include <sys/socket.h>
#include <sys/types.h>

#include <algorithm>
#include <any>
#include <array>
#include <atomic>
#include <condition_variable>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <thread>

#ifndef HTTPIPC_EN_CLOSE
#define HTTPIPC_EN_CLOSE 0
#endif
#ifndef HTTPIPC_EN_WL
#define HTTPIPC_EN_WL 0
#endif
#ifndef HTTPIPC_EN_LIFE
#define HTTPIPC_EN_LIFE 0
#endif
#ifndef HTTPIPC_EN_LP
#define HTTPIPC_EN_LP 0
#endif

extern "C" {
void httpipc_reset_httprpc();
void httpipc_reset_httpserver();
void httpipc_reset_rpc_server();
bool httpipc_has_root_handler();
void httpipc_pool_start(int n);
void httpipc_pool_stop();
int httpipc_http_pool_state();
}
void httpipc_dispatch(std::shared_ptr<HTTPRequest> req);

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"httpipc_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 200;
constexpr const char* AUTH_B64 = "YWxpY2U6c2VjcmV0";

struct CaptureSockState {
    std::string sent;
};

class CaptureSock final : public Sock {
public:
    std::shared_ptr<CaptureSockState> st;

    explicit CaptureSock(std::shared_ptr<CaptureSockState> s) : Sock(static_cast<SOCKET>(15000)), st(std::move(s)) {}
    ~CaptureSock() override { m_socket = INVALID_SOCKET; }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        st->sent.append(static_cast<const char*>(data), len);
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void*, size_t, int) const override { return 0; }
    bool IsConnected(std::string&) const override { return true; }
    bool Wait(std::chrono::milliseconds, Event, Event*) const override { return true; }
    bool WaitMany(std::chrono::milliseconds, EventsPerSock&) const override { return true; }
    std::unique_ptr<Sock> Accept(sockaddr*, socklen_t*) const override { return nullptr; }
    int Bind(const sockaddr*, socklen_t) const override { return 0; }
    int Listen(int) const override { return 0; }
    int Connect(const sockaddr*, socklen_t) const override { return 0; }
    int GetSockOpt(int, int, void*, socklen_t*) const override { return 0; }
    int SetSockOpt(int, int, const void*, socklen_t) const override { return 0; }
    int GetSockName(sockaddr*, socklen_t*) const override { return 0; }
    bool SetNonBlocking() const override { return true; }
    bool IsSelectable() const override { return true; }
};

int ParseHttpStatus(const std::string& resp)
{
    auto sp1 = resp.find(' ');
    if (sp1 == std::string::npos) return 0;
    auto sp2 = resp.find(' ', sp1 + 1);
    if (sp2 == std::string::npos) return 0;
    return std::stoi(resp.substr(sp1 + 1, sp2 - sp1 - 1));
}

std::string ExtractHeaderSection(const std::string& resp)
{
    auto pos = resp.find("\r\n\r\n");
    if (pos == std::string::npos) return resp;
    return resp.substr(0, pos);
}

std::string ExtractBodySection(const std::string& resp)
{
    auto pos = resp.find("\r\n\r\n");
    if (pos == std::string::npos) return {};
    return resp.substr(pos + 4);
}

bool HeaderHasLineCI(const std::string& hdrs, const std::string& needle_lower)
{
    std::string lo = ToLower(hdrs);
    size_t start = 0;
    while (start < lo.size()) {
        auto end = lo.find("\r\n", start);
        if (end == std::string::npos) end = lo.size();
        if (lo.substr(start, end - start) == needle_lower) return true;
        start = end + 2;
    }
    return false;
}

std::string ClassifyRpcReply(const std::string& body)
{
    std::string trimmed = util::TrimString(body);
    if (trimmed.empty()) return "NULL";
    UniValue v;
    if (!v.read(trimmed)) return "NULL";
    if (v.isNull()) return "NULL";
    if (v.isObject()) {
        const UniValue& err = v.find_value("error");
        if (!err.isNull() && err.isObject()) {
            int code = err.find_value("code").getInt<int>();
            if (code == RPC_IN_WARMUP) return "ERR_WARMUP";
            if (code == RPC_PARSE_ERROR) return "ERR_PARSE";
            if (code == RPC_INVALID_REQUEST) return "ERR_INVALID";
            if (code == RPC_METHOD_NOT_PERMITTED) return "ERR_FORBIDDEN";
            if (code == RPC_CLIENT_NOT_CONNECTED) return "ERR_SHUTDOWN";
            return "ERR_INVALID";
        }
        return "OK";
    }
    if (v.isArray()) {
        bool has_ok = false;
        bool has_err = false;
        bool has_not_permitted = false;
        bool has_not_executed = false;
        for (size_t i = 0; i < v.size(); ++i) {
            const UniValue& el = v[i];
            if (el.isObject() && !el.find_value("error").isNull()) {
                has_err = true;
                const UniValue& err = el.find_value("error");
                if (err.isObject()) {
                    int code = err.find_value("code").getInt<int>();
                    if (code == RPC_METHOD_NOT_PERMITTED) has_not_permitted = true;
                    if (code == RPC_REQUEST_NOT_EXECUTED) has_not_executed = true;
                }
            } else {
                has_ok = true;
            }
        }
        if (has_ok && has_err) return "BATCH_MIXED";
        if (has_ok) return "BATCH_OK";
        if (has_not_permitted && has_not_executed) return "BATCH_REFUSED";
        if (has_not_permitted) return "BATCH_DENIED";
        return "BATCH_ERRS";
    }
    return "NULL";
}

std::string ClassifyIpcReply(const UniValue& v)
{
    if (v.isNull()) return "NULL";
    if (v.isObject()) {
        const UniValue& err = v.find_value("error");
        if (!err.isNull() && err.isObject()) {
            int code = err.find_value("code").getInt<int>();
            if (code == RPC_IN_WARMUP) return "ERR_WARMUP";
            if (code == RPC_CLIENT_NOT_CONNECTED) return "ERR_SHUTDOWN";
            if (code == RPC_METHOD_NOT_PERMITTED) return "ERR_FORBIDDEN";
            return "ERR_OTHER";
        }
        return "OK";
    }
    return "NULL";
}

uint16_t PickFreePort()
{
    int fd = ::socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return 0;
    sockaddr_in sin{};
    sin.sin_family = AF_INET;
    sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sin.sin_port = 0;
    if (::bind(fd, reinterpret_cast<sockaddr*>(&sin), sizeof(sin)) != 0) {
        ::close(fd);
        return 0;
    }
    socklen_t len = sizeof(sin);
    if (::getsockname(fd, reinterpret_cast<sockaddr*>(&sin), &len) != 0) {
        ::close(fd);
        return 0;
    }
    uint16_t port = ntohs(sin.sin_port);
    ::close(fd);
    return port;
}

int ConnectLoopback(uint16_t port)
{
    int fd = ::socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    sockaddr_in sin{};
    sin.sin_family = AF_INET;
    sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sin.sin_port = htons(port);
    if (::connect(fd, reinterpret_cast<sockaddr*>(&sin), sizeof(sin)) != 0) {
        ::close(fd);
        return -1;
    }
    return fd;
}

bool SendAll(int fd, const std::string& data)
{
    size_t sent = 0;
    while (sent < data.size()) {
        ssize_t n = ::send(fd, data.data() + sent, data.size() - sent, MSG_NOSIGNAL);
        if (n <= 0) return false;
        sent += static_cast<size_t>(n);
    }
    return true;
}

std::string RecvAll(int fd)
{
    std::string out;
    char buf[4096];
    const auto deadline{std::chrono::steady_clock::now() + std::chrono::seconds{2}};
    for (;;) {
        const auto left{std::chrono::duration_cast<std::chrono::milliseconds>(deadline - std::chrono::steady_clock::now()).count()};
        if (left <= 0) break;
        pollfd pfd{fd, POLLIN, 0};
        if (::poll(&pfd, 1, static_cast<int>(left)) <= 0) break;
        ssize_t n = ::recv(fd, buf, sizeof(buf), 0);
        if (n <= 0) break;
        out.append(buf, static_cast<size_t>(n));
    }
    return out;
}

struct Observed {
    int close_http_status{0};
    bool resp_conn_close{false};
    bool resp_dup_conn_ka{false};
    bool cli_keep_alive{false};
    bool cli_disconnected{false};
    int http_status{0};
    std::string rpc_reply_kind;
    std::string last_rpc_call;
    std::string ipc_ret_kind;
    std::string ipc_last_call;
    std::string warmup;
    bool rpc_running{false};
    std::string http_state;
    bool http_rpc_reg{false};
    std::string queued_req;
    std::string post_int_submit;
    bool exec_after_stop{false};
    int tip_height{0};
    bool lp_shutdown_fired{false};
    std::string lp_outcome;
    int lp_interrupted_count{0};
    int lp_tip_returned{0};
};

struct Harness {
    bool en_close{HTTPIPC_EN_CLOSE != 0};
    bool en_wl{HTTPIPC_EN_WL != 0};
    bool en_life{HTTPIPC_EN_LIFE != 0};
    bool en_lp{HTTPIPC_EN_LP != 0};

    int close_http_status{0};
    bool resp_conn_close{false};
    bool resp_dup_conn_ka{false};
    bool cli_keep_alive{false};
    bool cli_disconnected{false};

    int http_status{0};
    std::string rpc_reply_kind{"NONE"};
    std::string last_rpc_call{"NONE"};
    std::string ipc_ret_kind{"NONE"};
    std::string ipc_last_call{"NONE"};

    std::string http_state{"RUNNING"};
    std::string queued_req{"NONE"};
    std::string post_int_submit{"NONE"};
    bool exec_after_stop{false};

    int tip_height{0};
    bool lp_shutdown_fired{false};
    std::string lp_outcome{"IDLE"};
    int lp_interrupted_count{0};
    int lp_tip_returned{0};

    node::NodeContext plain_node;
    std::unique_ptr<ChainTestingSetup> chain_setup;
    std::unique_ptr<interfaces::Mining> miner;
    CBlockIndex* lp_blk1_idx{nullptr};
    uint64_t lp_block_tag{1};
    bool params_selected{false};
    uint16_t http_port{0};
    bool http_started{false};
    bool pool_started{false};

    std::mutex hold_mu;
    std::condition_variable hold_cv;
    bool hold_entered{false};
    bool hold_release{false};
    int fd_hold{-1};
    int fd_queued{-1};

    Harness()
    {
        if (en_lp) {
            chain_setup = std::make_unique<ChainTestingSetup>(
                ChainType::REGTEST,
                TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = false});
            chain_setup->LoadVerifyActivateChainstate();
            params_selected = true;
        }
    }

    ~Harness()
    {
        TeardownEpisode();
        miner.reset();
        chain_setup.reset();
    }

    node::NodeContext& ActiveNode()
    {
        return chain_setup ? chain_setup->m_node : plain_node;
    }

    void TeardownEpisode()
    {
        if (http_started) {
            {
                std::lock_guard<std::mutex> lk(hold_mu);
                hold_release = true;
            }
            hold_cv.notify_all();
            if (fd_hold >= 0) {
                ::close(fd_hold);
                fd_hold = -1;
            }
            if (fd_queued >= 0) {
                ::close(fd_queued);
                fd_queued = -1;
            }
            if (http_state == "RUNNING") {
                InterruptHTTPServer();
            }
            if (http_state != "STOPPED") {
                StopHTTPServer();
            }
            http_started = false;
        } else {
            if (fd_hold >= 0) {
                ::close(fd_hold);
                fd_hold = -1;
            }
            if (fd_queued >= 0) {
                ::close(fd_queued);
                fd_queued = -1;
            }
        }
        if (pool_started) {
            httpipc_pool_stop();
            pool_started = false;
        }
        httpipc_reset_httpserver();
        httpipc_reset_httprpc();
        httpipc_reset_rpc_server();
        if (en_lp && chain_setup) {
            (void)chain_setup->m_node.shutdown_signal->reset();
            if (lp_blk1_idx != nullptr) {
                BlockValidationState state;
                chain_setup->m_node.chainman->ActiveChainstate().InvalidateBlock(state, lp_blk1_idx);
                if (chain_setup->m_node.validation_signals) {
                    chain_setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
                }
                lp_blk1_idx = nullptr;
            }
            miner.reset();
        }
    }

    void Reset()
    {
        TeardownEpisode();

        close_http_status = 0;
        resp_conn_close = false;
        resp_dup_conn_ka = false;
        cli_keep_alive = false;
        cli_disconnected = false;

        http_status = 0;
        rpc_reply_kind = "NONE";
        last_rpc_call = "NONE";
        ipc_ret_kind = "NONE";
        ipc_last_call = "NONE";

        http_state = "RUNNING";
        queued_req = "NONE";
        post_int_submit = "NONE";
        exec_after_stop = false;

        tip_height = 0;
        lp_shutdown_fired = false;
        lp_outcome = "IDLE";
        lp_interrupted_count = 0;
        lp_tip_returned = 0;

        {
            std::lock_guard<std::mutex> lk(hold_mu);
            hold_entered = false;
            hold_release = false;
        }

        if (en_lp) {
            miner = interfaces::MakeMining(chain_setup->m_node, false);
            auto tip = chain_setup->m_node.block_template_manager->GetTip();
            if (tip) {
                tip_height = tip->height;
                lp_tip_returned = tip->height;
            }
        }

        StartRPC();
        if (!en_life) {
            SetRPCWarmupFinished();
            httpipc_pool_start(1);
            pool_started = true;
        }
        if (en_close) {
            RegisterHTTPHandler("/ok", true, [](HTTPRequest* req, const std::string&) {
                req->WriteHeader("Content-Type", "application/json");
                req->WriteReply(HTTP_OK, "{}\n");
            });
            RegisterHTTPHandler("/boom", true, [](HTTPRequest*, const std::string&) {
                throw std::runtime_error("boom");
            });
        }
        if (en_wl || en_life) {
            if (!params_selected) {
                SelectParams(ChainType::REGTEST);
                params_selected = true;
            }
            gArgs.ClearArgs();
            SetupServerArgs(gArgs);
            gArgs.ForceSetArg("-rpcuser", "alice");
            gArgs.ForceSetArg("-rpcpassword", "secret");
            gArgs.ForceSetArg("-norpccookiefile", "1");
            gArgs.ForceSetArg("-rpcthreads", "1");
            gArgs.ForceSetArg("-rpcworkqueue", "1");
            gArgs.ForceSetArg("-rpcallowip", "127.0.0.1");
            if (en_life) {
                bool bound = false;
                for (int attempt = 0; attempt < 16 && !bound; ++attempt) {
                    http_port = PickFreePort();
                    if (http_port == 0) continue;
                    gArgs.ForceSetArg("-rpcbind", "127.0.0.1:" + std::to_string(http_port));
                    bound = InitHTTPServer();
                }
                if (!bound) std::abort();
                RegisterHTTPHandler("/hold", true, [this](HTTPRequest* req, const std::string&) {
                    {
                        std::unique_lock<std::mutex> lk(hold_mu);
                        hold_entered = true;
                        hold_cv.notify_all();
                        hold_cv.wait(lk, [this] { return hold_release; });
                    }
                    req->WriteReply(HTTP_OK, "held");
                });
                RegisterHTTPHandler("/probe", true, [](HTTPRequest* req, const std::string&) {
                    req->WriteReply(HTTP_OK, "ok");
                });
            }
            if (!en_wl) {
                StartHTTPRPC(std::any{&ActiveNode()});
            }
            if (en_life) {
                StartHTTPServer();
                http_started = true;
            }
        }
    }

    std::string Dispatch(const std::string& raw_req, std::shared_ptr<HTTPRemoteClient>& client)
    {
        auto sock_st = std::make_shared<CaptureSockState>();
        auto sock = std::make_unique<CaptureSock>(sock_st);
        CService peer;
        client = std::make_shared<HTTPRemoteClient>(1, peer, std::move(sock));
        client->MutateRecvBuffer() = raw_req;
        auto req = HTTPRemoteClient::TryReadRequest(client);
        if (!req) return {};
        httpipc_dispatch(std::shared_ptr<HTTPRequest>(std::move(req)));
        const auto deadline{std::chrono::steady_clock::now() + std::chrono::seconds{10}};
        while (client->m_req_busy.load() && std::chrono::steady_clock::now() < deadline) {
            std::this_thread::sleep_for(std::chrono::microseconds{50});
        }
        if (client->m_req_busy.load()) return {};
        return sock_st->sent;
    }

    void RunSlice1(const std::string& raw_req)
    {
        std::shared_ptr<HTTPRemoteClient> client;
        std::string sent = Dispatch(raw_req, client);
        close_http_status = ParseHttpStatus(sent);
        std::string hdrs = ExtractHeaderSection(sent);
        resp_conn_close = HeaderHasLineCI(hdrs, "connection: close");
        resp_dup_conn_ka = resp_conn_close && HeaderHasLineCI(hdrs, "connection: keep-alive");
        cli_keep_alive = client->m_keep_alive.load();
        cli_disconnected = client->m_disconnect.load();
    }

    void InitWhitelist(const std::vector<std::string>& wls, bool def_deny)
    {
        std::vector<std::string> storage;
        storage.push_back("httpipc");
        for (const auto& w : wls) {
            storage.push_back("-rpcwhitelist=" + w);
        }
        storage.push_back(def_deny ? "-rpcwhitelistdefault=1" : "-rpcwhitelistdefault=0");
        std::vector<const char*> argv;
        argv.reserve(storage.size());
        for (const auto& s : storage) argv.push_back(s.c_str());
        std::string err;
        (void)gArgs.ParseParameters(static_cast<int>(argv.size()), argv.data(), err);
        StartHTTPRPC(std::any{&ActiveNode()});
    }

    void RunHttpJsonRpc(const std::string& call_tag, const std::string& body)
    {
        std::string raw = "POST / HTTP/1.1\r\nHost: x\r\nAuthorization: Basic ";
        raw += AUTH_B64;
        raw += "\r\nContent-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
        std::shared_ptr<HTTPRemoteClient> client;
        std::string sent = Dispatch(raw, client);
        http_status = ParseHttpStatus(sent);
        rpc_reply_kind = ClassifyRpcReply(ExtractBodySection(sent));
        last_rpc_call = call_tag;
    }

    void RunIpcCall(const std::string& call_tag, const std::string& body, bool track_exec_after_stop)
    {
        auto rpc = interfaces::MakeRpc(ActiveNode());
        UniValue req;
        (void)req.read(body);
        UniValue rep = rpc->executeRpc(std::move(req), "/", "alice");
        ipc_ret_kind = ClassifyIpcReply(rep);
        ipc_last_call = call_tag;
        if (track_exec_after_stop && ipc_ret_kind == "OK" && !IsRPCRunning()) {
            exec_after_stop = true;
        }
    }

    void DoEnqueueHttpRpc()
    {
        fd_hold = ConnectLoopback(http_port);
        SendAll(fd_hold, "GET /hold HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n");
        {
            std::unique_lock<std::mutex> lk(hold_mu);
            hold_cv.wait(lk, [this] { return hold_entered; });
        }
        std::string body = R"({"jsonrpc":"2.0","method":"uptime","id":1})";
        std::string raw = "POST / HTTP/1.1\r\nHost: x\r\nAuthorization: Basic ";
        raw += AUTH_B64;
        raw += "\r\nConnection: close\r\nContent-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
        fd_queued = ConnectLoopback(http_port);
        SendAll(fd_queued, raw);

        for (int sync_i = 0; sync_i < 2; ++sync_i) {
            int sfd = ConnectLoopback(http_port);
            if (sfd >= 0) {
                SendAll(sfd, "GET /__sync_404__ HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n");
                (void)RecvAll(sfd);
                ::close(sfd);
            }
        }

        int pfd = ConnectLoopback(http_port);
        if (pfd >= 0) {
            SendAll(pfd, "GET /probe HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n");
            std::string presp = RecvAll(pfd);
            ::close(pfd);
            if (ParseHttpStatus(presp) == HTTP_SERVICE_UNAVAILABLE) {
                queued_req = "QUEUED";
            }
        }
    }

    void DoSubmitAfterInterrupt()
    {
        int fd = ConnectLoopback(http_port);
        if (fd >= 0) {
            std::string body = R"({"jsonrpc":"2.0","method":"uptime","id":1})";
            std::string raw = "POST / HTTP/1.1\r\nHost: x\r\nAuthorization: Basic ";
            raw += AUTH_B64;
            raw += "\r\nConnection: close\r\nContent-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
            SendAll(fd, raw);
            std::string resp = RecvAll(fd);
            ::close(fd);
            int st = ParseHttpStatus(resp);
            post_int_submit = (st == HTTP_SERVICE_UNAVAILABLE) ? "REJECTED_503" : "ACCEPTED";
        }
    }

    void DoStopHttpAndReadQueued()
    {
        {
            std::lock_guard<std::mutex> lk(hold_mu);
            hold_release = true;
        }
        hold_cv.notify_all();
        StopHTTPServer();
        http_state = "STOPPED";
        if (fd_hold >= 0) {
            RecvAll(fd_hold);
            ::close(fd_hold);
            fd_hold = -1;
        }
        if (fd_queued >= 0) {
            std::string resp = RecvAll(fd_queued);
            ::close(fd_queued);
            fd_queued = -1;
            std::string kind = ClassifyRpcReply(ExtractBodySection(resp));
            if (kind == "OK") {
                queued_req = "EXECUTED_OK";
                if (!IsRPCRunning()) exec_after_stop = true;
            } else if (kind == "ERR_WARMUP") {
                queued_req = "REJECTED_WARMUP";
            } else {
                queued_req = "REJECTED_SHUTDOWN";
            }
        }
    }

    static int ReturnedHeight(const std::optional<interfaces::BlockRef>& r1, const std::optional<interfaces::BlockRef>& r2, int waited_height)
    {
        if (r1 && r2) return std::min(r1->height, r2->height);
        if (r1) return r1->height;
        if (r2) return r2->height;
        return waited_height;
    }

    struct WaiterObs {
        std::optional<interfaces::BlockRef> res;
        std::chrono::milliseconds elapsed{0};
    };

    void WaitForWaitersParked(const std::atomic<int>& started, int expected)
    {
        while (started.load() < expected) std::this_thread::yield();
        std::this_thread::sleep_for(std::chrono::milliseconds(15));
        LOCK(chain_setup->m_node.notifications->m_tip_block_mutex);
    }

    static bool WokeInterrupted(const WaiterObs& w, std::chrono::milliseconds timeout)
    {
        return !w.res.has_value() && w.elapsed < (timeout / 2);
    }

    static bool WokeNewTip(const WaiterObs& w, const uint256& old_hash, std::chrono::milliseconds timeout)
    {
        return w.res.has_value() && w.res->hash != old_hash && w.elapsed < (timeout / 2);
    }

    static bool TimedOut(const WaiterObs& w, const uint256& old_hash, std::chrono::milliseconds timeout)
    {
        return w.res.has_value() && w.res->hash == old_hash && w.elapsed >= (timeout * 3) / 4;
    }

    void DoLpOneInterrupt()
    {
        auto tip = chain_setup->m_node.block_template_manager->GetTip().value();
        const auto timeout = std::chrono::milliseconds(2000);
        std::atomic<int> started{0};
        WaiterObs obs;
        std::thread t([&]() {
            const auto t0 = std::chrono::steady_clock::now();
            started.fetch_add(1);
            obs.res = miner->waitTipChanged(tip.hash, MillisecondsDouble{static_cast<double>(timeout.count())});
            obs.elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0);
        });
        WaitForWaitersParked(started, 1);
        miner->interrupt();
        t.join();
        const bool woke = WokeInterrupted(obs, timeout);
        lp_interrupted_count = woke ? 1 : 0;
        lp_tip_returned = obs.res.has_value() ? obs.res->height : tip.height;
        lp_outcome = woke ? "ONE_INT" : "TIMEOUT";
    }

    void DoLpTwoInterrupt()
    {
        auto tip = chain_setup->m_node.block_template_manager->GetTip().value();
        const auto timeout = std::chrono::milliseconds(120);
        std::atomic<int> started{0};
        WaiterObs w1;
        WaiterObs w2;
        std::thread t1([&]() {
            const auto t0 = std::chrono::steady_clock::now();
            started.fetch_add(1);
            w1.res = miner->waitTipChanged(tip.hash, MillisecondsDouble{static_cast<double>(timeout.count())});
            w1.elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0);
        });
        std::thread t2([&]() {
            const auto t0 = std::chrono::steady_clock::now();
            started.fetch_add(1);
            w2.res = miner->waitTipChanged(tip.hash, MillisecondsDouble{static_cast<double>(timeout.count())});
            w2.elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0);
        });
        WaitForWaitersParked(started, 2);
        miner->interrupt();
        t1.join();
        t2.join();
        const int int_cnt = (WokeInterrupted(w1, timeout) ? 1 : 0) + (WokeInterrupted(w2, timeout) ? 1 : 0);
        const int to_cnt = (TimedOut(w1, tip.hash, timeout) ? 1 : 0) + (TimedOut(w2, tip.hash, timeout) ? 1 : 0);
        lp_interrupted_count = int_cnt;
        lp_tip_returned = ReturnedHeight(w1.res, w2.res, tip.height);
        if (int_cnt == 2 && to_cnt == 0) {
            lp_outcome = "BOTH_INT";
        } else if (int_cnt == 1 && to_cnt == 1) {
            lp_outcome = "ONE_INT_ONE_TIMEOUT";
        } else {
            lp_outcome = "UNEXPECTED";
        }
    }

    void DoLpTwoBlockTip()
    {
        auto tip = chain_setup->m_node.block_template_manager->GetTip().value();
        const auto timeout = std::chrono::milliseconds(2000);
        std::atomic<int> started{0};
        WaiterObs w1;
        WaiterObs w2;
        std::thread t1([&]() {
            const auto t0 = std::chrono::steady_clock::now();
            started.fetch_add(1);
            w1.res = miner->waitTipChanged(tip.hash, MillisecondsDouble{static_cast<double>(timeout.count())});
            w1.elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0);
        });
        std::thread t2([&]() {
            const auto t0 = std::chrono::steady_clock::now();
            started.fetch_add(1);
            w2.res = miner->waitTipChanged(tip.hash, MillisecondsDouble{static_cast<double>(timeout.count())});
            w2.elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0);
        });
        WaitForWaitersParked(started, 2);

        auto tmpl = chain_setup->m_node.block_template_manager->CreateNewTemplate({});
        CBlock blk = tmpl->block;
        CMutableTransaction cb(*blk.vtx[0]);
        cb.vin[0].scriptSig << static_cast<int64_t>(lp_block_tag++);
        blk.vtx[0] = MakeTransactionRef(cb);
        blk.hashMerkleRoot = BlockMerkleRoot(blk);
        while (!CheckProofOfWork(blk.GetHash(), blk.nBits, chain_setup->m_node.chainman->GetParams().GetConsensus())) {
            ++blk.nNonce;
        }
        std::string reason;
        std::string dbg;
        chain_setup->m_node.block_template_manager->SubmitBlock(std::make_shared<const CBlock>(blk), reason, dbg);

        t1.join();
        t2.join();
        {
            LOCK(cs_main);
            lp_blk1_idx = chain_setup->m_node.chainman->m_blockman.LookupBlockIndex(blk.GetHash());
        }
        auto new_tip = chain_setup->m_node.block_template_manager->GetTip().value();
        tip_height = new_tip.height;
        const int int_cnt = (WokeInterrupted(w1, timeout) ? 1 : 0) + (WokeInterrupted(w2, timeout) ? 1 : 0);
        const bool both_new_tip = WokeNewTip(w1, tip.hash, timeout) && WokeNewTip(w2, tip.hash, timeout);
        lp_interrupted_count = int_cnt;
        lp_tip_returned = both_new_tip ? std::min(w1.res->height, w2.res->height) : 0;
        lp_outcome = (both_new_tip && lp_tip_returned == 1) ? "ALL_TIP_CHANGED" : "UNEXPECTED";
    }

    void DoLpTwoShutdown()
    {
        auto tip = chain_setup->m_node.block_template_manager->GetTip().value();
        const auto timeout = std::chrono::milliseconds(2000);
        std::atomic<int> started{0};
        WaiterObs w1;
        WaiterObs w2;
        std::thread t1([&]() {
            const auto t0 = std::chrono::steady_clock::now();
            started.fetch_add(1);
            w1.res = miner->waitTipChanged(tip.hash, MillisecondsDouble{static_cast<double>(timeout.count())});
            w1.elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0);
        });
        std::thread t2([&]() {
            const auto t0 = std::chrono::steady_clock::now();
            started.fetch_add(1);
            w2.res = miner->waitTipChanged(tip.hash, MillisecondsDouble{static_cast<double>(timeout.count())});
            w2.elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0);
        });
        WaitForWaitersParked(started, 2);
        (void)(*chain_setup->m_node.shutdown_signal)();
        {
            LOCK(chain_setup->m_node.notifications->m_tip_block_mutex);
            chain_setup->m_node.notifications->m_tip_block_cv.notify_all();
        }
        t1.join();
        t2.join();
        lp_shutdown_fired = static_cast<bool>(*chain_setup->m_node.shutdown_signal);
        const int int_cnt = (WokeInterrupted(w1, timeout) ? 1 : 0) + (WokeInterrupted(w2, timeout) ? 1 : 0);
        const int to_cnt = (TimedOut(w1, tip.hash, timeout) ? 1 : 0) + (TimedOut(w2, tip.hash, timeout) ? 1 : 0);
        lp_interrupted_count = int_cnt;
        lp_tip_returned = ReturnedHeight(w1.res, w2.res, tip.height);
        if (int_cnt == 2 && to_cnt == 0) {
            lp_outcome = "SHUTDOWN_ALL_INT";
        } else if (int_cnt == 1 && to_cnt == 1) {
            lp_outcome = "ONE_INT_ONE_TIMEOUT";
        } else {
            lp_outcome = "UNEXPECTED";
        }
    }

    Observed Observe()
    {
        Observed o;
        o.close_http_status = close_http_status;
        o.resp_conn_close = resp_conn_close;
        o.resp_dup_conn_ka = resp_dup_conn_ka;
        o.cli_keep_alive = cli_keep_alive;
        o.cli_disconnected = cli_disconnected;
        o.http_status = http_status;
        o.rpc_reply_kind = rpc_reply_kind;
        o.last_rpc_call = last_rpc_call;
        o.ipc_ret_kind = ipc_ret_kind;
        o.ipc_last_call = ipc_last_call;
        o.warmup = RPCIsInWarmup(nullptr) ? "IN_WARMUP" : "READY";
        o.rpc_running = IsRPCRunning();
        int ps = httpipc_http_pool_state();
        o.http_state = ps == 0 ? "RUNNING" : ps == 1 ? "INTERRUPTED" : "STOPPED";
        o.http_rpc_reg = (en_wl || en_life) ? httpipc_has_root_handler() : true;
        o.queued_req = queued_req;
        o.post_int_submit = post_int_submit;
        o.exec_after_stop = exec_after_stop;
        o.tip_height = tip_height;
        o.lp_shutdown_fired = lp_shutdown_fired;
        o.lp_outcome = lp_outcome;
        o.lp_interrupted_count = lp_interrupted_count;
        o.lp_tip_returned = lp_tip_returned;
        return o;
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "HttpNormalV11") == 0) {
            RunSlice1("POST /ok HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\n{}");
            return true;
        }
        if (std::strcmp(act, "HttpReqCloseV11") == 0) {
            RunSlice1("POST /ok HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 2\r\n\r\n{}");
            return true;
        }
        if (std::strcmp(act, "HttpBoomV11") == 0) {
            RunSlice1("POST /boom HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\n{}");
            return true;
        }
        if (std::strcmp(act, "HttpBoomV10Ka") == 0) {
            RunSlice1("POST /boom HTTP/1.0\r\nHost: x\r\nConnection: keep-alive\r\nContent-Length: 2\r\n\r\n{}");
            return true;
        }
        if (std::strcmp(act, "InitWlNone") == 0) {
            InitWhitelist({}, false);
            return true;
        }
        if (std::strcmp(act, "InitWlAllow") == 0) {
            InitWhitelist({"alice:uptime"}, true);
            return true;
        }
        if (std::strcmp(act, "InitWlRevokedFirst") == 0) {
            InitWhitelist({"alice", "alice:uptime"}, true);
            return true;
        }
        if (std::strcmp(act, "InitWlRevokedSecond") == 0) {
            InitWhitelist({"alice:uptime", "alice"}, true);
            return true;
        }
        if (std::strcmp(act, "InitWlDefaultDeny") == 0) {
            InitWhitelist({}, true);
            return true;
        }
        if (std::strcmp(act, "HttpCallSingleUptime") == 0) {
            RunHttpJsonRpc("SINGLE_UPTIME", R"({"jsonrpc":"2.0","method":"uptime","id":1})");
            return true;
        }
        if (std::strcmp(act, "HttpCallSingleNotif") == 0) {
            RunHttpJsonRpc("SINGLE_NOTIF", R"({"jsonrpc":"2.0","method":"uptime"})");
            return true;
        }
        if (std::strcmp(act, "HttpCallBatchMissingMethod") == 0) {
            RunHttpJsonRpc("BATCH_MISSING", R"([{"jsonrpc":"2.0","id":1},{"jsonrpc":"2.0","method":"uptime","id":2}])");
            return true;
        }
        if (std::strcmp(act, "HttpCallBatchNonObj") == 0) {
            RunHttpJsonRpc("BATCH_NONOBJ", R"([1,{"jsonrpc":"2.0","method":"uptime","id":2}])");
            return true;
        }
        if (std::strcmp(act, "HttpCallBatchForbidden") == 0) {
            RunHttpJsonRpc("BATCH_FORBID", R"([{"jsonrpc":"2.0","method":"uptime","id":1},{"jsonrpc":"2.0","method":"help","id":2}])");
            return true;
        }
        if (std::strcmp(act, "IpcCallNotif") == 0) {
            RunIpcCall("NOTIF", R"({"jsonrpc":"2.0","method":"uptime"})", false);
            return true;
        }
        if (std::strcmp(act, "IpcCallForbidden") == 0) {
            RunIpcCall("FORBIDDEN", R"({"jsonrpc":"2.0","method":"help","id":1})", false);
            return true;
        }
        if (std::strcmp(act, "FinishWarmup") == 0) {
            SetRPCWarmupFinished();
            return true;
        }
        if (std::strcmp(act, "CallV1Now") == 0) {
            RunHttpJsonRpc("V1_UPTIME", R"({"method":"uptime","id":1})");
            return true;
        }
        if (std::strcmp(act, "CallV2Now") == 0) {
            RunHttpJsonRpc("V2_UPTIME", R"({"jsonrpc":"2.0","method":"uptime","id":1})");
            return true;
        }
        if (std::strcmp(act, "EnqueueHttpRpc") == 0) {
            DoEnqueueHttpRpc();
            return true;
        }
        if (std::strcmp(act, "RunInterruptSeq") == 0) {
            InterruptHTTPServer();
            InterruptHTTPRPC();
            InterruptRPC();
            http_state = "INTERRUPTED";
            return true;
        }
        if (std::strcmp(act, "SubmitAfterInterrupt") == 0) {
            DoSubmitAfterInterrupt();
            return true;
        }
        if (std::strcmp(act, "RunShutdownStopRpc") == 0) {
            StopHTTPRPC();
            StopRPC();
            return true;
        }
        if (std::strcmp(act, "RunShutdownStopHttp") == 0) {
            DoStopHttpAndReadQueued();
            return true;
        }
        if (std::strcmp(act, "IpcCallNow") == 0) {
            RunIpcCall("UPTIME", R"({"jsonrpc":"2.0","method":"uptime","id":1})", true);
            return true;
        }
        if (std::strcmp(act, "LpOneWaiterInterrupt") == 0) {
            DoLpOneInterrupt();
            return true;
        }
        if (std::strcmp(act, "LpTwoWaitersInterrupt") == 0) {
            DoLpTwoInterrupt();
            return true;
        }
        if (std::strcmp(act, "LpTwoWaitersBlockTip") == 0) {
            DoLpTwoBlockTip();
            return true;
        }
        if (std::strcmp(act, "LpTwoWaitersShutdown") == 0) {
            DoLpTwoShutdown();
            return true;
        }
        return false;
    }
};

struct VarIdx {
    int closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected;
    int wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall;
    int warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop;
    int tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned;
};

Harness* g_core = nullptr;
size_t g_reset_count = 0;
constexpr size_t HARNESS_REFRESH_PERIOD = 250;
VarIdx g_v;
int g_nvars = 0;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

void cleanup_core()
{
    delete g_core;
    g_core = nullptr;
    tlac_common::cleanup_pid_tmp();
}

void reset_harness()
{
    if (!g_core || (g_core->en_lp && ++g_reset_count >= HARNESS_REFRESH_PERIOD)) {
        delete g_core;
        g_core = nullptr;
        tlac_common::global_tmp().ensure("httpipc_tlac");
        g_core = new Harness();
        g_reset_count = 0;
    }
    g_core->Reset();
}

void on_exit_cleanup()
{
    if (!tlac_common::is_bfs_mode() && tlac_common::env_flag("TLAC_STATS", false) && g_total_runs > 0) {
        uint64_t max_d = 0, cum = 0, med = 0;
        uint64_t half = (g_total_runs + 1) / 2;
        for (size_t i = 0; i < g_depth_hist.size(); ++i) {
            if (g_depth_hist[i] > 0) max_d = i;
            if (cum < half && cum + g_depth_hist[i] >= half) med = i;
            cum += g_depth_hist[i];
        }
        std::fprintf(stderr, "TLAC_STATS runs=%llu median_depth=%llu max_depth=%llu\n",
                     (unsigned long long)g_total_runs, (unsigned long long)med, (unsigned long long)max_d);
        tlac_fuzz_stats_report(stderr);
    }
    cleanup_core();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);

    tlac_common::init_model();
    g_nvars = tlac_fuzz_nvars();
    if (g_nvars > 64) std::abort();

    g_v.closeHttpStatus = tlac_common::var_index("closeHttpStatus");
    g_v.respConnClose = tlac_common::var_index("respConnClose");
    g_v.respDupConnKa = tlac_common::var_index("respDupConnKa");
    g_v.cliKeepAlive = tlac_common::var_index("cliKeepAlive");
    g_v.cliDisconnected = tlac_common::var_index("cliDisconnected");
    g_v.wlMode = tlac_common::var_index("wlMode");
    g_v.httpStatus = tlac_common::var_index("httpStatus");
    g_v.rpcReplyKind = tlac_common::var_index("rpcReplyKind");
    g_v.lastRpcCall = tlac_common::var_index("lastRpcCall");
    g_v.ipcRetKind = tlac_common::var_index("ipcRetKind");
    g_v.ipcLastCall = tlac_common::var_index("ipcLastCall");
    g_v.warmup = tlac_common::var_index("warmup");
    g_v.rpcState = tlac_common::var_index("rpcState");
    g_v.httpState = tlac_common::var_index("httpState");
    g_v.httpRpcReg = tlac_common::var_index("httpRpcReg");
    g_v.queuedReq = tlac_common::var_index("queuedReq");
    g_v.postIntSubmit = tlac_common::var_index("postIntSubmit");
    g_v.execAfterStop = tlac_common::var_index("execAfterStop");
    g_v.tipHeight = tlac_common::var_index("tipHeight");
    g_v.lpShutdownFired = tlac_common::var_index("lpShutdownFired");
    g_v.lpOutcome = tlac_common::var_index("lpOutcome");
    g_v.lpInterruptedCount = tlac_common::var_index("lpInterruptedCount");
    g_v.lpTipReturned = tlac_common::var_index("lpTipReturned");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 64> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    int m_chs = tlac_common::as_i32(vs[g_v.closeHttpStatus]);
    bool m_rcc = tlac_common::as_bool(vs[g_v.respConnClose]);
    bool m_rdck = tlac_common::as_bool(vs[g_v.respDupConnKa]);
    bool m_cka = tlac_common::as_bool(vs[g_v.cliKeepAlive]);
    bool m_cd = tlac_common::as_bool(vs[g_v.cliDisconnected]);
    std::string m_wl = tlac_common::as_str(vs[g_v.wlMode]);
    int m_hs = tlac_common::as_i32(vs[g_v.httpStatus]);
    std::string m_rrk = tlac_common::as_str(vs[g_v.rpcReplyKind]);
    std::string m_lrc = tlac_common::as_str(vs[g_v.lastRpcCall]);
    std::string m_irk = tlac_common::as_str(vs[g_v.ipcRetKind]);
    std::string m_ilc = tlac_common::as_str(vs[g_v.ipcLastCall]);
    std::string m_wu = tlac_common::as_str(vs[g_v.warmup]);
    std::string m_rs = tlac_common::as_str(vs[g_v.rpcState]);
    std::string m_hst = tlac_common::as_str(vs[g_v.httpState]);
    bool m_reg = tlac_common::as_bool(vs[g_v.httpRpcReg]);
    std::string m_qr = tlac_common::as_str(vs[g_v.queuedReq]);
    std::string m_pis = tlac_common::as_str(vs[g_v.postIntSubmit]);
    bool m_eas = tlac_common::as_bool(vs[g_v.execAfterStop]);
    int m_th = tlac_common::as_i32(vs[g_v.tipHeight]);
    bool m_lsf = tlac_common::as_bool(vs[g_v.lpShutdownFired]);
    std::string m_lo = tlac_common::as_str(vs[g_v.lpOutcome]);
    int m_lic = tlac_common::as_i32(vs[g_v.lpInterruptedCount]);
    int m_ltr = tlac_common::as_i32(vs[g_v.lpTipReturned]);

    if (m_chs != c.close_http_status || m_rcc != c.resp_conn_close || m_rdck != c.resp_dup_conn_ka ||
        m_cka != c.cli_keep_alive || m_cd != c.cli_disconnected ||
        m_hs != c.http_status || m_rrk != c.rpc_reply_kind || m_lrc != c.last_rpc_call ||
        m_irk != c.ipc_ret_kind || m_ilc != c.ipc_last_call || m_wu != c.warmup ||
        (m_rs == "RUNNING") != c.rpc_running || m_hst != c.http_state || m_reg != c.http_rpc_reg ||
        m_qr != c.queued_req || m_pis != c.post_int_submit || m_eas != c.exec_after_stop ||
        m_th != c.tip_height || m_lsf != c.lp_shutdown_fired || m_lo != c.lp_outcome ||
        m_lic != c.lp_interrupted_count || m_ltr != c.lp_tip_returned) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "httpipc step %zu (%s): mismatch "
            "model=(close=%d/%d%d%d%d wl=%s http=%d/%s/%s ipc=%s/%s life=%s/%s/%s/%d/%s/%s/%d lp=%d/%d/%s/%d/%d) "
            "core=(close=%d/%d%d%d%d wl=%s http=%d/%s/%s ipc=%s/%s life=%s/%s/%s/%d/%s/%s/%d lp=%d/%d/%s/%d/%d)",
            step, act,
            m_chs, (int)m_rcc, (int)m_rdck, (int)m_cka, (int)m_cd,
            m_wl.c_str(), m_hs, m_rrk.c_str(), m_lrc.c_str(), m_irk.c_str(), m_ilc.c_str(),
            m_wu.c_str(), m_rs.c_str(), m_hst.c_str(), (int)m_reg, m_qr.c_str(), m_pis.c_str(), (int)m_eas,
            m_th, (int)m_lsf, m_lo.c_str(), m_lic, m_ltr,
            c.close_http_status, (int)c.resp_conn_close, (int)c.resp_dup_conn_ka, (int)c.cli_keep_alive, (int)c.cli_disconnected,
            m_wl.c_str(), c.http_status, c.rpc_reply_kind.c_str(), c.last_rpc_call.c_str(), c.ipc_ret_kind.c_str(), c.ipc_last_call.c_str(),
            c.warmup.c_str(), c.rpc_running ? "RUNNING" : "NOT_RUNNING", c.http_state.c_str(), (int)c.http_rpc_reg, c.queued_req.c_str(), c.post_int_submit.c_str(), (int)c.exec_after_stop,
            c.tip_height, (int)c.lp_shutdown_fired, c.lp_outcome.c_str(), c.lp_interrupted_count, c.lp_tip_returned);
    }
    return true;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            reset_harness();
            return check_refinement(g_core->Observe(), 0, "Init", false);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) return tlac_common::mismatch(false, "unknown action: %s", act);
            return check_refinement(g_core->Observe(), step_idx, act, false);
        },
        cleanup_core);
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            reset_harness();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) tlac_common::mismatch(true, "unknown action: %s", act);
            check_refinement(g_core->Observe(), step_idx, act, true);
            reached = step_idx;
            return true;
        });
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
