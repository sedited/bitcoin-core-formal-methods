#include "../../../tools/fuzz_tlac_common.h"
#include "http_cfg.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cerrno>
#include <condition_variable>
#include <cstddef>
#include <deque>
#include <functional>
#include <future>
#include <memory>
#include <optional>
#include <netinet/in.h>
#include <pthread.h>
#include <queue>
#include <ranges>
#include <sys/socket.h>
#include <string>
#include <thread>
#include <type_traits>
#include <utility>
#include <vector>

#include <netaddress.h>
#include <rpc/protocol.h>
#include <sync.h>
#include <tinyformat.h>
#include <util/check.h>
#include <util/expected.h>
#include <util/sock.h>
#include <util/strencodings.h>
#include <util/thread.h>
#include <util/time.h>
#include <util/translation.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

#define private public
#include <httpserver.h>
#include <util/threadpool.h>
#undef private

namespace {

struct SendRun {
    std::thread th;
    std::atomic<int> paused{0};
    std::atomic<int> go{0};
    std::atomic<bool> done{false};
    void* mtx{nullptr};
    bool first{true};
};

thread_local SendRun* tl_run = nullptr;

void run_pause()
{
    SendRun* r = tl_run;
    int n = r->paused.load() + 1;
    r->paused.store(n);
    r->paused.notify_all();
    int g;
    while ((g = r->go.load()) < n) r->go.wait(g);
}

}

extern "C" int __real_pthread_mutex_lock(pthread_mutex_t* m);
extern "C" int __real_pthread_mutex_unlock(pthread_mutex_t* m);

extern "C" int __wrap_pthread_mutex_lock(pthread_mutex_t* m)
{
    if (tl_run && static_cast<void*>(m) == tl_run->mtx && tl_run->first) {
        tl_run->first = false;
        run_pause();
    }
    return __real_pthread_mutex_lock(m);
}

extern "C" int __wrap_pthread_mutex_unlock(pthread_mutex_t* m)
{
    int rc = __real_pthread_mutex_unlock(m);
    if (tl_run && static_cast<void*>(m) == tl_run->mtx) run_pause();
    return rc;
}

namespace {

constexpr size_t MAX_STEPS = 48;

struct VarIdx {
    int s{-1};
    int net{-1};
    int cli{-1};
    int pool{-1};
    int w{-1};
    int io{-1};
    int m{-1};
};

VarIdx g_v;
bool g_initialized = false;
std::vector<std::vector<HttpScriptReq>> g_script;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    g_script = http_script();
    SetMockTime(std::chrono::seconds{HTTP_CLOCK_NOW});
    tlac_common::init_model();
    g_v.s = tlac_common::var_index("s");
    g_v.net = tlac_common::var_index("net");
    g_v.cli = tlac_common::var_index("cli");
    g_v.pool = tlac_common::var_index("pool");
    g_v.w = tlac_common::var_index("w");
    g_v.io = tlac_common::var_index("io");
    g_v.m = tlac_common::var_index("m");
}

void write_no_store_error(HTTPRequest& req, HTTPStatusCode status, std::string_view reply = {})
{
    req.WriteHeader("Cache-Control", "no-store");
    req.WriteReply(status, reply);
}

struct InPkt {
    int r;
    int pt;
    bool cl;
    int body;
    int ver;
    int close_kind;
};

HTTPRequestMethod expected_method_for(int body, int ver)
{
    if (body == 1 || body == 2 || body == 6 || body == 9) return HTTPRequestMethod::POST;
    if (body == 5) return (ver == 9) ? HTTPRequestMethod::HEAD : HTTPRequestMethod::PUT;
    return HTTPRequestMethod::GET;
}

std::string make_pkt_bytes(const InPkt& p)
{
    if (p.pt == 3) {
        if (p.ver == 2) return "GET / HTTP/1.01\r\nHost: x\r\n\r\n";
        if (p.ver == 3) return "GET / HTTP/1.x\r\nHost: x\r\n\r\n";
        return "BAD\r\n\r\n";
    }
    if (p.pt == 4) {
        if (p.ver == 2) return "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n2000001\r\n";
        return "POST /r" + std::to_string(p.r) + " HTTP/1.1\r\nHost: x\r\nContent-Length: 33554433\r\n\r\n";
    }
    if (p.body == 8) {
        if (p.pt == 8) return "GET /";
        return " HTTP/1.1\r\nHost: x\r\n\r\n";
    }
    if (p.body == 9) {
        if (p.pt == 9) return "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n2";
        return "\r\nab\r\n0\r\n\r\n";
    }
    if (p.body == 5) {
        if (p.ver == 9) return "HEAD / HTTP/1.9\r\nHost: x\r\n\r\n";
        std::string head = "PUT / HTTP/1.1\r\nHost: x\r\n";
        if (p.cl) head += "Connection: close\r\n";
        return head + "\r\n";
    }
    if (p.body == 6) {
        std::string head = "POST / HTTP/1.1\r\nHost: x\r\n";
        if (p.cl) head += "Connection: close\r\n";
        head += "Transfer-Encoding: chunked\r\n\r\n";
        if (p.pt == 0) return head + "2\r\nab\r\n0\r\n\r\n";
        if (p.pt == 1) return head + "2\r\nab";
        return "\r\n0\r\n\r\n";
    }
    if (p.body == 4) {
        if (p.pt == 1) return "GET /r" + std::to_string(p.r) + " HTTP/1.1\r\n";
        if (p.pt == 5) return "Host: x\r\n";
        if (p.pt == 2) return "\r\n";
        return "GET /r" + std::to_string(p.r) + " HTTP/1.1\r\nHost: x\r\n\r\n";
    }
    if (p.body == 2) {
        std::string head = "POST /r" + std::to_string(p.r) + " HTTP/1.1\r\nHost: x\r\n";
        if (p.cl) head += "Connection: close\r\n";
        head += "Transfer-Encoding: chunked\r\n\r\n";
        if (p.pt == 0) return head + "2;ext=1\r\nab\r\n2\r\ncd\r\n0\r\nX-Tr: 1\r\n\r\n";
        if (p.pt == 1) return head + "4;k=v\r\nab";
        return "cd\r\n0\r\n\r\n";
    }
    if (p.body == 3) {
        std::string req_line = "GET /r" + std::to_string(p.r) + " HTTP/1.0\r\n";
        std::string hdrs = "Host: x\r\n";
        if (!p.cl) hdrs += "Connection: keep-alive\r\n";
        hdrs += "\r\n";
        if (p.pt == 0) return req_line + hdrs;
        if (p.pt == 1) return req_line;
        return hdrs;
    }
    if (p.body == 1) {
        std::string head = "POST /r" + std::to_string(p.r) + " HTTP/1.1\r\nHost: x\r\n";
        if (p.cl) head += "Connection: close\r\n";
        head += "Content-Length: 4\r\n\r\n";
        if (p.pt == 0) return head + "abcd";
        if (p.pt == 1) return head + "ab";
        return "cd";
    }
    std::string target = (p.r == 1) ? "/" : ("/r" + std::to_string(p.r));
    std::string req_line = "GET " + target + " HTTP/1.1\r\n";
    std::string hdrs = "Host: x\r\n";
    if (p.cl) hdrs += "Connection: close\r\n";
    hdrs += "\r\n";
    if (p.pt == 0) return req_line + hdrs;
    if (p.pt == 1) return req_line;
    return hdrs;
}

struct FakeSockState {
    std::deque<InPkt> in_q;
    std::deque<size_t> out_unit_sizes;
    std::deque<HTTPRequestMethod> expected_methods;
    std::string wire;
    int send_units{0};
    int recv_pkts{0};
    bool peer_closed{false};
};

class FakeClientSock : public Sock {
public:
    int cid;
    std::shared_ptr<FakeSockState> state;

    FakeClientSock(int id, std::shared_ptr<FakeSockState> st)
        : Sock(static_cast<SOCKET>(10000 + id)), cid(id), state(std::move(st)) {}
    ~FakeClientSock() override { m_socket = INVALID_SOCKET; }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        if (state->peer_closed || state->send_units < 0) {
            errno = EPIPE;
            return -1;
        }
        if (state->send_units == 0) {
            errno = EWOULDBLOCK;
            return -1;
        }
        size_t budget = 0;
        int n = state->send_units;
        state->send_units = 0;
        while (n > 0 && !state->out_unit_sizes.empty()) {
            budget += state->out_unit_sizes.front();
            state->out_unit_sizes.pop_front();
            --n;
        }
        if (budget == 0) budget = len;
        if (budget > len) budget = len;
        state->wire.append(static_cast<const char*>(data), budget);
        return static_cast<ssize_t>(budget);
    }

    ssize_t Recv(void* buf, size_t len, int) const override
    {
        if (state->in_q.empty()) {
            errno = EWOULDBLOCK;
            return -1;
        }
        if (state->in_q.front().close_kind == 1) {
            return 0;
        }
        if (state->in_q.front().close_kind == 2) {
            errno = ECONNRESET;
            return -1;
        }
        int n = state->recv_pkts;
        state->recv_pkts = 0;
        std::string out;
        while (n > 0 && !state->in_q.empty() && state->in_q.front().close_kind == 0) {
            out += make_pkt_bytes(state->in_q.front());
            state->in_q.pop_front();
            --n;
        }
        if (out.empty()) {
            errno = EWOULDBLOCK;
            return -1;
        }
        size_t cp = std::min(len, out.size());
        std::memcpy(buf, out.data(), cp);
        return static_cast<ssize_t>(cp);
    }

    int SetSockOpt(int, int, const void*, socklen_t) const override { return 0; }
    bool IsSelectable() const override { return true; }
};

class FakeListenSock : public Sock {
public:
    mutable std::deque<std::pair<int, std::unique_ptr<FakeClientSock>>> pending;

    FakeListenSock() : Sock(static_cast<SOCKET>(9999)) {}
    ~FakeListenSock() override { m_socket = INVALID_SOCKET; }

    std::unique_ptr<Sock> Accept(sockaddr* addr, socklen_t* addr_len) const override
    {
        if (pending.empty()) {
            errno = EWOULDBLOCK;
            return nullptr;
        }
        auto item = std::move(pending.front());
        pending.pop_front();
        if (addr && addr_len && *addr_len >= sizeof(sockaddr_in)) {
            sockaddr_in sin{};
            sin.sin_family = AF_INET;
            sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            sin.sin_port = htons(static_cast<uint16_t>(20000 + item.first));
            std::memcpy(addr, &sin, sizeof(sin));
            *addr_len = sizeof(sin);
        }
        return std::move(item.second);
    }

    int SetSockOpt(int, int, const void*, socklen_t) const override { return 0; }
    bool IsSelectable() const override { return true; }
};

struct ClientTrack {
    std::string pre_conn{"none"};
    std::string cli_st{"out"};
    bool ever_opened{false};
    std::shared_ptr<FakeSockState> sock_state;
    std::weak_ptr<HTTPRemoteClient> client;
    std::unique_ptr<FakeClientSock> pending_sock;
};

struct WorkerSlot {
    std::shared_ptr<HTTPRequest> req;
    std::shared_ptr<HTTPRemoteClient> cli;
    int cid{0};
    std::unique_ptr<SendRun> run;

    void wait_change(int seen)
    {
        while (run->paused.load() == seen) run->paused.wait(seen);
    }

    void start(void* mtx, std::function<void()> fn)
    {
        run = std::make_unique<SendRun>();
        run->mtx = mtx;
        SendRun* r = run.get();
        r->th = std::thread([r, fn = std::move(fn)] {
            tl_run = r;
            fn();
            tl_run = nullptr;
            r->done.store(true);
            r->paused.fetch_add(1);
            r->paused.notify_all();
        });
        wait_change(0);
    }

    void resume()
    {
        if (!run || run->done.load()) return;
        int k = run->paused.load();
        run->go.store(k);
        run->go.notify_all();
        wait_change(k);
    }

    void finish()
    {
        if (!run) return;
        while (!run->done.load()) resume();
        run->th.join();
        run.reset();
    }
};

const char* req_state_str(const HTTPRequest* req)
{
    if (!req) return "null";
    switch (req->GetState()) {
    case HTTPRequest::State::Init: return "init";
    case HTTPRequest::State::NeedsHeaders:
    case HTTPRequest::State::NeedsBody: return "partial";
    case HTTPRequest::State::Complete: return "complete";
    case HTTPRequest::State::Error: return "error";
    }
    return "null";
}

struct ReplySnap {
    int major{1};
    int minor{1};
    int st{0};
    std::string rs;
    std::vector<std::pair<std::string, std::string>> hs;
    size_t bl{0};

    bool operator==(const ReplySnap&) const = default;
};

std::string reply_str(const ReplySnap& r)
{
    std::string o = "HTTP/" + std::to_string(r.major) + "." + std::to_string(r.minor) + " " + std::to_string(r.st) + " " + r.rs;
    for (const auto& [k, v] : r.hs) o += " [" + k + ": " + v + "]";
    return o + " body=" + std::to_string(r.bl);
}

bool parse_replies(std::string_view b, std::vector<ReplySnap>& out)
{
    size_t pos = 0;
    while (pos < b.size()) {
        ReplySnap r;
        size_t eol = b.find("\r\n", pos);
        if (eol == std::string_view::npos) return false;
        std::string_view line = b.substr(pos, eol - pos);
        pos = eol + 2;
        if (line.size() < 13 || line.compare(0, 5, "HTTP/") != 0 || line[6] != '.' || line[8] != ' ' || line[12] != ' ') return false;
        if (line[5] < '0' || line[5] > '9' || line[7] < '0' || line[7] > '9') return false;
        r.major = line[5] - '0';
        r.minor = line[7] - '0';
        auto code = ToIntegral<int>(line.substr(9, 3));
        if (!code) return false;
        r.st = *code;
        r.rs = std::string(line.substr(13));
        std::optional<size_t> clen;
        while (true) {
            eol = b.find("\r\n", pos);
            if (eol == std::string_view::npos) return false;
            std::string_view h = b.substr(pos, eol - pos);
            pos = eol + 2;
            if (h.empty()) break;
            size_t sep = h.find(": ");
            if (sep == std::string_view::npos) return false;
            r.hs.emplace_back(std::string(h.substr(0, sep)), std::string(h.substr(sep + 2)));
            if (r.hs.back().first == "Content-Length") {
                auto n = ToIntegral<size_t>(r.hs.back().second);
                if (!n) return false;
                clen = *n;
            }
        }
        size_t rest = b.size() - pos;
        if ((r.st >= 100 && r.st < 200) || r.st == 204 || r.st == 304) {
            r.bl = 0;
        } else if (clen) {
            if (*clen > rest) return false;
            r.bl = *clen;
        } else {
            r.bl = rest;
        }
        pos += r.bl;
        out.push_back(std::move(r));
    }
    return true;
}

struct ModelClientSnap {
    std::string conn;
    bool rbuf_empty{true};
    std::string req_st;
    int req_r{0};
    bool rbusy{false};
    bool cbusy{false};
    bool sready{false};
    bool sbuf_empty{true};
    bool ka{false};
    bool disc{false};
    bool stale{false};
    std::string io_ev;
    bool io_occ{false};
    std::string cli_st;
    size_t net_in_len{0};
    size_t net_out_len{0};
    int last_pkt_r{0};
    int last_pkt_pt{0};
    std::vector<ReplySnap> hist;
};

struct ModelWorkerSnap {
    std::string pc;
    int c{0};
    int r{0};
};

struct ModelSnap {
    int open_cnt{0};
    int listen_cnt{1};
    bool disp_reject{false};
    bool stop_acc{false};
    bool disc_all{false};
    bool int_net{false};
    bool has_io{false};
    bool has_io_occ{false};
    bool io_lpoll{false};
    bool io_occ_l{false};
    int io_i{0};
    std::set<int> io_snap;
    size_t pool_q_len{0};
    bool pool_int{false};
    bool pool_on{true};
    std::vector<ModelWorkerSnap> w;
    std::vector<ModelClientSnap> c;
};

int pkt_kind_code(const char* p)
{
    if (std::strcmp(p, "full") == 0) return 0;
    if (std::strcmp(p, "head") == 0) return 1;
    if (std::strcmp(p, "tail") == 0) return 2;
    if (std::strcmp(p, "bad") == 0) return 3;
    if (std::strcmp(p, "toolarge") == 0) return 4;
    if (std::strcmp(p, "mid") == 0) return 5;
    if (std::strcmp(p, "eof") == 0) return 6;
    if (std::strcmp(p, "rst") == 0) return 7;
    if (std::strcmp(p, "frag") == 0) return 8;
    if (std::strcmp(p, "cfrag") == 0) return 9;
    return 0;
}

ModelSnap read_model_snap()
{
    using namespace tlac_common;
    ModelSnap ms;
    tlac_v vs = cur_var(g_v.s);
    tlac_v vnet = cur_var(g_v.net);
    tlac_v vcli = cur_var(g_v.cli);
    tlac_v vpool = cur_var(g_v.pool);
    tlac_v vw = cur_var(g_v.w);
    tlac_v vio = cur_var(g_v.io);
    tlac_v vm = cur_var(g_v.m);

    const char* m_pc = as_cstr(rec_get(vm, "pc"));
    ms.listen_cnt = (std::strcmp(m_pc, "done") == 0) ? 0 : 1;
    ms.disp_reject = (std::strcmp(as_cstr(rec_get(vm, "disp")), "reject") == 0);
    ms.stop_acc = rec_bool(vm, "stopAcc");
    ms.disc_all = rec_bool(vm, "discAll");
    ms.int_net = rec_bool(vm, "intNet");

    const char* io_pc = as_cstr(rec_get(vio, "pc"));
    ms.has_io_occ = (std::strcmp(io_pc, "svc") == 0 ||
                     std::strcmp(io_pc, "read") == 0 ||
                     std::strcmp(io_pc, "listen") == 0 ||
                     std::strcmp(io_pc, "disc") == 0);
    ms.has_io = (std::strcmp(io_pc, "wait") == 0 || ms.has_io_occ);
    ms.io_lpoll = ms.has_io && rec_bool(vio, "lpoll");
    ms.io_occ_l = rec_bool(vio, "occL");
    ms.io_i = static_cast<int>(rec_int(vio, "i"));
    for (int64_t x : to_int_set(rec_get(vio, "snap"))) ms.io_snap.insert(static_cast<int>(x));
    tlac_v vio_ev = rec_get(vio, "ev");
    tlac_v vio_occ = rec_get(vio, "occ");

    ms.pool_q_len = tlac_v_len(rec_get(vpool, "q"));
    ms.pool_int = rec_bool(vpool, "int");
    ms.pool_on = rec_bool(vpool, "on");

    ms.w.resize(HTTP_NW + 1);
    for (int x = 0; x <= HTTP_NW; ++x) {
        tlac_v wx = fcn_get_int(vw, x);
        const char* pc = as_cstr(rec_get(wx, "pc"));
        ms.w[x].pc = pc;
        ms.w[x].c = static_cast<int>(rec_int(wx, "c"));
        ms.w[x].r = static_cast<int>(rec_int(wx, "r"));
    }

    ms.c.resize(HTTP_NC + 1);
    for (int i = 1; i <= HTTP_NC; ++i) {
        tlac_v sc = fcn_get_int(vs, i);
        tlac_v nc = fcn_get_int(vnet, i);
        tlac_v cc = fcn_get_int(vcli, i);
        auto& cs = ms.c[i];
        cs.conn = rec_str(sc, "conn");
        if (cs.conn == "open") ms.open_cnt++;
        cs.rbuf_empty = (tlac_v_len(rec_get(sc, "rbuf")) == 0);
        cs.req_st = rec_str(rec_get(sc, "req"), "st");
        cs.req_r = static_cast<int>(rec_int(rec_get(sc, "req"), "r"));
        cs.rbusy = rec_bool(sc, "rbusy");
        cs.cbusy = rec_bool(sc, "cbusy");
        cs.sready = rec_bool(sc, "sready");
        cs.sbuf_empty = (tlac_v_len(rec_get(sc, "sbuf")) == 0);
        cs.ka = rec_bool(sc, "ka");
        cs.disc = rec_bool(sc, "disc");
        cs.stale = rec_bool(sc, "stale");
        cs.io_ev = ms.has_io ? fcn_str_at(vio_ev, i) : "none";
        cs.io_occ = fcn_bool_at(vio_occ, i);
        cs.cli_st = rec_str(cc, "st");
        tlac_v vh = rec_get(sc, "hist");
        for (size_t k = 1; k <= tlac_v_len(vh); ++k) {
            tlac_v hr = fcn_get_int(vh, static_cast<int64_t>(k));
            ReplySnap rp;
            rp.minor = static_cast<int>(rec_int(hr, "ver"));
            rp.st = static_cast<int>(rec_int(hr, "st"));
            rp.rs = rec_str(hr, "rs");
            rp.bl = static_cast<size_t>(rec_int(hr, "bl"));
            tlac_v vhs = rec_get(hr, "hs");
            for (size_t e = 1; e <= tlac_v_len(vhs); ++e) {
                tlac_v he = fcn_get_int(vhs, static_cast<int64_t>(e));
                int64_t n = rec_int(he, "n");
                rp.hs.emplace_back(rec_str(he, "k"), n >= 0 ? std::to_string(n) : rec_str(he, "v"));
            }
            cs.hist.push_back(std::move(rp));
        }
        tlac_v nin = rec_get(nc, "in");
        tlac_v nout = rec_get(nc, "out");
        cs.net_in_len = tlac_v_len(nin);
        cs.net_out_len = tlac_v_len(nout);
        if (cs.net_in_len > 0) {
            tlac_v last = fcn_get_int(nin, static_cast<int64_t>(cs.net_in_len));
            cs.last_pkt_r = static_cast<int>(rec_int(last, "r"));
            cs.last_pkt_pt = pkt_kind_code(as_cstr(rec_get(last, "p")));
        }
    }
    return ms;
}

struct Session {
    std::unique_ptr<HTTPServer> server;
    std::shared_ptr<FakeListenSock> listen_sock;
    std::vector<ClientTrack> clients;
    std::unique_ptr<ThreadPool> pool;
    std::pair<int, std::shared_ptr<HTTPRequest>> popped;
    std::vector<WorkerSlot> workers;
    HTTPServer::IOReadiness io;
    bool has_io{false};
    bool disp_reject{false};
    int64_t steady_sec{1000};
    bool send_ret_mismatch{false};
    bool req_meta_mismatch{false};
    ModelSnap prev;

    void check_req_method(int cid, const HTTPRequest& req)
    {
        if (cid >= 1 && cid <= HTTP_NC && clients[cid].sock_state && !clients[cid].sock_state->expected_methods.empty()) {
            HTTPRequestMethod want = clients[cid].sock_state->expected_methods.front();
            clients[cid].sock_state->expected_methods.pop_front();
            if (req.GetRequestMethod() != want) req_meta_mismatch = true;
        }
    }

    int find_client_id(const HTTPRemoteClient* ptr) const
    {
        if (!ptr) return 0;
        for (int c = 1; c <= HTTP_NC; ++c) {
            if (auto sp = clients[c].client.lock()) {
                if (sp.get() == ptr) return c;
            }
        }
        return 0;
    }

    bool is_open(int c) const
    {
        auto sp = clients[c].client.lock();
        if (!sp) return false;
        return std::find(server->m_connected.begin(), server->m_connected.end(), sp) != server->m_connected.end();
    }

    ~Session() { teardown(); }

    void teardown()
    {
        for (auto& wk : workers) wk.finish();
        popped = {0, nullptr};
        if (pool) {
            LOCK(pool->m_mutex);
            pool->m_workers.clear();
            pool->m_interrupt = false;
            while (!pool->m_work_queue.empty()) pool->m_work_queue.pop();
        }
        workers.clear();
        if (server) {
            server->m_connected.clear();
            server->m_listen.clear();
        }
        listen_sock.reset();
        server.reset();
        clients.clear();
    }

    void reset(const ModelSnap& init_snap)
    {
        teardown();
        workers.resize(HTTP_NW + 1);
        io = HTTPServer::IOReadiness{};
        has_io = false;
        disp_reject = false;
        steady_sec = 1000;
        MockableSteadyClock::SetMockTime(std::chrono::seconds{steady_sec});
        send_ret_mismatch = false;
        req_meta_mismatch = false;
        clients.resize(HTTP_NC + 1);
        if (!pool) pool = std::make_unique<ThreadPool>("http");
        {
            LOCK(pool->m_mutex);
            pool->m_interrupt = false;
            pool->m_workers.resize(HTTP_NW);
        }

        server = std::make_unique<HTTPServer>([this](std::unique_ptr<HTTPRequest>&& req) {
            int cid = find_client_id(req->GetClient().get());
            check_req_method(cid, *req);
            if (static_cast<int>(pool->WorkQueueSize()) >= HTTP_Q_DEPTH) {
                if (cid > 0 && clients[cid].sock_state) {
                    clients[cid].sock_state->out_unit_sizes.push_back(1000000);
                }
                write_no_store_error(*req, HTTP_SERVICE_UNAVAILABLE, "Work queue depth exceeded");
                return;
            }
            std::shared_ptr<HTTPRequest> hreq{std::move(req)};
            bool ok_submit = false;
            if (hreq->GetRequestMethod() == HTTPRequestMethod::PUT) {
                auto res = pool->Submit(std::array<std::function<void()>, 1>{[this, cid, req = hreq]() mutable {
                    popped = {cid, std::move(req)};
                }});
                ok_submit = res.has_value();
            } else {
                auto res = pool->Submit([this, cid, req = hreq]() mutable {
                    popped = {cid, std::move(req)};
                });
                ok_submit = res.has_value();
            }
            if (!ok_submit) {
                assert(hreq.use_count() == 1);
                if (cid > 0 && clients[cid].sock_state) {
                    clients[cid].sock_state->out_unit_sizes.push_back(1000000);
                }
                write_no_store_error(*hreq, HTTP_SERVICE_UNAVAILABLE, "Request rejected during server shutdown");
                return;
            }
        });

        in_addr ina{};
        ina.s_addr = htonl(INADDR_LOOPBACK);
        server->m_allow_subnets.push_back(CSubNet(CNetAddr(ina)));
        server->SetMaxConnections(HTTP_MAX_CONN);
        server->SetServerTimeout(std::chrono::seconds{HTTP_TIMEOUT_ON ? 10 : 0});

        listen_sock = std::make_shared<FakeListenSock>();
        server->m_listen.push_back(listen_sock);
        prev = init_snap;
    }

    bool check_state(const ModelSnap& ms, bool abort_on_fail) const
    {
        if (send_ret_mismatch || req_meta_mismatch) {
            if (abort_on_fail) {
                std::fprintf(stderr, "hook mismatch: send_ret=%d req_meta=%d\n",
                             send_ret_mismatch ? 1 : 0, req_meta_mismatch ? 1 : 0);
                std::abort();
            }
            return false;
        }
        int open_cnt = static_cast<int>(server->GetConnectionsCount());
        int listen_cnt = static_cast<int>(server->GetListeningSocketCount());
        bool stop_acc = server->m_stop_accepting;
        bool disc_all = server->m_disconnect_all_clients;
        bool io_lpoll = false;
        if (has_io && listen_sock) {
            auto it = io.events_per_sock.find(listen_sock);
            if (it != io.events_per_sock.end() && (it->second.requested & Sock::RecvEvent)) {
                io_lpoll = true;
            }
        }
        size_t q_len = pool->WorkQueueSize();
        bool p_int = false;
        bool p_on = false;
        {
            LOCK(pool->m_mutex);
            p_int = pool->m_interrupt;
            p_on = !pool->m_workers.empty();
        }
        if (open_cnt != ms.open_cnt || listen_cnt != ms.listen_cnt ||
            disp_reject != ms.disp_reject ||
            stop_acc != ms.stop_acc || disc_all != ms.disc_all ||
            io_lpoll != ms.io_lpoll || q_len != ms.pool_q_len ||
            p_int != ms.pool_int || p_on != ms.pool_on) {
            if (abort_on_fail) {
                std::fprintf(stderr, "top mismatch: open=%d/%d listen=%d/%d disp=%d/%d stop=%d/%d disc=%d/%d lpoll=%d/%d q=%zu/%zu\n",
                             ms.open_cnt, open_cnt, ms.listen_cnt, listen_cnt,
                             ms.disp_reject ? 1 : 0, disp_reject ? 1 : 0,
                             ms.stop_acc ? 1 : 0, stop_acc ? 1 : 0,
                             ms.disc_all ? 1 : 0, disc_all ? 1 : 0,
                             ms.io_lpoll ? 1 : 0, io_lpoll ? 1 : 0,
                             ms.pool_q_len, q_len);
                std::abort();
            }
            return false;
        }
        for (int x = 0; x <= HTTP_NW; ++x) {
            int mc = (ms.w[x].pc == "wait" || ms.w[x].pc == "exited") ? 0 : ms.w[x].c;
            if (mc != workers[x].cid) {
                if (abort_on_fail) std::abort();
                return false;
            }
        }
        for (int c = 1; c <= HTTP_NC; ++c) {
            std::string mconn = (ms.c[c].conn == "erased" || ms.c[c].conn == "dead") ? "gone" : ms.c[c].conn;
            bool m_rbuf_empty = true;
            std::string m_req_st = "null";
            bool m_has_req_since = false;
            bool m_rbusy = false, m_cbusy = false, m_sready = false, m_sbuf_empty = true, m_ka = false, m_disc = false;
            std::string m_io_ev = "none";
            if (mconn == "open") {
                m_rbuf_empty = ms.c[c].rbuf_empty;
                m_req_st = ms.c[c].req_st;
                m_has_req_since = (m_req_st == "partial" || m_req_st == "error" || (m_req_st == "init" && ms.c[c].req_r > 0));
                m_rbusy = ms.c[c].rbusy;
                m_cbusy = ms.c[c].cbusy;
                m_sready = ms.c[c].sready;
                m_sbuf_empty = ms.c[c].sbuf_empty;
                m_ka = ms.c[c].ka;
                m_disc = ms.c[c].disc;
                m_io_ev = ms.c[c].io_ev;
            }

            std::string cconn;
            bool c_rbuf_empty = true;
            std::string c_req_st = "null";
            bool c_has_req_since = false;
            bool c_rbusy = false, c_cbusy = false, c_sready = false, c_sbuf_empty = true, c_ka = false, c_disc = false;
            std::string c_io_ev = "none";
            bool c_io_err_occ = false;
            if (is_open(c)) {
                cconn = "open";
                auto sp = clients[c].client.lock();
                c_rbuf_empty = sp->ReceiveBufferEmpty();
                c_req_st = req_state_str(sp->GetRequest());
                c_has_req_since = sp->m_request_since.has_value();
                c_rbusy = sp->m_req_busy;
                c_cbusy = sp->m_connection_busy;
                c_sready = sp->ReadyToSend();
                {
                    LOCK(sp->m_send_mutex);
                    c_sbuf_empty = sp->m_send_buffer.empty();
                }
                c_ka = sp->m_keep_alive;
                c_disc = sp->m_disconnect;
                if (has_io) {
                    auto sock = sp->GetSock();
                    auto it = io.events_per_sock.find(sock);
                    if (it != io.events_per_sock.end()) {
                        if (it->second.requested & Sock::SendEvent) c_io_ev = "send";
                        else if (it->second.requested & Sock::RecvEvent) c_io_ev = "recv";
                        c_io_err_occ = (it->second.occurred & Sock::ErrorEvent) != 0;
                    }
                }
            } else if (clients[c].ever_opened) {
                cconn = "gone";
            } else {
                cconn = clients[c].pre_conn;
            }
            size_t c_net_in = clients[c].sock_state ? clients[c].sock_state->in_q.size() : 0;
            bool m_io_err_occ = (mconn == "open" && ms.has_io_occ && m_io_ev == "none") ? ms.c[c].io_occ : false;
            bool check_io_err_occ = (mconn == "open" && ms.has_io_occ && m_io_ev == "none") ? c_io_err_occ : false;

            if (mconn != cconn || m_rbuf_empty != c_rbuf_empty || m_req_st != c_req_st ||
                m_has_req_since != c_has_req_since ||
                m_rbusy != c_rbusy || m_cbusy != c_cbusy || m_sready != c_sready ||
                m_sbuf_empty != c_sbuf_empty || m_ka != c_ka || m_disc != c_disc ||
                m_io_ev != c_io_ev || m_io_err_occ != check_io_err_occ || ms.c[c].cli_st != clients[c].cli_st ||
                ms.c[c].net_in_len != c_net_in) {
                if (abort_on_fail) {
                    std::fprintf(stderr, "client %d mismatch: conn=%s/%s rbuf=%d/%d req=%s/%s rs=%d/%d rbusy=%d/%d cbusy=%d/%d sready=%d/%d sbuf=%d/%d ka=%d/%d disc=%d/%d ev=%s/%s cli=%s/%s nin=%zu/%zu\n",
                                 c, mconn.c_str(), cconn.c_str(),
                                 m_rbuf_empty ? 1 : 0, c_rbuf_empty ? 1 : 0,
                                 m_req_st.c_str(), c_req_st.c_str(),
                                 m_has_req_since ? 1 : 0, c_has_req_since ? 1 : 0,
                                 m_rbusy ? 1 : 0, c_rbusy ? 1 : 0,
                                 m_cbusy ? 1 : 0, c_cbusy ? 1 : 0,
                                 m_sready ? 1 : 0, c_sready ? 1 : 0,
                                 m_sbuf_empty ? 1 : 0, c_sbuf_empty ? 1 : 0,
                                 m_ka ? 1 : 0, c_ka ? 1 : 0,
                                 m_disc ? 1 : 0, c_disc ? 1 : 0,
                                 m_io_ev.c_str(), c_io_ev.c_str(),
                                 ms.c[c].cli_st.c_str(), clients[c].cli_st.c_str(),
                                 ms.c[c].net_in_len, c_net_in);
                    std::abort();
                }
                return false;
            }
            if (auto sp = clients[c].client.lock()) {
                static const std::string empty_wire;
                const std::string& wire = clients[c].sock_state ? clients[c].sock_state->wire : empty_wire;
                std::vector<ReplySnap> got;
                bool ok = false;
                {
                    LOCK(sp->m_send_mutex);
                    if (wire.empty()) {
                        std::string_view sv(reinterpret_cast<const char*>(sp->m_send_buffer.data()), sp->m_send_buffer.size());
                        ok = parse_replies(sv, got);
                    } else if (sp->m_send_buffer.empty()) {
                        ok = parse_replies(wire, got);
                    } else {
                        std::string stream = wire;
                        stream.append(reinterpret_cast<const char*>(sp->m_send_buffer.data()), sp->m_send_buffer.size());
                        ok = parse_replies(stream, got);
                    }
                }
                if (!ok || got != ms.c[c].hist) {
                    if (abort_on_fail) {
                        std::fprintf(stderr, "client %d reply mismatch (parsed=%d)\n", c, ok ? 1 : 0);
                        for (const auto& r : ms.c[c].hist) std::fprintf(stderr, "  model %s\n", reply_str(r).c_str());
                        for (const auto& r : got) std::fprintf(stderr, "  core  %s\n", reply_str(r).c_str());
                        std::abort();
                    }
                    return false;
                }
            }
        }
        return true;
    }

    int stepped_worker(const ModelSnap& cur, const char* from) const
    {
        for (int x = 0; x <= HTTP_NW; ++x) {
            if (prev.w[x].pc == from && cur.w[x].pc != from) return x;
        }
        return -1;
    }

    size_t send_buf_len(int x)
    {
        auto& wk = workers[x];
        if (!wk.cli) return 0;
        LOCK(wk.cli->m_send_mutex);
        return wk.cli->m_send_buffer.size();
    }

    void size_last_unit(int x, size_t added)
    {
        int c = workers[x].cid;
        if (c < 1 || c > HTTP_NC || !clients[c].sock_state) return;
        auto& units = clients[c].sock_state->out_unit_sizes;
        const auto q = g_script[prev.w[x].c - 1][prev.w[x].r - 1];
        size_t head = (q.out_kind == 0 && q.sz >= 2) ? 50 + 10 * static_cast<size_t>(q.sz - 2) : 0;
        if (!units.empty() && added > head) units.back() = added - head;
    }

    void begin_reply(int x)
    {
        auto& wk = workers[x];
        if (wk.run || !wk.req || !wk.cli) return;
        int c = wk.cid;
        const auto q = g_script[prev.w[x].c - 1][prev.w[x].r - 1];
        if (c >= 1 && c <= HTTP_NC && clients[c].sock_state) {
            auto& units = clients[c].sock_state->out_unit_sizes;
            if (q.out_kind == 0 && q.sz >= 2) {
                units.push_back(50);
                for (int u = 1; u < q.sz - 1; ++u) units.push_back(10);
                units.push_back(1000000);
            } else if (q.out_kind == 0 || q.out_kind == 1 || q.out_kind == 4 || q.out_kind == 7 || q.out_kind == 8 || q.out_kind == 9) {
                units.push_back(1000000);
            }
        }
        HTTPRequest* req = wk.req.get();
        wk.start(static_cast<void*>(wk.cli->m_send_mutex.native_handle()), [req, q] {
            if (q.out_kind == 0 || q.out_kind == 8 || q.out_kind == 9) {
                req->WriteReply(HTTP_OK, (q.sz >= 2) ? std::string(100, 'x') : std::string());
            } else if (q.out_kind == 1) {
                req->WriteHeader("Connection", "close");
                write_no_store_error(*req, HTTP_INTERNAL_SERVER_ERROR, "err");
            } else if (q.out_kind == 4) {
                req->WriteReply(HTTP_NO_CONTENT, std::string());
            } else if (q.out_kind == 7) {
                static const std::string big_body(33554305, 'x');
                req->WriteReply(HTTP_OK, big_body);
            }
        });
    }

    bool apply(const char* act, const ModelSnap& cur)
    {
        send_ret_mismatch = false;
        req_meta_mismatch = false;
        if (std::strcmp(act, "WKa") == 0) {
            int x = stepped_worker(cur, "ka");
            if (x >= 0) begin_reply(x);
            prev = cur;
            return true;
        }
        if (std::strcmp(act, "WAppend") == 0) {
            int x = stepped_worker(cur, "append");
            if (x >= 0) {
                begin_reply(x);
                size_t before = send_buf_len(x);
                workers[x].resume();
                size_last_unit(x, send_buf_len(x) - before);
            }
            prev = cur;
            return true;
        }
        if (std::strcmp(act, "WSetReady") == 0) {
            prev = cur;
            return true;
        }
        if (std::strcmp(act, "WOSend") == 0) {
            int x = stepped_worker(cur, "osend");
            if (x >= 0) {
                int ci = prev.w[x].c;
                int sn = (prev.c[ci].cli_st == "closed")
                    ? -1
                    : static_cast<int>(cur.c[ci].net_out_len) - static_cast<int>(prev.c[ci].net_out_len);
                if (clients[ci].sock_state) clients[ci].sock_state->send_units = sn;
                workers[x].resume();
            }
            prev = cur;
            return true;
        }
        if (std::strcmp(act, "WClear") == 0) {
            int x = stepped_worker(cur, "clear");
            if (x >= 0) {
                begin_reply(x);
                workers[x].resume();
                if (workers[x].run && workers[x].run->done.load()) workers[x].finish();
            }
            prev = cur;
            return true;
        }
        if (std::strcmp(act, "IOGen") == 0) {
            io = server->GenerateWaitSockets();
            has_io = true;
        } else if (std::strcmp(act, "IOWait") == 0) {
            if (has_io && listen_sock) {
                auto it = io.events_per_sock.find(listen_sock);
                if (it != io.events_per_sock.end()) {
                    it->second.occurred = cur.io_occ_l ? Sock::RecvEvent : 0;
                }
            }
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (has_io) {
                    if (auto sp = clients[c].client.lock()) {
                        auto sock = sp->GetSock();
                        auto it = io.events_per_sock.find(sock);
                        if (it != io.events_per_sock.end()) {
                            if (it->second.requested == 0) {
                                bool has_rst = false;
                                if (clients[c].sock_state) {
                                    for (const auto& pkt : clients[c].sock_state->in_q) {
                                        if (pkt.close_kind == 2) {
                                            has_rst = true;
                                            break;
                                        }
                                    }
                                }
                                it->second.occurred = has_rst ? Sock::ErrorEvent : 0;
                            } else {
                                it->second.occurred = cur.c[c].io_occ ? it->second.requested : 0;
                            }
                        }
                    }
                }
            }
        } else if (std::strcmp(act, "IOSvc") == 0) {
            int i = prev.io_i;
            if (!prev.int_net && i >= 1 && i <= HTTP_NC && prev.io_snap.contains(i)) {
                if (auto sp = clients[i].client.lock()) {
                    auto sock = sp->GetSock();
                    auto it = io.events_per_sock.find(sock);
                    Sock::Event occ = (it != io.events_per_sock.end()) ? it->second.occurred : 0;
                    bool send_ready = (occ & Sock::SendEvent) != 0;
                    bool recv_ready = (occ & Sock::RecvEvent) != 0;
                    bool err_ready = (occ & Sock::ErrorEvent) != 0;
                    if (send_ready) {
                        int sn = (prev.c[i].cli_st == "closed")
                            ? -1
                            : static_cast<int>(cur.c[i].net_out_len) - static_cast<int>(prev.c[i].net_out_len);
                        if (clients[i].sock_state) clients[i].sock_state->send_units = sn;
                        bool got_ok = sp->MaybeSendBytesFromBuffer();
                        bool want_ok = prev.c[i].sbuf_empty ||
                            !(prev.c[i].cli_st == "closed" || (cur.c[i].sbuf_empty && !prev.c[i].ka));
                        if (got_ok != want_ok) send_ret_mismatch = true;
                        if (!got_ok) recv_ready = false;
                    }
                    if (recv_ready || err_ready) {
                        int n = static_cast<int>(prev.c[i].net_in_len) - static_cast<int>(cur.c[i].net_in_len);
                        if (clients[i].sock_state) clients[i].sock_state->recv_pkts = n;
                        sp->Receive();
                    }
                }
            }
        } else if (std::strcmp(act, "IORead") == 0) {
            int i = prev.io_i;
            if (i >= 1 && i <= HTTP_NC) {
                int sn = (prev.c[i].cli_st == "closed")
                    ? -1
                    : static_cast<int>(cur.c[i].net_out_len) - static_cast<int>(prev.c[i].net_out_len);
                if (auto sp = clients[i].client.lock()) {
                    if (clients[i].sock_state) clients[i].sock_state->send_units = sn;
                    if (std::unique_ptr<HTTPRequest> req = HTTPRemoteClient::TryReadRequest(sp)) {
                        LOCK(server->m_request_dispatcher_mutex);
                        server->m_request_dispatcher(std::move(req));
                    }
                }
            }
        } else if (std::strcmp(act, "IOListen") == 0) {
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (prev.c[c].conn == "backlog" && cur.c[c].conn == "open") {
                    if (clients[c].pending_sock) {
                        listen_sock->pending.emplace_back(c, std::move(clients[c].pending_sock));
                    }
                }
            }
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (prev.c[c].conn == "backlog" && cur.c[c].conn == "backlog") {
                    if (clients[c].pending_sock) {
                        listen_sock->pending.emplace_back(c, std::move(clients[c].pending_sock));
                    }
                }
            }
            size_t before = server->m_connected.size();
            server->SocketHandlerListening(io.events_per_sock);
            while (!listen_sock->pending.empty()) {
                auto item = std::move(listen_sock->pending.front());
                listen_sock->pending.pop_front();
                if (item.first >= 1 && item.first <= HTTP_NC) {
                    clients[item.first].pending_sock = std::move(item.second);
                }
            }
            for (size_t idx = before; idx < server->m_connected.size(); ++idx) {
                auto sp = server->m_connected[idx];
                auto sock = sp->GetSock();
                auto* fs = dynamic_cast<FakeClientSock*>(sock.get());
                if (fs && fs->cid >= 1 && fs->cid <= HTTP_NC) {
                    clients[fs->cid].client = sp;
                    clients[fs->cid].ever_opened = true;
                    clients[fs->cid].pre_conn = "open";
                }
            }
        } else if (std::strcmp(act, "IODisc") == 0) {
            server->DisconnectClients();
            io = HTTPServer::IOReadiness{};
            has_io = false;
        } else if (std::strcmp(act, "WTake") == 0) {
            int taken = -1;
            for (int x = 0; x <= HTTP_NW; ++x) {
                if (prev.w[x].pc == "wait" && cur.w[x].pc != "wait") {
                    taken = x;
                    break;
                }
            }
            if (taken >= 0) {
                if (pool->ProcessTask()) {
                    workers[taken].cid = popped.first;
                    workers[taken].req = std::move(popped.second);
                    workers[taken].cli = workers[taken].req->GetClient();
                    popped = {0, nullptr};
                }
            } else if (cur.pool_q_len + 1 == prev.pool_q_len) {
                if (pool->ProcessTask()) {
                    popped = {0, nullptr};
                }
            }
        } else if (std::strcmp(act, "WRet") == 0) {
            for (int x = 0; x <= HTTP_NW; ++x) {
                if (prev.w[x].pc == "ret" && cur.w[x].pc == "wait") {
                    workers[x].finish();
                    workers[x].req.reset();
                    workers[x].cli.reset();
                    workers[x].cid = 0;
                    break;
                }
            }
        } else if (std::strcmp(act, "MStart") == 0) {
            if (cur.disp_reject) {
                disp_reject = true;
                server->SetRequestHandler([this](std::unique_ptr<HTTPRequest>&& req) {
                    int cid = find_client_id(req->GetClient().get());
                    check_req_method(cid, *req);
                    if (cid > 0 && clients[cid].sock_state) {
                        clients[cid].sock_state->out_unit_sizes.push_back(1000000);
                    }
                    write_no_store_error(*req, HTTP_SERVICE_UNAVAILABLE);
                });
            }
        } else if (std::strcmp(act, "MInt") == 0) {
            pool->Interrupt();
        } else if (std::strcmp(act, "MStop") == 0) {
            LOCK(pool->m_mutex);
            pool->m_interrupt = true;
            pool->m_workers.clear();
        } else if (std::strcmp(act, "MJoin") == 0) {
            LOCK(pool->m_mutex);
            pool->m_interrupt = false;
        } else if (std::strcmp(act, "MStopAcc") == 0) {
            server->StopAccepting();
        } else if (std::strcmp(act, "MDiscAll") == 0) {
            server->DisconnectAllClients();
        } else if (std::strcmp(act, "MIntNet") == 0) {
            server->InterruptNet();
        } else if (std::strcmp(act, "MClear") == 0) {
            server->ClearConnectedClients();
        } else if (std::strcmp(act, "MStopListen") == 0) {
            server->StopListening();
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (!clients[c].ever_opened && clients[c].pre_conn == "backlog") {
                    clients[c].pre_conn = "refused";
                }
            }
        } else if (std::strcmp(act, "CConnect") == 0) {
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (prev.c[c].cli_st == "out" && cur.c[c].cli_st == "on") {
                    clients[c].cli_st = "on";
                    auto st = std::make_shared<FakeSockState>();
                    clients[c].sock_state = st;
                    if (server->GetListeningSocketCount() == 0) {
                        clients[c].pre_conn = "refused";
                    } else {
                        clients[c].pre_conn = "backlog";
                        clients[c].pending_sock = std::make_unique<FakeClientSock>(c, std::move(st));
                    }
                    break;
                }
            }
        } else if (std::strcmp(act, "CSend") == 0 || std::strcmp(act, "CMid") == 0 || std::strcmp(act, "CTail") == 0) {
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (cur.c[c].net_in_len > prev.c[c].net_in_len) {
                    int r = cur.c[c].last_pkt_r;
                    int pt = cur.c[c].last_pkt_pt;
                    bool cl = g_script[c - 1][r - 1].cl;
                    int okind = g_script[c - 1][r - 1].out_kind;
                    int ver = g_script[c - 1][r - 1].v;
                    int body = HTTP_BODY_MODE;
                    if (okind == 8) body = 8;
                    else if (okind == 9) body = 9;
                    else if (HTTP_SLOW_ON) body = 4;
                    else if (ver == 0) body = 3;
                    else if (body == 0 && r > 1) body = 1;
                    if (clients[c].sock_state) {
                        clients[c].sock_state->in_q.push_back(InPkt{r, pt, cl, body, ver, 0});
                        if (std::strcmp(act, "CSend") == 0 && pt != 3 && pt != 4) {
                            clients[c].sock_state->expected_methods.push_back(expected_method_for(body, ver));
                        }
                    }
                    break;
                }
            }
        } else if (std::strcmp(act, "CClose") == 0) {
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (prev.c[c].cli_st == "on" && cur.c[c].cli_st == "closed") {
                    clients[c].cli_st = "closed";
                    if (clients[c].sock_state) {
                        clients[c].sock_state->peer_closed = true;
                        int ck = (cur.c[c].last_pkt_pt == 7) ? 2 : 1;
                        clients[c].sock_state->in_q.push_back(InPkt{0, 0, false, 0, 1, ck});
                    }
                    break;
                }
            }
        } else if (std::strcmp(act, "Stale") == 0) {
            for (int c = 1; c <= HTTP_NC; ++c) {
                if (!prev.c[c].stale && cur.c[c].stale) {
                    if (auto sp = clients[c].client.lock()) {
                        sp->m_idle_since = MockableSteadyClock::now() - std::chrono::seconds{20};
                    }
                    break;
                }
            }
        } else if (std::strcmp(act, "ReqTick") == 0) {
            steady_sec += 6;
            MockableSteadyClock::SetMockTime(std::chrono::seconds{steady_sec});
        } else if (std::strcmp(act, "WExit") == 0 ||
                   std::strcmp(act, "MHelp") == 0 ||
                   std::strcmp(act, "MWait") == 0 ||
                   std::strcmp(act, "MJoinIO") == 0 ||
                   std::strcmp(act, "CRead") == 0 ||
                   std::strcmp(act, "Destroy") == 0 ||
                   std::strcmp(act, "Next") == 0) {
        } else {
            return false;
        }
        prev = cur;
        return true;
    }
};

struct BfsCtx : tlac_common::BfsStats {
    Session sess;
};

int bfs_reset_cb(void* ud, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    ModelSnap init_snap = read_model_snap();
    c->sess.reset(init_snap);
    return c->record_check(c->sess.check_state(init_snap, false));
}

int bfs_step_cb(void* ud, const char* act, size_t, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    ModelSnap cur = read_model_snap();
    if (!c->sess.apply(act, cur)) {
        std::fprintf(stderr, "unknown action: %s\n", act);
        return TLAC_BFS_CB_STOP;
    }
    return c->record_check(c->sess.check_state(cur, false));
}

size_t bfs_save_cb(void* ud, void** buf)
{
    auto* c = static_cast<BfsCtx*>(ud);
    c->sess.teardown();
    return c->save(buf);
}

int bfs_merge_cb(void* ud, const void* buf, size_t len)
{
    auto* c = static_cast<BfsCtx*>(ud);
    if (c->merge(buf, len) != 0) std::abort();
    return (c->mismatches >= c->max_mismatches) ? TLAC_BFS_CB_STOP : TLAC_BFS_CB_OK;
}

int run_bfs_mode()
{
    BfsCtx ctx{};
    int rc = tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, bfs_save_cb, bfs_merge_cb);
    ctx.sess.teardown();
    return rc;
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();

    Session s;
    ModelSnap init_snap = read_model_snap();
    s.reset(init_snap);
    s.check_state(init_snap, true);

    size_t steps = size < MAX_STEPS ? size : MAX_STEPS;
    for (size_t step = 0; step < steps; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        size_t n_succ = tlac_fuzz_next_count();
        if (n_succ == 0) break;

        size_t pick = data[step] % n_succ;
        std::string act = tlac_fuzz_succ_act_name(pick);

        if (tlac_fuzz_select_next(pick) != TLAC_OK) std::abort();
        ModelSnap cur = read_model_snap();
        if (!s.apply(act.c_str(), cur)) {
            std::fprintf(stderr, "unknown action: %s\n", act.c_str());
            std::abort();
        }
        s.check_state(cur, true);
    }
    s.teardown();
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
