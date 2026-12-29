#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <cerrno>
#include <fstream>
#include <memory>

#include <compat/compat.h>
#include <netaddress.h>
#include <netbase.h>
#include <sync.h>
#include <util/fs.h>
#include <util/sock.h>
#include <util/strencodings.h>
#include <util/threadinterrupt.h>
#include <util/translation.h>

#define private public
#include <i2p.h>
#undef private

#include <test/util/net.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

#ifndef I2P_TRANSIENT
#define I2P_TRANSIENT 0
#endif

namespace {

constexpr bool CFG_TRANSIENT = (I2P_TRANSIENT != 0);
constexpr size_t MAX_STEPS = 32;

std::string MakeValidI2PB64(uint8_t fill)
{
    std::vector<uint8_t> raw(387, fill);
    raw[385] = 0;
    raw[386] = 0;
    std::string b64 = EncodeBase64(raw);
    for (char& c : b64) {
        if (c == '+') c = '-';
        else if (c == '/') c = '~';
    }
    return b64;
}

std::string MakeKeyB64(int key_id)
{
    return MakeValidI2PB64(static_cast<uint8_t>(0x40 + key_id));
}

int KeyIdFromRaw(const uint8_t* data, size_t len)
{
    if (len == 0) return 0;
    if (len != 387 || data[385] != 0 || data[386] != 0 || data[0] <= 0x40) return -1;
    uint8_t fill = data[0];
    for (size_t i = 1; i < 385; ++i) {
        if (data[i] != fill) return -1;
    }
    return static_cast<int>(fill - 0x40);
}

int KeyIdFromI2PB64(const std::string& b64)
{
    std::string std_b64 = b64;
    for (char& c : std_b64) {
        if (c == '-') c = '+';
        else if (c == '~') c = '/';
    }
    auto decoded = DecodeBase64(std_b64);
    if (!decoded) return -1;
    return KeyIdFromRaw(decoded->data(), decoded->size());
}

std::string ExtractKv(const std::string& line, const std::string& key)
{
    std::string prefix = key + "=";
    size_t pos = line.find(prefix);
    if (pos == std::string::npos) return {};
    pos += prefix.size();
    size_t end = line.find(' ', pos);
    if (end == std::string::npos) return line.substr(pos);
    return line.substr(pos, end - pos);
}

int ReadDiskKeyId(const fs::path& path)
{
    if (!fs::exists(path)) return 0;
    std::ifstream ifs(path.std_path(), std::ios::binary);
    if (!ifs) return -1;
    std::string data((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    return KeyIdFromRaw(reinterpret_cast<const uint8_t*>(data.data()), data.size());
}

struct SamPolicy {
    bool hello_ok{true};
    bool create_ok{true};
    std::string stream_accept_res{"OK"};
    bool lookup_ok{true};
    std::string stream_connect_res{"OK"};
};

SamPolicy g_policy;
std::shared_ptr<bool> g_ctrl_alive;
int g_key_gen{0};
int g_sess_dest_id{0};
std::string g_peer_b64;

class SamSock final : public ZeroSock {
public:
    SamSock() : m_alive(std::make_shared<bool>(true)) {}

    void PushRecv(const std::string& s)
    {
        m_recv.append(s);
    }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        const char* p = static_cast<const char*>(data);
        m_sent.append(p, len);
        size_t nl = 0;
        while ((nl = m_sent.find('\n')) != std::string::npos) {
            std::string line = m_sent.substr(0, nl);
            m_sent.erase(0, nl + 1);
            HandleLine(line);
        }
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void* buf, size_t len, int flags) const override
    {
        if (m_recv.empty()) {
            errno = EAGAIN;
            return -1;
        }
        size_t n = std::min(len, m_recv.size());
        std::memcpy(buf, m_recv.data(), n);
        if ((flags & MSG_PEEK) == 0) {
            m_recv.erase(0, n);
        }
        return static_cast<ssize_t>(n);
    }

    bool IsConnected(std::string& errmsg) const override
    {
        if (*m_alive) return true;
        errmsg = "control socket closed";
        return false;
    }

private:
    void HandleLine(const std::string& line) const
    {
        if (line.starts_with("HELLO VERSION")) {
            if (g_policy.hello_ok) {
                m_recv.append("HELLO REPLY RESULT=OK VERSION=3.1\n");
            } else {
                m_recv.append("HELLO REPLY RESULT=NOVERSION\n");
            }
            return;
        }
        if (line.starts_with("DEST GENERATE")) {
            ++g_key_gen;
            std::string key_b64 = MakeKeyB64(g_key_gen);
            m_recv.append("DEST REPLY PUB=" + key_b64 + " PRIV=" + key_b64 + "\n");
            return;
        }
        if (line.starts_with("SESSION CREATE")) {
            if (g_policy.create_ok) {
                g_ctrl_alive = m_alive;
                std::string dest = ExtractKv(line, "DESTINATION");
                if (dest == "TRANSIENT") {
                    ++g_key_gen;
                    std::string key_b64 = MakeKeyB64(g_key_gen);
                    g_sess_dest_id = g_key_gen;
                    m_recv.append("SESSION STATUS RESULT=OK DESTINATION=" + key_b64 + "\n");
                } else {
                    g_sess_dest_id = KeyIdFromI2PB64(dest);
                    m_recv.append("SESSION STATUS RESULT=OK DESTINATION=" + dest + "\n");
                }
            } else {
                m_recv.append("SESSION STATUS RESULT=I2P_ERROR\n");
            }
            return;
        }
        if (line.starts_with("STREAM ACCEPT")) {
            m_recv.append("STREAM STATUS RESULT=" + g_policy.stream_accept_res + "\n");
            return;
        }
        if (line.starts_with("NAMING LOOKUP")) {
            if (g_policy.lookup_ok) {
                m_recv.append("NAMING REPLY RESULT=OK NAME=peer.b32.i2p VALUE=" + g_peer_b64 + "\n");
            } else {
                m_recv.append("NAMING REPLY RESULT=KEY_NOT_FOUND\n");
            }
            return;
        }
        if (line.starts_with("STREAM CONNECT")) {
            m_recv.append("STREAM STATUS RESULT=" + g_policy.stream_connect_res + "\n");
            return;
        }
    }

    mutable std::string m_sent;
    mutable std::string m_recv;
    std::shared_ptr<bool> m_alive;
};

struct VarIdx {
    int ctrlSock = -1;
    int ctrlAlive = -1;
    int hasSess = -1;
    int sessGen = -1;
    int keyGen = -1;
    int keyId = -1;
    int diskKeyId = -1;
    int hasAddr = -1;
    int listening = -1;
    int interrupted = -1;
    int lastProxyErr = -1;
    int recreates = -1;
};

struct HarnessState {
    std::shared_ptr<CThreadInterrupt> interrupt;
    std::unique_ptr<i2p::sam::Session> session;
    i2p::Connection listen_conn;
    bool listening{false};
    bool ok_match{true};
    bool last_proxy_err{false};
    int recreates{0};
    int sess_gen{0};
    std::string last_sess_id;
};

fs::path g_key_file;
Proxy g_proxy;
CService g_peer_ok;
CService g_peer_bad_port;
VarIdx g_v;
bool g_initialized = false;

void ensure_worker_tmp()
{
    g_key_file = fs::PathFromString(tlac_common::init_pid_tmp("i2p_tlac")) / fs::PathFromString("i2p_private_key");
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    g_peer_b64 = MakeValidI2PB64(0x24);
    CService proxy_addr{in6_addr(COMPAT_IN6ADDR_LOOPBACK_INIT), 7656};
    g_proxy = Proxy{proxy_addr, false};
    CNetAddr peer_net;
    if (!peer_net.SetSpecial("udhdrtrcetjm5sxzskjyr5ztpeszydbh4dpl3pl4utgqqw2v4jna.b32.i2p")) std::abort();
    g_peer_ok = CService{peer_net, I2P_SAM31_PORT};
    g_peer_bad_port = CService{peer_net, 8333};
    CreateSock = [](int, int, int) -> std::unique_ptr<Sock> {
        return std::make_unique<SamSock>();
    };
    tlac_common::init_model();
    g_v.ctrlSock = tlac_common::var_index("ctrlSock");
    g_v.ctrlAlive = tlac_common::var_index("ctrlAlive");
    g_v.hasSess = tlac_common::var_index("hasSess");
    g_v.sessGen = tlac_common::var_index("sessGen");
    g_v.keyGen = tlac_common::var_index("keyGen");
    g_v.keyId = tlac_common::var_index("keyId");
    g_v.diskKeyId = tlac_common::var_index("diskKeyId");
    g_v.hasAddr = tlac_common::var_index("hasAddr");
    g_v.listening = tlac_common::var_index("listening");
    g_v.interrupted = tlac_common::var_index("interrupted");
    g_v.lastProxyErr = tlac_common::var_index("lastProxyErr");
    g_v.recreates = tlac_common::var_index("recreates");
}

void make_session(HarnessState& st)
{
    if (CFG_TRANSIENT) {
        st.session = std::make_unique<i2p::sam::Session>(g_proxy, st.interrupt);
    } else {
        st.session = std::make_unique<i2p::sam::Session>(g_key_file, g_proxy, st.interrupt);
    }
}

void reset_core(HarnessState& st)
{
    ensure_worker_tmp();
    st.session.reset();
    st.listen_conn = i2p::Connection{};
    g_ctrl_alive.reset();
    g_key_gen = 0;
    g_sess_dest_id = 0;
    g_policy = SamPolicy{};
    std::error_code ec;
    fs::remove(g_key_file, ec);
    st.interrupt = std::make_shared<CThreadInterrupt>();
    st.listening = false;
    st.ok_match = true;
    st.last_proxy_err = false;
    st.recreates = 0;
    st.sess_gen = 0;
    st.last_sess_id.clear();
    make_session(st);
}

void sync_sess_gen(HarnessState& st)
{
    LOCK(st.session->m_mutex);
    if (!st.session->m_session_id.empty() && st.session->m_session_id != st.last_sess_id) {
        st.last_sess_id = st.session->m_session_id;
        ++st.sess_gen;
    }
}

bool apply_action(HarnessState& st, const char* act)
{
    g_policy = SamPolicy{};
    st.ok_match = true;
    if (std::strcmp(act, "ListenOk") == 0) {
        st.listen_conn = i2p::Connection{};
        bool ok = st.session->Listen(st.listen_conn);
        st.ok_match = ok;
        st.last_proxy_err = false;
        st.listening = ok;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ListenCreateFail") == 0) {
        g_policy.create_ok = false;
        st.listen_conn = i2p::Connection{};
        bool ok = st.session->Listen(st.listen_conn);
        st.ok_match = !ok;
        st.last_proxy_err = false;
        st.listening = ok;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ListenHelloFail") == 0) {
        g_policy.hello_ok = false;
        st.listen_conn = i2p::Connection{};
        bool ok = st.session->Listen(st.listen_conn);
        st.ok_match = !ok;
        st.last_proxy_err = false;
        st.listening = ok;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ListenInvalidId") == 0) {
        g_policy.stream_accept_res = "INVALID_ID";
        st.listen_conn = i2p::Connection{};
        bool ok = st.session->Listen(st.listen_conn);
        st.ok_match = !ok;
        st.last_proxy_err = false;
        st.listening = ok;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ListenStreamErr") == 0) {
        g_policy.stream_accept_res = "I2P_ERROR";
        st.listen_conn = i2p::Connection{};
        bool ok = st.session->Listen(st.listen_conn);
        st.ok_match = !ok;
        st.last_proxy_err = false;
        st.listening = ok;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "AcceptOk") == 0) {
        static_cast<SamSock*>(st.listen_conn.sock.get())->PushRecv(g_peer_b64 + "\n");
        st.ok_match = st.session->Accept(st.listen_conn);
        st.last_proxy_err = false;
        st.listening = false;
        st.listen_conn = i2p::Connection{};
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "AcceptI2PError") == 0) {
        static_cast<SamSock*>(st.listen_conn.sock.get())->PushRecv("STREAM STATUS RESULT=I2P_ERROR MESSAGE=\"Session was closed\"\n");
        st.ok_match = !st.session->Accept(st.listen_conn);
        st.last_proxy_err = false;
        st.listening = false;
        st.listen_conn = i2p::Connection{};
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "AcceptBadDest") == 0) {
        static_cast<SamSock*>(st.listen_conn.sock.get())->PushRecv("NOT_VALID_BASE64!!!\n");
        st.ok_match = !st.session->Accept(st.listen_conn);
        st.last_proxy_err = false;
        st.listening = false;
        st.listen_conn = i2p::Connection{};
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "AcceptInterrupted") == 0) {
        st.ok_match = !st.session->Accept(st.listen_conn);
        st.last_proxy_err = false;
        st.listening = false;
        st.listen_conn = i2p::Connection{};
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ConnectBadPort") == 0) {
        i2p::Connection conn;
        bool perr = true;
        st.ok_match = !st.session->Connect(g_peer_bad_port, conn, perr);
        st.last_proxy_err = perr;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ConnectOk") == 0) {
        i2p::Connection conn;
        bool perr = false;
        st.ok_match = st.session->Connect(g_peer_ok, conn, perr);
        st.last_proxy_err = perr;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ConnectLookupFail") == 0) {
        g_policy.lookup_ok = false;
        i2p::Connection conn;
        bool perr = false;
        st.ok_match = !st.session->Connect(g_peer_ok, conn, perr);
        st.last_proxy_err = perr;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ConnectCantReach") == 0) {
        g_policy.stream_connect_res = "CANT_REACH_PEER";
        i2p::Connection conn;
        bool perr = false;
        st.ok_match = !st.session->Connect(g_peer_ok, conn, perr);
        st.last_proxy_err = perr;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ConnectInvalidId") == 0) {
        g_policy.stream_connect_res = "INVALID_ID";
        i2p::Connection conn;
        bool perr = false;
        st.ok_match = !st.session->Connect(g_peer_ok, conn, perr);
        st.last_proxy_err = perr;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "ConnectI2PError") == 0) {
        g_policy.stream_connect_res = "I2P_ERROR";
        i2p::Connection conn;
        bool perr = false;
        st.ok_match = !st.session->Connect(g_peer_ok, conn, perr);
        st.last_proxy_err = perr;
        sync_sess_gen(st);
        return true;
    }
    if (std::strcmp(act, "DropControl") == 0) {
        if (g_ctrl_alive) *g_ctrl_alive = false;
        return true;
    }
    if (std::strcmp(act, "SetInterrupt") == 0) {
        (*st.interrupt)();
        return true;
    }
    if (std::strcmp(act, "ClearInterrupt") == 0) {
        st.interrupt->reset();
        return true;
    }
    if (std::strcmp(act, "DestroyRecreate") == 0) {
        st.session.reset();
        g_ctrl_alive.reset();
        g_sess_dest_id = 0;
        st.last_sess_id.clear();
        make_session(st);
        ++st.recreates;
        st.last_proxy_err = false;
        return true;
    }
    return false;
}

bool check_refinement(HarnessState& st, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    bool c_ctrl_sock = false;
    bool c_ctrl_alive = false;
    bool c_has_sess = false;
    int c_key_id = 0;
    bool c_has_addr = false;
    {
        LOCK(st.session->m_mutex);
        c_ctrl_sock = (st.session->m_control_sock != nullptr);
        std::string errmsg;
        c_ctrl_alive = c_ctrl_sock && st.session->m_control_sock->IsConnected(errmsg);
        c_has_sess = !st.session->m_session_id.empty();
        c_key_id = KeyIdFromRaw(st.session->m_private_key.data(), st.session->m_private_key.size());
        c_has_addr = st.session->m_my_addr.IsValid();
    }
    int c_key_gen = g_key_gen;
    int c_disk_key_id = ReadDiskKeyId(g_key_file);
    bool c_sess_dest_ok = (!c_has_sess || g_sess_dest_id == c_key_id);
    bool c_listening = st.listening;
    bool c_interrupted = st.interrupt->interrupted();
    bool c_last_perr = st.last_proxy_err;
    int c_sess_gen = st.sess_gen;
    int c_recreates = st.recreates;

    bool m_ctrl_sock = tlac_common::as_bool(vs[g_v.ctrlSock]);
    bool m_ctrl_alive = tlac_common::as_bool(vs[g_v.ctrlAlive]);
    bool m_has_sess = tlac_common::as_bool(vs[g_v.hasSess]);
    int m_sess_gen = tlac_common::as_i32(vs[g_v.sessGen]);
    int m_key_gen = tlac_common::as_i32(vs[g_v.keyGen]);
    int m_key_id = tlac_common::as_i32(vs[g_v.keyId]);
    int m_disk_key_id = tlac_common::as_i32(vs[g_v.diskKeyId]);
    bool m_has_addr = tlac_common::as_bool(vs[g_v.hasAddr]);
    bool m_listening = tlac_common::as_bool(vs[g_v.listening]);
    bool m_interrupted = tlac_common::as_bool(vs[g_v.interrupted]);
    bool m_last_perr = tlac_common::as_bool(vs[g_v.lastProxyErr]);
    int m_recreates = tlac_common::as_i32(vs[g_v.recreates]);

    if (!st.ok_match || !c_sess_dest_ok ||
        c_ctrl_sock != m_ctrl_sock || c_ctrl_alive != m_ctrl_alive ||
        c_has_sess != m_has_sess || c_sess_gen != m_sess_gen ||
        c_key_gen != m_key_gen || c_key_id != m_key_id ||
        c_disk_key_id != m_disk_key_id ||
        c_has_addr != m_has_addr || c_listening != m_listening ||
        c_interrupted != m_interrupted ||
        c_last_perr != m_last_perr || c_recreates != m_recreates) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "i2p mismatch step %zu (%s): ok_match=%d dest_ok=%d sent=%d core=(cs=%d ca=%d hs=%d sg=%d kg=%d ki=%d dk=%d ha=%d ls=%d ir=%d pe=%d rc=%d) "
            "model=(cs=%d ca=%d hs=%d sg=%d kg=%d ki=%d dk=%d ha=%d ls=%d ir=%d pe=%d rc=%d)",
            step, act, (int)st.ok_match, (int)c_sess_dest_ok, g_sess_dest_id,
            (int)c_ctrl_sock, (int)c_ctrl_alive, (int)c_has_sess, c_sess_gen,
            c_key_gen, c_key_id, c_disk_key_id, (int)c_has_addr, (int)c_listening,
            (int)c_interrupted, (int)c_last_perr, c_recreates,
            (int)m_ctrl_sock, (int)m_ctrl_alive, (int)m_has_sess, m_sess_gen,
            m_key_gen, m_key_id, m_disk_key_id, (int)m_has_addr, (int)m_listening,
            (int)m_interrupted, (int)m_last_perr, m_recreates);
    }
    return true;
}

int run_bfs_mode()
{
    HarnessState st;
    return tlac_common::run_bfs(
        [&](size_t) {
            reset_core(st);
            return check_refinement(st, 0, "Init", false);
        },
        [&](const char* act, size_t step_idx) {
            if (!apply_action(st, act)) {
                std::fprintf(stderr, "i2p unknown action: %s\n", act);
                std::abort();
            }
            return check_refinement(st, step_idx, act, false);
        },
        [&]() {
            st.session.reset();
            st.listen_conn = i2p::Connection{};
            g_ctrl_alive.reset();
            tlac_common::cleanup_pid_tmp();
        });
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    HarnessState st;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            reset_core(st);
            check_refinement(st, 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!apply_action(st, act)) {
                std::fprintf(stderr, "i2p unknown action: %s\n", act);
                std::abort();
            }
            check_refinement(st, step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
