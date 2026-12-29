#include "../../../tools/fuzz_tlac_common.h"
#include "tc_cfg.h"

#include <algorithm>
#include <cerrno>
#include <cmath>
#include <deque>
#include <memory>
#include <optional>
#include <span>

#include <chainparams.h>
#include <common/args.h>
#include <crypto/hmac_sha256.h>
#include <net.h>
#include <netaddress.h>
#include <netbase.h>
#include <univalue.h>
#include <util/fs.h>
#include <util/readwritefile.h>
#include <util/sock.h>
#include <util/strencodings.h>
#include <util/threadinterrupt.h>
#include <util/translation.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

#define private public
#include <torcontrol.h>
#undef private

std::pair<std::string, std::string> SplitTorReplyLine(const std::string& s);
std::map<std::string, std::string> ParseTorReplyMapping(const std::string& s);

namespace {

constexpr size_t MAX_STEPS = 32;

const std::string ONION_ID_1{"pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd"};
const std::string ONION_ID_2{"kpgvmscirrdqpekbqjsvw5teanhatztpp2gl6eee4zkowvwfxwenqaid"};
struct KeyVal {
    std::string p;
    int64_t n{0};
};

std::string EncodeKey(const KeyVal& k)
{
    if (k.p == "none") return "";
    if (k.n < 0) return k.p + "not-valid-base64!!!";
    return k.p + EncodeBase64(std::vector<unsigned char>(static_cast<size_t>(k.n), 0x42));
}

const std::string VALID_KEY{EncodeKey(KeyVal{"ED25519-V3:", 64})};
const std::string MALFORMED_KEY{EncodeKey(KeyVal{"ED25519-V3:", -1})};
const std::string TOR_SERVER_KEY{"Tor safe cookie authentication server-to-controller hash"};
const std::string TOR_CLIENT_KEY{"Tor safe cookie authentication controller-to-server hash"};

struct FakeSockState {
    std::string in_bytes;
    std::deque<std::string> sent_cmds;
    std::string sent_acc;
    bool eof{false};
    int next_recv_err{0};
    Sock::Event next_wait_event{0};
};

class FakeTorSock final : public Sock {
public:
    std::shared_ptr<FakeSockState> st;

    explicit FakeTorSock(std::shared_ptr<FakeSockState> state)
        : Sock(static_cast<SOCKET>(12000)), st(std::move(state)) {}

    ~FakeTorSock() override { m_socket = INVALID_SOCKET; }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        const char* p = static_cast<const char*>(data);
        st->sent_acc.append(p, len);
        for (;;) {
            auto pos = st->sent_acc.find("\r\n");
            if (pos == std::string::npos) break;
            st->sent_cmds.push_back(st->sent_acc.substr(0, pos));
            st->sent_acc.erase(0, pos + 2);
        }
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void* buf, size_t len, int flags) const override
    {
        if (st->next_recv_err != 0) {
            errno = st->next_recv_err;
            st->next_recv_err = 0;
            return -1;
        }
        if (st->in_bytes.empty()) {
            if (st->eof) return 0;
            errno = EWOULDBLOCK;
            return -1;
        }
        size_t cp = std::min(len, st->in_bytes.size());
        std::memcpy(buf, st->in_bytes.data(), cp);
        if (!(flags & MSG_PEEK)) {
            st->in_bytes.erase(0, cp);
        }
        return static_cast<ssize_t>(cp);
    }

    bool Wait(std::chrono::milliseconds, Event, Event* occurred) const override
    {
        if (occurred) *occurred = st->next_wait_event;
        return true;
    }

    bool IsSelectable() const override { return true; }
};

bool g_model_init = false;
bool g_core_init = false;
fs::path g_worker_dir;

void cleanup_core()
{
    g_worker_dir.clear();
    tlac_common::cleanup_pid_tmp();
}

void ensure_core_once()
{
    if (g_core_init) return;
    g_core_init = true;
    SelectParams(ChainType::REGTEST);
    g_worker_dir = fs::PathFromString(tlac_common::init_pid_tmp("torcontrol_tlac"));
    std::error_code ec;
    fs::create_directories(g_worker_dir / "regtest", ec);
}

#if TC_IS_CTRL

struct VarIdx {
    int connState{-1};
    int backoff{-1};
    int pendingCmds{-1};
    int offeredMethods{-1};
    int authMethod{-1};
    int hasPassword{-1};
    int onionArgSet{-1};
    int onlynetAllowsOnion{-1};
    int cookieState{-1};
    int authenticated{-1};
    int socksProxy{-1};
    int onionReachable{-1};
    int memKey{-1};
    int diskKey{-1};
    int service{-1};
    int localAddrs{-1};
    int lastEv{-1};
};

struct ModelObs {
    std::string conn_state;
    int64_t backoff{0};
    std::vector<std::string> pending_cmds;
    std::set<std::string> offered_methods;
    std::string auth_method;
    bool has_password{false};
    bool onion_arg_set{false};
    bool onlynet_allows_onion{true};
    std::string cookie_state;
    bool authenticated{false};
    std::string socks_proxy;
    bool onion_reachable{false};
    KeyVal mem_key;
    KeyVal disk_key;
    std::string service;
    bool loc1{false};
    bool loc2{false};
    std::string last_ev;
};

VarIdx g_v;

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    tlac_common::init_model();
    g_v.connState = tlac_common::var_index("connState");
    g_v.backoff = tlac_common::var_index("backoff");
    g_v.pendingCmds = tlac_common::var_index("pendingCmds");
    g_v.offeredMethods = tlac_common::var_index("offeredMethods");
    g_v.authMethod = tlac_common::var_index("authMethod");
    g_v.hasPassword = tlac_common::var_index("hasPassword");
    g_v.onionArgSet = tlac_common::var_index("onionArgSet");
    g_v.onlynetAllowsOnion = tlac_common::var_index("onlynetAllowsOnion");
    g_v.cookieState = tlac_common::var_index("cookieState");
    g_v.authenticated = tlac_common::var_index("authenticated");
    g_v.socksProxy = tlac_common::var_index("socksProxy");
    g_v.onionReachable = tlac_common::var_index("onionReachable");
    g_v.memKey = tlac_common::var_index("memKey");
    g_v.diskKey = tlac_common::var_index("diskKey");
    g_v.service = tlac_common::var_index("service");
    g_v.localAddrs = tlac_common::var_index("localAddrs");
    g_v.lastEv = tlac_common::var_index("lastEv");
}

ModelObs read_model_obs()
{
    ModelObs m;
    m.conn_state = tlac_common::as_str(tlac_common::cur_var(g_v.connState));
    m.backoff = tlac_common::as_int(tlac_common::cur_var(g_v.backoff));
    m.pending_cmds = tlac_common::to_str_vec(tlac_common::cur_var(g_v.pendingCmds));
    m.offered_methods = tlac_common::to_str_set(tlac_common::cur_var(g_v.offeredMethods));
    m.auth_method = tlac_common::as_str(tlac_common::cur_var(g_v.authMethod));
    m.has_password = tlac_common::as_bool(tlac_common::cur_var(g_v.hasPassword));
    m.onion_arg_set = tlac_common::as_bool(tlac_common::cur_var(g_v.onionArgSet));
    m.onlynet_allows_onion = tlac_common::as_bool(tlac_common::cur_var(g_v.onlynetAllowsOnion));
    m.cookie_state = tlac_common::as_str(tlac_common::cur_var(g_v.cookieState));
    m.authenticated = tlac_common::as_bool(tlac_common::cur_var(g_v.authenticated));
    m.socks_proxy = tlac_common::as_str(tlac_common::cur_var(g_v.socksProxy));
    m.onion_reachable = tlac_common::as_bool(tlac_common::cur_var(g_v.onionReachable));
    tlac_v vmk = tlac_common::cur_var(g_v.memKey);
    tlac_v vdk = tlac_common::cur_var(g_v.diskKey);
    m.mem_key = KeyVal{tlac_common::rec_str(vmk, "p"), tlac_common::rec_int(vmk, "n")};
    m.disk_key = KeyVal{tlac_common::rec_str(vdk, "p"), tlac_common::rec_int(vdk, "n")};
    m.service = tlac_common::as_str(tlac_common::cur_var(g_v.service));
    tlac_v vloc = tlac_common::cur_var(g_v.localAddrs);
    m.loc1 = tlac_common::set_contains_str(vloc, "valid1");
    m.loc2 = tlac_common::set_contains_str(vloc, "valid2");
    m.last_ev = tlac_common::as_str(tlac_common::cur_var(g_v.lastEv));
    return m;
}

std::string ClassifyWireCmd(const std::string& wire)
{
    if (wire.starts_with("PROTOCOLINFO")) return "PROTOCOLINFO";
    if (wire.starts_with("AUTHCHALLENGE")) return "AUTHCHALLENGE";
    if (wire.starts_with("AUTHENTICATE")) return "AUTHENTICATE";
    if (wire.starts_with("GETINFO net/listeners/socks")) return "GETINFO_SOCKS";
    if (wire.starts_with("ADD_ONION")) {
        if (wire.find("PoWDefensesEnabled=1") != std::string::npos) return "ADD_ONION_POW";
        return "ADD_ONION_NOPOW";
    }
    return "OTHER";
}

std::string ClassifySocks()
{
    auto p = GetProxy(NET_ONION);
    if (!p.has_value()) return "none";
    uint16_t port = p->proxy.GetPort();
    std::string addr = p->proxy.ToStringAddr();
    if (addr == "127.0.0.1" && port == 1) return "none";
    if (!p->m_tor_stream_isolation) return "no_isolation";
    if (addr == "127.0.0.1" && port == 9150) return "localhost";
    if (addr == "192.0.2.1" && port == 9055) return "custom";
    if (addr == "127.0.0.1" && port == DEFAULT_TOR_SOCKS_PORT) return "fallback";
    return "other";
}

void ResetGlobals(const fs::path& datadir)
{
    gArgs.LockSettings([](common::Settings& s) {
        s.forced_settings.clear();
        s.command_line_options.clear();
        s.rw_settings.clear();
        s.ro_config.clear();
    });
    gArgs.ClearPathCache();
    gArgs.ForceSetArg("-datadir", fs::PathToString(datadir));
    gArgs.ForceSetArg("-regtest", "1");
    gArgs.SelectConfigNetwork(ChainTypeToString(ChainType::REGTEST));

    g_reachable_nets.RemoveAll();
    SetProxy(NET_ONION, Proxy(LookupNumeric("127.0.0.1", 1), false));

    const auto s1 = LookupNumeric(ONION_ID_1 + ".onion", Params().GetDefaultPort());
    const auto s2 = LookupNumeric(ONION_ID_2 + ".onion", Params().GetDefaultPort());
    RemoveLocal(s1);
    RemoveLocal(s2);

    std::error_code ec;
    fs::remove(datadir / "regtest" / "onion_v3_private_key", ec);
    fs::remove(datadir / "regtest" / "tor_cookie", ec);
}

struct Tagged {
    std::string cls;
    TorControlConnection::ReplyHandlerCB h;
    void operator()(TorControlConnection& c, const TorControlReply& r) const { h(c, r); }
};

struct Session {
    std::unique_ptr<TorController> ctrl;
    std::shared_ptr<FakeSockState> st;
    std::string auth_method{"none"};
    fs::path cookie_path;
    std::vector<uint8_t> cookie_bytes;
    std::vector<uint8_t> last_server_nonce;
    ModelObs prev;
    std::vector<std::pair<bool, std::string>> add_onion_cmds;
    bool wire_arg_mismatch{false};

    void teardown()
    {
        if (ctrl) {
            if (ctrl->m_service.IsValid()) {
                RemoveLocal(ctrl->m_service);
                ctrl->m_service = CService();
            }
            ctrl->m_conn.Disconnect();
            ctrl.reset();
        }
        st.reset();
    }

    void construct()
    {
        teardown();
        ctrl = std::make_unique<TorController>("127.0.0.1:1", DefaultOnionServiceTarget(Params().GetDefaultPort() + 1), false);
        ctrl->Interrupt();
        ctrl->Join();
        ctrl->m_conn.Disconnect();
        ctrl->m_interrupt.reset();
        ctrl->m_reconnect = true;
        ctrl->m_reconnect_timeout = std::chrono::duration<double>{1.0};
    }

    void reset(const ModelObs& init_obs)
    {
        ensure_core_once();
        teardown();
        ResetGlobals(g_worker_dir);
        construct();
        st = std::make_shared<FakeSockState>();
        auth_method = "none";
        cookie_path = g_worker_dir / "regtest" / "tor_cookie";
        cookie_bytes.assign(32, 0xAB);
        last_server_nonce.clear();
        add_onion_cmds.clear();
        wire_arg_mismatch = false;
        prev = init_obs;
    }

    std::vector<std::string> pending() const
    {
        std::vector<std::string> r;
        for (const auto& h : ctrl->m_conn.m_reply_handlers) {
            const Tagged* t = h.target<Tagged>();
            r.push_back(t ? t->cls : "?");
        }
        return r;
    }

    void sync_sent()
    {
        std::deque<std::string> sent;
        while (!st->sent_cmds.empty()) {
            std::string w = st->sent_cmds.front();
            st->sent_cmds.pop_front();
            std::string cls = ClassifyWireCmd(w);
            if (cls == "PROTOCOLINFO") {
                if (w != "PROTOCOLINFO 1") wire_arg_mismatch = true;
            } else if (cls == "GETINFO_SOCKS") {
                if (w != "GETINFO net/listeners/socks") wire_arg_mismatch = true;
            } else if (cls == "ADD_ONION_POW" || cls == "ADD_ONION_NOPOW") {
                add_onion_cmds.emplace_back(cls == "ADD_ONION_POW", w);
            } else if (cls == "AUTHCHALLENGE") {
                auth_method = "SAFECOOKIE";
                if (ctrl->m_client_nonce.size() != 32 ||
                    w != "AUTHCHALLENGE SAFECOOKIE " + HexStr(ctrl->m_client_nonce)) {
                    wire_arg_mismatch = true;
                }
            } else if (cls == "AUTHENTICATE") {
                if (w == "AUTHENTICATE") {
                    auth_method = "NULL";
                } else if (auth_method == "SAFECOOKIE") {
                    CHMAC_SHA256 hmac(reinterpret_cast<const uint8_t*>(TOR_CLIENT_KEY.data()), TOR_CLIENT_KEY.size());
                    hmac.Write(cookie_bytes.data(), cookie_bytes.size());
                    hmac.Write(ctrl->m_client_nonce.data(), ctrl->m_client_nonce.size());
                    hmac.Write(last_server_nonce.data(), last_server_nonce.size());
                    std::vector<uint8_t> expected_hash(CHMAC_SHA256::OUTPUT_SIZE, 0);
                    hmac.Finalize(expected_hash.data());
                    if (w != "AUTHENTICATE " + HexStr(expected_hash)) {
                        wire_arg_mismatch = true;
                    }
                } else {
                    auth_method = "HASHEDPASSWORD";
                    if (w != "AUTHENTICATE " + HexStr(std::string{"secret"})) {
                        wire_arg_mismatch = true;
                    }
                }
            } else {
                wire_arg_mismatch = true;
            }
            sent.push_back(cls);
        }
        for (auto& h : ctrl->m_conn.m_reply_handlers) {
            if (h.target<Tagged>() || sent.empty()) continue;
            h = Tagged{sent.front(), std::move(h)};
            sent.pop_front();
        }
    }

    void feed_and_process(const std::string& wire_reply)
    {
        st->in_bytes += wire_reply;
        (void)ctrl->m_conn.ReceiveAndProcess();
        sync_sent();
    }

    bool check_state(const ModelObs& m, bool abort_on_fail) const
    {
        const auto s1 = LookupNumeric(ONION_ID_1 + ".onion", Params().GetDefaultPort());
        const auto s2 = LookupNumeric(ONION_ID_2 + ".onion", Params().GetDefaultPort());

        std::string c_state = ctrl->m_conn.m_sock ? "connected" : "disconnected";
        const std::vector<std::string> c_pending = pending();
        std::string c_spx = ClassifySocks();
        bool c_reach = g_reachable_nets.Contains(NET_ONION);
        const std::string m_mkey = EncodeKey(m.mem_key);
        const bool m_dhas = m.disk_key.p != "none";
        const std::string m_dkey = EncodeKey(m.disk_key);
        const std::string& c_mkey = ctrl->m_private_key;
        auto pkf = ReadBinaryFile(ctrl->GetPrivateKeyFile());
        std::string c_svc = "none";
        if (ctrl->m_service.IsValid()) {
            if (ctrl->m_service == s1) c_svc = "valid1";
            else if (ctrl->m_service == s2) c_svc = "valid2";
            else c_svc = "other";
        }
        bool c_loc1 = IsLocal(s1);
        bool c_loc2 = IsLocal(s2);
        int64_t c_bo = static_cast<int64_t>(std::llround(ctrl->m_reconnect_timeout.count() * 65536.0));

        const std::string expected_target = DefaultOnionServiceTarget(Params().GetDefaultPort() + 1).ToStringAddrPort();
        const std::string expected_port = std::to_string(Params().GetDefaultPort());
        bool bad_add_onion = std::ranges::any_of(add_onion_cmds, [&](const auto& item) {
            const std::string expected = "ADD_ONION " + m_mkey +
                                         (item.first ? " PoWDefensesEnabled=1" : "") +
                                         " Port=" + expected_port + "," + expected_target;
            return item.second != expected;
        });

        if (wire_arg_mismatch || bad_add_onion ||
            c_state != m.conn_state || c_pending != m.pending_cmds ||
            auth_method != m.auth_method || c_spx != m.socks_proxy || c_reach != m.onion_reachable ||
            c_mkey != m_mkey || pkf.first != m_dhas || (pkf.first && pkf.second != m_dkey) || c_svc != m.service ||
            c_loc1 != m.loc1 || c_loc2 != m.loc2 || c_bo != m.backoff) {
            if (abort_on_fail) {
                std::fprintf(stderr, "ctrl mismatch: wire=%d ao=%d st=%s/%s plen=%zu/%zu ph=%s/%s auth=%s/%s spx=%s/%s reach=%d/%d mk=%s/%s dk=%s/%s svc=%s/%s loc=%d%d/%d%d bo=%lld/%lld\n",
                             (int)wire_arg_mismatch, (int)bad_add_onion,
                             m.conn_state.c_str(), c_state.c_str(),
                             m.pending_cmds.size(), c_pending.size(),
                             m.pending_cmds.empty() ? "none" : m.pending_cmds.front().c_str(),
                             c_pending.empty() ? "none" : c_pending.front().c_str(),
                             m.auth_method.c_str(), auth_method.c_str(),
                             m.socks_proxy.c_str(), c_spx.c_str(),
                             (int)m.onion_reachable, (int)c_reach,
                             m_mkey.c_str(), c_mkey.c_str(), m_dhas ? m_dkey.c_str() : "missing", pkf.first ? pkf.second.c_str() : "missing",
                             m.service.c_str(), c_svc.c_str(),
                             (int)m.loc1, (int)m.loc2, (int)c_loc1, (int)c_loc2,
                             (long long)m.backoff, (long long)c_bo);
                std::abort();
            }
            return false;
        }
        return true;
    }

    bool apply(const char* act, const ModelObs& cur)
    {
        add_onion_cmds.clear();
        wire_arg_mismatch = false;
        if (std::strcmp(act, "ConfigureAuthEnv") == 0) {
            gArgs.ForceSetArg("-onion", "127.0.0.1:9050");
            if (cur.has_password) {
                gArgs.ForceSetArg("-torpassword", "secret");
            }
            std::error_code ec;
            fs::remove(cookie_path, ec);
            if (cur.cookie_state == "short") {
                WriteBinaryFile(cookie_path, std::string(16, static_cast<char>(0xAB)));
            } else if (cur.cookie_state == "exact32") {
                WriteBinaryFile(cookie_path, std::string(32, static_cast<char>(0xAB)));
            } else if (cur.cookie_state == "oversized") {
                WriteBinaryFile(cookie_path, std::string(40, static_cast<char>(0xAB)));
            }
        } else if (std::strcmp(act, "ConfigureSocksEnv") == 0) {
            if (cur.onion_arg_set) {
                gArgs.ForceSetArg("-onion", "127.0.0.1:9050");
            }
            if (!cur.onlynet_allows_onion) {
                gArgs.LockSettings([](common::Settings& s) {
                    s.command_line_options["onlynet"].emplace_back("ipv4");
                });
            }
        } else if (std::strcmp(act, "ConfigureOnionEnv") == 0) {
            gArgs.ForceSetArg("-onion", "127.0.0.1:9050");
            g_reachable_nets.Add(NET_ONION);
            const fs::path key_file = ctrl->GetPrivateKeyFile();
            std::error_code ec;
            fs::remove(key_file, ec);
            if (cur.disk_key.p != "none") WriteBinaryFile(key_file, EncodeKey(cur.disk_key));
            construct();
        } else if (std::strcmp(act, "ConnectSuccess") == 0) {
            st = std::make_shared<FakeSockState>();
            ctrl->m_conn.m_sock = std::make_unique<FakeTorSock>(st);
            ctrl->m_conn.m_recv_buffer.clear();
            ctrl->m_conn.m_message.Clear();
            ctrl->m_conn.m_reply_handlers.clear();
            auth_method = "none";
            ctrl->connected_cb(ctrl->m_conn);
            sync_sent();
        } else if (std::strcmp(act, "ConnectFail") == 0 || std::strcmp(act, "PeerDisconnect") == 0) {
            ctrl->m_interrupt();
            ctrl->disconnected_cb(ctrl->m_conn);
            ctrl->m_interrupt.reset();
        } else if (std::strcmp(act, "HandleProtocolInfo") == 0) {
            if (cur.offered_methods.empty()) {
                feed_and_process("515 ERR\r\n");
            } else {
                std::string methods;
                for (const auto& m : cur.offered_methods) {
                    if (!methods.empty()) methods += ",";
                    methods += m;
                }
                std::string r = "250-PROTOCOLINFO 1\r\n250-AUTH METHODS=" + methods +
                                " COOKIEFILE=\"" + fs::PathToString(cookie_path) +
                                "\"\r\n250-VERSION Tor=\"0.4.8.10\"\r\n250 OK\r\n";
                feed_and_process(r);
            }
        } else if (std::strcmp(act, "HandleAuthChallenge") == 0) {
            std::string outcome = cur.last_ev.starts_with("ac_") ? cur.last_ev.substr(3) : "valid";
            if (outcome == "err_code") {
                feed_and_process("515 Challenge failed\r\n");
            } else {
                std::vector<uint8_t> sn(outcome == "bad_nonce_len" ? 16 : 32,
                                        outcome == "bad_nonce_len" ? 0x33 : 0x55);
                last_server_nonce = sn;
                CHMAC_SHA256 hmac(reinterpret_cast<const uint8_t*>(TOR_SERVER_KEY.data()), TOR_SERVER_KEY.size());
                hmac.Write(cookie_bytes.data(), cookie_bytes.size());
                hmac.Write(ctrl->m_client_nonce.data(), ctrl->m_client_nonce.size());
                hmac.Write(sn.data(), sn.size());
                std::vector<uint8_t> sh(CHMAC_SHA256::OUTPUT_SIZE, 0);
                hmac.Finalize(sh.data());
                if (outcome == "bad_hash") sh[0] ^= 0x01;
                feed_and_process("250 AUTHCHALLENGE SERVERHASH=" + HexStr(sh) +
                                 " SERVERNONCE=" + HexStr(sn) + "\r\n");
            }
        } else if (std::strcmp(act, "HandleAuthReply") == 0) {
            feed_and_process(cur.authenticated ? "250 OK\r\n" : "515 Authentication failed\r\n");
        } else if (std::strcmp(act, "HandleGetSocks") == 0) {
            std::string resp = cur.last_ev.starts_with("socks_") ? cur.last_ev.substr(6) : "empty";
            if (resp == "localhost") {
                feed_and_process("250-net/listeners/socks=127.0.0.1:9150 192.0.2.1:9055\r\n250 OK\r\n");
            } else if (resp == "quoted_lo") {
                feed_and_process("250-net/listeners/socks=\"127.0.0.1:9150\"\r\n250 OK\r\n");
            } else if (resp == "custom") {
                feed_and_process("250-net/listeners/socks=192.0.2.1:9055\r\n250 OK\r\n");
            } else if (resp == "empty") {
                feed_and_process("250-net/listeners/socks=\r\n250 OK\r\n");
            } else if (resp == "unrec") {
                feed_and_process("510 Unrecognized command\r\n");
            } else {
                feed_and_process("551 Internal error\r\n");
            }
        } else if (std::strcmp(act, "HandleAddOnion") == 0) {
            bool pow_on = (!prev.pending_cmds.empty() && prev.pending_cmds.front() == "ADD_ONION_POW");
            std::string outcome = cur.last_ev.starts_with("ao_") ? cur.last_ev.substr(3) : "ok_newkey";
            const std::string& sid = pow_on ? ONION_ID_1 : ONION_ID_2;
            if (outcome == "ok_newkey") {
                feed_and_process("250-ServiceID=" + sid + "\r\n250-PrivateKey=" + VALID_KEY + "\r\n250 OK\r\n");
            } else if (outcome == "ok_nokey") {
                feed_and_process("250-ServiceID=" + sid + "\r\n250 OK\r\n");
            } else if (outcome == "ok_badkey") {
                feed_and_process("250-ServiceID=" + sid + "\r\n250-PrivateKey=" + MALFORMED_KEY + "\r\n250 OK\r\n");
            } else if (outcome == "ok_badsid") {
                feed_and_process("250-ServiceID=notvalidonion\r\n250-PrivateKey=" + VALID_KEY + "\r\n250 OK\r\n");
            } else if (outcome == "err_512") {
                feed_and_process("512 Syntax error\r\n");
            } else {
                feed_and_process("510 Unrecognized\r\n");
            }
        } else if (std::strcmp(act, "InterruptShutdown") == 0) {
            ctrl->Interrupt();
            ctrl->disconnected_cb(ctrl->m_conn);
            ctrl->m_conn.Disconnect();
        } else {
            return false;
        }
        prev = cur;
        return true;
    }
};

#else

struct DispRec {
    int tag{0};
    int code{0};
    size_t nlines{0};
    bool operator==(const DispRec& o) const = default;
};

struct VarIdx {
    int sockOpen{-1};
    int handlers{-1};
    int hasPartial{-1};
    int msgCode{-1};
    int msgLines{-1};
    int dispatched{-1};
    int lastRecvOk{-1};
    int waitRet{-1};
    int parseCase{-1};
    int parseRes{-1};
};

struct ModelObs {
    bool sock_open{true};
    size_t handlers_len{0};
    bool has_partial{false};
    int msg_code{0};
    size_t msg_lines_len{0};
    bool last_recv_ok{true};
    bool wait_ret{false};
    std::vector<DispRec> dispatched;
    int parse_case{0};
    std::string parse_cmd;
    std::vector<std::pair<std::string, std::string>> parse_entries;
};

VarIdx g_v;

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    tlac_common::init_model();
    g_v.sockOpen = tlac_common::var_index("sockOpen");
    g_v.handlers = tlac_common::var_index("handlers");
    g_v.hasPartial = tlac_common::var_index("hasPartial");
    g_v.msgCode = tlac_common::var_index("msgCode");
    g_v.msgLines = tlac_common::var_index("msgLines");
    g_v.dispatched = tlac_common::var_index("dispatched");
    g_v.lastRecvOk = tlac_common::var_index("lastRecvOk");
    g_v.waitRet = tlac_common::var_index("waitRet");
    g_v.parseCase = tlac_common::var_index("parseCase");
    g_v.parseRes = tlac_common::var_index("parseRes");
}

std::string read_byte_seq(tlac_v v)
{
    size_t n = tlac_v_len(v);
    std::string out;
    out.reserve(n);
    for (size_t i = 1; i <= n; ++i) {
        out.push_back(static_cast<char>(tlac_common::fcn_int_at(v, static_cast<int64_t>(i))));
    }
    return out;
}

ModelObs read_model_obs()
{
    ModelObs m;
    m.sock_open = tlac_common::as_bool(tlac_common::cur_var(g_v.sockOpen));
    m.handlers_len = tlac_v_len(tlac_common::cur_var(g_v.handlers));
    m.has_partial = tlac_common::as_bool(tlac_common::cur_var(g_v.hasPartial));
    m.msg_code = tlac_common::as_i32(tlac_common::cur_var(g_v.msgCode));
    m.msg_lines_len = tlac_v_len(tlac_common::cur_var(g_v.msgLines));
    m.last_recv_ok = tlac_common::as_bool(tlac_common::cur_var(g_v.lastRecvOk));
    m.wait_ret = tlac_common::as_bool(tlac_common::cur_var(g_v.waitRet));
    tlac_v vd = tlac_common::cur_var(g_v.dispatched);
    size_t dlen = tlac_v_len(vd);
    for (size_t i = 1; i <= dlen; ++i) {
        tlac_v rec = tlac_common::fcn_get_int(vd, static_cast<int64_t>(i));
        DispRec dr;
        dr.tag = static_cast<int>(tlac_common::rec_int(rec, "tag"));
        dr.code = static_cast<int>(tlac_common::rec_int(rec, "code"));
        dr.nlines = static_cast<size_t>(tlac_common::rec_int(rec, "nlines"));
        m.dispatched.push_back(dr);
    }
    m.parse_case = tlac_common::as_i32(tlac_common::cur_var(g_v.parseCase));
    if (TC_IS_PARSE) {
        tlac_v pr = tlac_common::cur_var(g_v.parseRes);
        m.parse_cmd = read_byte_seq(tlac_common::rec_get(pr, "cmd"));
        tlac_v ent = tlac_common::rec_get(pr, "entries");
        size_t elen = tlac_v_len(ent);
        for (size_t i = 1; i <= elen; ++i) {
            tlac_v er = tlac_common::fcn_get_int(ent, static_cast<int64_t>(i));
            m.parse_entries.emplace_back(read_byte_seq(tlac_common::rec_get(er, "k")),
                                         read_byte_seq(tlac_common::rec_get(er, "v")));
        }
    }
    return m;
}

const std::string PARSE_CASES[10] = {
    "AUTH METHODS=COOKIE,SAFECOOKIE COOKIEFILE=\"/tmp/c\"",
    "VERSION Tor=\"0.4.8.10\"",
    "AUTHCHALLENGE SERVERHASH=aaaa SERVERNONCE=bbbb",
    "COMMAND",
    "KEY Foo=Bar=Baz Spam=Eggs",
    "KEY Esc=\"A\\\\B\\\"C\\nD\\tE\\rF\"",
    "KEY Oct=\"\\377\\400\\0\"",
    "KEY Bare=\"Escape\\\"",
    "KEY SOME=args,here MORE optional=arguments",
    "KEY A=1  B=2",
};

struct Session {
    std::unique_ptr<CThreadInterrupt> intr;
    std::unique_ptr<TorControlConnection> conn;
    std::shared_ptr<FakeSockState> st;
    std::vector<DispRec> disp;
    int next_tag{1};
    bool last_recv_ok{true};
    bool wait_ret{false};
    int cur_parse_case{0};
    std::string cur_parse_cmd;
    std::vector<std::pair<std::string, std::string>> cur_parse_entries;
    ModelObs prev;

    void teardown()
    {
        conn.reset();
        intr.reset();
        st.reset();
        disp.clear();
    }

    void reset(const ModelObs& init_obs)
    {
        ensure_core_once();
        teardown();
        if (TC_IS_PARSE) {
            cur_parse_case = 0;
            cur_parse_cmd.clear();
            cur_parse_entries.clear();
        } else {
            intr = std::make_unique<CThreadInterrupt>();
            conn = std::make_unique<TorControlConnection>(*intr);
            st = std::make_shared<FakeSockState>();
            conn->m_sock = std::make_unique<FakeTorSock>(st);
            disp.clear();
            next_tag = 1;
            last_recv_ok = true;
            wait_ret = false;
        }
        prev = init_obs;
    }

    bool check_state(const ModelObs& m, bool abort_on_fail) const
    {
        if (TC_IS_PARSE) {
            if (cur_parse_case != m.parse_case || cur_parse_cmd != m.parse_cmd || cur_parse_entries != m.parse_entries) {
                if (abort_on_fail) {
                    std::fprintf(stderr, "parse mismatch case=%d/%d entries=%zu/%zu\n",
                                 m.parse_case, cur_parse_case, m.parse_entries.size(), cur_parse_entries.size());
                    std::abort();
                }
                return false;
            }
            return true;
        }
        bool c_open = (conn->m_sock != nullptr);
        size_t c_hlen = conn->m_reply_handlers.size();
        bool c_part = !conn->m_recv_buffer.empty();
        int c_code = conn->m_message.code;
        size_t c_mlines = conn->m_message.lines.size() >= 1000 ? 2 : conn->m_message.lines.size();
        if (c_open != m.sock_open || c_hlen != m.handlers_len || c_part != m.has_partial ||
            c_code != m.msg_code || c_mlines != m.msg_lines_len ||
            last_recv_ok != m.last_recv_ok || wait_ret != m.wait_ret || disp != m.dispatched) {
            if (abort_on_fail) {
                std::fprintf(stderr, "conn mismatch: open=%d/%d h=%zu/%zu part=%d/%d code=%d/%d ml=%zu/%zu ok=%d/%d wr=%d/%d disp=%zu/%zu\n",
                             (int)m.sock_open, (int)c_open, m.handlers_len, c_hlen,
                             (int)m.has_partial, (int)c_part, m.msg_code, c_code,
                             m.msg_lines_len, c_mlines, (int)m.last_recv_ok, (int)last_recv_ok,
                             (int)m.wait_ret, (int)wait_ret, m.dispatched.size(), disp.size());
                std::abort();
            }
            return false;
        }
        return true;
    }

    bool apply(const char* act, const ModelObs& cur)
    {
        if (std::strcmp(act, "RunParseCase") == 0) {
            int c = cur.parse_case;
            if (c < 1 || c > 10) return false;
            cur_parse_case = c;
            auto sp = SplitTorReplyLine(PARSE_CASES[c - 1]);
            auto mp = ParseTorReplyMapping(sp.second);
            cur_parse_cmd = sp.first;
            cur_parse_entries.assign(mp.begin(), mp.end());
            prev = cur;
            return true;
        }
        bool over = (prev.msg_lines_len >= TC_MAX_LINES);
        if (std::strcmp(act, "SendCmd") == 0) {
            int tag = next_tag++;
            conn->Command("CMD" + std::to_string(tag), [this, tag](TorControlConnection&, const TorControlReply& r) {
                disp.push_back(DispRec{tag, r.code, r.lines.size()});
            });
        } else if (std::strcmp(act, "RecvSplitFirst") == 0) {
            st->in_bytes += "250-PART";
            last_recv_ok = conn->ReceiveAndProcess();
        } else if (std::strcmp(act, "RecvSplitSecond") == 0) {
            st->in_bytes += "IAL\r\n";
            if (over) {
                for (int i = 0; i < 998; ++i) st->in_bytes += "250-P\r\n";
            }
            while (!st->in_bytes.empty()) {
                last_recv_ok = conn->ReceiveAndProcess();
                if (!last_recv_ok) break;
            }
        } else if (std::strcmp(act, "RecvMidLine") == 0) {
            if (over) {
                for (int i = 0; i < 998; ++i) st->in_bytes += "250-P\r\n";
            }
            st->in_bytes += "250-MID\r\n";
            while (!st->in_bytes.empty()) {
                last_recv_ok = conn->ReceiveAndProcess();
                if (!last_recv_ok) break;
            }
        } else if (std::strcmp(act, "RecvShortLine") == 0) {
            if (over) {
                for (int i = 0; i < 998; ++i) st->in_bytes += "250-P\r\n";
            }
            st->in_bytes += "ab\r\n";
            while (!st->in_bytes.empty()) {
                last_recv_ok = conn->ReceiveAndProcess();
                if (!last_recv_ok) break;
            }
        } else if (std::strcmp(act, "RecvEndReply") == 0) {
            int code = 250;
            if (cur.dispatched.size() > prev.dispatched.size()) {
                code = cur.dispatched.back().code;
            } else if (cur.msg_code == 250 || cur.msg_code == 515) {
                code = cur.msg_code;
            }
            if (over) {
                for (int i = 0; i < 998; ++i) st->in_bytes += "250-P\r\n";
            }
            st->in_bytes += std::to_string(code) + " OK\r\n";
            while (!st->in_bytes.empty()) {
                last_recv_ok = conn->ReceiveAndProcess();
                if (!last_recv_ok) break;
            }
        } else if (std::strcmp(act, "RecvAsync650") == 0) {
            st->in_bytes += "650 ASYNC\r\n";
            last_recv_ok = conn->ReceiveAndProcess();
        } else if (std::strcmp(act, "RecvOversizedLine") == 0) {
            st->in_bytes += std::string(100001, 'A');
            while (!st->in_bytes.empty()) {
                last_recv_ok = conn->ReceiveAndProcess();
                if (!last_recv_ok) break;
            }
        } else if (std::strcmp(act, "RecvDataBlockWithSpaceAt3") == 0) {
            st->in_bytes += "250+info=\r\nfoo bar\r\n.\r\n250 OK\r\n";
            last_recv_ok = conn->ReceiveAndProcess();
        } else if (std::strcmp(act, "RecvEOF") == 0) {
            st->eof = true;
            last_recv_ok = conn->ReceiveAndProcess();
        } else if (std::strcmp(act, "RecvWouldBlock") == 0) {
            st->next_recv_err = EWOULDBLOCK;
            last_recv_ok = conn->ReceiveAndProcess();
        } else if (std::strcmp(act, "Disconnect") == 0) {
            conn->Disconnect();
        } else if (std::strcmp(act, "PeerSendAndClose") == 0) {
            st->in_bytes += "515 ERR\r\n";
            st->eof = true;
            st->next_wait_event = Sock::RecvEvent;
        } else if (std::strcmp(act, "PeerSendAndReset") == 0) {
            st->in_bytes += "515 ERR\r\n";
            st->eof = true;
            st->next_wait_event = Sock::RecvEvent | Sock::ErrorEvent;
        } else if (std::strcmp(act, "WaitForDataAction") == 0) {
            wait_ret = conn->WaitForData(std::chrono::milliseconds{10});
        } else if (std::strcmp(act, "DrainAfterWait") == 0) {
            last_recv_ok = conn->ReceiveAndProcess();
            wait_ret = false;
        } else {
            return false;
        }
        prev = cur;
        return true;
    }
};

#endif

int run_bfs_mode()
{
    Session sess;
    return tlac_common::run_bfs(
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            sess.reset(init_obs);
            return sess.check_state(init_obs, false);
        },
        [&](const char* act, size_t) {
            ModelObs cur = read_model_obs();
            if (!sess.apply(act, cur)) {
                return tlac_common::mismatch(false, "unknown action: %s", act);
            }
            return sess.check_state(cur, false);
        },
        [&]() {
            sess.teardown();
            cleanup_core();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    Session s;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            s.reset(init_obs);
            s.check_state(init_obs, true);
        },
        [&](const char* act, size_t) {
            ModelObs cur = read_model_obs();
            if (!s.apply(act, cur)) {
                tlac_common::mismatch(true, "unknown action: %s", act);
            }
            s.check_state(cur, true);
            return true;
        });
    s.teardown();
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_mode)
