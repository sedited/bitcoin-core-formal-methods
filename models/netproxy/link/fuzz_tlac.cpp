#include "../../../tools/fuzz_tlac_common.h"

#define private public
#include <net.h>
#undef private

#include <addrman.h>
#include <addrman_impl.h>
#include <chainparams.h>
#include <common/args.h>
#include <common/init.h>
#include <init.h>
#include <interfaces/chain.h>
#include <interfaces/init.h>
#include <interfaces/mining.h>
#include <kernel/context.h>
#include <key.h>
#include <netaddress.h>
#include <netbase.h>
#include <netgroup.h>
#include <node/context.h>
#include <node/warnings.h>
#include <util/chaintype.h>
#include <util/fs.h>
#include <util/sock.h>
#include <util/time.h>
#include <util/translation.h>

#include <arpa/inet.h>
#include <array>
#include <cassert>
#include <cerrno>
#include <cstdlib>
#include <map>
#include <memory>
#include <optional>
#include <sstream>
#include <sys/wait.h>
#include <unistd.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

extern void ResetNetbaseProxiesForHarness();

namespace {

constexpr size_t MAX_STEPS = 16;
const std::array<const char*, 5> NET_NAMES = {"ipv4", "ipv6", "onion", "i2p", "cjdns"};
const std::array<Network, 5> NET_ENUMS = {NET_IPV4, NET_IPV6, NET_ONION, NET_I2P, NET_CJDNS};

constexpr uint16_t PROXY_PORT{9050};
constexpr uint16_t ONION_PORT{9051};
constexpr uint16_t SAM_PORT{7656};

struct SpyState {
    bool direct_sock{false};
    bool proxy_sock{false};
    bool os_dns{false};
    std::string last_target_net{"none"};
};

SpyState g_spy;

struct VarIdx {
    int onlynet{-1};
    int opts{-1};
    int reachable{-1};
    int netProxy{-1};
    int nameProxy{-1};
    int dnsOpt{-1};
    int dnsseedOpt{-1};
    int configValid{-1};
    int directSock{-1};
    int proxySock{-1};
    int osDns{-1};
    int lastTargetNet{-1};
    int dial{-1};
    int seedAddrs{-1};
    int subnetIn{-1};
    int subnetValid{-1};
};

struct ModelOpts {
    std::set<std::string> onlynet;
    std::string proxy{"none"};
    std::string onion{"default"};
    bool listenonion{false};
    bool i2p{false};
    bool cjdns{false};
    bool dns{true};
    std::string dnsseed{"auto"};
};

struct ModelObs {
    ModelOpts opts;
    std::set<std::string> reachable;
    std::array<bool, 5> net_proxy{};
    bool name_proxy{false};
    bool dns_opt{true};
    bool dnsseed_opt{false};
    bool config_valid{true};
    bool direct_sock{false};
    bool proxy_sock{false};
    bool os_dns{false};
    std::string last_target_net{"none"};
    std::string dial_net{"none"};
    bool dial_auto{false};
    bool dial_feeler{false};
    bool seed_addrs{false};
    bool subnet_valid{false};
    std::string subnet_shape;
};

VarIdx g_v;
bool g_initialized = false;

std::string net_to_str(Network n)
{
    switch (n) {
    case NET_IPV4: return "ipv4";
    case NET_IPV6: return "ipv6";
    case NET_ONION: return "onion";
    case NET_I2P: return "i2p";
    case NET_CJDNS: return "cjdns";
    case NET_UNROUTABLE: return "unroutable";
    default: return "none";
    }
}

std::string socks_dest_net(const std::string& dest)
{
    unsigned char buf[16];
    if (inet_pton(AF_INET, dest.c_str(), buf) == 1) return "ipv4";
    if (inet_pton(AF_INET6, dest.c_str(), buf) == 1) return buf[0] == 0xfc ? "cjdns" : "ipv6";
    if (dest.size() > 6 && dest.compare(dest.size() - 6, 6, ".onion") == 0) return "onion";
    return "name";
}

class SpySock final : public Sock {
public:
    SpySock() : Sock(INVALID_SOCKET) {}
    ~SpySock() override = default;

    int Connect(const sockaddr* addr, socklen_t addr_len) const override
    {
        CService dst;
        if (!dst.SetSockAddr(addr, addr_len)) {
            errno = EINVAL;
            return SOCKET_ERROR;
        }
        if (dst.IsLocal() && dst.GetPort() == SAM_PORT) {
            g_spy.proxy_sock = true;
            g_spy.last_target_net = "i2p";
            errno = ECONNREFUSED;
            return SOCKET_ERROR;
        }
        if (dst.IsLocal() && (dst.GetPort() == PROXY_PORT || dst.GetPort() == ONION_PORT)) {
            g_spy.proxy_sock = true;
            m_socks = true;
            return 0;
        }
        g_spy.direct_sock = true;
        g_spy.last_target_net = net_to_str(dst.GetNetwork());
        errno = ECONNREFUSED;
        return SOCKET_ERROR;
    }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        if (!m_socks) {
            errno = EPIPE;
            return -1;
        }
        const auto* p = static_cast<const uint8_t*>(data);
        if (m_sends == 0) {
            m_reply = {0x05, 0x00};
        } else if (m_sends == 1 && len >= 5 && p[3] == 0x03) {
            const size_t n = p[4];
            if (len >= 5 + n) g_spy.last_target_net = socks_dest_net(std::string(reinterpret_cast<const char*>(p + 5), n));
            m_reply = {0x05, 0x05, 0x00, 0x01};
        }
        ++m_sends;
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void* buf, size_t len, int) const override
    {
        if (m_reply.empty()) return 0;
        const size_t n = std::min(len, m_reply.size());
        std::memcpy(buf, m_reply.data(), n);
        m_reply.erase(m_reply.begin(), m_reply.begin() + n);
        return static_cast<ssize_t>(n);
    }

    bool Wait(std::chrono::milliseconds, Event requested, Event* occurred = nullptr) const override
    {
        if (occurred) *occurred = requested;
        return true;
    }

    int GetSockOpt(int, int, void* opt_val, socklen_t* opt_len) const override
    {
        if (opt_val && opt_len && *opt_len >= sizeof(int)) *static_cast<int*>(opt_val) = 0;
        return 0;
    }

    int SetSockOpt(int, int, const void*, socklen_t) const override { return 0; }
    bool SetNonBlocking() const override { return true; }
    bool IsSelectable() const override { return true; }

private:
    mutable bool m_socks{false};
    mutable int m_sends{0};
    mutable std::vector<uint8_t> m_reply;
};

std::string target_literal(const std::string& net)
{
    if (net == "ipv4") return "1.2.3.4:8333";
    if (net == "ipv6") return "[2606:4700::1]:8333";
    if (net == "onion") return "pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd.onion:8333";
    if (net == "i2p") return "udhdrtrcetjm5sxzskjyr5ztpeszydbh4dpl3pl4utgqqw2v4jna.b32.i2p:0";
    if (net == "cjdns") return "[fc00::1]:8333";
    return "";
}

std::string subnet_literal(const std::string& shape)
{
    if (shape == "bracketed") return "[2001:db8::1]/64";
    if (shape == "bare") return "2001:db8::1/64";
    if (shape == "open_only") return "[2001:db8::1/64";
    if (shape == "close_only") return "2001:db8::1]/64";
    return "";
}

CService g_cjdns_svc;

CService target_service(const std::string& net)
{
    if (net == "cjdns") return g_cjdns_svc;
    return LookupNumeric(target_literal(net), 8333);
}

void reset_spy()
{
    g_spy = SpyState{};
}

struct InitResult {
    bool ok{false};
    std::array<bool, 5> reach{};
    std::array<std::optional<Proxy>, 5> proxy{};
    std::optional<Proxy> name_proxy;
    bool name_lookup{true};
    bool dnsseed_thread{false};
};

std::string encode_proxy(const std::optional<Proxy>& p)
{
    if (!p) return "-";
    return p->proxy.ToStringAddrPort() + "," + (p->m_tor_stream_isolation ? "1" : "0");
}

std::optional<Proxy> decode_proxy(const std::string& s)
{
    if (s == "-") return std::nullopt;
    const auto comma = s.rfind(',');
    return Proxy{LookupNumeric(s.substr(0, comma)), s.substr(comma + 1) == "1"};
}

class HarnessInit : public interfaces::Init
{
public:
    explicit HarnessInit(node::NodeContext& node) : m_node(node)
    {
        InitContext(m_node);
        m_node.init = this;
    }
    std::unique_ptr<interfaces::Chain> makeChain() override { return interfaces::MakeChain(m_node); }
    std::unique_ptr<interfaces::Mining> makeMining() override { return interfaces::MakeMining(m_node); }
    node::NodeContext& m_node;
};

[[noreturn]] void run_init_child(const std::vector<std::string>& argv_s, int fd)
{
    CreateSock = CreateSockOS;
    SetMockTime(0s);
    ResetNetbaseProxiesForHarness();
    g_reachable_nets.Reset();
    fNameLookup = DEFAULT_NAME_LOOKUP;
    std::vector<const char*> argv;
    for (const auto& a : argv_s) argv.push_back(a.c_str());
    node::NodeContext node;
    HarnessInit init{node};
    ArgsManager& args = *Assert(node.args);
    bool ok = false;
    try {
        SetupServerArgs(args, false);
        std::string error;
        ok = args.ParseParameters(static_cast<int>(argv.size()), argv.data(), error) && !common::InitConfig(args);
        if (ok) {
            InitLogging(args);
            InitParameterInteraction(args);
            ok = AppInitBasicSetup(args, node.exit_status) && AppInitParameterInteraction(args);
        }
        if (ok) {
            node.warnings = std::make_unique<node::Warnings>();
            node.kernel = std::make_unique<kernel::Context>();
            node.ecc_context = std::make_unique<ECC_Context>();
            ok = AppInitSanityChecks(*node.kernel) && AppInitLockDirectories() && AppInitInterfaces(node) && AppInitMain(node);
        }
    } catch (...) {
        ok = false;
    }
    std::ostringstream o;
    o << (ok ? 1 : 0) << "\n";
    for (size_t i = 0; i < 5; ++i) {
        o << (g_reachable_nets.Contains(NET_ENUMS[i]) ? 1 : 0) << " " << encode_proxy(GetProxy(NET_ENUMS[i])) << "\n";
    }
    o << encode_proxy(GetNameProxy()) << "\n";
    o << (fNameLookup ? 1 : 0) << "\n";
    o << ((node.connman && node.connman->threadDNSAddressSeed.joinable()) ? 1 : 0) << "\n";
    const std::string out = o.str();
    size_t off = 0;
    while (off < out.size()) {
        ssize_t w = ::write(fd, out.data() + off, out.size() - off);
        if (w <= 0) break;
        off += static_cast<size_t>(w);
    }
    ::close(fd);
    ::_exit(0);
}

std::vector<std::string> init_argv(const ModelOpts& o, const std::string& datadir)
{
    std::vector<std::string> a{"bitcoind", "-regtest", "-datadir=" + datadir, "-noconf", "-nodebuglogfile",
                               "-printtoconsole=0", "-server=0"};
    if (o.listenonion) {
        const int port = 20000 + (static_cast<int>(::getpid()) % 30000);
        a.push_back("-listen=1");
        a.push_back("-bind=127.0.0.1:" + std::to_string(port) + "=onion");
        a.push_back("-listenonion=1");
        a.push_back("-torcontrol=127.0.0.1:1");
    } else {
        a.push_back("-listen=0");
    }
    for (const char* n : NET_NAMES) {
        if (o.onlynet.contains(n)) a.push_back(std::string{"-onlynet="} + n);
    }
    if (o.proxy == "all") a.push_back("-proxy=127.0.0.1:" + std::to_string(PROXY_PORT));
    else if (o.proxy != "none") a.push_back("-proxy=127.0.0.1:" + std::to_string(PROXY_PORT) + "=" + o.proxy);
    if (o.onion == "custom") a.push_back("-onion=127.0.0.1:" + std::to_string(ONION_PORT));
    if (o.onion == "disabled") a.push_back("-onion=0");
    if (o.i2p) a.push_back("-i2psam=127.0.0.1:" + std::to_string(SAM_PORT));
    if (o.cjdns) a.push_back("-cjdnsreachable=1");
    a.push_back(o.dns ? "-dns=1" : "-dns=0");
    if (o.dnsseed == "on") a.push_back("-dnsseed=1");
    if (o.dnsseed == "off") a.push_back("-dnsseed=0");
    return a;
}

std::string opts_key(const ModelOpts& o)
{
    std::string k;
    for (const char* n : NET_NAMES) k += o.onlynet.contains(n) ? '1' : '0';
    k += ":" + o.proxy + ":" + o.onion + ":";
    k += o.listenonion ? '1' : '0';
    k += o.i2p ? '1' : '0';
    k += o.cjdns ? '1' : '0';
    k += o.dns ? '1' : '0';
    k += o.dnsseed;
    return k;
}

std::optional<InitResult> run_core_init(const ModelOpts& o)
{
    static std::map<std::string, InitResult> cache;
    const std::string key = opts_key(o);
    if (auto it = cache.find(key); it != cache.end()) return it->second;
    const char* tmp_env = std::getenv("TMPDIR");
    std::string tmpl = std::string{(tmp_env && *tmp_env) ? tmp_env : "/tmp"} + "/netproxy_init_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    if (!::mkdtemp(buf.data())) return std::nullopt;
    const std::string datadir{buf.data()};
    int fds[2];
    if (::pipe(fds) != 0) return std::nullopt;
    const auto argv = init_argv(o, datadir);
    std::fflush(nullptr);
    pid_t pid = ::fork();
    if (pid == 0) {
        ::close(fds[0]);
        run_init_child(argv, fds[1]);
    }
    ::close(fds[1]);
    std::string out;
    char rb[512];
    for (;;) {
        ssize_t r = ::read(fds[0], rb, sizeof(rb));
        if (r <= 0) break;
        out.append(rb, static_cast<size_t>(r));
    }
    ::close(fds[0]);
    int status = 0;
    ::waitpid(pid, &status, 0);
    std::error_code ec;
    fs::remove_all(fs::PathFromString(datadir), ec);
    std::istringstream in{out};
    InitResult r;
    int ok = -1;
    if (!(in >> ok)) return std::nullopt;
    r.ok = ok == 1;
    for (size_t i = 0; i < 5; ++i) {
        int rr;
        std::string ps;
        if (!(in >> rr >> ps)) return std::nullopt;
        r.reach[i] = rr == 1;
        r.proxy[i] = decode_proxy(ps);
    }
    std::string nps;
    int nl, ds;
    if (!(in >> nps >> nl >> ds)) return std::nullopt;
    r.name_proxy = decode_proxy(nps);
    r.name_lookup = nl == 1;
    r.dnsseed_thread = ds == 1;
    cache.emplace(key, r);
    return r;
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    tlac_common::init_model();
    g_v.onlynet = tlac_common::var_index("onlynet");
    g_v.opts = tlac_common::var_index("opts");
    g_v.reachable = tlac_common::var_index("reachable");
    g_v.netProxy = tlac_common::var_index("netProxy");
    g_v.nameProxy = tlac_common::var_index("nameProxy");
    g_v.dnsOpt = tlac_common::var_index("dnsOpt");
    g_v.dnsseedOpt = tlac_common::var_index("dnsseedOpt");
    g_v.configValid = tlac_common::var_index("configValid");
    g_v.directSock = tlac_common::var_index("directSock");
    g_v.proxySock = tlac_common::var_index("proxySock");
    g_v.osDns = tlac_common::var_index("osDns");
    g_v.lastTargetNet = tlac_common::var_index("lastTargetNet");
    g_v.dial = tlac_common::var_index("dial");
    g_v.seedAddrs = tlac_common::var_index("seedAddrs");
    g_v.subnetIn = tlac_common::var_index("subnetIn");
    g_v.subnetValid = tlac_common::var_index("subnetValid");
    SelectParams(ChainType::MAIN);
    CreateSock = [](int, int, int) -> std::unique_ptr<Sock> {
        return std::make_unique<SpySock>();
    };
    g_dns_lookup = [](const std::string& name, bool allow_lookup) -> std::vector<CNetAddr> {
        auto numeric = WrappedGetAddrInfo(name, false);
        if (!numeric.empty()) return numeric;
        if (allow_lookup) {
            g_spy.os_dns = true;
            in_addr ia{};
            ia.s_addr = htonl(0x01020304u);
            return {CNetAddr{ia}};
        }
        return {};
    };
    g_reachable_nets.Add(NET_CJDNS);
    g_cjdns_svc = MaybeFlipIPv6toCJDNS(LookupNumeric(target_literal("cjdns"), 8333));
    g_reachable_nets.Reset();
}

ModelObs read_model_obs()
{
    using namespace tlac_common;
    ModelObs m;
    m.opts.onlynet = to_str_set(cur_var(g_v.onlynet));
    tlac_v vo = cur_var(g_v.opts);
    m.opts.proxy = rec_str(vo, "proxy");
    m.opts.onion = rec_str(vo, "onion");
    m.opts.listenonion = rec_bool(vo, "listenonion");
    m.opts.i2p = rec_bool(vo, "i2p");
    m.opts.cjdns = rec_bool(vo, "cjdns");
    m.opts.dns = rec_bool(vo, "dns");
    m.opts.dnsseed = rec_str(vo, "dnsseed");
    m.reachable = to_str_set(cur_var(g_v.reachable));
    tlac_v vnp = cur_var(g_v.netProxy);
    for (size_t i = 0; i < 5; ++i) m.net_proxy[i] = fcn_str_bool(vnp, NET_NAMES[i]);
    m.name_proxy = as_bool(cur_var(g_v.nameProxy));
    m.dns_opt = as_bool(cur_var(g_v.dnsOpt));
    m.dnsseed_opt = as_bool(cur_var(g_v.dnsseedOpt));
    m.config_valid = as_bool(cur_var(g_v.configValid));
    m.direct_sock = as_bool(cur_var(g_v.directSock));
    m.proxy_sock = as_bool(cur_var(g_v.proxySock));
    m.os_dns = as_bool(cur_var(g_v.osDns));
    m.last_target_net = as_str(cur_var(g_v.lastTargetNet));
    tlac_v vd = cur_var(g_v.dial);
    m.dial_net = as_str(fcn_get_int(vd, 1));
    m.dial_auto = fcn_bool_at(vd, 2);
    m.dial_feeler = fcn_bool_at(vd, 3);
    m.seed_addrs = as_bool(cur_var(g_v.seedAddrs));
    m.subnet_shape = as_str(cur_var(g_v.subnetIn));
    m.subnet_valid = as_bool(cur_var(g_v.subnetValid));
    return m;
}

struct Session {
    bool config_valid{true};
    bool dnsseed_thread{false};
    bool seed_addrs{false};
    bool subnet_valid{false};
    std::chrono::seconds now{2000000000};

    void reset()
    {
        ResetNetbaseProxiesForHarness();
        g_reachable_nets.Reset();
        fNameLookup = DEFAULT_NAME_LOOKUP;
        config_valid = true;
        dnsseed_thread = false;
        seed_addrs = false;
        subnet_valid = false;
        reset_spy();
    }

    bool check_state(const ModelObs& m, bool abort_on_fail) const
    {
        if (config_valid != m.config_valid || dnsseed_thread != m.dnsseed_opt ||
            seed_addrs != m.seed_addrs || subnet_valid != m.subnet_valid) {
            return tlac_common::mismatch(
                abort_on_fail, "init mismatch (%s): valid=%d/%d dnsseed=%d/%d seeded=%d/%d subnet=%d/%d",
                opts_key(m.opts).c_str(),
                (int)m.config_valid, (int)config_valid, (int)m.dnsseed_opt, (int)dnsseed_thread,
                (int)m.seed_addrs, (int)seed_addrs, (int)m.subnet_valid, (int)subnet_valid);
        }
        if (HaveNameProxy() != m.name_proxy || fNameLookup != m.dns_opt ||
            g_spy.direct_sock != m.direct_sock || g_spy.proxy_sock != m.proxy_sock ||
            g_spy.os_dns != m.os_dns || g_spy.last_target_net != m.last_target_net) {
            return tlac_common::mismatch(
                abort_on_fail,
                "top mismatch (%s dial=%s/%d/%d): np=%d/%d dns=%d/%d dir=%d/%d prx=%d/%d osdns=%d/%d tgt=%s/%s",
                opts_key(m.opts).c_str(), m.dial_net.c_str(), (int)m.dial_auto, (int)m.dial_feeler,
                (int)m.name_proxy, (int)HaveNameProxy(), (int)m.dns_opt, (int)fNameLookup,
                (int)m.direct_sock, (int)g_spy.direct_sock,
                (int)m.proxy_sock, (int)g_spy.proxy_sock,
                (int)m.os_dns, (int)g_spy.os_dns,
                m.last_target_net.c_str(), g_spy.last_target_net.c_str());
        }
        for (size_t i = 0; i < 5; ++i) {
            bool cr = g_reachable_nets.Contains(NET_ENUMS[i]);
            bool mr = m.reachable.contains(NET_NAMES[i]);
            bool cp = GetProxy(NET_ENUMS[i]).has_value();
            bool mp = m.net_proxy[i];
            if (cr != mr || cp != mp) {
                return tlac_common::mismatch(
                    abort_on_fail,
                    "net %s mismatch: reach=%d/%d proxy=%d/%d",
                    NET_NAMES[i], (int)mr, (int)cr, (int)mp, (int)cp);
            }
        }
        return true;
    }

    void tick()
    {
        now += 1s;
        SetMockTime(now);
    }

    void dial(const ModelObs& cur)
    {
        tick();
        NetGroupManager ngm{NetGroupManager::NoAsmap()};
        AddrMan am{ngm, false, 0};
        CConnman cm{0x1337, 0x1337, am, ngm, Params()};
        const std::string& net = cur.dial_net;
        CAddress cjdns_entry{g_cjdns_svc, NODE_NONE};
        cjdns_entry.nTime = Now<NodeSeconds>() - 1h;
        if (cur.dial_auto) {
            CAddress entry{target_service(net), NODE_NONE};
            entry.nTime = Now<NodeSeconds>() - 1h;
            (void)am.Add({entry}, CNetAddr{});
            const auto [sel, last_try] = am.Select(cur.dial_feeler, g_reachable_nets.All());
            if (sel.IsValid() && g_reachable_nets.Contains(sel)) {
                CNode* node = cm.ConnectNode(sel, nullptr, false,
                                             cur.dial_feeler ? ConnectionType::FEELER : ConnectionType::OUTBOUND_FULL_RELAY,
                                             false, std::nullopt);
                delete node;
            }
        } else {
            if (net == "cjdns") (void)am.Add({cjdns_entry}, CNetAddr{});
            CNode* node = cm.ConnectNode(CAddress{}, target_literal(net).c_str(), false, ConnectionType::MANUAL, false, std::nullopt);
            delete node;
        }
        if (g_spy.direct_sock && net == "cjdns") {
            for (const auto& [ai, pos] : am.GetEntries(false)) {
                if (CService{ai} == g_cjdns_svc && ai.m_last_try != NodeSeconds{0s}) g_spy.last_target_net = "cjdns";
            }
        }
    }

    bool apply(const char* act, const ModelObs& cur)
    {
        const bool r = apply_inner(act, cur);
        g_socks5_interrupt.reset();
        return r;
    }

    bool apply_inner(const char* act, const ModelObs& cur)
    {
        if (std::strcmp(act, "Configure") == 0) {
            reset_spy();
            auto r = run_core_init(cur.opts);
            if (!r) return tlac_common::mismatch(false, "init child failed");
            config_valid = r->ok;
            ResetNetbaseProxiesForHarness();
            g_reachable_nets.Reset();
            fNameLookup = DEFAULT_NAME_LOOKUP;
            dnsseed_thread = false;
            if (r->ok) {
                g_reachable_nets.RemoveAll();
                for (size_t i = 0; i < 5; ++i) {
                    if (r->reach[i]) g_reachable_nets.Add(NET_ENUMS[i]);
                    if (r->proxy[i]) SetProxy(NET_ENUMS[i], *r->proxy[i]);
                }
                if (r->name_proxy) SetNameProxy(*r->name_proxy);
                fNameLookup = r->name_lookup;
                dnsseed_thread = r->dnsseed_thread;
            }
            return true;
        }
        if (std::strcmp(act, "DialRouted") == 0) {
            reset_spy();
            dial(cur);
            return true;
        }
        if (std::strcmp(act, "ManualAddNodeHost") == 0) {
            reset_spy();
            tick();
            NetGroupManager ngm{NetGroupManager::NoAsmap()};
            AddrMan am{ngm, false, 0};
            CConnman cm{0x1337, 0x1337, am, ngm, Params()};
            CNode* node = cm.ConnectNode(CAddress{}, "peer.example:8333", false, ConnectionType::MANUAL, false, std::nullopt);
            delete node;
            return true;
        }
        if (std::strcmp(act, "DNSSeedQuery") == 0) {
            reset_spy();
            tick();
            NetGroupManager ngm{NetGroupManager::NoAsmap()};
            AddrMan am{ngm, false, 0};
            CConnman cm{0x1337, 0x1337, am, ngm, Params()};
            cm.semOutbound = std::make_unique<std::counting_semaphore<>>(8);
            cm.ThreadDNSAddressSeed();
            cm.ProcessAddrFetch();
            seed_addrs = am.Size() > 0;
            return true;
        }
        if (std::strcmp(act, "LookupSubNetCheck") == 0) {
            reset_spy();
            subnet_valid = LookupSubNet("peer.example/24").IsValid();
            return true;
        }
        if (std::strcmp(act, "LookupSubNetShape") == 0) {
            reset_spy();
            subnet_valid = LookupSubNet(subnet_literal(cur.subnet_shape)).IsValid();
            return true;
        }
        return false;
    }
};

int run_bfs_mode()
{
    Session sess;
    return tlac_common::run_bfs(
        [&](size_t) {
            sess.reset();
            return sess.check_state(read_model_obs(), false);
        },
        [&](const char* act, size_t) {
            ModelObs cur = read_model_obs();
            if (!sess.apply(act, cur)) return tlac_common::mismatch(false, "unknown action: %s", act);
            return sess.check_state(cur, false);
        });
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    Session s;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            s.reset();
            s.check_state(read_model_obs(), true);
        },
        [&](const char* act, size_t) {
            ModelObs cur = read_model_obs();
            if (!s.apply(act, cur)) tlac_common::mismatch(true, "unknown action: %s", act);
            s.check_state(cur, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
