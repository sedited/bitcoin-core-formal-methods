#include "../../../tools/fuzz_tlac_common.h"
#include "hs_cfg.h"

#include "fuzz_tlac_np.h"

#include <addrman.h>
#include <arith_uint256.h>
#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/params.h>
#include <kernel/chainparams.h>
#include <net.h>
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/block_template_manager.h>
#include <node/kernel_notifications.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <protocol.h>
#include <random.h>
#include <script/script.h>
#include <streams.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <uint256.h>
#include <util/bitdeque.h>
#include <util/check.h>
#include <util/hasher.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <sstream>
#include <vector>

#define private public
#define protected public
#include <headerssync.h>
#undef protected
#undef private

extern void MakeRandDeterministicDANGEROUS(const uint256& seed) noexcept;

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"headerssync_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr int P = HS_CFG_P;
constexpr int B = HS_CFG_B;
constexpr int M = HS_CFG_M;
constexpr int Cmax = HS_CFG_CMAX;
constexpr int Wmin = HS_CFG_WMIN;
constexpr int MinCW = HS_CFG_MINCW;
constexpr int NH0 = HS_CFG_NH0;
constexpr int NHmax = HS_CFG_NHMAX;
constexpr int NL = HS_CFG_NL;
constexpr int FH = HS_CFG_FH;
constexpr int NF = HS_CFG_NF;
constexpr int TipH = HS_CFG_TIPH;
constexpr bool HONEST = (HS_CFG_HONEST != 0);
constexpr int ANN = HS_CFG_ANN;
constexpr size_t MAX_FUZZ_STEPS = 32;
constexpr int PREFIX = 18;
constexpr int64_t EXPIRE_SECS = 121;
constexpr uint32_t HARD_BITS = 0x207fffff;
constexpr uint32_t EASY_BITS = 0x2100ffff;
constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};

static_assert(TipH >= 1);
static_assert(MinCW == Wmin);
static_assert(PREFIX % P == 0);
static_assert(6 % P == 0);
static_assert((Cmax * P) % 6 == 0);

struct HsParams : CChainParams {
    explicit HsParams(const CChainParams& base) : CChainParams(base)
    {
        consensus.powLimit = uint256{"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"};
        m_headers_sync_params = HeadersSyncParams{.commitment_period = static_cast<size_t>(P), .redownload_buffer_size = static_cast<size_t>(B)};
    }
};

struct Univ {
    std::unique_ptr<HsParams> params;
    std::vector<CBlock> hchain;
    std::map<std::string, CBlockHeader> hdr;
    std::map<uint256, std::string> name;
    std::vector<std::string> names;
    int64_t now0{0};
    bool ready{false};
};
Univ g_u;

std::string Canon(char b, int h)
{
    if (h == 0 || (b == 'F' && h <= FH)) return "H" + std::to_string(h);
    return std::string(1, b) + std::to_string(h);
}

void Mine(CBlockHeader& x)
{
    while (!CheckProofOfWork(x.GetHash(), x.nBits, g_u.params->GetConsensus())) ++x.nNonce;
}

int64_t MedianPast(const std::vector<int64_t>& t, size_t i)
{
    std::vector<int64_t> w(t.begin() + (i >= 10 ? i - 10 : 0), t.begin() + i + 1);
    std::sort(w.begin(), w.end());
    return w[w.size() / 2];
}

void init_universe_once()
{
    if (g_u.ready) return;
    g_u.ready = true;
    g_u.params = std::make_unique<HsParams>(*CChainParams::RegTest());
    const CBlock& genesis = g_u.params->GenesisBlock();
    const int64_t g = genesis.nTime;
    std::vector<int64_t> t{g};
    for (int i = 1; i <= 7; ++i) t.push_back(g + i);
    for (int i = 0; i < 5; ++i) t.push_back(g + 14);
    for (int i = 0; i < 6; ++i) t.push_back(g + 8 + i);
    if (static_cast<int>(t.size()) != PREFIX + 1) std::abort();
    const int64_t m = t[PREFIX];
    for (int h = 1; h <= NHmax; ++h) t.push_back(std::max(MedianPast(t, t.size() - 1) + 1, m + 1));
    for (size_t i = 1; i < t.size(); ++i) {
        if (t[i] <= MedianPast(t, i - 1)) std::abort();
    }
    for (int h = 0; h <= std::min(5, NHmax); ++h) {
        if (MedianPast(t, PREFIX + h) != m) std::abort();
    }
    const int64_t cap_secs = static_cast<int64_t>(Cmax) * P / 6;
    for (size_t i = 0; i < t.size(); ++i) {
        if (t[i] > m + cap_secs) {
            std::fprintf(stderr, "headerssync link: Cmax=%d too small for header times (need %lld s)\n", Cmax, static_cast<long long>(t.back() - m));
            std::abort();
        }
    }
    g_u.now0 = m + cap_secs - MAX_FUTURE_BLOCK_TIME;
    g_u.hchain.push_back(genesis);
    for (int r = 1; r < static_cast<int>(t.size()); ++r) {
        CBlock b;
        CMutableTransaction cb;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << r << OP_0;
        cb.vout.resize(1);
        cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
        cb.vout[0].nValue = COIN;
        b.nVersion = 0x20000000;
        b.hashPrevBlock = g_u.hchain.back().GetHash();
        b.nTime = static_cast<uint32_t>(t[r]);
        b.nBits = HARD_BITS;
        b.nNonce = 0;
        b.vtx = {MakeTransactionRef(std::move(cb))};
        b.hashMerkleRoot = BlockMerkleRoot(b);
        Mine(b);
        g_u.hchain.push_back(b);
    }
    for (int r = 0; r < static_cast<int>(g_u.hchain.size()); ++r) {
        std::string n = r < PREFIX ? "P" + std::to_string(r) : "H" + std::to_string(r - PREFIX);
        g_u.hdr[n] = static_cast<const CBlockHeader&>(g_u.hchain[r]);
        g_u.name[g_u.hchain[r].GetHash()] = n;
        if (r > PREFIX) g_u.names.push_back(n);
    }
    for (char b : {'L', 'F'}) {
        int top = b == 'L' ? NL : NF;
        for (int h = 1; h <= top; ++h) {
            std::string n = Canon(b, h);
            if (g_u.hdr.count(n)) continue;
            CBlockHeader x;
            x.nVersion = 0x20000000;
            x.hashPrevBlock = g_u.hdr.at(Canon(b, h - 1)).GetHash();
            x.hashMerkleRoot = ArithToUint256(arith_uint256{static_cast<uint64_t>((b == 'L' ? 1000 : 2000) + h)});
            x.nTime = static_cast<uint32_t>(m + 1);
            x.nBits = EASY_BITS;
            x.nNonce = 0;
            Mine(x);
            g_u.hdr[n] = x;
            g_u.name[x.GetHash()] = n;
            g_u.names.push_back(n);
        }
    }
}

std::string NameOf(const uint256& h)
{
    auto it = g_u.name.find(h);
    return it == g_u.name.end() ? "?" + h.ToString().substr(0, 8) : it->second;
}

int ModelHeight(int real) { return real - PREFIX; }

struct World : ChainTestingSetup {
    World() : ChainTestingSetup{ChainType::REGTEST, TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = false}} {}
};

struct Seeds {
    std::array<uint256, P> seed{};
    bool ready{false};
};
Seeds g_seeds;

struct Session {
    pid_t owner{0};
    std::unique_ptr<World> world;
    std::unique_ptr<NetGroupManager> netgroupman;
    std::unique_ptr<AddrMan> addrman;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    CNode* node{nullptr};
    NodeId next_id{0};
    int64_t now{0};
    arith_uint256 base_work;

    std::deque<std::string> ask;
    bool askover{false};
    bool got_sendheaders{false};
    int peer_sent{-1};
    int hlen{0};
    int clock{0};
    std::vector<std::string> gh;
    std::vector<std::pair<std::string, std::vector<unsigned char>>> out;

    ~Session() { Stop(); }

    ChainstateManager& Chainman() { return *world->m_node.chainman; }

    void DropPeer()
    {
        if (peerman && node) peerman->FinalizeNode(*node);
        if (connman) connman->ClearTestNodes();
        node = nullptr;
        peerman.reset();
        connman.reset();
    }

    void Stop()
    {
        if (world && world->m_node.validation_signals) world->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        DropPeer();
        addrman.reset();
        netgroupman.reset();
        world.reset();
        owner = 0;
    }

    void SetTime(int64_t s)
    {
        now = s;
        SetMockTime(NodeSeconds{std::chrono::seconds{s}});
    }

    void NewChainman()
    {
        auto& n = world->m_node;
        if (n.validation_signals) n.validation_signals->SyncWithValidationInterfaceQueue();
        n.block_template_manager.reset();
        n.chainman.reset();
        ChainstateManager::Options chainman_opts{
            .chainparams = *g_u.params,
            .datadir = world->m_args.GetDataDirNet(),
            .check_block_index = 0,
            .minimum_chain_work = arith_uint256{static_cast<uint64_t>(2 * (PREFIX + 1) + Wmin)},
            .notifications = *n.notifications,
            .signals = n.validation_signals.get(),
            .worker_threads_num = 0,
            .prevoutfetch_threads_num = 0,
            .script_execution_cache_bytes = 1 << 12,
            .signature_cache_bytes = 1 << 12,
        };
        const node::BlockManager::Options blockman_opts{
            .chainparams = chainman_opts.chainparams,
            .blocks_dir = world->m_args.GetBlocksDirPath(),
            .notifications = chainman_opts.notifications,
            .block_tree_db_params = DBParams{
                .path = world->m_args.GetDataDirNet() / "blocks" / "index",
                .cache_bytes = world->m_kernel_cache_sizes.block_tree_db,
                .memory_only = true,
                .wipe_data = false,
            },
        };
        n.chainman = std::make_unique<ChainstateManager>(*Assert(n.shutdown_signal), chainman_opts, blockman_opts);
        world->LoadVerifyActivateChainstate();
        for (int r = 1; r <= PREFIX + TipH; ++r) {
            auto blk = std::make_shared<const CBlock>(g_u.hchain[r]);
            bool new_blk = false;
            if (!n.chainman->ProcessNewBlock(blk, true, true, &new_blk) || !new_blk) std::abort();
        }
        if (n.validation_signals) n.validation_signals->SyncWithValidationInterfaceQueue();
        LOCK(cs_main);
        const CBlockIndex* tip = n.chainman->ActiveChain().Tip();
        if (!tip || tip->GetBlockHash() != g_u.hchain[PREFIX + TipH].GetHash()) std::abort();
        base_work = n.chainman->m_blockman.LookupBlockIndex(g_u.hchain[PREFIX].GetHash())->nChainWork;
    }

    void FindSeeds()
    {
        if (g_seeds.ready) return;
        const CBlockIndex* start;
        {
            LOCK(cs_main);
            start = Chainman().m_blockman.LookupBlockIndex(g_u.hchain[PREFIX].GetHash());
        }
        std::array<bool, P> have{};
        int found = 0;
        for (uint64_t s = 1; found < P; ++s) {
            uint256 seed = ArithToUint256(arith_uint256{s});
            MakeRandDeterministicDANGEROUS(seed);
            HeadersSyncState probe(0, g_u.params->GetConsensus(), g_u.params->HeadersSync(), *start, arith_uint256{0});
            int o = static_cast<int>(probe.m_commit_offset);
            if (have[o]) continue;
            bool good = true;
            for (int h = 1; h <= std::max(NL, NF) && good; ++h) {
                if (h > NHmax || (h + PREFIX) % P != o) continue;
                bool hb = probe.m_hasher(g_u.hdr.at(Canon('H', h)).GetHash()) & 1;
                for (char b : {'L', 'F'}) {
                    int top = b == 'L' ? NL : NF;
                    if (h > top || Canon(b, h)[0] == 'H') continue;
                    if ((probe.m_hasher(g_u.hdr.at(Canon(b, h)).GetHash()) & 1) == hb) good = false;
                }
            }
            if (!good) continue;
            have[o] = true;
            g_seeds.seed[o] = seed;
            ++found;
        }
        g_seeds.ready = true;
    }

    void Capture()
    {
        CaptureMessage = [this](const CAddress&, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) out.emplace_back(type, std::vector<unsigned char>{data.begin(), data.end()});
        };
        connman->SetCaptureMessages(true);
    }

    void Drain()
    {
        for (const auto& [type, data] : out) {
            if (type == NetMsgType::SENDHEADERS) got_sendheaders = true;
            if (type != NetMsgType::GETHEADERS) continue;
            DataStream ds{data};
            CBlockLocator loc;
            uint256 stop;
            ds >> loc >> stop;
            std::string front = loc.vHave.empty() ? "?empty" : NameOf(loc.vHave.front());
            gh.push_back(front);
            if (!HONEST) continue;
            if (ask.size() >= 3) {
                askover = true;
            } else {
                ask.push_back(front);
            }
        }
        out.clear();
    }

    void RunSend()
    {
        if (!node) return;
        LOCK(NetEventsInterface::g_msgproc_mutex);
        peerman->SendMessages(*node);
        connman->FlushSendBuffer(*node);
    }

    void Start()
    {
        init_universe_once();
        if (owner != ::getpid()) {
            world.reset();
            init_pid_tmp("hs_link");
            SetTime(g_u.now0);
            world = std::make_unique<World>();
            netgroupman = std::make_unique<NetGroupManager>(NetGroupManager::NoAsmap());
            addrman = std::make_unique<AddrMan>(*netgroupman, true, 0);
            owner = ::getpid();
        }
        DropPeer();
        SetTime(g_u.now0);
        NewChainman();
        FindSeeds();
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *addrman, *netgroupman, *g_u.params);
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        opts.max_headers_result = M;
        opts.ignore_incoming_txs = true;
        peerman = PeerManager::make(*connman, *addrman, nullptr, Chainman(), *world->m_node.mempool, *world->m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        CAddress addr{CService{CNetAddr{in_addr{0x0a0b0c0d}}, 8333}, SERVICES};
        node = new CNode{++next_id, nullptr, addr, 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0};
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->Handshake(*node, false, SERVICES, SERVICES, PROTOCOL_VERSION, true);
            (void)connman->ReceiveMsgFrom(*node, NetMsg::Make(NetMsgType::VERACK));
            node->fPauseSend = false;
            connman->ProcessMessagesOnce(*node);
            connman->FlushSendBuffer(*node);
        }
        connman->AddTestNode(*node);
        ask.clear();
        askover = false;
        got_sendheaders = false;
        peer_sent = -1;
        hlen = HONEST ? NH0 : NHmax;
        clock = 0;
        gh.clear();
        out.clear();
        Capture();
        RunSend();
        Drain();
    }

    void Deliver(CSerializedNetMsg&& msg, int o)
    {
        MakeRandDeterministicDANGEROUS(g_seeds.seed[o]);
        (void)connman->ReceiveMsgFrom(*node, std::move(msg));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 16; ++i) {
                node->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*node)) break;
            }
            connman->FlushSendBuffer(*node);
        }
    }

    void SendHeaders(const std::vector<std::string>& names, int o)
    {
        std::vector<CBlock> hdrs;
        for (const auto& n : names) {
            CBlock b;
            static_cast<CBlockHeader&>(b) = g_u.hdr.at(n);
            hdrs.push_back(b);
        }
        Deliver(NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)), o);
    }

    void SendInv(const std::string& n)
    {
        std::vector<CInv> inv{CInv{MSG_BLOCK, g_u.hdr.at(n).GetHash()}};
        Deliver(NetMsg::Make(NetMsgType::INV, inv), 0);
    }
};

Session g_s;

struct VarIdx {
    int hlen{-1}, stored{-1}, sync{-1}, ask{-1}, recent{-1}, askover{-1}, sent{-1}, clock{-1}, gh{-1}, ev{-1}, unk{-1};
};
VarIdx g_v;

void init_model_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    init_model();
    g_v.hlen = var_index("hlen");
    g_v.stored = var_index("stored");
    g_v.sync = var_index("sync");
    g_v.ask = var_index("ask");
    g_v.recent = var_index("recent");
    g_v.askover = var_index("askover");
    g_v.sent = var_index("sent");
    g_v.clock = var_index("clock");
    g_v.gh = var_index("gh");
    g_v.ev = var_index("ev");
    g_v.unk = var_index("unk");
    init_universe_once();
}

std::string tuple_name(tlac_v tup)
{
    return fcn_str_at(tup, 1) + std::to_string(fcn_int_at(tup, 2));
}

std::vector<std::string> seq_names(tlac_v seq)
{
    size_t n = tlac_v_len(seq);
    std::vector<std::string> r;
    r.reserve(n);
    for (size_t i = 0; i < n; ++i) r.push_back(tuple_name(fcn_get_int(seq, static_cast<int64_t>(i + 1))));
    return r;
}

std::set<std::string> set_names(tlac_v s)
{
    size_t n = tlac_v_len(s);
    std::set<std::string> r;
    for (size_t i = 0; i < n; ++i) r.insert(tuple_name(tlac_v_set_elem(s, i)));
    return r;
}

int64_t WorkUnits(const arith_uint256& w, const arith_uint256& base)
{
    if (w < base) return -1 - static_cast<int64_t>((base - w).GetLow64());
    return static_cast<int64_t>((w - base).GetLow64());
}

std::string Compare(Session& s, const tlac_v* vs)
{
    std::ostringstream err;
    if (!s.node || s.node->fDisconnect) {
        err << " disconnected";
        return err.str();
    }
    std::set<std::string> real_stored;
    {
        LOCK(cs_main);
        for (const auto& n : g_u.names) {
            if (s.Chainman().m_blockman.LookupBlockIndex(g_u.hdr.at(n).GetHash())) real_stored.insert(n);
        }
    }
    if (real_stored != set_names(vs[g_v.stored])) err << " stored";
    if (s.hlen != as_i32(vs[g_v.hlen])) err << " hlen";
    if (s.peer_sent != as_i32(vs[g_v.sent])) err << " sent(" << s.peer_sent << "!=" << as_i32(vs[g_v.sent]) << ")";
    if (s.clock != as_i32(vs[g_v.clock])) err << " clock";
    std::vector<std::string> m_ask = seq_names(vs[g_v.ask]);
    if (std::vector<std::string>(s.ask.begin(), s.ask.end()) != m_ask) err << " ask";
    if (s.askover != as_bool(vs[g_v.askover])) err << " askover";
    if (s.gh != seq_names(vs[g_v.gh])) err << " getheaders";
    HsPeerView view = HsPeerState(*s.peerman, s.node->GetId());
    if (!view.found) {
        err << " nopeer";
        return err.str();
    }
    if (view.recent != as_bool(vs[g_v.recent])) err << " recent";
    std::string real_unk = view.unk.IsNull() ? "H0" : NameOf(view.unk);
    if (real_unk != tuple_name(vs[g_v.unk])) err << " unk(" << real_unk << "!=" << tuple_name(vs[g_v.unk]) << ")";
    tlac_v sy = vs[g_v.sync];
    std::string st = rec_str(sy, "st");
    if (!view.sync) {
        if (st != "none") err << " sync real=none model=" << st;
        return err.str();
    }
    const HeadersSyncState& h = *view.sync;
    const char* real_st = h.GetState() == HeadersSyncState::State::PRESYNC ? "pre"
                        : h.GetState() == HeadersSyncState::State::REDOWNLOAD ? "redl" : "final";
    if (st != real_st) {
        err << " sync real=" << real_st << " model=" << st;
        return err.str();
    }
    if (static_cast<int64_t>(h.m_commit_offset) != rec_int(sy, "off")) err << " off";
    if (NameOf(h.m_chain_start.GetBlockHash()) != tuple_name(rec_get(sy, "start"))) err << " start";
    if (WorkUnits(h.m_minimum_required_work, s.base_work) != rec_int(sy, "target")) err << " target";
    if (static_cast<int64_t>(h.m_max_commitments) != rec_int(sy, "cmax")) err << " cmax(" << h.m_max_commitments << ")";
    if (h.m_params.commitment_period != static_cast<size_t>(P)) err << " period";
    if (h.m_params.redownload_buffer_size != static_cast<size_t>(B)) err << " bufsize";
    std::string rbits, mbits;
    for (size_t i = 0; i < h.m_header_commitments.size(); ++i) rbits += h.m_header_commitments[i] ? '1' : '0';
    for (const auto& n : seq_names(rec_get(sy, "comm"))) mbits += (h.m_hasher(g_u.hdr.at(n).GetHash()) & 1) ? '1' : '0';
    if (rbits != mbits) err << " comm";
    if (ModelHeight(h.m_current_height) != rec_int(sy, "h")) err << " h";
    if (NameOf(h.m_last_header_received.GetHash()) != tuple_name(rec_get(sy, "last"))) err << " last";
    if (WorkUnits(h.m_current_chain_work, s.base_work) != rec_int(sy, "work")) err << " work";
    if (st == "redl") {
        if (ModelHeight(h.m_redownload_buffer_last_height) != rec_int(sy, "bh")) err << " bh";
        if (NameOf(h.m_redownload_buffer_last_hash) != tuple_name(rec_get(sy, "blast"))) err << " blast";
        if (WorkUnits(h.m_redownload_chain_work, s.base_work) != rec_int(sy, "rwork")) err << " rwork";
        if (h.m_process_all_remaining_headers != rec_bool(sy, "all")) err << " all";
        std::vector<std::string> rbuf;
        uint256 prev = h.m_redownload_buffer_first_prev_hash;
        for (const auto& c : h.m_redownloaded_headers) {
            CBlockHeader x = c.GetFullHeader(prev);
            prev = x.GetHash();
            rbuf.push_back(NameOf(prev));
        }
        if (rbuf != seq_names(rec_get(sy, "buf"))) err << " buf";
    }
    return err.str();
}

int SyncOff(const tlac_v* vs)
{
    tlac_v sy = vs[g_v.sync];
    std::string st = rec_str(sy, "st");
    return (st == "pre" || st == "redl") ? static_cast<int>(rec_int(sy, "off")) : 0;
}

bool Step(Session& s, const tlac_v* vs, std::string& err)
{
    tlac_v ev = vs[g_v.ev];
    std::string a = rec_str(ev, "a");
    int o = SyncOff(vs);
    s.gh.clear();
    if (a == "reply") {
        if (s.ask.empty()) {
            err = " reply without request";
            return false;
        }
        std::string loc = s.ask.front();
        s.ask.pop_front();
        if (loc.empty() || loc[0] != 'H') {
            err = " reply to locator " + loc;
            return false;
        }
        int lh = std::stoi(loc.substr(1));
        int k = std::min(M, s.hlen - lh);
        if (k <= 0) {
            s.peer_sent = s.hlen;
            s.SendHeaders({}, o);
        } else {
            std::vector<std::string> msg;
            for (int i = 1; i <= k; ++i) msg.push_back("H" + std::to_string(lh + i));
            s.peer_sent = lh + k;
            s.SendHeaders(msg, o);
        }
    } else if (a == "ann") {
        std::string next = "H" + std::to_string(s.hlen + 1);
        if (ANN == 2 && s.got_sendheaders && s.peer_sent >= s.hlen) {
            s.peer_sent = s.hlen + 1;
            s.hlen += 1;
            s.SendHeaders({next}, o);
        } else {
            s.hlen += 1;
            s.SendInv(next);
        }
    } else if (a == "expire") {
        s.clock += 1;
        s.SetTime(s.now + EXPIRE_SECS);
    } else if (a == "adv") {
        s.SendHeaders(seq_names(rec_get(ev, "m")), o);
    } else if (a == "advempty") {
        s.SendHeaders({}, o);
    } else {
        err = " unknown event " + a;
        return false;
    }
    s.RunSend();
    s.Drain();
    err = Compare(s, vs);
    return err.empty();
}

int run_bfs_mode()
{
    ::setenv("TLAC_BFS_ALL_EDGES", "1", 0);
    size_t err_printed = 0;
    auto on_reset = [&](size_t) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        g_s.Start();
        std::string err = Compare(g_s, vs.data());
        if (!err.empty()) {
            if (++err_printed <= 3) return mismatch(false, "headerssync init mismatch:%s", err.c_str());
            return false;
        }
        return true;
    };
    auto on_step = [&](const char* act_name, size_t) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        std::string err;
        if (!Step(g_s, vs.data(), err)) {
            if (++err_printed <= 3) return mismatch(false, "headerssync mismatch on %s:%s", act_name ? act_name : "?", err.c_str());
            return false;
        }
        return true;
    };
    auto on_cleanup = [&]() {
        g_s.Stop();
        cleanup_pid_tmp();
    };
    return run_bfs(on_reset, on_step, on_cleanup);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 1) return 0;
    auto on_reset = [&](size_t) {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        g_s.Start();
        std::string err = Compare(g_s, vs.data());
        if (!err.empty()) mismatch(true, "headerssync fuzz init mismatch:%s", err.c_str());
    };
    auto on_step = [&](const char*, size_t) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        std::string err;
        if (!Step(g_s, vs.data(), err)) mismatch(true, "headerssync fuzz mismatch:%s", err.c_str());
        return true;
    };
    return run_fuzz_trace(data, size, MAX_FUZZ_STEPS, true, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_one)
