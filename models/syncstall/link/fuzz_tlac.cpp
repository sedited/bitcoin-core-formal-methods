#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <arpa/inet.h>
#include <banman.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <logging.h>
#include <net.h>
#include <net_permissions.h>
#include <net_processing.h>
#include <netaddress.h>
#include <netmessagemaker.h>
#include <node/connection_types.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <protocol.h>
#include <script/script.h>
#include <streams.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <util/fs.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <algorithm>
#include <cctype>
#include <array>
#include <functional>
#include <list>
#include <memory>
#include <mutex>
#include <tuple>

#ifndef SYNCSTALL_MODE
#define SYNCSTALL_MODE "invfork"
#endif

#ifndef SYNCSTALL_ROLE
#define SYNCSTALL_ROLE "block"
#endif

#ifndef SYNCSTALL_DIRECT_FETCH
#define SYNCSTALL_DIRECT_FETCH 0
#endif

#ifndef SYNCSTALL_HSYNC_TIMEOUT_FIRST
#define SYNCSTALL_HSYNC_TIMEOUT_FIRST 0
#endif

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"syncstall_fuzz_tlac"};
};

namespace {

using namespace std::chrono_literals;

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 200;

CAddress MakeAddr(uint8_t a, uint8_t b, uint8_t c, uint8_t d, uint16_t port)
{
    in_addr ia{};
    ia.s_addr = htonl((uint32_t(a) << 24) | (uint32_t(b) << 16) | (uint32_t(c) << 8) | uint32_t(d));
    return CAddress{CService{CNetAddr{ia}, port}, SERVICES};
}

struct BanFileGuard {
    fs::path p1;
    fs::path p2;
    ~BanFileGuard()
    {
        std::error_code ec;
        if (!p1.empty()) fs::remove(p1, ec);
        if (!p2.empty()) fs::remove(p2, ec);
    }
};

struct Observed {
    std::string tip;
    std::string best_hdr;
    std::string i1_stat;
    std::string i2_stat;
    std::string g1_stat;
    int p1_sync_h{-1};
    int p2_sync_h{-1};
    std::string p1_infl;
    std::string p2_infl;
    std::string p1_hsync;
    bool p1_g1_req{false};
    bool p1_sync_started{false};
    bool p2_sync_started{false};
    bool p1_prot{false};
    bool p2_prot{false};
    bool p1_probed{false};
    bool p2_probed{false};
    bool p1_disc{false};
    bool p2_disc{false};
    bool p1_discouraged{false};
    bool p2_discouraged{false};
    bool try_extra_out{false};
    int clk{0};
    std::string last_gh;
    std::string last_gh2;
    std::string last_evt;
};

struct SyncHarness {
    TestingSetup* setup{nullptr};
    std::unique_ptr<TestChain100Setup> invfork_setup;
    std::unique_ptr<TestingSetup> hsync_setup;

    std::string mode{SYNCSTALL_MODE};
    std::string role{SYNCSTALL_ROLE};

    CScript spk;
    const CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    uint256 prev_hash;
    int base_height{0};
    uint32_t block_tag{1};

    CBlock blkI1;
    CBlock blkI2;
    CBlock blkG1;
    uint256 hashI1;
    uint256 hashI2;
    uint256 hashG1;

    CBlock blkB0_hsync;
    CBlockHeader hdrH2;
    CBlockHeader hdrH3;
    CBlockHeader hdrH4;
    CBlockHeader hdrH5;
    uint256 hashH2;
    uint256 hashH3;
    uint256 hashH4;
    uint256 hashH5;

    fs::path ban_file;
    fs::path ban_json;
    BanFileGuard ban_guard;
    std::unique_ptr<BanMan> bm;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;

    CAddress addr_p1;
    CAddress addr_p2;
    CNode* p1{nullptr};
    CNode* p2{nullptr};
    bool p1_finalized{false};
    bool p2_finalized{false};
    NodeId next_id{0};

    NodeSeconds t0{};
    NodeSeconds now{};

    std::mutex log_mtx;
    std::vector<std::string> step_logs;
    std::vector<std::tuple<CAddress, std::string, std::vector<unsigned char>>> captured_out;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_registered{false};

    bool p1_sync_started{false};
    bool p2_sync_started{false};
    bool p1_g1_req{false};
    bool p1_prot{false};
    bool p2_prot{false};
    bool p1_probed{false};
    bool p2_probed{false};
    std::string last_gh{"none"};
    std::string last_gh2{"none"};
    std::string last_evt{"none"};

    SyncHarness()
    {
        const char* tmp_env = std::getenv("TMPDIR");
        fs::path tmp_dir = fs::PathFromString((tmp_env && *tmp_env) ? tmp_env : "/tmp");
        ban_file = tmp_dir / fs::PathFromString("syncstall_fuzz_ban_" + std::to_string(getpid()));
        ban_json = fs::PathFromString(ban_file.utf8string() + ".json");
        ban_guard = BanFileGuard{ban_file, ban_json};

        addr_p1 = MakeAddr(1, 1, 0, 1, 8333);
        addr_p2 = MakeAddr(1, 2, 0, 1, 8333);
        spk = CScript() << OP_TRUE;
    }

    ~SyncHarness()
    {
        TeardownNet();
        if (log_registered) {
            LogInstance().DeleteCallback(log_it);
            log_registered = false;
        }
        CaptureMessage = [](const CAddress&, const std::string&, std::span<const unsigned char>, bool) {};
    }

    void EnsureLog()
    {
        if (log_registered) return;
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().EnableCategory(BCLog::VALIDATION);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.push_back(s);
        });
        log_registered = true;
    }

    void ClearLogs()
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        step_logs.clear();
        captured_out.clear();
    }

    bool LogHas(const std::string& needle)
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& s : step_logs) {
            if (s.find(needle) != std::string::npos) return true;
        }
        return false;
    }

    static bool LineNamesPeer(const std::string& s, NodeId id)
    {
        const std::string tag = "peer=" + std::to_string(id);
        for (size_t pos = s.find(tag); pos != std::string::npos; pos = s.find(tag, pos + 1)) {
            size_t end = pos + tag.size();
            if (end >= s.size() || !std::isdigit(static_cast<unsigned char>(s[end]))) return true;
        }
        return false;
    }

    bool LogHasFor(const std::string& needle, const CNode* node)
    {
        if (!node) return false;
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& s : step_logs) {
            if (s.find(needle) != std::string::npos && LineNamesPeer(s, node->GetId())) return true;
        }
        return false;
    }

    CBlock BuildBlock(const uint256& prev, int height, uint32_t prev_time, uint32_t nbits, bool invalid_cb)
    {
        const auto& consensus = setup->m_node.chainman->GetConsensus();
        CBlock block;
        block.nVersion = 0x20000000;
        block.hashPrevBlock = prev;
        block.nTime = prev_time + 1;
        block.nBits = nbits;
        block.nNonce = 0;

        CMutableTransaction cb;
        cb.version = 2;
        cb.vin.resize(1);
        if (invalid_cb) {
            cb.vin[0].scriptSig = CScript() << static_cast<int64_t>(height + 999) << static_cast<int64_t>(block_tag++) << OP_0;
        } else {
            cb.vin[0].scriptSig = CScript() << static_cast<int64_t>(height) << static_cast<int64_t>(block_tag++) << OP_0;
        }
        cb.vout.emplace_back(GetBlockSubsidy(height, consensus), spk);

        block.vtx.push_back(MakeTransactionRef(cb));
        block.hashMerkleRoot = BlockMerkleRoot(block);
        while (!CheckProofOfWork(block.GetHash(), block.nBits, consensus)) {
            ++block.nNonce;
        }
        return block;
    }

    CBlockHeader BuildHeader(const uint256& prev, uint32_t prev_time, uint32_t nbits)
    {
        const auto& consensus = setup->m_node.chainman->GetConsensus();
        CBlockHeader h;
        h.nVersion = 0x20000000;
        h.hashPrevBlock = prev;
        h.nTime = prev_time + 1;
        h.nBits = nbits;
        h.nNonce = 0;
        uint256 mr;
        uint32_t tag = block_tag++;
        mr.begin()[0] = static_cast<unsigned char>(tag & 0xff);
        mr.begin()[1] = static_cast<unsigned char>((tag >> 8) & 0xff);
        mr.begin()[2] = static_cast<unsigned char>((tag >> 16) & 0xff);
        mr.begin()[3] = static_cast<unsigned char>((tag >> 24) & 0xff);
        h.hashMerkleRoot = mr;
        while (!CheckProofOfWork(h.GetHash(), h.nBits, consensus)) {
            ++h.nNonce;
        }
        return h;
    }

    void EnsureSetup(const std::string& m)
    {
        if (m == "invfork") {
            if (!invfork_setup) {
                invfork_setup = std::make_unique<TestChain100Setup>(
                    ChainType::REGTEST,
                    TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = true, .setup_validation_interface = true});
                invfork_setup->m_node.peerman.reset();
            }
            setup = invfork_setup.get();
            EnsureLog();
            LOCK(cs_main);
            base_tip = setup->m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
            prev_hash = base_tip->pprev->GetBlockHash();
            base_height = base_tip->nHeight;
        } else {
            if (!hsync_setup) {
                hsync_setup = std::make_unique<TestingSetup>(
                    ChainType::REGTEST,
                    TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = true, .setup_validation_interface = true});
                hsync_setup->m_node.peerman.reset();
                const_cast<std::optional<arith_uint256>&>(hsync_setup->m_node.chainman->m_options.minimum_chain_work) = arith_uint256{12};
                static_cast<TestChainstateManager&>(*hsync_setup->m_node.chainman).ResetIbd();
                setup = hsync_setup.get();
                EnsureLog();
                uint256 gen_hash;
                uint32_t gen_time = 0;
                uint32_t gen_bits = 0;
                {
                    LOCK(cs_main);
                    const CBlockIndex* gen = setup->m_node.chainman->ActiveChain().Genesis();
                    gen_hash = gen->GetBlockHash();
                    gen_time = gen->GetBlockTime();
                    gen_bits = gen->nBits;
                }
                blkB0_hsync = BuildBlock(gen_hash, 1, gen_time, gen_bits, false);
                bool nb = false;
                setup->m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blkB0_hsync), true, true, &nb);
                if (setup->m_node.validation_signals) {
                    setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
                }
            }
            setup = hsync_setup.get();
            EnsureLog();
            LOCK(cs_main);
            base_tip = setup->m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
            prev_hash = base_tip->pprev->GetBlockHash();
            base_height = base_tip->nHeight;
        }
    }

    void TeardownNet()
    {
        if (setup && setup->m_node.validation_signals) {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        if (peerman && setup && setup->m_node.validation_signals) {
            setup->m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        }
        if (p1 && peerman && !p1_finalized) {
            peerman->FinalizeNode(*p1);
        }
        if (p2 && peerman && !p2_finalized) {
            peerman->FinalizeNode(*p2);
        }
        p1 = nullptr;
        p2 = nullptr;
        p1_finalized = false;
        p2_finalized = false;
        if (connman) {
            connman->ClearTestNodes();
        }
        peerman.reset();
        connman.reset();
        bm.reset();
    }

    void Clock(std::chrono::seconds delta)
    {
        now += delta;
        SetMockTime(now);
    }

    void Deliver(CNode* node, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(*node);
        (void)connman->ReceiveMsgFrom(*node, std::move(m));
    }

    void Drain(CNode* node)
    {
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 16; ++i) {
                node->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*node)) break;
            }
        }
        if (setup->m_node.validation_signals) {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
    }

    void SyncLogsAndFinalize(CNode* node, bool& finalized)
    {
        if (!node || finalized) return;
        connman->FlushSendBuffer(*node);
        if (node->fDisconnect) {
            peerman->FinalizeNode(*node);
            finalized = true;
        }
    }

    void SendOne(CNode* node, bool& finalized)
    {
        if (!node || finalized) return;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*node);
        }
        SyncLogsAndFinalize(node, finalized);
    }

    void SendAll()
    {
        SendOne(p1, p1_finalized);
        SendOne(p2, p2_finalized);
    }

    void HandshakePeer(CNode* node)
    {
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*node);
        }
        Deliver(node, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                                   int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                   uint64_t{0}, std::string{"/test/"}, int32_t{0}, true));
        Drain(node);
        Deliver(node, NetMsg::Make(NetMsgType::VERACK));
        Drain(node);
    }

    std::string ClassifyGhFor(const CAddress& target)
    {
        std::string found = "none";
        size_t n = 0;
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& [addr, mtype, data] : captured_out) {
            if (addr != target || mtype != NetMsgType::GETHEADERS) continue;
            ++n;
            CBlockLocator loc;
            uint256 stop;
            SpanReader ds{data};
            ds >> loc >> stop;
            found = "other";
            if (!loc.vHave.empty()) {
                const uint256& f = loc.vHave.front();
                if (f == prev_hash) found = "prev";
                else if (f == base_hash) found = "B0";
                else if (!hashH2.IsNull() && f == hashH2) found = "H2";
                else if (!hashH3.IsNull() && f == hashH3) found = "H3";
                else if (!hashH4.IsNull() && f == hashH4) found = "H4";
                else if (!hashH5.IsNull() && f == hashH5) found = "H5";
            }
        }
        return n > 1 ? "multi" : found;
    }

    bool CapturedGetDataHas(const CAddress& target, const uint256& hash)
    {
        if (hash.IsNull()) return false;
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& [addr, mtype, data] : captured_out) {
            if (addr != target || mtype != NetMsgType::GETDATA) continue;
            std::vector<CInv> invs;
            SpanReader ds{data};
            ds >> invs;
            for (const auto& inv : invs) {
                if (inv.hash == hash) return true;
            }
        }
        return false;
    }

    void UpdatePeerFlags(CNode* node, bool finalized, bool& sync_started, bool& prot, bool* probed)
    {
        if (!node) return;
        if (LogHasFor("initial getheaders (", node)) sync_started = true;
        if (LogHasFor("Timeout downloading headers from noban peer", node)) sync_started = false;
        if (LogHasFor("Protecting outbound peer=", node)) prot = true;
        if (probed && LogHasFor("sending getheaders to outbound peer=", node)) *probed = true;
        if (finalized) {
            sync_started = false;
            prot = false;
            if (probed) *probed = false;
        }
    }

    void UpdateFlagsFromLogs()
    {
        UpdatePeerFlags(p1, p1_finalized, p1_sync_started, p1_prot, &p1_probed);
        UpdatePeerFlags(p2, p2_finalized, p2_sync_started, p2_prot, &p2_probed);
    }

    void Reset()
    {
        TeardownNet();
        EnsureSetup(mode);

        BlockValidationState state;
        std::vector<uint256> old_hashes;
        if (mode == "invfork") {
            old_hashes = {hashI1, hashG1};
        } else {
            old_hashes = {hashH2};
        }
        for (const uint256& h : old_hashes) {
            if (!h.IsNull()) {
                CBlockIndex* idx = nullptr;
                {
                    LOCK(cs_main);
                    idx = setup->m_node.chainman->m_blockman.LookupBlockIndex(h);
                }
                if (idx != nullptr) {
                    setup->m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
                }
            }
        }
        if (setup->m_node.validation_signals) {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }

        uint32_t base_time = 0;
        uint32_t nbits = 0;
        {
            LOCK(cs_main);
            base_tip = setup->m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
            prev_hash = base_tip->pprev->GetBlockHash();
            base_height = base_tip->nHeight;
            base_time = std::max<uint32_t>(base_tip->GetMedianTimePast(), base_tip->GetBlockTime());
            nbits = base_tip->nBits;
        }

        hashI1.SetNull();
        hashI2.SetNull();
        hashG1.SetNull();
        hashH2.SetNull();
        hashH3.SetNull();
        hashH4.SetNull();
        hashH5.SetNull();

        if (mode == "invfork") {
            blkI1 = BuildBlock(base_hash, base_height + 1, base_time, nbits, true);
            blkI2 = BuildBlock(blkI1.GetHash(), base_height + 2, blkI1.nTime, nbits, false);
            blkG1 = BuildBlock(base_hash, base_height + 1, base_time, nbits, false);
            hashI1 = blkI1.GetHash();
            hashI2 = blkI2.GetHash();
            hashG1 = blkG1.GetHash();
            t0 = NodeSeconds{std::chrono::seconds{base_time + (SYNCSTALL_DIRECT_FETCH ? 5 : 25) * 600}};
        } else {
            hdrH2 = BuildHeader(base_hash, base_time, nbits);
            hdrH3 = BuildHeader(hdrH2.GetHash(), hdrH2.nTime, nbits);
            hdrH4 = BuildHeader(hdrH3.GetHash(), hdrH3.nTime, nbits);
            hdrH5 = BuildHeader(hdrH4.GetHash(), hdrH4.nTime, nbits);
            hashH2 = hdrH2.GetHash();
            hashH3 = hdrH3.GetHash();
            hashH4 = hdrH4.GetHash();
            hashH5 = hdrH5.GetHash();
            t0 = NodeSeconds{std::chrono::seconds{static_cast<int64_t>(base_time) + (SYNCSTALL_HSYNC_TIMEOUT_FIRST ? 2LL : 9LL * 365LL) * 86400LL}};
        }

        now = t0;
        SetMockTime(now);
        if (mode == "invfork" && setup->m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*setup->m_node.chainman).JumpOutOfIbd();
        }

        std::error_code ec;
        fs::remove(ban_file, ec);
        fs::remove(ban_json, ec);
        bm = std::make_unique<BanMan>(ban_file, nullptr, DEFAULT_MISBEHAVING_BANTIME);

        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *setup->m_node.addrman, *setup->m_node.netgroupman, Params());
        CConnman::Options conn_opts;
        conn_opts.m_banman = bm.get();
        conn_opts.m_use_addrman_outgoing = true;
        conn_opts.m_peer_connect_timeout = 86400;
        connman->Init(conn_opts);
        connman->SetPeerConnectTimeout(86400s);

        CaptureMessage = [this](const CAddress& addr, const std::string& msg_type, std::span<const unsigned char> data, bool is_incoming) {
            if (is_incoming) return;
            std::lock_guard<std::mutex> lk(log_mtx);
            captured_out.emplace_back(addr, msg_type, std::vector<unsigned char>(data.begin(), data.end()));
        };
        connman->SetCaptureMessages(true);

        PeerManager::Options opts;
        opts.deterministic_rng = true;
        if (mode == "hsync") {
            opts.max_headers_result = 2;
        }
        peerman = PeerManager::make(*connman, *setup->m_node.addrman, bm.get(), *setup->m_node.chainman, *setup->m_node.mempool, *setup->m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        setup->m_node.validation_signals->RegisterValidationInterface(peerman.get());

        ConnectionType p1_type = (role == "block") ? ConnectionType::BLOCK_RELAY : ConnectionType::OUTBOUND_FULL_RELAY;
        CNodeOptions p1_opts;
        if (role == "noban") {
            p1_opts.permission_flags = NetPermissionFlags::NoBan;
        }
        p1 = new CNode{++next_id, nullptr, addr_p1, 0, 0, CAddress{}, "", p1_type, false, 0, std::move(p1_opts)};
        p2 = new CNode{++next_id, nullptr, addr_p2, 0, 0, CAddress{}, "", ConnectionType::OUTBOUND_FULL_RELAY, false, 0};
        p1_finalized = false;
        p2_finalized = false;

        peerman->InitializeNode(*p1, SERVICES);
        connman->AddTestNode(*p1);
        peerman->InitializeNode(*p2, SERVICES);
        connman->AddTestNode(*p2);

        HandshakePeer(p1);
        HandshakePeer(p2);

        p1_sync_started = false;
        p2_sync_started = false;
        p1_g1_req = false;
        p1_prot = false;
        p2_prot = false;
        p1_probed = false;
        p2_probed = false;
        last_gh = "none";
        last_gh2 = "none";
        last_evt = "none";

        ClearLogs();
        if (mode == "invfork") {
            SendOne(p1, p1_finalized);
            SendOne(p2, p2_finalized);
            UpdateFlagsFromLogs();
            peerman->CheckForStaleTipAndEvictPeers();
            ClearLogs();
        }
    }

    std::string InFlightName(const std::vector<int>& heights) const
    {
        bool has1 = false;
        bool has2 = false;
        bool other = false;
        for (int h : heights) {
            if (h == base_height + 1) has1 = true;
            else if (h == base_height + 2) has2 = true;
            else other = true;
        }
        if (other) return "other";
        if (has1 && has2) return "h12";
        if (has1) return "h1";
        if (has2) return "h2";
        return "none";
    }

    Observed Observe()
    {
        Observed o;
        o.tip = "other";
        o.best_hdr = "other";
        o.i1_stat = "none";
        o.i2_stat = "none";
        o.g1_stat = "none";
        {
            LOCK(cs_main);
            const CBlockIndex* t = setup->m_node.chainman->ActiveChain().Tip();
            if (t && t->GetBlockHash() == base_hash) o.tip = "B0";
            else if (t && !hashG1.IsNull() && t->GetBlockHash() == hashG1) o.tip = "G1";

            const CBlockIndex* bh = setup->m_node.chainman->m_best_header;
            if (bh) {
                uint256 h = bh->GetBlockHash();
                if (h == base_hash) o.best_hdr = "B0";
                else if (!hashI1.IsNull() && h == hashI1) o.best_hdr = "I1";
                else if (!hashI2.IsNull() && h == hashI2) o.best_hdr = "I2";
                else if (!hashG1.IsNull() && h == hashG1) o.best_hdr = "G1";
                else if (!hashH2.IsNull() && h == hashH2) o.best_hdr = "H2";
                else if (!hashH3.IsNull() && h == hashH3) o.best_hdr = "H3";
                else if (!hashH4.IsNull() && h == hashH4) o.best_hdr = "H4";
                else if (!hashH5.IsNull() && h == hashH5) o.best_hdr = "H5";
            }

            if (!hashI1.IsNull()) {
                if (const CBlockIndex* p = setup->m_node.chainman->m_blockman.LookupBlockIndex(hashI1)) {
                    o.i1_stat = (p->nStatus & BLOCK_FAILED_VALID) ? "invalid" : "hdr";
                }
            }
            if (!hashI2.IsNull()) {
                if (const CBlockIndex* p = setup->m_node.chainman->m_blockman.LookupBlockIndex(hashI2)) {
                    o.i2_stat = (p->nStatus & BLOCK_FAILED_VALID) ? "invalid" : "hdr";
                }
            }
            if (!hashG1.IsNull()) {
                if (const CBlockIndex* p = setup->m_node.chainman->m_blockman.LookupBlockIndex(hashG1)) {
                    o.g1_stat = (p->nStatus & BLOCK_HAVE_DATA) ? "data" : "hdr";
                }
            }
        }

        o.p1_sync_h = -1;
        o.p2_sync_h = -1;
        o.p1_infl = "none";
        o.p2_infl = "none";
        o.p1_hsync = "none";

        if (p1 && !p1_finalized) {
            CNodeStateStats st;
            if (peerman->GetNodeStateStats(p1->GetId(), st)) {
                if (st.nSyncHeight >= 0) o.p1_sync_h = st.nSyncHeight - base_height;
                o.p1_infl = InFlightName(st.vHeightInFlight);
                if (st.presync_height >= 0) {
                    int dh = static_cast<int>(st.presync_height) - base_height;
                    if (dh == 1) o.p1_hsync = "regressed";
                    else if (dh == 2) o.p1_hsync = "presync";
                    else if (dh == 4) o.p1_hsync = "redownload";
                    else o.p1_hsync = "other";
                }
            }
        }
        if (p2 && !p2_finalized) {
            CNodeStateStats st;
            if (peerman->GetNodeStateStats(p2->GetId(), st)) {
                if (st.nSyncHeight >= 0) o.p2_sync_h = st.nSyncHeight - base_height;
                o.p2_infl = InFlightName(st.vHeightInFlight);
                if (st.presync_height >= 0) o.p2_infl = "hsync";
            }
        }

        o.p1_g1_req = p1_g1_req;
        o.p1_sync_started = p1_sync_started;
        o.p2_sync_started = p2_sync_started;
        o.p1_prot = p1_prot;
        o.p2_prot = p2_prot;
        o.p1_probed = p1_probed;
        o.p2_probed = p2_probed;
        o.p1_disc = (p1 && (p1->fDisconnect || p1_finalized));
        o.p2_disc = (p2 && (p2->fDisconnect || p2_finalized));
        o.p1_discouraged = bm->IsDiscouraged(addr_p1);
        o.p2_discouraged = bm->IsDiscouraged(addr_p2);
        o.try_extra_out = connman->GetTryNewOutboundPeer();

        int64_t dt = std::chrono::duration_cast<std::chrono::seconds>(now - t0).count();
        o.clk = 0;
        if (mode == "hsync" && SYNCSTALL_HSYNC_TIMEOUT_FIRST) {
            if (dt >= 900) o.clk = 3;
        } else if (mode == "hsync") {
            if (dt >= 1375) o.clk = 3;
            else if (dt >= 1320) o.clk = 2;
            else if (dt >= 1200) o.clk = 1;
        } else {
            if (dt >= 1800) o.clk = 3;
            else if (dt >= 1320) o.clk = 2;
            else if (dt >= 1200) o.clk = 1;
        }

        o.last_gh = last_gh;
        o.last_gh2 = last_gh2;
        o.last_evt = last_evt;
        return o;
    }

    bool ApplyAction(const char* act)
    {
        ClearLogs();
        last_gh = "none";
        last_gh2 = "none";
        last_evt = "none";
        if (!ApplyActionInner(act)) return false;
        UpdateFlagsFromLogs();
        if (CapturedGetDataHas(addr_p1, hashG1)) p1_g1_req = true;
        if (p1_finalized) p1_g1_req = false;
        last_gh = ClassifyGhFor(addr_p1);
        last_gh2 = ClassifyGhFor(addr_p2);
        return true;
    }

    bool ApplyActionInner(const char* act)
    {
        if (std::strncmp(act, "Do", 2) == 0) act += 2;

        if (std::strcmp(act, "P1HdrI1") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blkI1));
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            return true;
        }
        if (std::strcmp(act, "P1HdrI1I2") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blkI1));
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blkI2));
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            return true;
        }
        if (std::strcmp(act, "P2HdrI1I2") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blkI1));
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blkI2));
            Deliver(p2, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p2);
            SyncLogsAndFinalize(p2, p2_finalized);
            return true;
        }
        if (std::strcmp(act, "SendP1") == 0) {
            SendOne(p1, p1_finalized);
            return true;
        }
        if (std::strcmp(act, "SendP2") == 0) {
            SendOne(p2, p2_finalized);
            return true;
        }
        if (std::strcmp(act, "P1BlkI1") == 0) {
            Deliver(p1, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blkI1)));
            Drain(p1);
            SendOne(p1, p1_finalized);
            last_evt = "bad_blk_i1";
            return true;
        }
        if (std::strcmp(act, "P2BlkI1") == 0) {
            Deliver(p2, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blkI1)));
            Drain(p2);
            SendOne(p2, p2_finalized);
            last_evt = "bad_blk_i1";
            return true;
        }
        if (std::strcmp(act, "P2BlkI2") == 0) {
            Deliver(p2, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blkI2)));
            Drain(p2);
            SendOne(p2, p2_finalized);
            last_evt = "cached_invalid_i2";
            return true;
        }
        if (std::strcmp(act, "P1HdrG1") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blkG1));
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            return true;
        }
        if (std::strcmp(act, "ConnectG1") == 0) {
            bool nb = false;
            setup->m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blkG1), true, true, &nb);
            if (setup->m_node.validation_signals) {
                setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            p1_g1_req = false;
            return true;
        }
        if (std::strcmp(act, "TickStale") == 0) {
            Clock(1801s);
            peerman->CheckForStaleTipAndEvictPeers();
            return true;
        }
        if (std::strcmp(act, "DlTimeout") == 0) {
            Clock(901s);
            SendAll();
            t0 += 901s;
            return true;
        }
        if (std::strcmp(act, "StartSyncP1") == 0) {
            SendOne(p1, p1_finalized);
            if (LogHasFor("initial getheaders (", p1)) {
                last_evt = "sync_p1";
            }
            return true;
        }
        if (std::strcmp(act, "TrySyncP2") == 0) {
            SendOne(p2, p2_finalized);
            if (LogHasFor("initial getheaders (", p2)) {
                last_evt = "sync_p2";
            } else {
                last_evt = "sync_p2_blocked";
            }
            return true;
        }
        if (std::strcmp(act, "P1Presync1") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(hdrH2);
            hdrs.emplace_back(hdrH3);
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            return true;
        }
        if (std::strcmp(act, "P1Presync2") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(hdrH4);
            hdrs.emplace_back(hdrH5);
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            return true;
        }
        if (std::strcmp(act, "P1Redown1") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(hdrH2);
            hdrs.emplace_back(hdrH3);
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            return true;
        }
        if (std::strcmp(act, "P1Redown2") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(hdrH4);
            hdrs.emplace_back(hdrH5);
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            if (LogHas("Initial headers sync complete")) {
                last_evt = "hsync_done";
            }
            return true;
        }
        if (std::strcmp(act, "P1LowWorkShort") == 0) {
            CNodeStateStats pre_st;
            bool in_presync = (p1 && !p1_finalized && peerman->GetNodeStateStats(p1->GetId(), pre_st) && pre_st.presync_height >= 0);
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(in_presync ? hdrH4 : hdrH2);
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            if (LogHas("outbound peer headers chain has insufficient work")) {
                last_evt = "low_work_disc";
            } else if (LogHas("incomplete headers message")) {
                last_evt = "presync_aborted";
            } else if (LogHas("Ignoring low-work chain")) {
                last_evt = "low_work_ignored";
            }
            return true;
        }
        if (std::strcmp(act, "P1RogueReply") == 0) {
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blkB0_hsync));
            hdrs.emplace_back(hdrH2);
            Deliver(p1, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            Drain(p1);
            SyncLogsAndFinalize(p1, p1_finalized);
            if (LogHas("non-continuous headers")) {
                last_evt = "rogue_abort";
            }
            return true;
        }
        if (std::strcmp(act, "Tick20m") == 0) {
            SendAll();
            Clock(1201s);
            SendAll();
            if (LogHasFor("sending getheaders to outbound peer=", p1)) {
                last_evt = "evict_probe";
            }
            return true;
        }
        if (std::strcmp(act, "Tick2m") == 0) {
            Clock(121s);
            SendAll();
            if (LogHasFor("Outbound peer has old chain", p1)) {
                last_evt = "evict_disc";
            }
            return true;
        }
        if (std::strcmp(act, "TickHsyncTimeout") == 0) {
            Clock(SYNCSTALL_HSYNC_TIMEOUT_FIRST ? 902s : 60s);
            SendAll();
            if (LogHasFor("Timeout downloading headers from noban peer", p1)) {
                last_evt = "hsync_timeout_noban";
            } else if (LogHasFor("Timeout downloading headers", p1)) {
                last_evt = "hsync_timeout_disc";
            }
            return true;
        }
        return false;
    }
};

struct VarIdx {
    int tip, bestHdr, i1Stat, i2Stat, g1Stat;
    int p1SyncH, p2SyncH, p1InFl, p2InFl, p1Hsync, p1G1Req;
    int p1SyncStarted, p2SyncStarted, p1Prot, p1Probed;
    int p1Disc, p2Disc, p1Discouraged, p2Discouraged;
    int tryExtraOut, clk, lastGh, lastGh2, lastEvt, p2Prot, p2Probed;
};

SyncHarness* g_core = nullptr;
size_t g_reset_count = 0;
constexpr size_t HARNESS_REFRESH_PERIOD = 250;
VarIdx g_v;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

void reset_harness()
{
    if (++g_reset_count >= HARNESS_REFRESH_PERIOD) {
        delete g_core;
        g_core = new SyncHarness();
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
    delete g_core;
    g_core = nullptr;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);
    g_core = new SyncHarness();

    tlac_common::init_model();
    g_v.tip = tlac_common::var_index("tip");
    g_v.bestHdr = tlac_common::var_index("bestHdr");
    g_v.i1Stat = tlac_common::var_index("i1Stat");
    g_v.i2Stat = tlac_common::var_index("i2Stat");
    g_v.g1Stat = tlac_common::var_index("g1Stat");
    g_v.p1SyncH = tlac_common::var_index("p1SyncH");
    g_v.p2SyncH = tlac_common::var_index("p2SyncH");
    g_v.p1InFl = tlac_common::var_index("p1InFl");
    g_v.p2InFl = tlac_common::var_index("p2InFl");
    g_v.p1Hsync = tlac_common::var_index("p1Hsync");
    g_v.p1G1Req = tlac_common::var_index("p1G1Req");
    g_v.p1SyncStarted = tlac_common::var_index("p1SyncStarted");
    g_v.p2SyncStarted = tlac_common::var_index("p2SyncStarted");
    g_v.p1Prot = tlac_common::var_index("p1Prot");
    g_v.p1Probed = tlac_common::var_index("p1Probed");
    g_v.p1Disc = tlac_common::var_index("p1Disc");
    g_v.p2Disc = tlac_common::var_index("p2Disc");
    g_v.p1Discouraged = tlac_common::var_index("p1Discouraged");
    g_v.p2Discouraged = tlac_common::var_index("p2Discouraged");
    g_v.tryExtraOut = tlac_common::var_index("tryExtraOut");
    g_v.clk = tlac_common::var_index("clk");
    g_v.lastGh = tlac_common::var_index("lastGh");
    g_v.lastGh2 = tlac_common::var_index("lastGh2");
    g_v.p2Prot = tlac_common::var_index("p2Prot");
    g_v.p2Probed = tlac_common::var_index("p2Probed");
    g_v.lastEvt = tlac_common::var_index("lastEvt");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 48> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    std::string m_bh = tlac_common::as_str(vs[g_v.bestHdr]);
    std::string m_i1 = tlac_common::as_str(vs[g_v.i1Stat]);
    std::string m_i2 = tlac_common::as_str(vs[g_v.i2Stat]);
    std::string m_g1 = tlac_common::as_str(vs[g_v.g1Stat]);
    int m_p1sh = tlac_common::as_i32(vs[g_v.p1SyncH]);
    int m_p2sh = tlac_common::as_i32(vs[g_v.p2SyncH]);
    std::string m_p1if = tlac_common::as_str(vs[g_v.p1InFl]);
    std::string m_p2if = tlac_common::as_str(vs[g_v.p2InFl]);
    std::string m_p1hs = tlac_common::as_str(vs[g_v.p1Hsync]);
    bool m_p1g1 = tlac_common::as_bool(vs[g_v.p1G1Req]);
    bool m_p1ss = tlac_common::as_bool(vs[g_v.p1SyncStarted]);
    bool m_p2ss = tlac_common::as_bool(vs[g_v.p2SyncStarted]);
    bool m_p1pr = tlac_common::as_bool(vs[g_v.p1Prot]);
    bool m_p2pr = tlac_common::as_bool(vs[g_v.p2Prot]);
    bool m_p1pb = tlac_common::as_bool(vs[g_v.p1Probed]);
    bool m_p2pb = tlac_common::as_bool(vs[g_v.p2Probed]);
    bool m_p1d = tlac_common::as_bool(vs[g_v.p1Disc]);
    bool m_p2d = tlac_common::as_bool(vs[g_v.p2Disc]);
    bool m_p1dc = tlac_common::as_bool(vs[g_v.p1Discouraged]);
    bool m_p2dc = tlac_common::as_bool(vs[g_v.p2Discouraged]);
    bool m_teo = tlac_common::as_bool(vs[g_v.tryExtraOut]);
    int m_clk = tlac_common::as_i32(vs[g_v.clk]);
    std::string m_gh = tlac_common::as_str(vs[g_v.lastGh]);
    std::string m_gh2 = tlac_common::as_str(vs[g_v.lastGh2]);
    std::string m_evt = tlac_common::as_str(vs[g_v.lastEvt]);

    if (m_tip != c.tip || m_bh != c.best_hdr || m_i1 != c.i1_stat || m_i2 != c.i2_stat ||
        m_g1 != c.g1_stat || m_p1sh != c.p1_sync_h || m_p2sh != c.p2_sync_h ||
        m_p1if != c.p1_infl || m_p2if != c.p2_infl || m_p1hs != c.p1_hsync || m_p1g1 != c.p1_g1_req ||
        m_p1ss != c.p1_sync_started || m_p2ss != c.p2_sync_started ||
        m_p1pr != c.p1_prot || m_p2pr != c.p2_prot || m_p1pb != c.p1_probed || m_p2pb != c.p2_probed ||
        m_p1d != c.p1_disc || m_p2d != c.p2_disc ||
        m_p1dc != c.p1_discouraged || m_p2dc != c.p2_discouraged ||
        m_teo != c.try_extra_out || m_clk != c.clk || m_gh != c.last_gh || m_gh2 != c.last_gh2 || m_evt != c.last_evt) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "syncstall step %zu (%s): mismatch "
                                     "model=(tip=%s bh=%s i1=%s i2=%s g1=%s sh=%d/%d if=%s/%s hs=%s ss=%d%d pr=%d%d pb=%d%d disc=%d%d dcg=%d%d teo=%d clk=%d gh=%s/%s evt=%s) "
                                     "core=(tip=%s bh=%s i1=%s i2=%s g1=%s sh=%d/%d if=%s/%s hs=%s ss=%d%d pr=%d%d pb=%d%d disc=%d%d dcg=%d%d teo=%d clk=%d gh=%s/%s evt=%s)",
                                     step, act,
                                     m_tip.c_str(), m_bh.c_str(), m_i1.c_str(), m_i2.c_str(), m_g1.c_str(),
                                     m_p1sh, m_p2sh, m_p1if.c_str(), m_p2if.c_str(), m_p1hs.c_str(),
                                     (int)m_p1ss, (int)m_p2ss, (int)m_p1pr, (int)m_p2pr, (int)m_p1pb, (int)m_p2pb,
                                     (int)m_p1d, (int)m_p2d, (int)m_p1dc, (int)m_p2dc, (int)m_teo, m_clk,
                                     m_gh.c_str(), m_gh2.c_str(), m_evt.c_str(),
                                     c.tip.c_str(), c.best_hdr.c_str(), c.i1_stat.c_str(), c.i2_stat.c_str(), c.g1_stat.c_str(),
                                     c.p1_sync_h, c.p2_sync_h, c.p1_infl.c_str(), c.p2_infl.c_str(), c.p1_hsync.c_str(),
                                     (int)c.p1_sync_started, (int)c.p2_sync_started, (int)c.p1_prot, (int)c.p2_prot, (int)c.p1_probed, (int)c.p2_probed,
                                     (int)c.p1_disc, (int)c.p2_disc, (int)c.p1_discouraged, (int)c.p2_discouraged,
                                     (int)c.try_extra_out, c.clk, c.last_gh.c_str(), c.last_gh2.c_str(), c.last_evt.c_str());
    }
    return true;
}

int bfs_reset_cb(void* raw, size_t)
{
    reset_harness();
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), 0, "Init", false));
}

int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    if (!g_core->ApplyAction(act)) {
        tlac_common::mismatch(false, "unknown action: %s", act);
        return TLAC_BFS_CB_STOP;
    }
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), step_idx, act, false));
}

int run_bfs_mode()
{
    tlac_common::BfsStats ctx;
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, nullptr, nullptr);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            reset_harness();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) {
                tlac_common::mismatch(true, "unknown action: %s", act);
            }
            check_refinement(g_core->Observe(), step_idx, act, true);
            reached = step_idx;
            return true;
        });
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
