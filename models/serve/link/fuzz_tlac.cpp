#include "../../../tools/fuzz_tlac_common.h"
#include "../../../tools/probe.h"
#include "serve_cfg.h"

#include <addrman.h>
#include <blockencodings.h>
#include <blockfilter.h>
#include <chainparams.h>
#include <common/bloom.h>
#include <consensus/merkle.h>
#include <flatfile.h>
#include <index/blockfilterindex.h>
#include <interfaces/chain.h>
#include <key.h>
#include <merkleblock.h>
#include <net.h>
#include <net_permissions.h>
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/blockstorage.h>
#include <node/protocol_version.h>
#include <node/txdownloadman.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <protocol.h>
#include <random.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/txmempool.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>
#include <versionbits.h>

#include <algorithm>
#include <arpa/inet.h>
#include <cassert>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"serve_fuzz_tlac"};
};

namespace {

bool g_nf_called{false};
NodeId g_nf_peer_id{-1};
size_t g_nf_count{0};

}

LINK_PROBE_DEFINE_PUSH_MESSAGE_WRAPPER()
LINK_PROBE_DEFINE_DISK_READ_WRAPPERS()

FILE* RealFlatFileOpen(const FlatFileSeq*, const FlatFilePos&, bool)
    asm("__real__ZNK11FlatFileSeq4OpenERK11FlatFilePosb");
FILE* WrapFlatFileOpen(const FlatFileSeq* self, const FlatFilePos& pos, bool read_only)
    asm("__wrap__ZNK11FlatFileSeq4OpenERK11FlatFilePosb");
FILE* WrapFlatFileOpen(const FlatFileSeq* self, const FlatFilePos& pos, bool read_only)
{
    if (read_only && link_probe::detail::disk_read_depth() == 0) {
        link_probe::record_disk_read_block();
    }
    return RealFlatFileOpen(self, pos, read_only);
}

extern "C" void __real__ZN4node17TxDownloadManager16ReceivedNotFoundElRKSt6vectorI7GenTxidSaIS2_EE(
    node::TxDownloadManager*, NodeId, const std::vector<GenTxid>&);
extern "C" void __wrap__ZN4node17TxDownloadManager16ReceivedNotFoundElRKSt6vectorI7GenTxidSaIS2_EE(
    node::TxDownloadManager* self, NodeId id, const std::vector<GenTxid>& txids)
{
    if (link_probe::active()) {
        g_nf_called = true;
        g_nf_peer_id = id;
        g_nf_count = txids.size();
    }
    __real__ZN4node17TxDownloadManager16ReceivedNotFoundElRKSt6vectorI7GenTxidSaIS2_EE(self, id, txids);
}

namespace {

constexpr uint64_t UB{48'000'000};
constexpr std::chrono::seconds TS{21600};
constexpr size_t MAX_STEPS{32};
constexpr uint64_t P2P_V1_HEADER_BYTES{24};

struct HoldState {
    std::map<std::string, bool> hold;
    std::string flush_peer;
    bool partial_flush{false};
    CNode* flush_node{nullptr};
    size_t partial_sent_msgs{0};
};
HoldState g_hs;

class HoldSock : public ZeroSock {
public:
    explicit HoldSock(std::string name) : m_name{std::move(name)} {}

    ssize_t Send(const void*, size_t len, int) const override
    {
        if (g_hs.hold[m_name]) {
            errno = EAGAIN;
            return -1;
        }
        if (g_hs.partial_flush && g_hs.flush_peer == m_name && g_hs.flush_node) {
            const size_t rem_mem = g_hs.flush_node->m_send_memusage + g_hs.flush_node->m_transport->GetSendMemoryUsage();
            if (g_hs.partial_sent_msgs > 0 && rem_mem <= SV_SB) {
                errno = EAGAIN;
                return -1;
            }
            ++g_hs.partial_sent_msgs;
        }
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void*, size_t, int) const override
    {
        errno = EAGAIN;
        return -1;
    }

    bool WaitMany(std::chrono::milliseconds, EventsPerSock& events_per_sock) const override
    {
        bool any{false};
        for (auto& [sock, ev] : events_per_sock) {
            auto* hs = dynamic_cast<const HoldSock*>(sock.get());
            ev.occurred = (hs && hs->m_name == g_hs.flush_peer) ? (ev.requested & SendEvent) : 0;
            any |= ev.occurred != 0;
        }
        return any;
    }

private:
    std::string m_name;
};

struct Sent {
    CAddress addr;
    std::string type;
    std::vector<unsigned char> data;
};
std::vector<Sent> g_sent;

struct VarIdx {
    int conn{-1};
    int q{-1};
    int sv{-1};
    int rdp{-1};
    int srv{-1};
    int rpb{-1};
    int ev{-1};
    int tg{-1};
};

struct ModelObs {
    std::string ev_p;
    std::string ev_m;
    std::string ev_k;
    std::string ev_b;
    std::string ev_r;
    int64_t ev_sz{0};
    int ev_rd{0};
    int ev_n{0};
    bool ev_th{false};
    bool ev_tf{false};
    bool tg_h{false};
    bool tg_f{false};
    std::map<std::string, bool> conn;
    std::map<std::string, uint64_t> q;
    std::map<std::string, uint64_t> sv;
    std::map<std::string, uint64_t> rdp;
    std::map<std::string, uint64_t> rpb;
    std::map<std::string, std::set<std::pair<std::string, std::string>>> srv;
};

VarIdx g_v;
bool g_model_init = false;
std::vector<std::pair<std::string, std::string>> g_peers;

bool is_data_resp(const std::string& r)
{
    return r == "nw" || r == "w" || r == "mk" || r == "cmp" || r == "tx";
}

uint64_t notfound_wire_sz(size_t n)
{
    return static_cast<uint64_t>(GetSizeOfCompactSize(n)) + static_cast<uint64_t>(n) * 36ULL;
}

uint64_t headers_wire_sz(size_t n)
{
    return static_cast<uint64_t>(GetSizeOfCompactSize(n)) + static_cast<uint64_t>(n) * 81ULL;
}

uint64_t cfheaders_wire_sz(size_t n)
{
    return 65ULL + static_cast<uint64_t>(GetSizeOfCompactSize(n)) + static_cast<uint64_t>(n) * 32ULL;
}

uint64_t cfcheckpt_wire_sz(int stop_h)
{
    size_t n = static_cast<size_t>(stop_h / CFCHECKPT_INTERVAL);
    return 33ULL + static_cast<uint64_t>(GetSizeOfCompactSize(n)) + static_cast<uint64_t>(n) * 32ULL;
}

ModelObs read_model_obs()
{
    ModelObs m;
    tlac_v vev = tlac_common::cur_var(g_v.ev);
    m.ev_p = tlac_common::rec_str(vev, "p");
    m.ev_m = tlac_common::rec_str(vev, "m");
    m.ev_k = tlac_common::rec_str(vev, "k");
    m.ev_b = tlac_common::rec_str(vev, "b");
    m.ev_r = tlac_common::rec_str(vev, "r");
    m.ev_sz = tlac_common::rec_int(vev, "sz");
    m.ev_rd = static_cast<int>(tlac_common::rec_int(vev, "rd"));
    m.ev_n = static_cast<int>(tlac_common::rec_int(vev, "n"));
    m.ev_th = tlac_common::rec_bool(vev, "th");
    m.ev_tf = tlac_common::rec_bool(vev, "tf");
    tlac_v vtg = tlac_common::cur_var(g_v.tg);
    m.tg_h = tlac_common::rec_bool(vtg, "h");
    m.tg_f = tlac_common::rec_bool(vtg, "f");
    tlac_v vconn = tlac_common::cur_var(g_v.conn);
    tlac_v vq = tlac_common::cur_var(g_v.q);
    tlac_v vsv = tlac_common::cur_var(g_v.sv);
    tlac_v vrdp = tlac_common::cur_var(g_v.rdp);
    tlac_v vsrv = tlac_common::cur_var(g_v.srv);
    tlac_v vrpb = tlac_common::cur_var(g_v.rpb);
    for (const auto& [name, _] : g_peers) {
        m.conn[name] = tlac_common::fcn_str_bool(vconn, name.c_str());
        m.q[name] = static_cast<uint64_t>(tlac_common::fcn_str_int(vq, name.c_str()));
        m.sv[name] = static_cast<uint64_t>(tlac_common::fcn_str_int(vsv, name.c_str()));
        m.rdp[name] = static_cast<uint64_t>(tlac_common::fcn_str_int(vrdp, name.c_str()));
        m.rpb[name] = static_cast<uint64_t>(tlac_common::fcn_str_int(vrpb, name.c_str()));
        tlac_v psrv = tlac_common::fcn_get_str(vsrv, name.c_str());
        auto& sset = m.srv[name];
        size_t sn = tlac_v_len(psrv);
        for (size_t i = 0; i < sn; ++i) {
            tlac_v pair_v = tlac_v_set_elem(psrv, i);
            sset.emplace(tlac_common::fcn_str_at(pair_v, 1), tlac_common::fcn_str_at(pair_v, 2));
        }
    }
    return m;
}

struct Link : TestChain100Setup {
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::unique_ptr<BlockFilterIndex> filter_index;
    std::shared_ptr<CBlock> tip_block;
    std::map<std::string, CNode*> peers;
    std::set<NodeId> finalized_ids;
    std::unique_ptr<CNode> sink;
    std::map<std::string, int> heights{{"tip", 400}, {"b3", 397}, {"b4", 396}, {"b5", 395}, {"b10", 390}, {"b11", 389}, {"b290", 110}, {"b291", 109}, {"h", 100}};
    uint256 unk_block_hash;
    int tip_height{400};
    std::map<std::string, uint256> block_hashes;
    std::map<std::string, int> block_heights;
    std::map<uint256, std::string> names;
    std::map<std::string, CTransactionRef> known_txs;
    std::map<uint256, std::string> tx_names;
    std::map<std::string, size_t> tx_wire_sz;
    std::map<std::string, size_t> blk_nw_sz;
    std::map<std::string, size_t> blk_w_sz;
    std::map<std::string, size_t> blk_cmp_sz;
    std::map<std::string, size_t> blk_mk_sz;
    std::map<std::string, size_t> blk_txn_sz;
    std::vector<size_t> cf_wire_sz;
    NodeId next_id{0};
    NodeSeconds t0{};
    bool lazy_mode{SV_LAZY != 0};
    uint32_t cf_cap{SV_CFCAP};
    bool active{false};
    ModelObs prev_obs{};
    std::map<std::string, std::set<std::pair<std::string, std::string>>> core_served;
    std::map<std::string, uint64_t> core_cum_out_bytes;
    std::map<std::string, uint64_t> core_rep_out_bytes;
    std::map<std::string, uint64_t> core_cum_disk_reads;
    std::map<std::string, uint64_t> core_queued_wire_bytes;
    std::map<std::string, uint64_t> model_cum_out_bytes;
    std::map<std::string, uint64_t> model_cum_rep_bytes;
    std::map<std::string, uint64_t> model_cum_disk_reads;

    ~Link()
    {
        End();
        if (filter_index) filter_index->Stop();
    }

    CAddress RandAddr()
    {
        CAddress a;
        do {
            a = CAddress{CService{CNetAddr{in_addr{m_rng.rand32()}}, 8333}, NODE_NETWORK};
        } while (!a.IsRoutable());
        return a;
    }

    const CBlockIndex* At(int h)
    {
        LOCK(cs_main);
        return m_node.chainman->ActiveChain()[h];
    }

    const CBlockIndex* BuildAndProcessBlockOn(const CBlockIndex* parent, uint32_t tag)
    {
        const Consensus::Params& consensus = m_node.chainman->GetConsensus();
        CBlock block;
        block.nVersion = VERSIONBITS_TOP_BITS;
        block.hashPrevBlock = parent->GetBlockHash();
        block.nTime = static_cast<uint32_t>(std::max<int64_t>(parent->GetMedianTimePast() + 1, GetTime()));
        block.nBits = GetNextWorkRequired(parent, &block, consensus);
        block.nNonce = 0;
        CMutableTransaction coinbase;
        coinbase.vin.resize(1);
        coinbase.vin[0].prevout.SetNull();
        coinbase.vin[0].scriptSig = CScript() << (parent->nHeight + 1) << static_cast<int64_t>(tag);
        coinbase.vout.resize(1);
        coinbase.vout[0].nValue = GetBlockSubsidy(parent->nHeight + 1, consensus);
        coinbase.vout[0].scriptPubKey = CScript() << ToByteVector(coinbaseKey.GetPubKey()) << OP_CHECKSIG;
        block.vtx.push_back(MakeTransactionRef(std::move(coinbase)));
        block.hashMerkleRoot = BlockMerkleRoot(block);
        while (!CheckProofOfWork(block.GetHash(), block.nBits, consensus)) ++block.nNonce;
        std::shared_ptr<const CBlock> shared_pblock = std::make_shared<const CBlock>(block);
        bool ok = m_node.chainman->ProcessNewBlock(shared_pblock, true, true, nullptr);
        assert(ok);
        LOCK(cs_main);
        const CBlockIndex* idx = m_node.chainman->m_blockman.LookupBlockIndex(block.GetHash());
        assert(idx != nullptr);
        return idx;
    }

    uint256 Hash(const std::string& b)
    {
        if (b == "unk") return unk_block_hash;
        return block_hashes.at(b);
    }

    uint64_t cfilter_range_wire_sz(int stop_h, int n) const
    {
        if (n <= 0 || stop_h < 0) return 0;
        int start_h = (stop_h + 1 > n) ? (stop_h + 1 - n) : 0;
        uint64_t total = 0;
        for (int h = start_h; h <= stop_h; ++h) {
            total += static_cast<uint64_t>(cf_wire_sz.at(static_cast<size_t>(h)));
        }
        return total;
    }

    void Setup()
    {
        link_probe::set_active(false);
        const CBlockIndex* h100 = At(100);
        const CBlockIndex* ofk_idx = BuildAndProcessBlockOn(h100, 1001);
        m_clock += std::chrono::hours{24 * 35};
        const CBlockIndex* r101 = BuildAndProcessBlockOn(h100, 1002);
        m_clock += std::chrono::seconds{1};
        const CBlockIndex* r102 = BuildAndProcessBlockOn(r101, 1003);
        (void)r102;
        m_clock += std::chrono::seconds{1};
        mineBlocks(296);
        const CBlockIndex* h398 = At(398);
        const CBlockIndex* fk_idx = BuildAndProcessBlockOn(h398, 2001);
        m_clock += std::chrono::seconds{1};
        const CBlockIndex* r399 = BuildAndProcessBlockOn(h398, 2002);
        m_clock += std::chrono::seconds{1};
        const CBlockIndex* r400 = BuildAndProcessBlockOn(r399, 2003);
        (void)r400;
        m_clock += std::chrono::seconds{1};
        const CBlockIndex* ufk_idx = BuildAndProcessBlockOn(r399, 3001);
        if (m_node.validation_signals) m_node.validation_signals->SyncWithValidationInterfaceQueue();
        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }
        {
            LOCK(cs_main);
            assert(m_node.chainman->ActiveChain().Height() == 400);
            const CBlockIndex* best_hdr = m_node.chainman->m_best_header;
            assert(best_hdr != nullptr);
            assert(!m_node.chainman->ActiveChain().Contains(*fk_idx));
            assert(fk_idx->IsValid(BLOCK_VALID_SCRIPTS));
            assert((fk_idx->nStatus & BLOCK_HAVE_DATA) != 0);
            assert(best_hdr->GetBlockTime() - fk_idx->GetBlockTime() < 30 * 24 * 60 * 60);
            assert(!m_node.chainman->ActiveChain().Contains(*ofk_idx));
            assert(ofk_idx->IsValid(BLOCK_VALID_SCRIPTS));
            assert((ofk_idx->nStatus & BLOCK_HAVE_DATA) != 0);
            assert(best_hdr->GetBlockTime() - ofk_idx->GetBlockTime() >= 30 * 24 * 60 * 60);
            assert(!m_node.chainman->ActiveChain().Contains(*ufk_idx));
            assert(!ufk_idx->IsValid(BLOCK_VALID_SCRIPTS));
            assert((ufk_idx->nStatus & BLOCK_HAVE_DATA) != 0);
            assert(best_hdr->GetBlockTime() - ufk_idx->GetBlockTime() < 30 * 24 * 60 * 60);
        }
        DataStream ds_bf{};
        ds_bf << std::vector<unsigned char>{0} << uint32_t{1} << uint32_t{0} << uint8_t{0};
        CBloomFilter empty_bf;
        ds_bf >> empty_bf;
        auto register_block = [&](const std::string& n, const CBlockIndex* idx) {
            uint256 bh = idx->GetBlockHash();
            block_hashes[n] = bh;
            block_heights[n] = idx->nHeight;
            names[bh] = n;
            CBlock blk;
            bool rd_ok = m_node.chainman->m_blockman.ReadBlock(blk, *idx);
            assert(rd_ok);
            blk_nw_sz[n] = NetMsg::Make(NetMsgType::BLOCK, TX_NO_WITNESS(blk)).data.size();
            blk_w_sz[n] = NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blk)).data.size();
            CBlockHeaderAndShortTxIDs cmp{blk, 0};
            blk_cmp_sz[n] = NetMsg::Make(NetMsgType::CMPCTBLOCK, cmp).data.size();
            CMerkleBlock mk{blk, empty_bf};
            blk_mk_sz[n] = NetMsg::Make(NetMsgType::MERKLEBLOCK, mk).data.size();
            BlockTransactions btx;
            btx.blockhash = bh;
            btx.txn.push_back(blk.vtx.at(0));
            blk_txn_sz[n] = NetMsg::Make(NetMsgType::BLOCKTXN, btx).data.size();
        };
        for (const auto& [n, h] : heights) {
            register_block(n, At(h));
        }
        register_block("fk", fk_idx);
        register_block("ofk", ofk_idx);
        register_block("ufk", ufk_idx);
        unk_block_hash = m_rng.rand256();
        size_t tx_idx = 0;
        for (const auto& [n, _] : heights) {
            CScript spk = CScript() << OP_0 << std::vector<unsigned char>(20, static_cast<unsigned char>(tx_idx + 1));
            CMutableTransaction mtx = CreateValidMempoolTransaction(
                m_coinbase_txns.at(tx_idx), 0, static_cast<int>(tx_idx + 1),
                coinbaseKey, spk, CAmount(50 * COIN - 10000), true);
            CTransactionRef tx = MakeTransactionRef(std::move(mtx));
            known_txs[n] = tx;
            tx_names[tx->GetHash().ToUint256()] = n;
            tx_wire_sz[n] = NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)).data.size();
            ++tx_idx;
        }
        tip_block = std::make_shared<CBlock>();
        bool ok = m_node.chainman->m_blockman.ReadBlock(*tip_block, *At(400));
        assert(ok);
        filter_index = std::make_unique<BlockFilterIndex>(interfaces::MakeChain(m_node), BlockFilterType::BASIC, 1 << 20, true, true);
        assert(filter_index->Init());
        filter_index->Sync();
        cf_wire_sz.resize(401, 0);
        for (int h = 0; h <= 400; ++h) {
            BlockFilter bf;
            bool fok = filter_index->LookupFilter(At(h), bf);
            assert(fok);
            cf_wire_sz[static_cast<size_t>(h)] = NetMsg::Make(NetMsgType::CFILTER, bf).data.size();
        }
        filter_index->Stop();
        t0 = NodeSeconds{std::chrono::seconds{GetTime()}};
        CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in && type != "bg") g_sent.push_back({addr, type, {data.begin(), data.end()}});
        };
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        V1Transport t{n.GetId()};
        assert(t.SetMessageToSend(m));
        bool complete{false};
        while (true) {
            const auto& [to_send, _more, _msg_type] = t.GetBytesToSend(false);
            if (to_send.empty()) break;
            connman->NodeReceiveMsgBytes(n, to_send, complete);
            t.MarkBytesSent(to_send.size());
        }
    }

    void Once(CNode& n)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->ProcessMessagesOnce(n);
    }

    void Begin()
    {
        End();
        link_probe::set_active(false);
        lazy_mode = (SV_LAZY != 0);
        cf_cap = SV_CFCAP;
        finalized_ids.clear();
        g_hs.hold.clear();
        g_hs.flush_peer.clear();
        g_hs.partial_flush = false;
        g_hs.flush_node = nullptr;
        g_hs.partial_sent_msgs = 0;
        core_served.clear();
        core_cum_out_bytes.clear();
        core_rep_out_bytes.clear();
        core_cum_disk_reads.clear();
        core_queued_wire_bytes.clear();
        model_cum_out_bytes.clear();
        model_cum_rep_bytes.clear();
        model_cum_disk_reads.clear();
        m_clock.set(t0);
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *m_node.addrman, *m_node.netgroupman, Params());
        CConnman::Options co;
        static_assert(SV_BGU > 0 && SV_T % SV_BGU == 0);
        co.nMaxOutboundLimit = SV_T / SV_BGU * UB;
        co.nSendBufferMaxSize = lazy_mode ? (SV_SB > 0 ? SV_SB : 100u) : 4'000'000'000u;
        co.m_peer_connect_timeout = 1 << 30;
        connman->Init(co);
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        opts.get_block_filter_index = [this](BlockFilterType t) -> BlockFilterIndex* {
            return (SV_IDX != 0) && t == BlockFilterType::BASIC ? filter_index.get() : nullptr;
        };
        peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);
        m_node.validation_signals->RegisterValidationInterface(peerman.get());
        m_node.validation_signals->NewPoWValidBlock(At(tip_height), tip_block);
        m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        ServiceFlags ours{ServiceFlags(NODE_WITNESS | ((SV_LIM != 0) ? NODE_NETWORK_LIMITED : NODE_NETWORK) |
                                       ((SV_BLOOM != 0) ? NODE_BLOOM : 0) | ((SV_FILT != 0) ? NODE_COMPACT_FILTERS : 0))};
        for (const auto& [name, perms] : g_peers) {
            ConnectPeer(name, perms, ours);
        }
        for (const auto& [name, n] : peers) {
            assert(n->fSuccessfullyConnected && !n->fDisconnect);
        }
        for (const auto& [name, _] : peers) g_hs.hold[name] = false;
        m_clock += std::chrono::seconds{10};
        for (const auto& [_, tx] : known_txs) {
            peerman->InitiateTxBroadcastToAll(tx->GetWitnessHash());
        }
        m_clock += std::chrono::seconds{300};
        for (const auto& [name, n] : peers) {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
            connman->FlushSendBuffer(*n);
            n->fPauseSend = false;
            g_hs.hold[name] = lazy_mode;
        }
        m_clock.set(t0);
        sink = std::make_unique<CNode>(++next_id, std::make_shared<ZeroSock>(), RandAddr(), 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0);
        connman->ResetMaxOutboundCycle();
        g_sent.clear();
        g_nf_called = false;
        g_nf_count = 0;
        g_nf_peer_id = -1;
        link_probe::reset_counters();
        link_probe::set_active(false);
        active = true;
    }

    void ConnectPeer(const std::string& name, const std::string& perms, ServiceFlags ours)
    {
        NetPermissionFlags pf{NetPermissionFlags::None};
        if (perms.find('d') != std::string::npos) pf = pf | NetPermissionFlags::Download;
        if (perms.find('n') != std::string::npos) pf = pf | NetPermissionFlags::NoBan;
        if (perms.find('m') != std::string::npos) pf = pf | NetPermissionFlags::Mempool;
        g_hs.hold[name] = false;
        std::shared_ptr<Sock> sock = lazy_mode ? std::static_pointer_cast<Sock>(std::make_shared<HoldSock>(name))
                                               : std::static_pointer_cast<Sock>(std::make_shared<ZeroSock>());
        CNode* n = new CNode{++next_id, sock, RandAddr(), 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0, CNodeOptions{.permission_flags = pf}};
        peerman->InitializeNode(*n, ours);
        connman->AddTestNode(*n);
        peers[name] = n;
        Deliver(*n, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(ServiceFlags(NODE_NETWORK | NODE_WITNESS)), int64_t{0},
                                 int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                 uint64_t{m_rng.rand64() | 1}, std::string{}, int32_t{tip_height}, true));
        Deliver(*n, NetMsg::Make(NetMsgType::VERACK));
        for (int i = 0; i < 4; ++i) {
            n->fPauseSend = false;
            Once(*n);
        }
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
            connman->FlushSendBuffer(*n);
        }
        n->fPauseSend = false;
        g_hs.hold[name] = lazy_mode;
    }

    void End()
    {
        link_probe::set_active(false);
        if (!active) return;
        for (CNode* n : connman->TestNodes()) {
            if (!finalized_ids.count(n->GetId())) peerman->FinalizeNode(*n);
        }
        finalized_ids.clear();
        connman->ClearTestNodes();
        peers.clear();
        sink.reset();
        peerman.reset();
        connman.reset();
        g_sent.clear();
        active = false;
    }

    std::string Name(const uint256& h) const
    {
        auto it = names.find(h);
        return it == names.end() ? "?" : it->second;
    }

    bool CheckInit(const ModelObs& init_obs, bool abort_on_fail)
    {
        prev_obs = init_obs;
        if (!CheckTarget(init_obs.tg_h, init_obs.tg_f, 0, "init", "init", abort_on_fail)) return false;
        link_probe::StepCounters zero_obs{};
        return CheckStep(init_obs, "Init", 0, zero_obs, nullptr, nullptr, abort_on_fail, nullptr);
    }

    bool StepAndCheck(const char* act, size_t step_idx, const ModelObs& cur, bool abort_on_fail, link_probe::StepCounters* obs_out)
    {
        std::map<std::string, link_probe::NodeOutboundSnapshot> node_before;
        for (const auto& [name, n] : peers) {
            node_before[name] = link_probe::sample_node_outbound(*n);
        }
        if (!CheckTarget(cur.ev_th, cur.ev_tf, step_idx, cur.ev_m.c_str(), "pre", abort_on_fail)) return false;
        link_probe::StepCounters obs{};
        {
            link_probe::SingleThreadStepGuard st_guard;
            link_probe::StepDelta sd = link_probe::StepDelta::begin();
            if (!Apply(cur)) {
                return tlac_common::mismatch(abort_on_fail, "unknown event %s (act %s)", cur.ev_m.c_str(), act ? act : "<unknown>");
            }
            obs = sd.end();
        }
        std::map<std::string, link_probe::NodeOutboundSnapshot> node_after;
        for (const auto& [name, n] : peers) {
            node_after[name] = link_probe::sample_node_outbound(*n);
        }
        if (!CheckTarget(cur.tg_h, cur.tg_f, step_idx, cur.ev_m.c_str(), "post", abort_on_fail)) return false;
        return CheckStep(cur, act, step_idx, obs, &node_before, &node_after, abort_on_fail, obs_out);
    }

    bool CheckTarget(bool m_h, bool m_f, size_t step_idx, const char* ev, const char* when, bool abort_on_fail)
    {
        bool c_h = connman->OutboundTargetReached(true);
        bool c_f = connman->OutboundTargetReached(false);
        if (c_h == m_h && c_f == m_f) return true;
        return tlac_common::mismatch(
            abort_on_fail,
            "top mismatch %s step=%zu (%s): H=%d/%d F=%d/%d",
            when, step_idx, ev,
            static_cast<int>(m_h), static_cast<int>(c_h),
            static_cast<int>(m_f), static_cast<int>(c_f));
    }

    bool CheckStep(
        const ModelObs& m,
        const char* act,
        size_t step_idx,
        link_probe::StepCounters obs,
        const std::map<std::string, link_probe::NodeOutboundSnapshot>* node_before,
        const std::map<std::string, link_probe::NodeOutboundSnapshot>* node_after,
        bool abort_on_fail,
        link_probe::StepCounters* obs_out)
    {
        std::map<std::string, std::vector<std::string>> out;
        std::map<std::string, int> cf_cnt;
        std::map<std::string, uint64_t> core_step_out_bytes;
        std::map<std::string, uint64_t> core_step_out_msgs;
        uint64_t core_g_sent_bytes = 0;
        uint64_t core_g_sent_msgs = 0;
        uint64_t step_rep_bytes = 0;
        for (auto& msg : g_sent) {
            std::string to;
            for (const auto& [name, n] : peers) {
                if (n->addr == msg.addr) to = name;
            }
            const uint64_t msz = static_cast<uint64_t>(msg.data.size());
            core_g_sent_bytes += msz;
            ++core_g_sent_msgs;
            if (!to.empty()) {
                core_step_out_bytes[to] += msz;
                core_step_out_msgs[to] += 1;
            }
            if (msg.type == NetMsgType::CFILTER) {
                cf_cnt[to]++;
                continue;
            }
            DataStream s{msg.data};
            std::string w = msg.type;
            std::string data_item_name;
            if (msg.type == NetMsgType::BLOCK) {
                CBlockHeader h;
                s >> h;
                std::string bn = Name(h.GetHash());
                bool sz_ok = (bn != "?") && ((m.ev_r == "nw") ? (msg.data.size() == blk_nw_sz.at(bn))
                                           : (m.ev_r == "w") ? (msg.data.size() == blk_w_sz.at(bn))
                                           : (msg.data.size() == blk_nw_sz.at(bn) || msg.data.size() == blk_w_sz.at(bn)));
                w += ":" + (sz_ok ? bn : std::string{"bad_sz"});
                if (bn != "?") data_item_name = bn;
            } else if (msg.type == NetMsgType::MERKLEBLOCK || msg.type == NetMsgType::CMPCTBLOCK) {
                CBlockHeader h;
                s >> h;
                std::string bn = Name(h.GetHash());
                w += ":" + bn;
                if (bn != "?") data_item_name = bn;
            } else if (msg.type == NetMsgType::TX) {
                CMutableTransaction tx;
                s >> TX_WITH_WITNESS(tx);
                auto it = tx_names.find(tx.GetHash().ToUint256());
                std::string tn = (it == tx_names.end()) ? "?" : it->second;
                bool sz_ok = (it != tx_names.end()) && (msg.data.size() == tx_wire_sz.at(tn));
                w = (sz_ok ? "tx:" : "tx_bad:") + tn;
                if (it != tx_names.end()) data_item_name = tn;
            } else if (msg.type == NetMsgType::NOTFOUND) {
                std::vector<CInv> invs;
                s >> invs;
                w = "notfound:" + std::to_string(invs.size());
            } else if (msg.type == NetMsgType::BLOCKTXN) {
                uint256 h;
                s >> h;
                w += ":" + Name(h);
            } else if (msg.type == NetMsgType::HEADERS) {
                w += ":" + std::to_string(ReadCompactSize(s));
            } else if (msg.type == NetMsgType::CFHEADERS) {
                uint8_t ft;
                uint256 stop, prev;
                std::vector<uint256> hs;
                s >> ft >> stop >> prev >> hs;
                w += ":" + std::to_string(hs.size());
            } else if (msg.type == NetMsgType::CFCHECKPT) {
                w = "cfcheckpt";
            }
            if (!to.empty() && !data_item_name.empty()) {
                if (core_served[to].insert({m.ev_k, data_item_name}).second) {
                    obs.distinct_items += 1;
                } else {
                    step_rep_bytes += msz;
                    core_rep_out_bytes[to] += msz;
                }
            }
            out[to].push_back(w);
        }
        for (const auto& [to, cnt] : cf_cnt) {
            out[to].push_back("cfilter:" + std::to_string(cnt));
        }
        if (g_nf_called) {
            for (const auto& [name, n] : peers) {
                if (n->GetId() == g_nf_peer_id) out[name].push_back("nf:" + std::to_string(g_nf_count));
            }
        }
        g_sent.clear();
        g_nf_called = false;
        g_nf_count = 0;
        g_nf_peer_id = -1;

        if (SV_TRACK_REP != 0) {
            obs.custom_work = step_rep_bytes;
        }
        for (const auto& [to, bytes] : core_step_out_bytes) {
            core_cum_out_bytes[to] += bytes;
            if (lazy_mode) {
                core_queued_wire_bytes[to] += bytes + P2P_V1_HEADER_BYTES * core_step_out_msgs[to];
            }
        }
        if (m.ev_p != "none" && peers.count(m.ev_p)) {
            core_cum_disk_reads[m.ev_p] += obs.total_disk_reads();
        }
        for (const auto& [name, n] : peers) {
            if (n->fDisconnect) {
                core_served[name].clear();
                core_queued_wire_bytes[name] = 0;
            }
        }

        if (m.ev_m != "bg" && (obs.outbound_msgs != core_g_sent_msgs || obs.outbound_bytes != core_g_sent_bytes)) {
            return tlac_common::mismatch(
                abort_on_fail,
                "probe/capture mismatch step=%zu act=%s push_msgs=%llu cap_msgs=%llu push_bytes=%llu cap_bytes=%llu",
                step_idx, act ? act : "<unknown>",
                static_cast<unsigned long long>(obs.outbound_msgs),
                static_cast<unsigned long long>(core_g_sent_msgs),
                static_cast<unsigned long long>(obs.outbound_bytes),
                static_cast<unsigned long long>(core_g_sent_bytes));
        }

        const uint64_t exp_total_rd = static_cast<uint64_t>(m.ev_rd);
        const bool is_raw_block_path = (m.ev_m == "getdata" || m.ev_m == "proc") && m.ev_k == "wblk";
        const uint64_t exp_raw_rd = is_raw_block_path ? exp_total_rd : 0ULL;
        const uint64_t exp_blk_rd = is_raw_block_path ? 0ULL : exp_total_rd;

        uint64_t exp_out_msgs = 0;
        uint64_t exp_out_bytes = 0;
        if (m.ev_m == "bg") {
            exp_out_msgs = 1;
            exp_out_bytes = UB - P2P_V1_HEADER_BYTES;
        } else if (m.ev_r == "nw") {
            exp_out_msgs = 1;
            exp_out_bytes = static_cast<uint64_t>(blk_nw_sz.at(m.ev_b));
        } else if (m.ev_r == "w") {
            exp_out_msgs = 1;
            exp_out_bytes = static_cast<uint64_t>(blk_w_sz.at(m.ev_b));
        } else if (m.ev_r == "cmp") {
            exp_out_msgs = 1;
            exp_out_bytes = static_cast<uint64_t>(blk_cmp_sz.at(m.ev_b));
        } else if (m.ev_r == "mk") {
            exp_out_msgs = 1;
            exp_out_bytes = static_cast<uint64_t>(blk_mk_sz.at(m.ev_b));
        } else if (m.ev_r == "txn") {
            exp_out_msgs = 1;
            exp_out_bytes = static_cast<uint64_t>(blk_txn_sz.at(m.ev_b));
        } else if (m.ev_r == "tx") {
            exp_out_msgs = 1;
            exp_out_bytes = static_cast<uint64_t>(tx_wire_sz.at(m.ev_b));
        } else if (m.ev_r == "notfound") {
            exp_out_msgs = 1;
            exp_out_bytes = notfound_wire_sz(static_cast<size_t>(m.ev_n));
        } else if (m.ev_r == "headers") {
            exp_out_msgs = 1;
            exp_out_bytes = headers_wire_sz(static_cast<size_t>(m.ev_n));
        } else if (m.ev_r == "cf") {
            exp_out_msgs = static_cast<uint64_t>(m.ev_n);
            exp_out_bytes = cfilter_range_wire_sz(heights.at(m.ev_b), m.ev_n);
        } else if (m.ev_r == "cfh") {
            exp_out_msgs = 1;
            exp_out_bytes = cfheaders_wire_sz(static_cast<size_t>(m.ev_n));
        } else if (m.ev_r == "cfc") {
            exp_out_msgs = 1;
            exp_out_bytes = cfcheckpt_wire_sz(heights.at(m.ev_b));
        }

        link_probe::StepBindingCheck expected{};
        expected.disk_read_blocks = link_probe::CounterBound::exact(exp_blk_rd);
        expected.disk_read_raw_blocks = link_probe::CounterBound::exact(exp_raw_rd);
        expected.total_disk_reads = link_probe::CounterBound::exact(exp_total_rd);
        expected.outbound_msgs = link_probe::CounterBound::exact(exp_out_msgs);
        expected.outbound_bytes = link_probe::CounterBound::exact(exp_out_bytes);

        uint64_t exp_rep_bytes = 0;
        if (SV_TRACK_REP != 0) {
            uint64_t exp_distinct = 0;
            if (step_idx > 0 && m.ev_p != "none" && peers.count(m.ev_p)) {
                const auto& prev_s = prev_obs.srv.at(m.ev_p);
                const auto& cur_s = m.srv.at(m.ev_p);
                if (cur_s.size() > prev_s.size()) {
                    exp_distinct = static_cast<uint64_t>(cur_s.size() - prev_s.size());
                }
                if (is_data_resp(m.ev_r) && prev_s.count({m.ev_k, m.ev_b}) > 0) {
                    exp_rep_bytes = exp_out_bytes;
                }
            }
            expected.distinct_items = link_probe::CounterBound::exact(exp_distinct);
            expected.custom_work = link_probe::CounterBound::exact(exp_rep_bytes);
        }

        auto bind_res = link_probe::CheckStepBinding(static_cast<uint64_t>(step_idx), act, obs, expected, stderr);
        if (!bind_res.ok) {
            if (abort_on_fail) std::abort();
            return false;
        }
        if (obs_out) *obs_out = obs;

        if (m.ev_m != "bg" && m.ev_p != "none" && peers.count(m.ev_p)) {
            model_cum_out_bytes[m.ev_p] += exp_out_bytes;
            model_cum_rep_bytes[m.ev_p] += exp_rep_bytes;
            model_cum_disk_reads[m.ev_p] += exp_total_rd;
        }

        if (lazy_mode && m.ev_m == "flush" && node_before && node_after && peers.count(m.ev_p)) {
            auto nd = link_probe::node_outbound_delta(node_before->at(m.ev_p), node_after->at(m.ev_p));
            if (m.q.at(m.ev_p) == 0) {
                if (nd.sent_bytes != core_queued_wire_bytes[m.ev_p]) {
                    return tlac_common::mismatch(
                        abort_on_fail,
                        "flush bytes mismatch step=%zu peer=%s expected=%llu core=%llu",
                        step_idx, m.ev_p.c_str(),
                        static_cast<unsigned long long>(core_queued_wire_bytes[m.ev_p]),
                        static_cast<unsigned long long>(nd.sent_bytes));
                }
                core_queued_wire_bytes[m.ev_p] = 0;
            } else {
                if (nd.sent_bytes == 0 || nd.sent_bytes >= core_queued_wire_bytes[m.ev_p]) {
                    return tlac_common::mismatch(
                        abort_on_fail,
                        "partial flush bytes mismatch step=%zu peer=%s queued=%llu core=%llu",
                        step_idx, m.ev_p.c_str(),
                        static_cast<unsigned long long>(core_queued_wire_bytes[m.ev_p]),
                        static_cast<unsigned long long>(nd.sent_bytes));
                }
                core_queued_wire_bytes[m.ev_p] -= nd.sent_bytes;
            }
        }

        std::string mw;
        if (m.ev_r == "nw" || m.ev_r == "w") mw = "block:" + m.ev_b;
        else if (m.ev_r == "cmp") mw = "cmpctblock:" + m.ev_b;
        else if (m.ev_r == "mk") mw = "merkleblock:" + m.ev_b;
        else if (m.ev_r == "txn") mw = "blocktxn:" + m.ev_b;
        else if (m.ev_r == "headers") mw = "headers:" + std::to_string(m.ev_n);
        else if (m.ev_r == "cf") mw = "cfilter:" + std::to_string(m.ev_n);
        else if (m.ev_r == "cfh") mw = "cfheaders:" + std::to_string(m.ev_n);
        else if (m.ev_r == "cfc") mw = "cfcheckpt";
        else if (m.ev_r == "tx") mw = "tx:" + m.ev_b;
        else if (m.ev_r == "notfound") mw = "notfound:" + std::to_string(m.ev_n);
        else if (m.ev_r == "nf_ok" || m.ev_r == "nf_drop") mw = "nf:" + std::to_string(m.ev_n);

        for (const auto& [name, n] : peers) {
            auto& v = out[name];
            std::sort(v.begin(), v.end());
            std::string cw;
            for (size_t i = 0; i < v.size(); ++i) {
                if (i) cw += ",";
                cw += v[i];
            }
            std::string exp_w = (!mw.empty() && m.ev_p == name) ? mw : "";
            char c_st = n->fDisconnect ? 'd' : ((lazy_mode && n->fPauseSend) ? 'p' : 'c');
            bool m_conn = m.conn.at(name);
            uint64_t m_q = m.q.at(name);
            char m_st = !m_conn ? 'd' : ((lazy_mode && m_q > SV_SB) ? 'p' : 'c');
            if (cw != exp_w || c_st != m_st) {
                return tlac_common::mismatch(
                    abort_on_fail,
                    "peer %s mismatch: w=%s/%s st=%c/%c (ev=%s/%s/%s)",
                    name.c_str(), exp_w.c_str(), cw.c_str(), m_st, c_st,
                    m.ev_m.c_str(), m.ev_k.c_str(), m.ev_b.c_str());
            }
            if (core_cum_out_bytes[name] != model_cum_out_bytes[name]) {
                return tlac_common::mismatch(
                    abort_on_fail,
                    "peer %s cum outbound_bytes mismatch step=%zu model=%llu core=%llu",
                    name.c_str(), step_idx,
                    static_cast<unsigned long long>(model_cum_out_bytes[name]),
                    static_cast<unsigned long long>(core_cum_out_bytes[name]));
            }
            if (core_cum_disk_reads[name] != model_cum_disk_reads[name]) {
                return tlac_common::mismatch(
                    abort_on_fail,
                    "peer %s cum disk_reads mismatch step=%zu model=%llu core=%llu",
                    name.c_str(), step_idx,
                    static_cast<unsigned long long>(model_cum_disk_reads[name]),
                    static_cast<unsigned long long>(core_cum_disk_reads[name]));
            }
            if (step_idx > 0) {
                uint64_t rdp_delta = m.rdp.at(name) - prev_obs.rdp.at(name);
                uint64_t step_rd = (m.ev_p == name) ? obs.total_disk_reads() : 0ULL;
                if (rdp_delta != step_rd) {
                    return tlac_common::mismatch(
                        abort_on_fail,
                        "peer %s rdp delta mismatch step=%zu model=%llu core=%llu",
                        name.c_str(), step_idx,
                        static_cast<unsigned long long>(rdp_delta),
                        static_cast<unsigned long long>(step_rd));
                }
            }
            if (step_idx > 0 && m.ev_p == name && m.ev_sz > 0) {
                uint64_t sv_delta = m.sv.at(name) - prev_obs.sv.at(name);
                if (sv_delta != static_cast<uint64_t>(m.ev_sz) || core_step_out_bytes[name] == 0) {
                    return tlac_common::mismatch(
                        abort_on_fail,
                        "peer %s sv delta mismatch step=%zu sv_delta=%llu ev_sz=%lld core_bytes=%llu",
                        name.c_str(), step_idx,
                        static_cast<unsigned long long>(sv_delta),
                        static_cast<long long>(m.ev_sz),
                        static_cast<unsigned long long>(core_step_out_bytes[name]));
                }
            }
            if (SV_TRACK_REP != 0) {
                if (core_served[name] != m.srv.at(name)) {
                    return tlac_common::mismatch(
                        abort_on_fail,
                        "peer %s srv set mismatch step=%zu model_sz=%zu core_sz=%zu",
                        name.c_str(), step_idx, m.srv.at(name).size(), core_served[name].size());
                }
                if (core_rep_out_bytes[name] != model_cum_rep_bytes[name]) {
                    return tlac_common::mismatch(
                        abort_on_fail,
                        "peer %s cum repeat_bytes mismatch step=%zu model=%llu core=%llu",
                        name.c_str(), step_idx,
                        static_cast<unsigned long long>(model_cum_rep_bytes[name]),
                        static_cast<unsigned long long>(core_rep_out_bytes[name]));
                }
                if (step_idx > 0 && m.ev_p == name && m.ev_sz > 0) {
                    bool model_rpb_inc = m.rpb.at(name) > prev_obs.rpb.at(name);
                    bool core_rep_inc = step_rep_bytes > 0;
                    if (model_rpb_inc != core_rep_inc) {
                        return tlac_common::mismatch(
                            abort_on_fail,
                            "peer %s rpb sign mismatch step=%zu model_inc=%d core_inc=%d",
                            name.c_str(), step_idx,
                            static_cast<int>(model_rpb_inc), static_cast<int>(core_rep_inc));
                    }
                }
            }
        }
        prev_obs = m;
        return true;
    }

    struct ProbePause {
        bool prev;
        ProbePause() noexcept : prev(link_probe::active()) { link_probe::set_active(false); }
        ~ProbePause() noexcept { link_probe::set_active(prev); }
        ProbePause(const ProbePause&) = delete;
        ProbePause& operator=(const ProbePause&) = delete;
    };

    void GetData(const std::string& p, const std::string& k, const std::string& b)
    {
        {
            ProbePause pause;
            CInv inv;
            if (k == "ktx") {
                inv = CInv{MSG_WITNESS_TX, known_txs.at(b)->GetHash().ToUint256()};
            } else if (k == "utx") {
                inv = CInv{MSG_WITNESS_TX, m_rng.rand256()};
            } else if (k == "ublk") {
                inv = CInv{MSG_WITNESS_BLOCK, m_rng.rand256()};
            } else {
                uint32_t t = (k == "blk") ? MSG_BLOCK : (k == "wblk") ? MSG_WITNESS_BLOCK : (k == "fblk") ? MSG_FILTERED_BLOCK : MSG_CMPCT_BLOCK;
                inv = CInv{t, Hash(b)};
            }
            Deliver(*peers.at(p), NetMsg::Make(NetMsgType::GETDATA, std::vector<CInv>{inv}));
        }
        Once(*peers.at(p));
    }

    void GetHeaders(const std::string& p, int d)
    {
        {
            ProbePause pause;
            CBlockLocator loc{std::vector<uint256>{At(tip_height - d)->GetBlockHash()}};
            Deliver(*peers.at(p), NetMsg::Make(NetMsgType::GETHEADERS, loc, uint256{}));
        }
        Once(*peers.at(p));
    }

    void GetBlocks(const std::string& p, int d)
    {
        CNode& n = *peers.at(p);
        {
            ProbePause pause;
            CBlockLocator loc{std::vector<uint256>{At(tip_height - d)->GetBlockHash()}};
            Deliver(n, NetMsg::Make(NetMsgType::GETBLOCKS, loc, uint256{}));
        }
        Once(n);
    }

    void GetBlockTxn(const std::string& p, const std::string& b)
    {
        {
            ProbePause pause;
            BlockTransactionsRequest req;
            req.blockhash = Hash(b);
            req.indexes = {0};
            Deliver(*peers.at(p), NetMsg::Make(NetMsgType::GETBLOCKTXN, req));
        }
        Once(*peers.at(p));
    }

    void GetCf(const std::string& p, const std::string& t, const std::string& b, const std::string& nc)
    {
        CNode& n = *peers.at(p);
        {
            ProbePause pause;
            uint8_t ft{0};
            uint32_t stop = block_heights.at(b);
            uint32_t cap = (t == "cfh") ? SV_CFHCAP : cf_cap;
            uint32_t start = stop;
            if (nc == "neg") {
                start = stop + 1;
            } else if (nc == "over") {
                start = (stop >= cap) ? (stop - cap) : (stop + 1);
            } else if (nc == "cap") {
                start = (stop + 1 > cap) ? (stop + 1 - cap) : 0;
            }
            if (t == "cf") Deliver(n, NetMsg::Make(NetMsgType::GETCFILTERS, ft, start, Hash(b)));
            if (t == "cfh") Deliver(n, NetMsg::Make(NetMsgType::GETCFHEADERS, ft, start, Hash(b)));
            if (t == "cfc") Deliver(n, NetMsg::Make(NetMsgType::GETCFCHECKPT, ft, Hash(b)));
        }
        Once(n);
    }

    void NotFound(const std::string& p, size_t count)
    {
        CNode& n = *peers.at(p);
        {
            ProbePause pause;
            std::vector<CInv> v;
            v.reserve(count);
            for (size_t i = 0; i < count; ++i) v.emplace_back(MSG_WTX, m_rng.rand256());
            Deliver(n, NetMsg::Make(NetMsgType::NOTFOUND, v));
        }
        Once(n);
        LOCK(NetEventsInterface::g_msgproc_mutex);
        peerman->SendMessages(n);
    }

    void GetAddr(const std::string& p, const std::string& r)
    {
        CNode& n = *peers.at(p);
        {
            ProbePause pause;
            Deliver(n, NetMsg::Make(NetMsgType::GETADDR));
        }
        Once(n);
        (void)r;
    }

    void Flush(const std::string& p, bool partial)
    {
        g_hs.hold[p] = false;
        g_hs.flush_peer = p;
        g_hs.partial_flush = partial;
        g_hs.flush_node = peers.at(p);
        g_hs.partial_sent_msgs = 0;
        connman->SocketHandlerPublic();
        g_hs.partial_flush = false;
        g_hs.flush_node = nullptr;
        g_hs.partial_sent_msgs = 0;
        g_hs.flush_peer.clear();
        g_hs.hold[p] = lazy_mode;
    }

    void Send(const std::string& p)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        peerman->SendMessages(*peers.at(p));
    }

    void FilterLoad(const std::string& p)
    {
        {
            ProbePause pause;
            Deliver(*peers.at(p), NetMsg::Make(NetMsgType::FILTERLOAD, std::vector<unsigned char>{0}, uint32_t{1}, uint32_t{0}, uint8_t{0}));
        }
        Once(*peers.at(p));
    }

    void MemPool(const std::string& p, const std::string& r)
    {
        CNode& n = *peers.at(p);
        {
            ProbePause pause;
            Deliver(n, NetMsg::Make(NetMsgType::MEMPOOL));
        }
        Once(n);
        (void)r;
    }

    void Reconnect(const std::string& p)
    {
        ProbePause pause;
        CNode* old = peers.at(p);
        if (!finalized_ids.count(old->GetId())) {
            peerman->FinalizeNode(*old);
            finalized_ids.insert(old->GetId());
        }
        old->fDisconnect = true;
        std::string perms;
        for (const auto& [name, pr] : g_peers) {
            if (name == p) perms = pr;
        }
        ServiceFlags ours{ServiceFlags(NODE_WITNESS | ((SV_LIM != 0) ? NODE_NETWORK_LIMITED : NODE_NETWORK) |
                                       ((SV_BLOOM != 0) ? NODE_BLOOM : 0) | ((SV_FILT != 0) ? NODE_COMPACT_FILTERS : 0))};
        ConnectPeer(p, perms, ours);
        if (!known_txs.empty()) {
            m_clock += std::chrono::seconds{10};
            for (const auto& [_, tx] : known_txs) {
                peerman->InitiateTxBroadcastToAll(tx->GetWitnessHash());
            }
            m_clock += std::chrono::seconds{300};
            CNode* n = peers.at(p);
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
            connman->FlushSendBuffer(*n);
            n->fPauseSend = false;
        }
        core_served[p].clear();
        core_queued_wire_bytes[p] = 0;
        g_sent.clear();
    }

    void Bg()
    {
        CSerializedNetMsg m;
        m.m_type = "bg";
        m.data.assign(UB - P2P_V1_HEADER_BYTES, 0);
        connman->PushMessage(sink.get(), std::move(m));
    }

    bool Apply(const ModelObs& cur)
    {
        const std::string& m = cur.ev_m;
        if (m == "getdata") { GetData(cur.ev_p, cur.ev_k, cur.ev_b); return true; }
        if (m == "proc") { Once(*peers.at(cur.ev_p)); return true; }
        if (m == "getheaders") { GetHeaders(cur.ev_p, cur.ev_n); return true; }
        if (m == "getblocks") { GetBlocks(cur.ev_p, cur.ev_n); return true; }
        if (m == "getblocktxn") { GetBlockTxn(cur.ev_p, cur.ev_b); return true; }
        if (m == "cf" || m == "cfh" || m == "cfc") { GetCf(cur.ev_p, m, cur.ev_b, cur.ev_k); return true; }
        if (m == "notfound") { NotFound(cur.ev_p, std::stoul(cur.ev_k.substr(2))); return true; }
        if (m == "getaddr") { GetAddr(cur.ev_p, cur.ev_r); return true; }
        if (m == "send") { Send(cur.ev_p); return true; }
        if (m == "flush") { Flush(cur.ev_p, cur.q.at(cur.ev_p) > 0); return true; }
        if (m == "filterload") { FilterLoad(cur.ev_p); return true; }
        if (m == "mempool") { MemPool(cur.ev_p, cur.ev_r); return true; }
        if (m == "reconnect") { Reconnect(cur.ev_p); return true; }
        if (m == "bg") { Bg(); return true; }
        if (m == "tick") { m_clock += TS; return true; }
        return false;
    }
};

struct ServeBfsCtx : tlac_common::BfsStats {
    uint64_t bound_steps{0};
    uint64_t read_block_calls{0};
    uint64_t read_raw_block_calls{0};
    uint64_t outbound_msgs{0};
    uint64_t outbound_bytes{0};
    uint64_t distinct_items{0};
    uint64_t repeat_bytes{0};

    void record_obs(const link_probe::StepCounters& obs)
    {
        ++bound_steps;
        read_block_calls += obs.disk_read_blocks;
        read_raw_block_calls += obs.disk_read_raw_blocks;
        outbound_msgs += obs.outbound_msgs;
        outbound_bytes += obs.outbound_bytes;
        distinct_items += obs.distinct_items;
        repeat_bytes += obs.custom_work;
    }

    size_t save(void** buf) const
    {
        constexpr size_t N = 9;
        auto* out = static_cast<uint64_t*>(std::malloc(N * sizeof(uint64_t)));
        if (!out) std::abort();
        out[0] = static_cast<uint64_t>(compared);
        out[1] = static_cast<uint64_t>(mismatches);
        out[2] = bound_steps;
        out[3] = read_block_calls;
        out[4] = read_raw_block_calls;
        out[5] = outbound_msgs;
        out[6] = outbound_bytes;
        out[7] = distinct_items;
        out[8] = repeat_bytes;
        *buf = out;
        return N * sizeof(uint64_t);
    }

    int merge(const void* buf, size_t len)
    {
        constexpr size_t N = 9;
        if (len != N * sizeof(uint64_t)) return -1;
        uint64_t vals[N];
        std::memcpy(vals, buf, sizeof(vals));
        compared += static_cast<size_t>(vals[0]);
        mismatches += static_cast<size_t>(vals[1]);
        bound_steps += vals[2];
        read_block_calls += vals[3];
        read_raw_block_calls += vals[4];
        outbound_msgs += vals[5];
        outbound_bytes += vals[6];
        distinct_items += vals[7];
        repeat_bytes += vals[8];
        return 0;
    }
};

Link* g_link = nullptr;

void cleanup_core()
{
    if (g_link) {
        g_link->End();
        delete g_link;
        g_link = nullptr;
    }
    tlac_common::cleanup_pid_tmp();
}

void ensure_core_once()
{
    tlac_common::init_pid_tmp("serve_tlac");
    if (!g_link) {
        g_link = new Link();
        g_link->Setup();
    }
}

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    std::atexit(cleanup_core);
    g_peers = serve_peers();
    tlac_common::init_model();
    g_v.conn = tlac_common::var_index("conn");
    g_v.q = tlac_common::var_index("q");
    g_v.sv = tlac_common::var_index("sv");
    g_v.rdp = tlac_common::var_index("rdp");
    g_v.srv = tlac_common::var_index("srv");
    g_v.rpb = tlac_common::var_index("rpb");
    g_v.ev = tlac_common::var_index("ev");
    g_v.tg = tlac_common::var_index("tg");
}

int run_bfs_mode()
{
    ServeBfsCtx ctx;
    auto on_reset = [](void* ud, size_t) -> int {
        auto* c = static_cast<ServeBfsCtx*>(ud);
        ensure_core_once();
        g_link->Begin();
        ModelObs init_obs = read_model_obs();
        return c->record_check(g_link->CheckInit(init_obs, false));
    };
    auto on_step = [](void* ud, const char* act, size_t step_idx, size_t) -> int {
        auto* c = static_cast<ServeBfsCtx*>(ud);
        ModelObs cur = read_model_obs();
        link_probe::StepCounters obs{};
        bool ok = g_link->StepAndCheck(act, step_idx, cur, false, &obs);
        if (ok) c->record_obs(obs);
        return c->record_check(ok);
    };
    auto on_save = [](void* ud, void** buf) -> size_t {
        cleanup_core();
        return static_cast<ServeBfsCtx*>(ud)->save(buf);
    };
    int rc = tlac_common::run_bfs_ctx(
        on_reset,
        on_step,
        ctx,
        on_save,
        tlac_common::bfs_stats_merge_cb<ServeBfsCtx>,
        cleanup_core);
    std::printf(
        "serve-cost-bind: toolchain=%s steps=%llu read_block=%llu read_raw_block=%llu outbound_msgs=%llu outbound_bytes=%llu distinct_items=%llu repeat_bytes=%llu\n",
        link_probe::toolchain_id(),
        static_cast<unsigned long long>(ctx.bound_steps),
        static_cast<unsigned long long>(ctx.read_block_calls),
        static_cast<unsigned long long>(ctx.read_raw_block_calls),
        static_cast<unsigned long long>(ctx.outbound_msgs),
        static_cast<unsigned long long>(ctx.outbound_bytes),
        static_cast<unsigned long long>(ctx.distinct_items),
        static_cast<unsigned long long>(ctx.repeat_bytes));
    std::fflush(stdout);
    return rc;
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    ensure_core_once();
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            g_link->Begin();
            ModelObs init_obs = read_model_obs();
            g_link->CheckInit(init_obs, true);
        },
        [](const char* act, size_t step_idx) {
            ModelObs cur = read_model_obs();
            g_link->StepAndCheck(act, step_idx, cur, true, nullptr);
            return true;
        });
    g_link->End();
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_mode)
