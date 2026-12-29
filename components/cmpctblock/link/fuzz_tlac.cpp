#include "../../../tools/fuzz_tlac_common.h"
#include "cmpctblock_cfg.h"

#include <addrman.h>
#include <arpa/inet.h>
#include <blockencodings.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <crypto/sha256.h>
#include <hash.h>
#include <logging.h>
#include <net.h>
#include <net_permissions.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/connection_types.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <protocol.h>
#include <script/script.h>
#include <streams.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/txmempool.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <unistd.h>
#include <util/fs.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <functional>
#include <list>
#include <memory>
#include <mutex>
#include <tuple>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"cmpctblock_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr uint64_t CMPCT_NONCE{0x1234567890abcdefULL};
constexpr uint32_t MAX_EXTRA_CFG{CB_MAX_EXTRA};
constexpr size_t MAX_STEPS{120};

std::optional<PresaltedSipHasher> CBlockHeaderAndShortTxIDs::* HasherMember();
template <std::optional<PresaltedSipHasher> CBlockHeaderAndShortTxIDs::* P>
struct HasherAccess {
    friend std::optional<PresaltedSipHasher> CBlockHeaderAndShortTxIDs::* HasherMember() { return P; }
};
template struct HasherAccess<&CBlockHeaderAndShortTxIDs::m_hasher>;

struct CmpctBuilder : public CBlockHeaderAndShortTxIDs {
    CmpctBuilder(const CBlock& b, uint64_t n) : CBlockHeaderAndShortTxIDs(b, n) {}
    void SetHasher(const std::optional<PresaltedSipHasher>& h)
    {
        if (h) (this->*HasherMember()).emplace(*h);
    }
    void Set(std::vector<uint64_t> sids, std::vector<PrefilledTransaction> pre)
    {
        shorttxids = std::move(sids);
        prefilledtxn = std::move(pre);
    }
};

struct PDBInspect : public PartiallyDownloadedBlock {
    using PartiallyDownloadedBlock::PartiallyDownloadedBlock;
    std::vector<std::string> Avail(const std::map<Wtxid, std::string>& names) const
    {
        std::vector<std::string> out;
        for (const auto& t : txn_available) {
            out.push_back(t ? names.at(t->GetWitnessHash()) : "_");
        }
        return out;
    }
};

void AddCommitment(CMutableTransaction& cb, const uint256& wroot)
{
    std::vector<unsigned char> nonce(32, 0);
    cb.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{nonce}};
    uint256 h;
    CHash256().Write(wroot).Write(nonce).Finalize(h);
    CScript s;
    s.resize(38);
    s[0] = OP_RETURN;
    s[1] = 0x24;
    s[2] = 0xaa;
    s[3] = 0x21;
    s[4] = 0xa9;
    s[5] = 0xed;
    std::copy(h.begin(), h.end(), s.begin() + 6);
    CTxOut out;
    out.nValue = 0;
    out.scriptPubKey = s;
    cb.vout.push_back(out);
}

uint256 WRoot(const std::vector<CTransactionRef>& txs)
{
    CBlock b;
    b.vtx = txs;
    return BlockWitnessMerkleRoot(b);
}

std::string StatusName(ReadStatus st)
{
    switch (st) {
    case READ_STATUS_OK: return "OK";
    case READ_STATUS_INVALID: return "INVALID";
    case READ_STATUS_FAILED: return "FAILED";
    default: return "OTHER";
    }
}

std::vector<std::string> PoolOrder(const CTxMemPool& pool, const std::map<Wtxid, std::string>& names)
{
    LOCK(pool.cs);
    std::vector<std::string> out;
    for (const auto& [w, it] : pool.txns_randomized) {
        auto f = names.find(w);
        out.push_back(f == names.end() ? "?" : f->second);
    }
    return out;
}

std::vector<std::string> TxNames(const std::vector<CTransactionRef>& vtx, const std::map<Wtxid, std::string>& names)
{
    std::vector<std::string> out;
    for (const auto& t : vtx) {
        auto f = t ? names.find(t->GetWitnessHash()) : names.end();
        out.push_back(f == names.end() ? "?" : f->second);
    }
    return out;
}

bool MerkleMutated(const CBlock& b)
{
    CBlock nw = b;
    for (auto& t : nw.vtx) {
        CMutableTransaction m{*t};
        for (auto& in : m.vin) in.scriptWitness = CScriptWitness{};
        t = MakeTransactionRef(std::move(m));
    }
    return IsBlockMutated(nw, false);
}

std::string Join(const std::vector<std::string>& v)
{
    std::string out;
    for (const auto& x : v) out += (out.empty() ? "" : ",") + x;
    return "<" + out + ">";
}

struct MsgRec {
    std::string type;
    std::vector<std::pair<int, std::string>> pre;
    std::vector<std::string> sids;
    std::vector<std::string> txs;
    std::vector<int> idx;
};

struct PbRec {
    bool hdr{false};
    std::vector<std::string> av;
};

struct PdbOpRec {
    std::string op;
    std::string st;
    std::vector<std::string> av;
    std::vector<std::string> blk;
    bool mk{false};
};

struct ModelState {
    std::string scen;
    std::vector<std::string> mempool;
    std::vector<std::string> extra;
    std::map<std::string, std::string> entry;
    std::map<std::string, PbRec> pb;
    std::vector<std::string> inflight;
    bool have{false};
    std::set<std::string> punished;
    std::map<std::string, std::vector<MsgRec>> toNode;
    std::map<std::string, std::vector<MsgRec>> toPeer;
    std::vector<PdbOpRec> ops;
    std::vector<std::pair<std::string, MsgRec>> sent;
    std::vector<std::string> pun;
};

struct VarIdx {
    int scen{-1}, mempool{-1}, extra{-1}, entry{-1}, pb{-1};
    int inflight{-1}, have{-1}, punished{-1}, toNode{-1}, toPeer{-1}, obs{-1};
};

VarIdx g_v;
std::vector<std::string> g_peers;
std::set<std::string> g_honest;
std::set<std::string> g_hb;
std::set<std::string> g_out;

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    g_peers = cb_peers();
    g_honest = cb_honest();
    g_hb = cb_hb();
    g_out = cb_outbound();
    init_model();
    g_v.scen = var_index("scen");
    g_v.mempool = var_index("mempool");
    g_v.extra = var_index("extra");
    g_v.entry = var_index("entry");
    g_v.pb = var_index("pb");
    g_v.inflight = var_index("inflight");
    g_v.have = var_index("have");
    g_v.punished = var_index("punished");
    g_v.toNode = var_index("toNode");
    g_v.toPeer = var_index("toPeer");
    g_v.obs = var_index("obs");
}

MsgRec read_msg(tlac_v mv)
{
    MsgRec r;
    r.type = rec_str(mv, "type");
    if (r.type == "cmpct") {
        tlac_v vp = rec_get(mv, "pre");
        size_t np = tlac_v_len(vp);
        for (size_t i = 1; i <= np; ++i) {
            tlac_v pair = fcn_get_int(vp, static_cast<int64_t>(i));
            r.pre.emplace_back(static_cast<int>(fcn_int_at(pair, 1)), fcn_str_at(pair, 2));
        }
        r.sids = to_str_vec(rec_get(mv, "sids"));
    } else if (r.type == "blocktxn" || r.type == "block") {
        r.txs = to_str_vec(rec_get(mv, "txs"));
    } else if (r.type == "getblocktxn") {
        for (int64_t x : to_int_vec(rec_get(mv, "idx"))) r.idx.push_back(static_cast<int>(x));
    }
    return r;
}

ModelState read_model_state()
{
    ModelState ms;
    ms.scen = as_str(cur_var(g_v.scen));
    ms.mempool = to_str_vec(cur_var(g_v.mempool));
    ms.extra = to_str_vec(cur_var(g_v.extra));
    ms.inflight = to_str_vec(cur_var(g_v.inflight));
    ms.have = as_bool(cur_var(g_v.have));
    ms.punished = to_str_set(cur_var(g_v.punished));
    ms.entry = to_str_str_map(cur_var(g_v.entry));
    tlac_v vpb = cur_var(g_v.pb);
    for (size_t i = 0; i < tlac_v_len(vpb); ++i) {
        std::string p = as_str(tlac_v_fcn_key(vpb, i));
        tlac_v rv = tlac_v_fcn_val(vpb, i);
        PbRec pr;
        pr.hdr = rec_bool(rv, "hdr");
        pr.av = to_str_vec(rec_get(rv, "av"));
        ms.pb[p] = std::move(pr);
    }
    auto read_msg_map = [](int vi, std::map<std::string, std::vector<MsgRec>>& out) {
        tlac_v fn = cur_var(vi);
        for (size_t i = 0; i < tlac_v_len(fn); ++i) {
            std::string p = as_str(tlac_v_fcn_key(fn, i));
            tlac_v seq = tlac_v_fcn_val(fn, i);
            auto& vec = out[p];
            size_t n = tlac_v_len(seq);
            for (size_t j = 1; j <= n; ++j) {
                vec.push_back(read_msg(fcn_get_int(seq, static_cast<int64_t>(j))));
            }
        }
    };
    read_msg_map(g_v.toNode, ms.toNode);
    read_msg_map(g_v.toPeer, ms.toPeer);
    tlac_v ov = cur_var(g_v.obs);
    tlac_v ops = rec_get(ov, "pdb");
    for (size_t j = 1, n = tlac_v_len(ops); j <= n; ++j) {
        tlac_v o = fcn_get_int(ops, static_cast<int64_t>(j));
        ms.ops.push_back(PdbOpRec{rec_str(o, "op"), rec_str(o, "st"), to_str_vec(rec_get(o, "av")), to_str_vec(rec_get(o, "blk")),
                                  rec_bool(o, "mk")});
    }
    tlac_v sv = rec_get(ov, "sent");
    for (size_t j = 1, n = tlac_v_len(sv); j <= n; ++j) {
        tlac_v e = fcn_get_int(sv, static_cast<int64_t>(j));
        ms.sent.emplace_back(rec_str(e, "to"), read_msg(rec_get(e, "m")));
    }
    ms.pun = to_str_vec(rec_get(ov, "pun"));
    return ms;
}

CMutableTransaction MakeCollSpend(const std::string& tag, uint8_t wkind, uint32_t ctr)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(Txid::FromUint256((HashWriter{} << tag).GetSHA256()), 0);
    tx.vout.resize(1);
    tx.vout[0].nValue = 1000;
    tx.vout[0].scriptPubKey = CScript() << OP_TRUE;
    std::vector<unsigned char> w{wkind, uint8_t(ctr), uint8_t(ctr >> 8), uint8_t(ctr >> 16), uint8_t(ctr >> 24)};
    tx.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{w}};
    return tx;
}

CMutableTransaction MakeCollCoinbase(unsigned char tag)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(1);
    tx.vin[0].prevout.SetNull();
    tx.vin[0].scriptSig = CScript() << std::vector<unsigned char>{tag, tag, tag};
    tx.vout.resize(1);
    tx.vout[0].nValue = 50 * COIN;
    tx.vout[0].scriptPubKey = CScript() << OP_TRUE;
    return tx;
}

struct CollHarness {
    std::unique_ptr<BasicTestingSetup> bfx;
    std::unique_ptr<CTxMemPool> pool;
    std::map<std::string, CTransactionRef> tx;
    std::map<Wtxid, std::string> names;
    CBlock real;
    std::optional<PresaltedSipHasher> coll_hasher;
    std::vector<std::pair<Wtxid, CTransactionRef>> extra;
    size_t ex_it{0};
    std::map<std::string, std::unique_ptr<PDBInspect>> pdbs;

    void Shutdown()
    {
        pdbs.clear();
        pool.reset();
        bool had = (bfx != nullptr);
        bfx.reset();
        if (had) cleanup_pid_tmp();
    }

    ~CollHarness() { Shutdown(); }

    void Reset(const std::string& scen, const std::vector<std::string>& init_mp, const std::vector<std::string>& init_ex)
    {
        if (!bfx) {
            init_pid_tmp("cb_tmp");
            bfx = std::make_unique<BasicTestingSetup>(ChainType::REGTEST);
        }
        uint32_t ct1{1}, ct2{2}, cw{3}, cx{4};
        uint8_t kt1{0x01}, kt2{0x01}, kw{0x02}, kx{0x02};
        if (scen == "xt1") { ct1 = 3619486; cx = 16501268; }
        else if (scen == "t1t2") { ct1 = 1296712; ct2 = 28495493; kt2 = 0x02; }
        else if (scen == "wt2") { ct2 = 2434436; cw = 23063772; }
        CMutableTransaction c_raw = MakeCollCoinbase(0x51), cxb_raw = MakeCollCoinbase(0x52);
        CTransactionRef t1 = MakeTransactionRef(MakeCollSpend("t1", kt1, ct1));
        CTransactionRef t2 = MakeTransactionRef(MakeCollSpend("t2", kt2, ct2));
        CTransactionRef w = MakeTransactionRef(MakeCollSpend("t2", kw, cw));
        CTransactionRef x = MakeTransactionRef(MakeCollSpend("x", kx, cx));
        CBlock key_blk;
        key_blk.nVersion = 0x20000000;
        key_blk.hashPrevBlock = uint256::ONE;
        key_blk.nBits = 0x207fffff;
        key_blk.nTime = 1700000000;
        key_blk.vtx = {MakeTransactionRef(c_raw), t1, t2};
        key_blk.hashMerkleRoot = BlockMerkleRoot(key_blk);
        CBlockHeaderAndShortTxIDs key_cmpct{key_blk, CMPCT_NONCE};
        if (const auto& kh = key_cmpct.*HasherMember()) coll_hasher.emplace(*kh);
        CMutableTransaction c = c_raw;
        CMutableTransaction cxb = cxb_raw;
        AddCommitment(c, WRoot({MakeTransactionRef(c_raw), t1, t2}));
        AddCommitment(cxb, WRoot({MakeTransactionRef(cxb_raw), t1, x}));
        tx = {{"c", MakeTransactionRef(c)}, {"cx", MakeTransactionRef(cxb)}, {"t1", t1}, {"t2", t2}, {"w", w}, {"x", x}};
        names.clear();
        for (const auto& [n, t] : tx) names[t->GetWitnessHash()] = n;
        real.nVersion = 0x20000000;
        real.hashPrevBlock = uint256::ONE;
        real.nBits = 0x207fffff;
        real.nTime = 1700000000;
        real.vtx = {tx["c"], t1, t2};
        real.hashMerkleRoot = BlockMerkleRoot(real);
        if (IsBlockMutated(real, true)) std::abort();

        bilingual_str error;
        pool = std::make_unique<CTxMemPool>(MemPoolOptionsForTest(bfx->m_node), error);
        TestMemPoolEntryHelper entry;
        for (const auto& t : init_mp) TryAddToMempool(*pool, entry.FromTx(tx.at(t)));
        extra.clear();
        for (const auto& t : init_ex) extra.emplace_back(tx.at(t)->GetWitnessHash(), tx.at(t));
        ex_it = MAX_EXTRA_CFG > 0 ? (extra.size() % MAX_EXTRA_CFG) : 0;
        pdbs.clear();
    }

    CBlockHeaderAndShortTxIDs MakeCmpct(const MsgRec& m) const
    {
        CmpctBuilder cb{real, CMPCT_NONCE};
        cb.SetHasher(coll_hasher);
        std::vector<uint64_t> sids;
        for (const auto& s : m.sids) sids.push_back(cb.GetShortID(tx.at(s)->GetWitnessHash()));
        std::vector<PrefilledTransaction> pre;
        int prev_pos = -1;
        for (const auto& [pos1, tn] : m.pre) {
            int pos0 = pos1 - 1;
            uint16_t diff = static_cast<uint16_t>(prev_pos < 0 ? pos0 : (pos0 - prev_pos - 1));
            pre.push_back(PrefilledTransaction{diff, tx.at(tn)});
            prev_pos = pos0;
        }
        cb.Set(std::move(sids), std::move(pre));
        return static_cast<const CBlockHeaderAndShortTxIDs&>(cb);
    }
};

struct CoreHarness {
    std::unique_ptr<TestingSetup> fx;
    int base_height{0};
    int beh_id{0};
    size_t iters_in_fx{0};
    bool chain_dirty{true};
    CScript redeem;
    CScript p2wsh;
    std::vector<Txid> mature_cbs;
    std::map<std::string, CTransactionRef> tx;
    std::map<std::string, CTransactionRef> conflict_tx;
    std::map<Wtxid, std::string> names;
    CBlock real;
    uint256 real_hash;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::map<std::string, CNode*> peers;
    NodeId next_id{0};
    uint32_t addr_seq{1};
    NodeSeconds now{};

    std::mutex log_mtx;
    std::vector<std::string> logs;
    std::vector<std::tuple<CAddress, std::string, std::vector<unsigned char>>> sent;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_reg{false};

    CoreHarness()
    {
        init_pid_tmp("cb_tmp");
        redeem = CScript() << OP_DROP << OP_TRUE;
        uint256 rh;
        CSHA256().Write(redeem.data(), redeem.size()).Finalize(rh.begin());
        p2wsh = CScript() << OP_0 << std::vector<unsigned char>(rh.begin(), rh.end());
        RecreateFx();
    }

    ~CoreHarness()
    {
        End();
        if (log_reg) {
            LogInstance().DeleteCallback(log_it);
            log_reg = false;
        }
        CaptureMessage = [](const CAddress&, const std::string&, std::span<const unsigned char>, bool) {};
        fx.reset();
        cleanup_pid_tmp();
    }

    void EnsureLog()
    {
        if (log_reg) return;
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().EnableCategory(BCLog::CMPCTBLOCK);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            std::lock_guard<std::mutex> lk(log_mtx);
            logs.push_back(s);
        });
        log_reg = true;
    }

    void ClearLogs()
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        logs.clear();
        sent.clear();
    }

    CBlock MineCoinbaseBlock(const uint256& ph, int h, uint32_t pt, uint32_t nb, const CScript& out_spk)
    {
        const auto& consensus = Params().GetConsensus();
        CBlock b;
        CMutableTransaction cb;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << h << OP_0;
        cb.vout.resize(1);
        cb.vout[0].scriptPubKey = out_spk;
        cb.vout[0].nValue = GetBlockSubsidy(h, consensus);
        b.nVersion = 0x20000000;
        b.hashPrevBlock = ph;
        b.nTime = pt + 1;
        b.nBits = nb;
        b.nNonce = 0;
        b.vtx = {MakeTransactionRef(std::move(cb))};
        b.hashMerkleRoot = BlockMerkleRoot(b);
        while (!CheckProofOfWork(b.GetHash(), b.nBits, consensus)) ++b.nNonce;
        return b;
    }

    CTransactionRef MakeWitnessSpend(const Txid& prev_txid, uint8_t wtag) const
    {
        CMutableTransaction m;
        m.version = 2;
        m.vin.resize(1);
        m.vin[0].prevout = COutPoint(prev_txid, 0);
        m.vout.resize(1);
        m.vout[0].nValue = 49 * COIN;
        m.vout[0].scriptPubKey = p2wsh;
        m.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{
            std::vector<unsigned char>{wtag},
            std::vector<unsigned char>(redeem.begin(), redeem.end()),
        }};
        return MakeTransactionRef(std::move(m));
    }

    void RecreateFx()
    {
        End();
        if (log_reg) {
            LogInstance().DeleteCallback(log_it);
            log_reg = false;
        }
        if (fx) {
            if (fx->m_node.validation_signals) {
                fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            fx->m_node.peerman.reset();
        }
        fx.reset();
        TestOpts o;
        o.extra_args = {"-nodebuglogfile"};
        fx = std::make_unique<TestingSetup>(ChainType::REGTEST, o);
        EnsureLog();
        iters_in_fx = 0;
        beh_id = 0;
        next_id = 0;
        addr_seq = 1;
        chain_dirty = true;
        mature_cbs.clear();
        for (int i = 0; i < 103; ++i) {
            uint256 ph;
            int h = 0;
            uint32_t pt = 0, nb = 0;
            {
                LOCK(cs_main);
                const CBlockIndex* tip = fx->m_node.chainman->ActiveChain().Tip();
                ph = tip->GetBlockHash();
                h = tip->nHeight + 1;
                pt = tip->GetBlockTime();
                nb = tip->nBits;
            }
            CBlock b = MineCoinbaseBlock(ph, h, pt, nb, i < 3 ? p2wsh : (CScript() << OP_TRUE));
            if (i < 3) mature_cbs.push_back(b.vtx[0]->GetHash());
            bool nb_out = false;
            fx->m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(b), true, true, &nb_out);
        }
    }

    void BuildRealBlock()
    {
        const auto& consensus = Params().GetConsensus();
        uint256 ph;
        uint32_t pt = 0, nb = 0;
        {
            LOCK(cs_main);
            const CBlockIndex* tip = fx->m_node.chainman->ActiveChain().Tip();
            base_height = tip->nHeight;
            ph = tip->GetBlockHash();
            pt = tip->GetBlockTime();
            nb = tip->nBits;
        }
        ++beh_id;
        CTransactionRef t1 = MakeWitnessSpend(mature_cbs[0], 1);
        CTransactionRef t2 = MakeWitnessSpend(mature_cbs[1], 2);
        CTransactionRef w = MakeWitnessSpend(mature_cbs[1], 3);
        CTransactionRef x = MakeWitnessSpend(mature_cbs[2], 4);

        auto make_cb = [&](int tag, const CTransactionRef& second_tx) {
            CMutableTransaction cb;
            cb.version = 2;
            cb.vin.resize(1);
            cb.vin[0].prevout.SetNull();
            cb.vin[0].scriptSig = CScript() << (base_height + 1) << beh_id << tag << OP_0;
            cb.vout.resize(1);
            cb.vout[0].nValue = GetBlockSubsidy(base_height + 1, consensus);
            cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
            CTransactionRef null_cb = MakeTransactionRef(cb);
            AddCommitment(cb, WRoot({null_cb, t1, second_tx}));
            return MakeTransactionRef(std::move(cb));
        };
        CTransactionRef c = make_cb(1, t2);
        CTransactionRef cx = make_cb(2, x);
        tx = {{"c", c}, {"cx", cx}, {"t1", t1}, {"t2", t2}, {"w", w}, {"x", x}};
        conflict_tx = {
            {"t1", MakeWitnessSpend(mature_cbs[0], 101)},
            {"t2", MakeWitnessSpend(mature_cbs[1], 102)},
            {"w", MakeWitnessSpend(mature_cbs[1], 102)},
            {"x", MakeWitnessSpend(mature_cbs[2], 104)},
        };
        names.clear();
        for (const auto& [n, t] : tx) names[t->GetWitnessHash()] = n;

        real = CBlock{};
        real.nVersion = 0x20000000;
        real.hashPrevBlock = ph;
        real.nTime = pt + 1;
        real.nBits = nb;
        real.nNonce = 0;
        real.vtx = {c, t1, t2};
        real.hashMerkleRoot = BlockMerkleRoot(real);
        while (!CheckProofOfWork(real.GetHash(), real.nBits, consensus)) ++real.nNonce;
        real_hash = real.GetHash();

        BlockValidationState st;
        const CBlockIndex* plast = nullptr;
        std::vector<CBlockHeader> hdrs{static_cast<const CBlockHeader&>(real)};
        (void)fx->m_node.chainman->ProcessNewBlockHeaders(hdrs, true, st, &plast);
#if CB_EQUAL_WORK
        CBlock alt = MineCoinbaseBlock(ph, base_height + 1, pt, nb, CScript() << OP_TRUE);
        bool nb_out = false;
        fx->m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(alt), true, true, &nb_out);
#endif
    }

    CAddress NextAddr()
    {
        uint32_t k = addr_seq++;
        in_addr ia{};
        ia.s_addr = htonl((1u << 24) | ((1u + (k >> 8)) << 16) | (1u + (k & 0xffu)));
        return CAddress{CService{CNetAddr{ia}, 8333}, SERVICES};
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(n);
        (void)connman->ReceiveMsgFrom(n, std::move(m));
        LOCK(NetEventsInterface::g_msgproc_mutex);
        for (int i = 0; i < 16 && !n.fDisconnect; ++i) {
            n.fPauseSend = false;
            if (!connman->ProcessMessagesOnce(n)) break;
        }
    }

    void PushExtra(const std::string& t)
    {
        auto saved_mp = PoolOrder(*fx->m_node.mempool, names);
        const bool have_coin = WITH_LOCK(cs_main, return fx->m_node.chainman->ActiveChainstate().CoinsTip().HaveCoin(tx.at(t)->vin[0].prevout));
        {
            LOCK2(cs_main, fx->m_node.mempool->cs);
            for (const auto& m : saved_mp) {
                fx->m_node.mempool->removeRecursive(*tx.at(m), MemPoolRemovalReason::REPLACED);
            }
        }
        if (have_coin) {
            TestMemPoolEntryHelper entry;
            TryAddToMempool(*fx->m_node.mempool, entry.Fee(1000).FromTx(conflict_tx.at(t)));
        }
        Deliver(*peers.at(g_peers.front()), NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx.at(t))));
        if (have_coin) {
            LOCK2(cs_main, fx->m_node.mempool->cs);
            fx->m_node.mempool->removeRecursive(*conflict_tx.at(t), MemPoolRemovalReason::REPLACED);
        }
        {
            TestMemPoolEntryHelper entry;
            for (const auto& m : saved_mp) {
                TryAddToMempool(*fx->m_node.mempool, entry.Fee(1000).FromTx(tx.at(m)));
            }
        }
    }

    void Begin(const std::vector<std::string>& init_mp, const std::vector<std::string>& init_ex)
    {
        End();
        if (chain_dirty && iters_in_fx >= 128) RecreateFx();
        if (chain_dirty) {
            ++iters_in_fx;
            BuildRealBlock();
            chain_dirty = false;
        }
        {
            LOCK2(cs_main, fx->m_node.mempool->cs);
            for (const auto& [tn, tref] : tx) {
                fx->m_node.mempool->removeRecursive(*tref, MemPoolRemovalReason::REPLACED);
            }
        }
        {
            TestMemPoolEntryHelper entry;
            for (const auto& t : init_mp) {
                TryAddToMempool(*fx->m_node.mempool, entry.Fee(1000).FromTx(tx.at(t)));
            }
        }
        uint32_t tip_time = 0;
        {
            LOCK(cs_main);
            tip_time = fx->m_node.chainman->ActiveChain().Tip()->GetBlockTime();
        }
        now = NodeSeconds{std::chrono::seconds{tip_time + 600}};
        SetMockTime(now);
        if (fx->m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*fx->m_node.chainman).JumpOutOfIbd();
        }
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *fx->m_node.addrman, *fx->m_node.netgroupman, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        opts.max_extra_txs = MAX_EXTRA_CFG;
        peerman = PeerManager::make(*connman, *fx->m_node.addrman, nullptr, *fx->m_node.chainman, *fx->m_node.mempool, *fx->m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);
        CaptureMessage = [this](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) {
                std::lock_guard<std::mutex> lk(log_mtx);
                sent.emplace_back(addr, type, std::vector<unsigned char>(data.begin(), data.end()));
            }
        };

        for (const auto& p : g_peers) {
            ConnectionType ct = g_out.count(p) ? ConnectionType::OUTBOUND_FULL_RELAY : ConnectionType::INBOUND;
            CNodeOptions nopts{};
            nopts.permission_flags = NetPermissionFlags::NoBan;
            CNode* n = new CNode{++next_id, nullptr, NextAddr(), 0, 0, CAddress{}, "", ct, false, 0, std::move(nopts)};
            peerman->InitializeNode(*n, SERVICES);
            connman->AddTestNode(*n);
            peers[p] = n;
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                peerman->SendMessages(*n);
            }
            Deliver(*n, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES),
                                     int64_t{0}, int64_t{0}, CNetAddr::V1(CService{}), int64_t{0},
                                     CNetAddr::V1(CService{}), uint64_t{fx->m_rng.rand64() | 1},
                                     std::string{"/test/"}, int32_t{base_height}, true));
            Deliver(*n, NetMsg::Make(NetMsgType::VERACK));
            Deliver(*n, NetMsg::Make(NetMsgType::SENDCMPCT, false, CMPCTBLOCKS_VERSION));
            if (g_hb.count(p)) {
                n->m_bip152_highbandwidth_to = true;
            }
        }
        for (const auto& t : init_ex) {
            PushExtra(t);
        }
        ClearLogs();
    }

    void End()
    {
        if (!connman && !peerman) return;
        if (fx && fx->m_node.validation_signals) {
            fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        for (auto& [_, n] : peers) {
            if (n) peerman->FinalizeNode(*n);
        }
        if (connman) connman->ClearTestNodes();
        peers.clear();
        peerman.reset();
        connman.reset();
        if (chain_dirty && fx) {
            CBlockIndex* b1 = nullptr;
            {
                LOCK(cs_main);
                b1 = fx->m_node.chainman->m_blockman.LookupBlockIndex(real_hash);
            }
            if (b1 && !(b1->nStatus & BLOCK_FAILED_VALID)) {
                BlockValidationState st;
                fx->m_node.chainman->ActiveChainstate().InvalidateBlock(st, b1);
                if (fx->m_node.validation_signals) {
                    fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
                }
            }
        }
        ClearLogs();
    }

    CBlockHeaderAndShortTxIDs MakeCmpct(const MsgRec& m) const
    {
        CmpctBuilder cb{real, CMPCT_NONCE};
        std::vector<uint64_t> sids;
        for (const auto& s : m.sids) sids.push_back(cb.GetShortID(tx.at(s)->GetWitnessHash()));
        std::vector<PrefilledTransaction> pre;
        int prev_pos = -1;
        for (const auto& [pos1, tn] : m.pre) {
            int pos0 = pos1 - 1;
            uint16_t diff = static_cast<uint16_t>(prev_pos < 0 ? pos0 : (pos0 - prev_pos - 1));
            pre.push_back(PrefilledTransaction{diff, tx.at(tn)});
            prev_pos = pos0;
        }
        cb.Set(std::move(sids), std::move(pre));
        return static_cast<const CBlockHeaderAndShortTxIDs&>(cb);
    }

    bool HaveRealBlock() const
    {
        LOCK(cs_main);
        const CBlockIndex* idx = fx->m_node.chainman->m_blockman.LookupBlockIndex(real_hash);
        return idx != nullptr && (idx->nStatus & BLOCK_HAVE_DATA) != 0;
    }

    bool PeerInFlight(const std::string& p) const
    {
        CNode* n = peers.at(p);
        CNodeStateStats stats;
        if (!peerman->GetNodeStateStats(n->GetId(), stats)) return false;
        for (int h : stats.vHeightInFlight) {
            if (h == base_height + 1) return true;
        }
        return false;
    }

    using OutMsg = std::tuple<std::string, std::string, std::vector<int>>;

    std::vector<OutMsg> TakeOutMsgs()
    {
        std::map<CAddress, std::string> who;
        for (const auto& [p, n] : peers) who[n->addr] = p;
        std::vector<OutMsg> out;
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& [addr, type, data] : sent) {
            auto wit = who.find(addr);
            std::string p = wit == who.end() ? "?" : wit->second;
            if (type == NetMsgType::GETBLOCKTXN) {
                BlockTransactionsRequest req;
                DataStream{data} >> req;
                std::vector<int> idx1;
                for (uint16_t i : req.indexes) idx1.push_back(static_cast<int>(i) + 1);
                out.emplace_back(p, req.blockhash == real_hash ? "getblocktxn" : "getblocktxn?", std::move(idx1));
            } else if (type == NetMsgType::GETDATA) {
                std::vector<CInv> invs;
                DataStream{data} >> invs;
                for (const auto& inv : invs) {
                    std::string k = "getdata?";
                    if (inv.hash == real_hash && inv.IsMsgCmpctBlk()) k = "getcmpct";
                    else if (inv.hash == real_hash && (inv.IsMsgBlk() || inv.IsMsgWitnessBlk())) k = "getdata";
                    out.emplace_back(p, k, std::vector<int>{});
                }
            }
        }
        return out;
    }

    std::map<std::string, int> TakeMisbehaving()
    {
        std::map<NodeId, std::string> who;
        for (const auto& [p, n] : peers) who[n->GetId()] = p;
        std::map<std::string, int> out;
        const std::string needle{"Misbehaving: peer="};
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& line : logs) {
            for (size_t pos = line.find(needle); pos != std::string::npos; pos = line.find(needle, pos + 1)) {
                const char* b = line.c_str() + pos + needle.size();
                char* e = nullptr;
                long id = std::strtol(b, &e, 10);
                auto wit = (e != b) ? who.find(static_cast<NodeId>(id)) : who.end();
                ++out[wit == who.end() ? std::string{"?"} : wit->second];
            }
        }
        return out;
    }
};

struct Session : BfsStats {
    std::unique_ptr<CoreHarness> core;
    CollHarness coll;
    bool use_coll{false};
    ModelState prev;
    bool abort_on_mismatch{true};

    CoreHarness& ch()
    {
        if (!core) core = std::make_unique<CoreHarness>();
        return *core;
    }
};

bool report_mismatch(Session& s, const char* act, const std::string& msg)
{
    if (s.mismatches < 5) {
        return mismatch(s.abort_on_mismatch, "cmpctblock mismatch (%s): %s", act, msg.c_str());
    }
    if (s.abort_on_mismatch) std::abort();
    return false;
}

bool check_core_state(Session& s, const ModelState& cur, const char* act)
{
    auto& c = s.ch();
    bool chave = c.HaveRealBlock();
    if (chave != cur.have) {
        return report_mismatch(s, act, "have model=" + std::to_string(cur.have) + " core=" + std::to_string(chave));
    }
    if (chave) c.chain_dirty = true;
    for (const auto& p : g_peers) {
        bool c_inf = c.PeerInFlight(p);
        bool m_inf = (cur.entry.at(p) != "none");
        if (c_inf != m_inf) {
            return report_mismatch(s, act, "inflight[" + p + "] model=" + std::to_string(m_inf) + " core=" + std::to_string(c_inf));
        }
    }
    auto pool = PoolOrder(*c.fx->m_node.mempool, c.names);
    if (pool != cur.mempool) {
        return report_mismatch(s, act, "mempool model=" + Join(cur.mempool) + " core=" + Join(pool));
    }
    std::map<std::string, int> m_pun;
    for (const auto& p : cur.pun) ++m_pun[p];
    auto c_pun = c.TakeMisbehaving();
    if (c_pun != m_pun) {
        std::string d;
        for (const auto& p : g_peers) d += " " + p + "=" + std::to_string(m_pun[p]) + "/" + std::to_string(c_pun[p]);
        return report_mismatch(s, act, "misbehaving model/core:" + d);
    }
    std::vector<CoreHarness::OutMsg> m_msgs;
    for (const auto& [to, m] : cur.sent) m_msgs.emplace_back(to, m.type, m.idx);
    auto c_msgs = c.TakeOutMsgs();
    if (c_msgs != m_msgs) {
        auto fmt = [](const std::vector<CoreHarness::OutMsg>& v) {
            std::string out;
            for (const auto& [p, t, idx] : v) {
                out += " " + p + ":" + t;
                for (int i : idx) out += "," + std::to_string(i);
            }
            return out;
        };
        return report_mismatch(s, act, "outmsgs model=[" + fmt(m_msgs) + " ] core=[" + fmt(c_msgs) + " ]");
    }
    return true;
}

bool reset_session(Session& s)
{
    s.prev = read_model_state();
    s.use_coll = (s.prev.scen != "distinct");
    if (s.use_coll) {
        s.coll.Reset(s.prev.scen, s.prev.mempool, s.prev.extra);
        auto pool = PoolOrder(*s.coll.pool, s.coll.names);
        if (pool != s.prev.mempool) return report_mismatch(s, "Init", "mempool model=" + Join(s.prev.mempool) + " core=" + Join(pool));
        return true;
    }
    s.ch().Begin(s.prev.mempool, s.prev.extra);
    return check_core_state(s, s.prev, "Init");
}

std::string act_peer(const std::string& act, const char* prefix)
{
    size_t n = std::strlen(prefix);
    return act.rfind(prefix, 0) == 0 ? act.substr(n) : std::string{};
}

bool apply_coll_step(Session& s, const ModelState& cur, const std::string& act)
{
    auto& c = s.coll;
    const char* an = act.c_str();
    std::string p;
    const MsgRec* msg = nullptr;
    for (const char* pre : {"RecvCmpct_", "RecvBlockTxn_", "RecvBlock_"}) {
        std::string q = act_peer(act, pre);
        if (!q.empty()) {
            p = q;
            msg = &s.prev.toNode.at(p).front();
        }
    }
    if (act.rfind("MpAdd_", 0) == 0) {
        TestMemPoolEntryHelper entry;
        TryAddToMempool(*c.pool, entry.FromTx(c.tx.at(act.substr(6))));
    } else if (act.rfind("MpDel_", 0) == 0) {
        LOCK2(cs_main, c.pool->cs);
        c.pool->removeRecursive(*c.tx.at(act.substr(6)), MemPoolRemovalReason::REPLACED);
    } else if (act.rfind("ExAdd_", 0) == 0) {
        const std::string tn = act.substr(6);
        if (MAX_EXTRA_CFG > 0) {
            if (c.extra.size() < MAX_EXTRA_CFG) {
                c.extra.emplace_back(c.tx.at(tn)->GetWitnessHash(), c.tx.at(tn));
            } else {
                c.extra[c.ex_it] = std::make_pair(c.tx.at(tn)->GetWitnessHash(), c.tx.at(tn));
            }
            c.ex_it = (c.ex_it + 1) % MAX_EXTRA_CFG;
        }
    } else if (!msg && act.rfind("HbAnnounce_", 0) != 0 && act.rfind("Serve_", 0) != 0 && act.rfind("AdvSend_", 0) != 0) {
        std::fprintf(stderr, "cmpctblock: action %s is not driven in collision mode\n", an);
        std::abort();
    }
    if (!msg && !cur.ops.empty()) return report_mismatch(s, an, "model calls blockencodings on a peer-side action");
    for (const auto& op : cur.ops) {
        if (op.op == "init") {
            if (msg->type != "cmpct") return report_mismatch(s, an, "init op on " + msg->type);
            auto pool = PoolOrder(*c.pool, c.names);
            if (pool != s.prev.mempool) return report_mismatch(s, an, "mempool model=" + Join(s.prev.mempool) + " core=" + Join(pool));
            CBlockHeaderAndShortTxIDs cmpct = c.MakeCmpct(*msg);
            auto& pdb = c.pdbs[p];
            pdb = std::make_unique<PDBInspect>(c.pool.get());
            std::string st = StatusName(pdb->InitData(cmpct, c.extra));
            if (st != op.st) return report_mismatch(s, an, "InitData model=" + op.st + " core=" + st);
            if (st != "INVALID") {
                auto av = pdb->Avail(c.names);
                if (av != op.av) return report_mismatch(s, an, "InitData avail model=" + Join(op.av) + " core=" + Join(av));
            }
        } else if (op.op == "fill") {
            auto it = c.pdbs.find(p);
            if (it == c.pdbs.end()) return report_mismatch(s, an, "FillBlock without a PartiallyDownloadedBlock");
            std::vector<CTransactionRef> missing;
            if (msg->type == "blocktxn") {
                for (const auto& tn : msg->txs) missing.push_back(c.tx.at(tn));
            }
            CBlock block;
            std::string st = StatusName(it->second->FillBlock(block, missing, true));
            if (st != op.st) return report_mismatch(s, an, "FillBlock model=" + op.st + " core=" + st);
            if (st != "INVALID") {
                auto blk = TxNames(block.vtx, c.names);
                if (blk != op.blk) return report_mismatch(s, an, "FillBlock block model=" + Join(op.blk) + " core=" + Join(blk));
                if (MerkleMutated(block) != op.mk) {
                    return report_mismatch(s, an, "FillBlock merkle model=" + std::to_string(op.mk) + " core=" + std::to_string(!op.mk));
                }
            }
        } else if (op.op == "mut") {
            if (msg->type != "block") return report_mismatch(s, an, "mutation check on " + msg->type);
            CBlock b = c.real;
            b.vtx.clear();
            for (const auto& tn : msg->txs) b.vtx.push_back(c.tx.at(tn));
            if (MerkleMutated(b) != op.mk) return report_mismatch(s, an, "merkle model=" + std::to_string(op.mk) + " core=" + std::to_string(!op.mk));
        } else {
            return report_mismatch(s, an, "unknown blockencodings op " + op.op);
        }
    }
    return true;
}

bool apply_step(Session& s, const char* act_name)
{
    ModelState cur = read_model_state();
    std::string act = act_name ? act_name : "";

    if (s.use_coll) {
        bool ok = apply_coll_step(s, cur, act);
        s.prev = std::move(cur);
        return ok;
    }

    auto& c = s.ch();
    c.ClearLogs();
    if (act.rfind("Request_", 0) == 0) {
        std::string rest = act.substr(8);
        auto pos = rest.rfind('_');
        std::string p = rest.substr(0, pos);
        std::string kind = rest.substr(pos + 1);
        CNode* n = c.peers.at(p);
        if (kind == "cmpct") {
            CBlock hdr;
            static_cast<CBlockHeader&>(hdr) = static_cast<const CBlockHeader&>(c.real);
            std::vector<CBlock> hdrs{hdr};
            c.Deliver(*n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
        } else {
            const CBlockIndex* idx = WITH_LOCK(cs_main, return c.fx->m_node.chainman->m_blockman.LookupBlockIndex(c.real_hash));
            (void)c.peerman->FetchBlock(n->GetId(), *idx);
        }
    } else if (act.rfind("FetchBlock_", 0) == 0) {
        CNode* n = c.peers.at(act.substr(11));
        const CBlockIndex* idx = WITH_LOCK(cs_main, return c.fx->m_node.chainman->m_blockman.LookupBlockIndex(c.real_hash));
        (void)c.peerman->FetchBlock(n->GetId(), *idx);
    } else if (act.rfind("RecvCmpct_", 0) == 0) {
        std::string p = act.substr(10);
        CBlockHeaderAndShortTxIDs cmpct = c.MakeCmpct(s.prev.toNode.at(p).front());
        c.Deliver(*c.peers.at(p), NetMsg::Make(NetMsgType::CMPCTBLOCK, cmpct));
    } else if (act.rfind("RecvBlockTxn_", 0) == 0) {
        std::string p = act.substr(13);
        const MsgRec& m = s.prev.toNode.at(p).front();
        BlockTransactions resp;
        resp.blockhash = c.real_hash;
        for (const auto& tn : m.txs) resp.txn.push_back(c.tx.at(tn));
        c.Deliver(*c.peers.at(p), NetMsg::Make(NetMsgType::BLOCKTXN, TX_WITH_WITNESS(resp)));
    } else if (act.rfind("RecvBlock_", 0) == 0) {
        std::string p = act.substr(10);
        const MsgRec& m = s.prev.toNode.at(p).front();
        CBlock b = c.real;
        b.vtx.clear();
        for (const auto& tn : m.txs) b.vtx.push_back(c.tx.at(tn));
        c.Deliver(*c.peers.at(p), NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(b)));
    } else if (act.rfind("MpAdd_", 0) == 0) {
        TestMemPoolEntryHelper entry;
        TryAddToMempool(*c.fx->m_node.mempool, entry.Fee(1000).FromTx(c.tx.at(act.substr(6))));
    } else if (act.rfind("MpDel_", 0) == 0) {
        LOCK2(cs_main, c.fx->m_node.mempool->cs);
        c.fx->m_node.mempool->removeRecursive(*c.tx.at(act.substr(6)), MemPoolRemovalReason::REPLACED);
    } else if (act.rfind("ExAdd_", 0) == 0) {
        c.PushExtra(act.substr(6));
    } else if (act.rfind("HbAnnounce_", 0) == 0 || act.rfind("Serve_", 0) == 0 || act.rfind("AdvSend_", 0) == 0) {
    } else {
        std::fprintf(stderr, "cmpctblock unknown action: %s\n", act.c_str());
        std::abort();
    }
    bool ok = check_core_state(s, cur, act_name);
    s.prev = std::move(cur);
    return ok;
}

int on_bfs_reset(void* raw, size_t)
{
    auto* s = static_cast<Session*>(raw);
    return s->record_check(reset_session(*s));
}

int on_bfs_step(void* raw, const char* act_name, size_t, size_t)
{
    auto* s = static_cast<Session*>(raw);
    return s->record_check(apply_step(*s, act_name));
}

size_t on_bfs_save(void* raw, void** buf)
{
    auto* s = static_cast<Session*>(raw);
    s->core.reset();
    s->coll.Shutdown();
    return s->save(buf);
}

int run_bfs_mode()
{
    Session s;
    s.abort_on_mismatch = false;
    int rc = run_bfs_ctx(on_bfs_reset, on_bfs_step, s, on_bfs_save);
    s.core.reset();
    s.coll.Shutdown();
    return rc;
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 2) return 0;
    static Session s;
    s.abort_on_mismatch = true;
    return run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [&](size_t) { reset_session(s); },
        [&](const char* act, size_t) {
            apply_step(s, act);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
