#include "../../../tools/fuzz_tlac_common.h"
#include "mempool_cfg.h"

#include <addresstype.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <core_memusage.h>
#include <key.h>
#include <node/context.h>
#include <policy/packages.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <algorithm>
#include <array>
#include <condition_variable>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <queue>
#include <stdexcept>
#include <thread>
#include <tuple>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"mempool_fuzz_tlac_"} + std::to_string(static_cast<long>(::getpid()));
};

namespace {

constexpr CAmount HBASE{100000};
constexpr CAmount KFEE{MEMPOOL_KFEE};
constexpr int64_t VSIZE{MEMPOOL_VSIZE};
constexpr int64_t KVB{KFEE * 1000 / VSIZE};
constexpr size_t MAX_STEPS{120};
constexpr int N_TXS{MEMPOOL_N_TXS};
constexpr int MAX_CLUSTER{MEMPOOL_MAX_CLUSTER};
constexpr int64_t MAX_BYTES{MEMPOOL_MAX_BYTES};
constexpr bool DECAY_MODE{MEMPOOL_DECAY_MODE != 0};
constexpr bool EXPIRY_ON{MEMPOOL_EXPIRY_ON != 0};
constexpr bool TRACK_REASONS{MEMPOOL_TRACK_REASONS != 0};
static_assert(MEMPOOL_FEE_MODE != 0);
static_assert(MEMPOOL_MAX_POOL == 0);

struct MTx {
    bool nonfinal{false};
    std::vector<std::string> ins;
    std::vector<std::string> outs;
    int64_t fee{0};
    int64_t size{1};
    uint32_t ver{2};
    uint32_t seq{0xfffffffd};
    CTransactionRef tx;
};

struct MBlk {
    int par{-1};
    std::vector<int> txs;
};

struct Fx : public TestChain100Setup {
    std::vector<CTransactionRef> segwit_utxos;
    explicit Fx(const TestOpts& o) : TestChain100Setup{ChainType::REGTEST, o}
    {
        CScript ws = CScript() << OP_DROP << OP_TRUE;
        CScript spk = GetScriptForDestination(WitnessV0ScriptHash(ws));
        for (size_t i = 0; i < 7; ++i) {
            CBlock b = CreateAndProcessBlock({}, spk, false);
            m_clock += std::chrono::seconds{1};
            segwit_utxos.push_back(b.vtx[0]);
        }
        mineBlocks(98);
    }
};

struct ObsState {
    std::vector<int> chain;
    std::vector<int> mp;
    std::vector<std::pair<int, int>> anc;
    std::vector<std::vector<int>> cl;
    std::vector<std::pair<int, int64_t>> dl;
    std::vector<std::pair<int, int64_t>> gf;
    std::vector<std::tuple<int, int64_t, int64_t>> chk;
    std::vector<int> acc;
    int64_t mf{0};
    int fblk{0};
    bool gap{false};
    int rt{0};
    bool rinv{false};
    bool wtxid_ok{true};
    std::vector<std::pair<int, std::string>> rem;

    auto operator<=>(const ObsState&) const = default;
    bool operator==(const ObsState& o) const = default;
};

struct RemListener final : public CValidationInterface {
    std::mutex mu;
    const std::map<Txid, int>* id_of{nullptr};
    std::vector<std::pair<int, std::string>> removed;
    bool active{false};

    void Clear()
    {
        std::lock_guard l(mu);
        removed.clear();
    }

    std::vector<std::pair<int, std::string>> Take()
    {
        std::lock_guard l(mu);
        auto out = removed;
        std::sort(out.begin(), out.end());
        return out;
    }

    void TransactionRemovedFromMempool(const CTransactionRef& tx, MemPoolRemovalReason reason, uint64_t) override
    {
        std::lock_guard l(mu);
        if (!active || !id_of) return;
        auto it = id_of->find(tx->GetHash());
        if (it == id_of->end()) return;
        std::string r;
        switch (reason) {
            case MemPoolRemovalReason::EXPIRY: r = "EXPIRY"; break;
            case MemPoolRemovalReason::SIZELIMIT: r = "SIZELIMIT"; break;
            case MemPoolRemovalReason::REORG: r = "REORG"; break;
            case MemPoolRemovalReason::BLOCK: r = "BLOCK"; break;
            case MemPoolRemovalReason::CONFLICT: r = "CONFLICT"; break;
            case MemPoolRemovalReason::REPLACED: r = "REPLACED"; break;
        }
        removed.emplace_back(it->second, std::move(r));
    }

    void MempoolTransactionsRemovedForBlock(const std::shared_ptr<const CBlock>&, const std::vector<RemovedMempoolTransactionInfo>& txs, unsigned int) override
    {
        std::lock_guard l(mu);
        if (!active || !id_of) return;
        for (const auto& info : txs) {
            auto it = id_of->find(info.info.m_tx->GetHash());
            if (it != id_of->end()) removed.emplace_back(it->second, "BLOCK");
        }
    }
};

struct PoolAcc : CTxMemPool {
    bool Fblk() const { LOCK(cs); return blockSinceLastRollingFeeBump; }
};

struct Harness {
    std::map<int, MTx> txs;
    std::map<int, MBlk> blks;
    std::set<std::string> dust;
    std::string relay{MEMPOOL_RELAY_STR};
    std::string incr{MEMPOOL_INCR_STR};
    std::string mut{"none"};
    CAmount unit{KFEE};
    std::unique_ptr<Fx> fx;
    std::map<uint256, int> carrier_of;
    std::set<uint256> pad_blocks;
    std::map<int, uint256> carrier;
    std::vector<uint256> built;
    uint256 base_hash;
    int base_height{0};
    std::map<Txid, int> id_of;
    std::vector<int64_t> rank;
    uint32_t tag{0};
    size_t total_built{0};
    int64_t mock_time{1700000000};
    int64_t tx_seq{0};
    bool pkg_wtxid_ok{true};
    uint64_t pkg_checks{0};
    uint64_t eph_reject_hits{0};
    uint64_t eph_accept_hits{0};
    uint64_t eph_single_reject_hits{0};

    std::mutex gm;
    std::condition_variable gcv;
    int gap_reached{-1};
    int gap_release{-1};
    bool plug_started{false};
    bool inv_done{false};
    std::vector<const CBlockIndex*> gap_tips;
    int gap_cur{-1};
    int gap_target{0};
    std::thread helper;
    std::shared_ptr<RemListener> rem_listener;

    Harness()
    {
        mut = tlac_common::env_str("MEMPOOL_LINK_MUT", "none");
        mempool_load_cfg(txs, blks, dust);
        Recreate();
    }

    ~Harness()
    {
        Drain();
        if (rem_listener && fx && fx->m_node.validation_signals) {
            fx->m_node.validation_signals->UnregisterSharedValidationInterface(rem_listener);
        }
        rem_listener.reset();
        fx.reset();
    }

    ChainstateManager& CM() { return *fx->m_node.chainman; }
    Chainstate& CS() { return CM().ActiveChainstate(); }
    CTxMemPool& Pool() { return *fx->m_node.mempool; }

    void Drain()
    {
        if (gap_cur < 0) return;
        {
            std::unique_lock l(gm);
            gap_release = 1 << 30;
        }
        gcv.notify_all();
        {
            std::unique_lock l(gm);
            if (!gcv.wait_for(l, std::chrono::seconds(60), [&] { return inv_done; })) std::abort();
        }
        helper.join();
        gap_cur = -1;
        gap_target = 0;
    }

    std::pair<int, uint32_t> Producer(const std::string& name)
    {
        int t = std::stoi(name.substr(1));
        const auto& outs = txs.at(t).outs;
        for (uint32_t i = 0; i < outs.size(); ++i) {
            if (outs[i] == name) return {t, i};
        }
        std::abort();
    }

    CMutableTransaction FeeShape(int id, std::map<int, CTransactionRef>& done, size_t pad, size_t item)
    {
        MTx& m = txs.at(id);
        CScript ws = CScript() << OP_DROP << OP_TRUE;
        CScript spk = GetScriptForDestination(WitnessV0ScriptHash(ws));
        CMutableTransaction mtx;
        mtx.version = m.ver;
        bool has_imm_cb = std::find(m.ins.begin(), m.ins.end(), "g7") != m.ins.end();
        mtx.nLockTime = (m.nonfinal && m.seq == 0xfffffffdU && !has_imm_cb) ? base_height + 1 : 0;
        CAmount in_val = 0;
        bool first = true;
        for (const auto& in : m.ins) {
            CTxIn txin;
            txin.nSequence = m.seq;
            if (in[0] == 'g') {
                const CTransactionRef& utxo = fx->segwit_utxos.at(std::stoi(in.substr(1)) - 1);
                txin.prevout = COutPoint(utxo->GetHash(), 0);
                in_val += utxo->vout[0].nValue;
            } else {
                auto [pt, pi] = Producer(in);
                CTransactionRef parent = BuildFeeTx(pt, done);
                txin.prevout = COutPoint(parent->GetHash(), pi);
                in_val += parent->vout[pi].nValue;
            }
            std::vector<unsigned char> it(first ? item : 1, 0x01);
            first = false;
            txin.scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{it, std::vector<unsigned char>(ws.begin(), ws.end())}};
            mtx.vin.push_back(txin);
        }
        CAmount rest = in_val - m.fee * KFEE;
        size_t main_out = mtx.vout.size();
        for (const auto& o : m.outs) {
            CAmount v = dust.contains(o) ? 0 : (o[0] == 'o' ? 0 : 100000);
            if (o[0] == 'o') main_out = mtx.vout.size();
            mtx.vout.emplace_back(v, spk);
            rest -= v;
        }
        mtx.vout[main_out].nValue = rest;
        size_t rem_pad = pad;
        while (rem_pad > 4000) {
            mtx.vout.emplace_back(0, CScript() << OP_RETURN << std::vector<unsigned char>(4000, 0x06));
            rem_pad -= 4000;
        }
        mtx.vout.emplace_back(0, CScript() << OP_RETURN << std::vector<unsigned char>(rem_pad, 0x06));
        return mtx;
    }

    CTransactionRef BuildFeeTx(int id, std::map<int, CTransactionRef>& done)
    {
        if (done.count(id)) return done[id];
        MTx& m = txs.at(id);
        const int64_t target = 4 * VSIZE * m.size;
        size_t pad = 1, item = 1;
        for (int round = 0; round < 64; ++round) {
            CMutableTransaction mtx = FeeShape(id, done, pad, item);
            int64_t w = GetTransactionWeight(CTransaction(mtx));
            if (w == target) {
                CTransactionRef tx = MakeTransactionRef(mtx);
                if (!tx->HasWitness() || tx->GetWitnessHash() == Wtxid::FromUint256(tx->GetHash().ToUint256())) std::abort();
                done[id] = tx;
                return tx;
            }
            int64_t d = target - w;
            int64_t r = ((d % 4) + 4) % 4;
            if (item + r > 80) r -= 4;
            if ((int64_t)item + r < 1) r += 4;
            item += r;
            d -= r;
            if ((int64_t)pad + d / 4 < 1) std::abort();
            pad += d / 4;
        }
        std::abort();
    }

    void Recreate()
    {
        Drain();
        if (rem_listener && fx && fx->m_node.validation_signals) {
            fx->m_node.validation_signals->UnregisterSharedValidationInterface(rem_listener);
        }
        rem_listener.reset();
        fx.reset();
        TestOpts o;
        o.setup_net = false;
        std::string lc = "-limitclustercount=" + std::to_string(MAX_CLUSTER);
        std::vector<std::string> keep{lc, "-nodebuglogfile"};
        keep.push_back("-minrelaytxfee=" + relay);
        keep.push_back("-incrementalrelayfee=" + (mut == "noincr" ? std::string{"0"} : incr));
        if (DECAY_MODE || EXPIRY_ON) keep.push_back("-mempoolexpiry=87600");
        static std::vector<std::string> storage;
        storage = keep;
        for (const auto& s : storage) o.extra_args.push_back(s.c_str());
        fx = std::make_unique<Fx>(o);
        if (TRACK_REASONS) {
            rem_listener = std::make_shared<RemListener>();
            rem_listener->id_of = &id_of;
            fx->m_node.validation_signals->RegisterSharedValidationInterface(rem_listener);
        }
        carrier_of.clear();
        pad_blocks.clear();
        carrier.clear();
        built.clear();
        id_of.clear();
        total_built = 0;
        mock_time = 1700000000;
        tx_seq = 0;
        pkg_wtxid_ok = true;
        SetMockTime(std::chrono::seconds{mock_time});
        {
            LOCK(cs_main);
            base_hash = CM().ActiveChain().Tip()->GetBlockHash();
            base_height = CM().ActiveChain().Height();
        }
        carrier[0] = base_hash;
        carrier_of[base_hash] = 0;
        std::map<int, CTransactionRef> done;
        for (auto& [id, m] : txs) {
            m.tx = BuildFeeTx(id, done);
            id_of[m.tx->GetHash()] = id;
        }
        rank.assign(N_TXS + 1, 0);
        for (const auto& [t, m] : txs) {
            int64_t r = 1;
            for (const auto& [u, n] : txs) {
                if (n.tx->GetHash() < m.tx->GetHash()) ++r;
            }
            rank[t] = r;
        }
        static size_t cached_limit{0};
        if (MAX_BYTES > 0 && mut != "notrimbytes" && cached_limit > 0) {
            const_cast<CTxMemPool::Options&>(Pool().m_opts).max_size_bytes = cached_limit;
        } else if (MAX_BYTES > 0 && mut != "notrimbytes") {
            size_t max_fit = 0, min_over = SIZE_MAX;
            auto& limit = const_cast<CTxMemPool::Options&>(Pool().m_opts).max_size_bytes;
            std::vector<int> tips{0};
            for (const auto& [b, _] : blks) {
                if (b != 0) tips.push_back(b);
            }
            auto on_tip = [&](int b, auto&& body) {
                for (int x : Path(b)) {
                    if (x != 0) DoConnect(x);
                }
                body();
                CalClear();
                if (b != 0) Reset();
            };
            std::map<int, std::vector<int>> fit_masks;
            for (int b : tips) {
                on_tip(b, [&] {
                    fit_masks[b].push_back(0);
                    for (int mask = 1; mask < (1 << N_TXS); ++mask) {
                        if (CalAccept(mask)) {
                            const size_t u = WITH_LOCK(Pool().cs, return Pool().DynamicMemoryUsage());
                            if (MaskBytes(PoolMask()) <= MAX_BYTES) {
                                max_fit = std::max(max_fit, u);
                                fit_masks[b].push_back(mask);
                            } else {
                                min_over = std::min(min_over, u);
                            }
                        }
                        CalClear();
                    }
                });
            }
            if (max_fit >= min_over) std::abort();
            for (int b : tips) {
                on_tip(b, [&] {
                    for (int mask : fit_masks[b]) {
                        for (int x = 1; x <= N_TXS; ++x) {
                            for (int y = 0; y <= N_TXS; ++y) {
                                if (y != 0 && !Spends(x, y)) continue;
                                limit = SIZE_MAX;
                                if (!CalAccept(mask)) std::abort();
                                limit = min_over - 1;
                                {
                                    LOCK(cs_main);
                                    if (y == 0) {
                                        (void)CM().ProcessTransaction(txs.at(x).tx);
                                    } else {
                                        Package pk{txs.at(x).tx, txs.at(y).tx};
                                        (void)ProcessNewPackage(CS(), Pool(), pk, false, std::nullopt);
                                    }
                                }
                                if (MaskBytes(PoolMask()) <= MAX_BYTES) {
                                    max_fit = std::max(max_fit, WITH_LOCK(Pool().cs, return Pool().DynamicMemoryUsage()));
                                }
                                limit = SIZE_MAX;
                                CalClear();
                            }
                        }
                    }
                });
            }
            if (max_fit >= min_over) std::abort();
            cached_limit = max_fit;
            const_cast<CTxMemPool::Options&>(Pool().m_opts).max_size_bytes = cached_limit;
        }
    }

    int PoolMask()
    {
        LOCK(Pool().cs);
        int mask = 0;
        for (const auto& [t, m] : txs) {
            if (Pool().exists(m.tx->GetHash())) mask |= 1 << (t - 1);
        }
        return mask;
    }

    int64_t MaskBytes(int mask) const
    {
        int64_t s = 0;
        for (const auto& [t, m] : txs) {
            if (mask & (1 << (t - 1))) s += m.size;
        }
        return s;
    }

    bool Spends(int a, int b) const
    {
        for (const auto& o : txs.at(a).outs) {
            for (const auto& in : txs.at(b).ins) {
                if (in == o) return true;
            }
        }
        return false;
    }

    bool CalAccept(int mask)
    {
        bool ok = true;
        std::vector<int> sub;
        for (int i = 0; i < N_TXS; ++i) {
            if (mask & (1 << i)) sub.push_back(i + 1);
        }
        for (int t : sub) {
            Prio(t, HBASE);
            if (!ok) continue;
            LOCK(cs_main);
            auto r = AcceptToMemoryPool(CS(), txs.at(t).tx, GetTime(), false, false);
            if (r.m_result_type != MempoolAcceptResult::ResultType::VALID) ok = false;
        }
        for (int t : sub) Prio(t, -HBASE);
        return ok;
    }

    void CalClear()
    {
        LOCK2(cs_main, Pool().cs);
        for (const auto& [_, m] : txs) {
            if (Pool().exists(m.tx->GetHash())) {
                Pool().removeRecursive(*m.tx, MemPoolRemovalReason::REPLACED);
            }
            Pool().ClearPrioritisation(m.tx->GetHash());
        }
    }

    void Reset()
    {
        Drain();
        if (total_built >= 64) {
            Recreate();
            return;
        }
        for (const uint256& h : built) {
            CBlockIndex* idx = nullptr;
            {
                LOCK(cs_main);
                idx = CM().m_blockman.LookupBlockIndex(h);
                if (!idx || (idx->nStatus & BLOCK_FAILED_VALID)) continue;
            }
            BlockValidationState st;
            CS().InvalidateBlock(st, idx);
        }
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        built.clear();
        pad_blocks.clear();
        carrier.clear();
        carrier_of.clear();
        tx_seq = 0;
        pkg_wtxid_ok = true;
        carrier[0] = base_hash;
        carrier_of[base_hash] = 0;
        {
            LOCK2(cs_main, Pool().cs);
            for (const auto& [_, m] : txs) {
                if (Pool().exists(m.tx->GetHash())) {
                    Pool().removeRecursive(*m.tx, MemPoolRemovalReason::REPLACED);
                }
                Pool().ClearPrioritisation(m.tx->GetHash());
            }
            if (CM().ActiveChain().Tip()->GetBlockHash() != base_hash) std::abort();
        }
        if (Pool().GetMinFee().GetFeePerK() > 0) {
            {
                LOCK(Pool().cs);
                Pool().removeForBlock({});
            }
            mock_time += 30 * 24 * 3600;
            SetMockTime(std::chrono::seconds{mock_time});
            if (Pool().GetMinFee().GetFeePerK() != 0) {
                Recreate();
            }
        }
        if (TRACK_REASONS && rem_listener) {
            fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            rem_listener->Clear();
        }
    }

    const CBlockIndex* Index(const uint256& h)
    {
        LOCK(cs_main);
        return CM().m_blockman.LookupBlockIndex(h);
    }

    uint256 MakeBlock(const uint256& prev_hash, const std::vector<int>& tx_ids, int model_id, bool activate = true)
    {
        const CBlockIndex* prev = Index(prev_hash);
        if (!prev) std::abort();
        CBlock b;
        b.nVersion = 0x20000000;
        b.hashPrevBlock = prev_hash;
        b.nTime = prev->GetBlockTime() + 1;
        b.nBits = prev->nBits;
        b.nNonce = 0;
        CMutableTransaction cb;
        cb.version = 2;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << (prev->nHeight + 1) << CScriptNum(++tag);
        cb.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{std::vector<unsigned char>(32, 0)}};
        cb.vout.emplace_back(COIN, CScript() << OP_TRUE);
        b.vtx.push_back(MakeTransactionRef(cb));
        for (int t : tx_ids) b.vtx.push_back(txs.at(t).tx);
        uint256 wroot = BlockWitnessMerkleRoot(b);
        std::vector<unsigned char> reserved(32, 0);
        uint256 commit = (HashWriter{} << wroot << std::span<const unsigned char>{reserved}).GetHash();
        CScript cs;
        std::vector<unsigned char> data{0xaa, 0x21, 0xa9, 0xed};
        data.insert(data.end(), commit.begin(), commit.end());
        cs << OP_RETURN << data;
        cb.vout.emplace_back(0, cs);
        b.vtx[0] = MakeTransactionRef(cb);
        b.hashMerkleRoot = BlockMerkleRoot(b);
        while (!CheckProofOfWork(b.GetHash(), b.nBits, Params().GetConsensus())) ++b.nNonce;
        bool newb = false;
        if (activate) {
            if (!CM().ProcessNewBlock(std::make_shared<const CBlock>(b), true, true, &newb)) std::abort();
        } else {
            LOCK(cs_main);
            BlockValidationState st;
            if (!CM().AcceptBlock(std::make_shared<const CBlock>(b), st, nullptr, true, nullptr, &newb, true)) std::abort();
        }
        uint256 h = b.GetHash();
        built.push_back(h);
        ++total_built;
        if (model_id >= 0) {
            carrier[model_id] = h;
            carrier_of[h] = model_id;
        } else {
            pad_blocks.insert(h);
        }
        return h;
    }

    void Retire()
    {
        for (const uint256& h : built) {
            CBlockIndex* idx = nullptr;
            {
                LOCK(cs_main);
                idx = CM().m_blockman.LookupBlockIndex(h);
                if (!idx || CM().ActiveChain().Contains(*idx) || (idx->nStatus & BLOCK_FAILED_VALID)) continue;
            }
            BlockValidationState st;
            CS().InvalidateBlock(st, idx);
        }
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    }

    std::vector<int> ModelChain()
    {
        LOCK(cs_main);
        std::vector<int> c;
        const CChain& ch = CM().ActiveChain();
        for (int h = base_height; h <= ch.Height(); ++h) {
            uint256 hash = ch[h]->GetBlockHash();
            if (pad_blocks.count(hash)) continue;
            auto it = carrier_of.find(hash);
            c.push_back(it == carrier_of.end() ? -1 : it->second);
        }
        return c;
    }

    int Tip() { return ModelChain().back(); }

    void Prio(int t, CAmount d)
    {
        Pool().PrioritiseTransaction(txs.at(t).tx->GetHash(), d);
    }

    void BeginReasonCapture()
    {
        if (!TRACK_REASONS || !rem_listener) return;
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        rem_listener->Clear();
        std::lock_guard l(rem_listener->mu);
        rem_listener->active = true;
    }

    void EndReasonCapture()
    {
        if (!TRACK_REASONS || !rem_listener) return;
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        std::lock_guard l(rem_listener->mu);
        rem_listener->active = false;
    }

    void EnterTime()
    {
        if (!EXPIRY_ON) return;
        ++tx_seq;
        SetMockTime(std::chrono::seconds{mock_time - 3600 + tx_seq});
    }

    void LeaveTime()
    {
        if (EXPIRY_ON) SetMockTime(std::chrono::seconds{mock_time});
    }

    bool HasDust(int id) const
    {
        for (const auto& o : txs.at(id).outs) {
            if (dust.contains(o)) return true;
        }
        return false;
    }

    bool SpendsAllDust(int a, int b) const
    {
        const auto& bins = txs.at(b).ins;
        for (const auto& o : txs.at(a).outs) {
            if (!dust.contains(o)) continue;
            if (std::find(bins.begin(), bins.end(), o) == bins.end()) return false;
        }
        return true;
    }

    void InspectPkgResult(const std::vector<int>& ids, const Package& p, const PackageMempoolAcceptResult& res, bool expect_child_truc_blame)
    {
        ++pkg_checks;
        if (res.m_tx_results.size() != p.size()) {
            std::fprintf(stderr, "mempool pkg m_tx_results size=%zu expected=%zu\n", res.m_tx_results.size(), p.size());
            pkg_wtxid_ok = false;
            return;
        }
        std::set<Wtxid> real_wtxids;
        std::set<Wtxid> fake_wtxids;
        for (const auto& tx : p) {
            const Wtxid wtxid = tx->GetWitnessHash();
            const Wtxid fake_wtxid = Wtxid::FromUint256(tx->GetHash().ToUint256());
            real_wtxids.insert(wtxid);
            fake_wtxids.insert(fake_wtxid);
            if (!tx->HasWitness() || wtxid == fake_wtxid) {
                std::fprintf(stderr, "mempool pkg non-segwit txid==wtxid\n");
                pkg_wtxid_ok = false;
                return;
            }
            if (!res.m_tx_results.contains(wtxid)) {
                std::fprintf(stderr, "mempool pkg m_tx_results missing wtxid %s\n", wtxid.ToString().c_str());
                pkg_wtxid_ok = false;
                return;
            }
            if (res.m_tx_results.contains(fake_wtxid)) {
                std::fprintf(stderr, "mempool pkg m_tx_results keyed by txid %s\n", fake_wtxid.ToString().c_str());
                pkg_wtxid_ok = false;
                return;
            }
            const auto& txres = res.m_tx_results.at(wtxid);
            bool in_pool_w = false;
            bool in_pool_t = false;
            {
                LOCK(Pool().cs);
                in_pool_w = Pool().exists(wtxid);
                in_pool_t = Pool().exists(tx->GetHash());
            }
            if (in_pool_w != in_pool_t) {
                std::fprintf(stderr, "mempool pkg pool wtxid/txid mismatch\n");
                pkg_wtxid_ok = false;
                return;
            }
            const bool res_in_pool = (txres.m_result_type == MempoolAcceptResult::ResultType::VALID ||
                                      txres.m_result_type == MempoolAcceptResult::ResultType::MEMPOOL_ENTRY);
            if (in_pool_w != res_in_pool) {
                std::fprintf(stderr, "mempool pkg result type vs pool mismatch\n");
                pkg_wtxid_ok = false;
                return;
            }
            if (res.m_state.IsValid() && !res_in_pool) {
                std::fprintf(stderr, "mempool pkg valid state with rejected tx\n");
                pkg_wtxid_ok = false;
                return;
            }
        }
        for (const auto& [w, txres] : res.m_tx_results) {
            if (!real_wtxids.contains(w) || fake_wtxids.contains(w)) {
                std::fprintf(stderr, "mempool pkg unexpected m_tx_results key %s\n", w.ToString().c_str());
                pkg_wtxid_ok = false;
                return;
            }
            if (txres.m_wtxids_fee_calculations) {
                for (const Wtxid& fw : *txres.m_wtxids_fee_calculations) {
                    if (!real_wtxids.contains(fw) || fake_wtxids.contains(fw)) {
                        std::fprintf(stderr, "mempool pkg fee calc wtxid mismatch %s\n", fw.ToString().c_str());
                        pkg_wtxid_ok = false;
                        return;
                    }
                }
            }
        }
        const Wtxid child_wtxid = p.back()->GetWitnessHash();
        const auto& child_res = res.m_tx_results.at(child_wtxid);
        if (res.m_state.IsInvalid() && res.m_state.GetRejectReason() == "unspent-dust") {
            if (child_res.m_result_type != MempoolAcceptResult::ResultType::INVALID ||
                child_res.m_state.GetRejectReason() != "missing-ephemeral-spends") {
                std::fprintf(stderr, "mempool pkg unspent-dust child wtxid lookup failed: reason=%s\n",
                             child_res.m_state.GetRejectReason().c_str());
                pkg_wtxid_ok = false;
                return;
            }
            ++eph_reject_hits;
        }
        if (expect_child_truc_blame && res.m_state.IsInvalid() && res.m_state.GetRejectReason() == "TRUC-violation") {
            if (res.m_state.GetDebugMessage().find(p.back()->GetHash().ToString()) == std::string::npos) {
                std::fprintf(stderr, "mempool pkg truc blame mismatch: %s\n", res.m_state.GetDebugMessage().c_str());
                pkg_wtxid_ok = false;
                return;
            }
        }
        if (res.m_state.IsValid()) {
            for (size_t i = 0; i + 1 < ids.size(); ++i) {
                if (HasDust(ids[i])) {
                    if (!SpendsAllDust(ids[i], ids.back())) {
                        std::fprintf(stderr, "mempool pkg accepted unspent dust\n");
                        pkg_wtxid_ok = false;
                        return;
                    }
                    ++eph_accept_hits;
                }
            }
        }
    }

    void DoAtmp(int t)
    {
        EnterTime();
        const auto& tx = txs.at(t).tx;
        const Wtxid wtxid = tx->GetWitnessHash();
        const Wtxid fake_wtxid = Wtxid::FromUint256(tx->GetHash().ToUint256());
        bool expect_sib_evict = false;
        if (txs.at(t).ver == 3 && txs.at(t).size * VSIZE <= 1000) {
            LOCK(Pool().cs);
            if (!Pool().exists(tx->GetHash())) {
                bool has_direct_conflict = false;
                std::set<const CTxMemPoolEntry*> mp_pars;
                for (const auto& txin : tx->vin) {
                    if (Pool().GetConflictTx(txin.prevout) != nullptr) has_direct_conflict = true;
                    if (const auto* pe = Pool().GetEntry(txin.prevout.hash)) mp_pars.insert(pe);
                }
                if (!has_direct_conflict && mp_pars.size() == 1) {
                    const CTxMemPoolEntry* pe = *mp_pars.begin();
                    if (pe->GetTx().version == 3 && Pool().GetAncestorCount(*pe) == 1 && Pool().GetDescendantCount(*pe) == 2) {
                        CTxMemPool::setEntries desc;
                        auto pit = Pool().CalculateDescendants(*pe, desc);
                        desc.erase(pit);
                        if (desc.size() == 1 && Pool().GetAncestorCount(**desc.begin()) == 2) {
                            expect_sib_evict = true;
                        }
                    }
                }
            }
        }
        BeginReasonCapture();
        MempoolAcceptResult res = [&] {
            LOCK(cs_main);
            return CM().ProcessTransaction(tx);
        }();
        EndReasonCapture();
        LeaveTime();
        if (!tx->HasWitness() || wtxid == fake_wtxid) {
            pkg_wtxid_ok = false;
            return;
        }
        if (res.m_wtxids_fee_calculations) {
            bool has_w = false;
            for (const Wtxid& w : *res.m_wtxids_fee_calculations) {
                if (w == wtxid) has_w = true;
                if (w == fake_wtxid) pkg_wtxid_ok = false;
            }
            if (!has_w) pkg_wtxid_ok = false;
        }
        if (expect_sib_evict && res.m_result_type == MempoolAcceptResult::ResultType::INVALID) {
            const std::string& reason = res.m_state.GetRejectReason();
            if ((reason.starts_with("insufficient fee") || reason.starts_with("too many potential replacements")) &&
                reason.find("(including sibling eviction)") == std::string::npos) {
                std::fprintf(stderr, "mempool sibling eviction reason mismatch: %s\n", reason.c_str());
                pkg_wtxid_ok = false;
            }
        }
        if (res.m_result_type == MempoolAcceptResult::ResultType::INVALID &&
            res.m_state.GetRejectReason() == "missing-ephemeral-spends") {
            ++eph_single_reject_hits;
        }
    }

    void DoPkgVec(const std::vector<int>& ids)
    {
        EnterTime();
        Package p;
        p.reserve(ids.size());
        for (int id : ids) p.push_back(txs.at(id).tx);
        bool expect_child_truc_blame = false;
        if (ids.size() == 2 && txs.at(ids[0]).ver == 3 && txs.at(ids[1]).ver == 3 &&
            txs.at(ids[0]).fee == 0 && txs.at(ids[0]).size * VSIZE <= 1000 && Spends(ids[0], ids[1])) {
            LOCK(Pool().cs);
            if (!Pool().exists(p[0]->GetHash()) && !Pool().exists(p[1]->GetHash())) {
                std::set<const CTxMemPoolEntry*> p0_pars;
                std::set<const CTxMemPoolEntry*> c_pars;
                for (const auto& txin : p[0]->vin) {
                    if (const auto* pe = Pool().GetEntry(txin.prevout.hash)) p0_pars.insert(pe);
                }
                for (const auto& txin : p[1]->vin) {
                    if (const auto* pe = Pool().GetEntry(txin.prevout.hash)) c_pars.insert(pe);
                }
                if (p0_pars.size() == 1 && c_pars.empty()) {
                    const CTxMemPoolEntry* pe = *p0_pars.begin();
                    if (pe->GetTx().version == 3 && Pool().GetAncestorCount(*pe) == 1 && Pool().GetDescendantCount(*pe) == 1) {
                        expect_child_truc_blame = true;
                    }
                }
            }
        }
        BeginReasonCapture();
        PackageMempoolAcceptResult res = [&] {
            LOCK(cs_main);
            return ProcessNewPackage(CS(), Pool(), p, false, std::nullopt);
        }();
        EndReasonCapture();
        LeaveTime();
        InspectPkgResult(ids, p, res, expect_child_truc_blame);
    }

    void DoPkg(int a, int b)
    {
        DoPkgVec({a, b});
    }

    void DoConnect(int b)
    {
        Retire();
        uint256 tip_hash;
        {
            LOCK(cs_main);
            tip_hash = CM().ActiveChain().Tip()->GetBlockHash();
        }
        BeginReasonCapture();
        MakeBlock(tip_hash, blks.at(b).txs, b);
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        if (Tip() != b) std::abort();
        EndReasonCapture();
    }

    std::vector<int> Path(int b)
    {
        std::vector<int> p;
        for (int x = b; x != -1; x = (x == 0 ? -1 : blks.at(x).par)) p.insert(p.begin(), x);
        return p;
    }

    void DoReorgAbc(int b)
    {
        Retire();
        std::vector<int> mc = ModelChain();
        std::vector<int> pb = Path(b);
        size_t f = 0;
        while (f + 1 < mc.size() && f + 1 < pb.size() && mc[f + 1] == pb[f + 1]) ++f;
        int fork = pb[f];
        std::vector<int> todo(pb.begin() + f + 1, pb.end());
        int w = 0, fh = 0;
        {
            LOCK(cs_main);
            w = CM().ActiveChain().Height();
            fh = CM().m_blockman.LookupBlockIndex(carrier.at(fork))->nHeight;
        }
        int n = static_cast<int>(todo.size());
        uint256 prev = carrier.at(fork);
        int npads = std::max(0, w + 1 - (fh + n));
        for (int i = 0; i < n; ++i) {
            if (i == n - 1) {
                for (int k = 0; k < npads; ++k) prev = MakeBlock(prev, {}, -1, false);
            }
            prev = MakeBlock(prev, blks.at(todo[i]).txs, todo[i], false);
        }
        BlockValidationState st;
        if (!CS().ActivateBestChain(st)) std::abort();
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        if (Tip() != b) std::abort();
    }

    void Plug(int k)
    {
        auto& sig = *fx->m_node.validation_signals;
        sig.CallFunctionInValidationInterfaceQueue([this, k] {
            {
                std::unique_lock l(gm);
                plug_started = true;
            }
            gcv.notify_all();
            auto start = std::chrono::steady_clock::now();
            while (true) {
                const CBlockIndex* tip = nullptr;
                {
                    LOCK(cs_main);
                    tip = CM().ActiveChain().Tip();
                }
                if (tip == gap_tips[k]) break;
                if (std::chrono::steady_clock::now() - start > std::chrono::seconds(30)) std::abort();
                std::this_thread::sleep_for(std::chrono::microseconds(200));
            }
            std::unique_lock l(gm);
            gap_reached = k;
            gcv.notify_all();
            gcv.wait(l, [&] { return gap_release >= k; });
        });
        for (int i = 0; i < 10; ++i) sig.CallFunctionInValidationInterfaceQueue([] {});
    }

    void WaitGapOrDone(int k)
    {
        std::unique_lock l(gm);
        if (!gcv.wait_for(l, std::chrono::seconds(60), [&] { return gap_reached >= k || inv_done; })) std::abort();
        if (inv_done) {
            l.unlock();
            helper.join();
            gap_cur = -1;
            gap_target = 0;
        } else {
            gap_cur = k;
        }
    }

    void DoReorgInv(int b, bool add_to_mempool = true)
    {
        if (!add_to_mempool) {
            uint256 tip_hash;
            {
                LOCK(cs_main);
                tip_hash = CM().ActiveChain().Tip()->GetBlockHash();
            }
            for (int k = 0; k < 10; ++k) tip_hash = MakeBlock(tip_hash, {}, -1, true);
            fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        gap_target = b;
        std::vector<int> mc = ModelChain();
        std::vector<int> above;
        size_t i = 0;
        while (mc[i] != b) ++i;
        for (size_t j = mc.size() - 1; j > i; --j) above.push_back(mc[j]);
        CBlockIndex* target = nullptr;
        {
            LOCK(cs_main);
            const CBlockIndex* cb = CM().m_blockman.LookupBlockIndex(carrier.at(b));
            target = CM().ActiveChain()[cb->nHeight + 1];
            gap_tips.clear();
            for (size_t j = 0; j + 1 < above.size(); ++j) {
                gap_tips.push_back(CM().m_blockman.LookupBlockIndex(carrier.at(above[j]))->pprev);
            }
        }
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            std::unique_lock l(gm);
            gap_reached = -1;
            gap_release = -1;
            plug_started = false;
            inv_done = false;
        }
        if (!gap_tips.empty()) {
            Plug(0);
            std::unique_lock l(gm);
            if (!gcv.wait_for(l, std::chrono::seconds(30), [&] { return plug_started; })) std::abort();
        }
        helper = std::thread([this, target] {
            BlockValidationState st;
            CS().InvalidateBlock(st, target);
            std::unique_lock l(gm);
            inv_done = true;
            gcv.notify_all();
        });
        WaitGapOrDone(0);
        if (gap_cur < 0) fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    }

    void DoResume()
    {
        if (gap_cur < 0) std::abort();
        int k = gap_cur;
        if (k + 1 < static_cast<int>(gap_tips.size())) Plug(k + 1);
        {
            std::unique_lock l(gm);
            gap_release = k;
        }
        gcv.notify_all();
        WaitGapOrDone(k + 1);
        if (gap_cur < 0) fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    }

    void DoPrio(int t, int64_t d)
    {
        if (mut != "noprio") Prio(t, d * unit);
    }

    void DoDecay()
    {
        if (mut == "nodecay") return;
        mock_time += 7 * 24 * 3600;
        SetMockTime(std::chrono::seconds{mock_time});
        (void)Pool().GetMinFee();
        if (TRACK_REASONS && rem_listener) rem_listener->Clear();
    }

    void DoExpire()
    {
        BeginReasonCapture();
        {
            LOCK2(cs_main, Pool().cs);
            std::optional<std::chrono::seconds> oldest;
            for (const auto& r : Pool().entryAll()) {
                auto t = r.get().GetTime();
                if (!oldest || t < *oldest) oldest = t;
            }
            if (oldest) {
                Pool().Expire(*oldest + std::chrono::seconds{1});
            }
        }
        EndReasonCapture();
    }

    std::vector<int> Probe()
    {
        std::vector<int> acc;
        for (auto& [t, m] : txs) {
            bool in = false;
            {
                LOCK(Pool().cs);
                in = Pool().exists(m.tx->GetHash());
            }
            CAmount d = HBASE;
            if (!in) Prio(t, d);
            bool ok = false;
            {
                LOCK(cs_main);
                ok = AcceptToMemoryPool(CS(), m.tx, GetTime(), false, true).m_result_type == MempoolAcceptResult::ResultType::VALID;
            }
            if (!in) Prio(t, -d);
            if (ok) acc.push_back(t);
        }
        std::sort(acc.begin(), acc.end());
        return acc;
    }

    ObsState Observe()
    {
        ObsState o;
        o.chain = ModelChain();
        std::set<std::vector<int>> clusters;
        {
            LOCK2(cs_main, Pool().cs);
            Pool().check(CS().CoinsTip(), CM().ActiveChain().Height() + 1);
            std::map<int, const CTxMemPoolEntry*> ents;
            for (const auto& r : Pool().entryAll()) {
                const CTxMemPoolEntry& e = r.get();
                auto it = id_of.find(e.GetTx().GetHash());
                if (it == id_of.end()) std::abort();
                ents[it->second] = &e;
            }
            for (const auto& [t, e] : ents) {
                o.mp.push_back(t);
                std::set<int> a;
                for (const auto& x : Pool().CalculateMemPoolAncestors(*e)) a.insert(id_of.at(x->GetTx().GetHash()));
                for (int x : a) o.anc.emplace_back(x, t);
                std::set<int> c;
                for (const auto* x : Pool().GetCluster(e->GetTx().GetHash())) c.insert(id_of.at(x->GetTx().GetHash()));
                clusters.emplace(c.begin(), c.end());
                CAmount g = e->GetModifiedFee() - e->GetFee();
                if (g % unit != 0) std::abort();
                o.gf.emplace_back(t, g / unit);
                FeePerWeight ck = Pool().GetMainChunkFeerate(*e);
                if (ck.fee % KFEE != 0 || ck.size % (4 * VSIZE) != 0) std::abort();
                o.chk.emplace_back(t, ck.fee / KFEE, ck.size / (4 * VSIZE));
                bool exp_cb = false;
                for (const auto& in : txs.at(t).ins) {
                    if (!in.empty() && in[0] == 'g') exp_cb = true;
                }
                if (e->GetSpendsCoinbase() != exp_cb) pkg_wtxid_ok = false;
            }
        }
        for (const auto& di : Pool().GetPrioritisedTransactions()) {
            auto it = id_of.find(di.txid);
            if (it == id_of.end()) std::abort();
            CAmount v = di.delta;
            if (v % unit != 0) std::abort();
            if (v != 0) o.dl.emplace_back(it->second, v / unit);
        }
        std::sort(o.anc.begin(), o.anc.end());
        o.cl.assign(clusters.begin(), clusters.end());
        std::sort(o.dl.begin(), o.dl.end());
        std::sort(o.gf.begin(), o.gf.end());
        std::sort(o.chk.begin(), o.chk.end());
        o.acc = Probe();
        o.mf = Pool().GetMinFee().GetFeePerK();
        o.fblk = (o.mf > 0 && static_cast<const PoolAcc&>(Pool()).Fblk()) ? 1 : 0;
        o.gap = (gap_cur >= 0);
        o.rt = (gap_cur >= 0 ? gap_target : 0);
        o.rinv = (gap_cur >= 0);
        o.wtxid_ok = pkg_wtxid_ok;
        if (TRACK_REASONS && rem_listener) {
            o.rem = rem_listener->Take();
        }
        return o;
    }
};

struct VarIdx {
    int chain, mp, deps, delta, gfee, rp, rTarget, rInv, fblk, lbl, acc, chk, minfee;
};

Harness* g_core = nullptr;
VarIdx g_v;
int g_nvars = 0;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};
bool g_ran_bfs{false};

void cleanup_core()
{
    if (g_core) {
        g_core->Drain();
        delete g_core;
        g_core = nullptr;
    }
    tlac_common::cleanup_pid_tmp();
}

Harness& get_core()
{
    if (!g_core) {
        if (!g_ran_bfs) (void)tlac_common::init_pid_tmp("mempool_tlac");
        g_core = new Harness();
    }
    return *g_core;
}

void dump_stats()
{
    if (g_ran_bfs || !tlac_common::env_flag("TLAC_STATS", false)) return;
    uint64_t max_d = 0;
    uint64_t cum = 0;
    uint64_t med = 0;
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

std::string tuple_str_opt(tlac_v tup, int64_t idx)
{
    tlac_v out = 0;
    return tlac_common::fcn_try_get_int(tup, idx, &out) ? tlac_common::as_str(out) : "";
}

ObsState extract_model_obs(const tlac_v* vs)
{
    using namespace tlac_common;
    ObsState o;
    for (int64_t x : to_int_vec(vs[g_v.chain])) o.chain.push_back(static_cast<int>(x));

    std::set<int> mp_set;
    for (int64_t x : to_int_set(vs[g_v.mp])) {
        int t = static_cast<int>(x);
        mp_set.insert(t);
        o.mp.push_back(t);
    }

    tlac_v v_deps = vs[g_v.deps];
    size_t dlen = tlac_v_len(v_deps);
    std::map<int, std::set<int>> adj;
    for (int t : o.mp) adj[t];
    for (size_t i = 0; i < dlen; ++i) {
        tlac_v pair = tlac_v_set_elem(v_deps, i);
        int a = static_cast<int>(fcn_int_at(pair, 1));
        int b = static_cast<int>(fcn_int_at(pair, 2));
        if (mp_set.count(a) && mp_set.count(b)) {
            o.anc.emplace_back(a, b);
            adj[a].insert(b);
            adj[b].insert(a);
        }
    }
    std::sort(o.anc.begin(), o.anc.end());

    std::set<int> seen;
    for (int t : o.mp) {
        if (seen.count(t)) continue;
        std::vector<int> comp;
        std::vector<int> st{t};
        seen.insert(t);
        while (!st.empty()) {
            int u = st.back();
            st.pop_back();
            comp.push_back(u);
            for (int v : adj[u]) {
                if (!seen.count(v)) {
                    seen.insert(v);
                    st.push_back(v);
                }
            }
        }
        std::sort(comp.begin(), comp.end());
        o.cl.push_back(std::move(comp));
    }
    std::sort(o.cl.begin(), o.cl.end());

    tlac_v v_delta = vs[g_v.delta];
    tlac_v v_gfee = vs[g_v.gfee];
    for (int t = 1; t <= N_TXS; ++t) {
        int64_t dv = fcn_int_at(v_delta, t);
        if (dv != 0) o.dl.emplace_back(t, dv);
        if (mp_set.count(t)) o.gf.emplace_back(t, fcn_int_at(v_gfee, t));
    }
    std::sort(o.dl.begin(), o.dl.end());
    std::sort(o.gf.begin(), o.gf.end());

    {
        tlac_v v_chk = vs[g_v.chk];
        size_t klen = tlac_v_len(v_chk);
        for (size_t i = 0; i < klen; ++i) {
            tlac_v tup = tlac_v_set_elem(v_chk, i);
            o.chk.emplace_back(static_cast<int>(fcn_int_at(tup, 1)), fcn_int_at(tup, 2), fcn_int_at(tup, 3));
        }
        std::sort(o.chk.begin(), o.chk.end());

        tlac_v v_mf = vs[g_v.minfee];
        int64_t num = fcn_int_at(v_mf, 1);
        int64_t den = fcn_int_at(v_mf, 2);
        if ((num * KVB) % den != 0) std::abort();
        o.mf = (num * KVB) / den;
        o.fblk = (as_bool(vs[g_v.fblk]) && num > 0) ? 1 : 0;
    }

    tlac_v v_acc = vs[g_v.acc];
    size_t alen = tlac_v_len(v_acc);
    for (size_t i = 0; i < alen; ++i) {
        tlac_v s = tlac_v_set_elem(v_acc, i);
        if (tlac_v_len(s) == 1) {
            o.acc.push_back(as_i32(tlac_v_set_elem(s, 0)));
        }
    }
    std::sort(o.acc.begin(), o.acc.end());

    o.gap = (as_str(vs[g_v.rp]) == "gap");
    o.rt = as_i32(vs[g_v.rTarget]);
    o.rinv = as_bool(vs[g_v.rInv]);
    if (TRACK_REASONS) {
        tlac_v lbl = vs[g_v.lbl];
        std::string kind = tuple_str_opt(lbl, 1);
        int64_t ridx = 0;
        if (kind == "atmp" || kind == "connect") ridx = 3;
        else if (kind == "pkg") ridx = 4;
        else if (kind == "expire") ridx = 2;
        if (ridx > 0) {
            tlac_v rset = 0;
            if (fcn_try_get_int(lbl, ridx, &rset)) {
                size_t rlen = tlac_v_len(rset);
                for (size_t i = 0; i < rlen; ++i) {
                    tlac_v pair = tlac_v_set_elem(rset, i);
                    o.rem.emplace_back(static_cast<int>(fcn_int_at(pair, 1)), tuple_str_opt(pair, 2));
                }
                std::sort(o.rem.begin(), o.rem.end());
            }
        }
    }
    return o;
}

std::string label_key(tlac_v lbl)
{
    using namespace tlac_common;
    std::string k = tuple_str_opt(lbl, 1);
    if (k == "atmp" || k == "connect") return k + ":" + std::to_string(fcn_int_at(lbl, 2));
    if (k == "pkg") return k + ":" + std::to_string(fcn_int_at(lbl, 2)) + ":" + std::to_string(fcn_int_at(lbl, 3));
    if (k == "pkg3") return k + ":" + std::to_string(fcn_int_at(lbl, 2)) + ":" + std::to_string(fcn_int_at(lbl, 3)) + ":" + std::to_string(fcn_int_at(lbl, 4));
    if (k == "reorg") {
        std::string s = k + ":" + std::to_string(fcn_int_at(lbl, 2)) + ":" + (fcn_bool_at(lbl, 3) ? "1" : "0");
        tlac_v add_v = 0;
        if (fcn_try_get_int(lbl, 4, &add_v)) s += as_bool(add_v) ? ":1" : ":0";
        return s;
    }
    if (k == "prio") return k + ":" + std::to_string(fcn_int_at(lbl, 2)) + ":" + std::to_string(fcn_int_at(lbl, 3));
    return k;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(dump_stats);
    tlac_common::init_model();
    g_nvars = tlac_fuzz_nvars();
    g_v.chain = tlac_common::var_index("chain");
    g_v.mp = tlac_common::var_index("mp");
    g_v.deps = tlac_common::var_index("deps");
    g_v.delta = tlac_common::var_index("delta");
    g_v.gfee = tlac_common::var_index("gfee");
    g_v.rp = tlac_common::var_index("rp");
    g_v.rTarget = tlac_common::var_index("rTarget");
    g_v.rInv = tlac_common::var_index("rInv");
    g_v.fblk = tlac_common::var_index("fblk");
    g_v.lbl = tlac_common::var_index("lbl");
    g_v.acc = tlac_common::var_index("acc");
    g_v.chk = tlac_common::var_index("chk");
    g_v.minfee = tlac_common::var_index("minfee");
}

bool rank_ok(const tlac_v* vs, const Harness& core)
{
    using namespace tlac_common;
    tlac_v rk = 0;
    bool ok = fcn_try_get_int(vs[g_v.lbl], 2, &rk);
    for (int t = 1; ok && t <= N_TXS; ++t) ok = fcn_int_at(rk, t) == core.rank[t];
    if (!ok) {
        std::fprintf(stderr, "mempool txid rank mismatch, core Rank == [t \\in 1..%d |-> CASE", N_TXS);
        for (int t = 1; t <= N_TXS; ++t) std::fprintf(stderr, "%s t = %d -> %lld", t == 1 ? "" : " []", t, (long long)core.rank[t]);
        std::fprintf(stderr, "]\n");
    }
    return ok;
}

struct BfsCtx : tlac_common::BfsStats {
    ObsState pending_core;
    std::string macro_lab;
    bool in_macro{false};
    uint64_t pkg_checks{0};
    uint64_t eph_reject_hits{0};
    uint64_t eph_accept_hits{0};
    uint64_t eph_single_reject_hits{0};

    size_t save_ext(void** buf) const
    {
        auto* out = static_cast<uint64_t*>(std::malloc(6 * sizeof(uint64_t)));
        if (!out) std::abort();
        out[0] = compared;
        out[1] = mismatches;
        out[2] = pkg_checks;
        out[3] = eph_reject_hits;
        out[4] = eph_accept_hits;
        out[5] = eph_single_reject_hits;
        *buf = out;
        return 6 * sizeof(uint64_t);
    }

    int merge_ext(const void* buf, size_t len)
    {
        if (len != 6 * sizeof(uint64_t)) return -1;
        uint64_t vals[6];
        std::memcpy(vals, buf, sizeof(vals));
        compared += vals[0];
        mismatches += vals[1];
        pkg_checks += vals[2];
        eph_reject_hits += vals[3];
        eph_accept_hits += vals[4];
        eph_single_reject_hits += vals[5];
        return 0;
    }
};

int bfs_reset_cb(void* raw, size_t)
{
    auto* c = static_cast<BfsCtx*>(raw);
    c->in_macro = false;
    Harness& core = get_core();
    core.Reset();
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    if (!rank_ok(vs.data(), core)) return c->on_mismatch();
    ObsState c_obs = core.Observe();
    ObsState m_obs = extract_model_obs(vs.data());
    c->compared++;
    if (!(c_obs == m_obs)) {
        std::fprintf(stderr, "mempool init mismatch\n");
        return c->on_mismatch();
    }
    return TLAC_BFS_CB_OK;
}

int bfs_step_cb(void* raw, const char*, size_t step_idx, size_t)
{
    using namespace tlac_common;
    auto* c = static_cast<BfsCtx*>(raw);
    Harness& core = get_core();
    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    std::string rp = as_str(vs[g_v.rp]);
    bool is_quiet = (rp == "idle" || rp == "gap");

    if (!c->in_macro) {
        tlac_v lbl = vs[g_v.lbl];
        std::string kind = tuple_str_opt(lbl, 1);
        std::string lkey = label_key(lbl);
        if (kind == "atmp") {
            core.DoAtmp(static_cast<int>(fcn_int_at(lbl, 2)));
        } else if (kind == "pkg") {
            core.DoPkg(static_cast<int>(fcn_int_at(lbl, 2)), static_cast<int>(fcn_int_at(lbl, 3)));
        } else if (kind == "pkg3") {
            core.DoPkgVec({static_cast<int>(fcn_int_at(lbl, 2)), static_cast<int>(fcn_int_at(lbl, 3)), static_cast<int>(fcn_int_at(lbl, 4))});
        } else if (kind == "connect") {
            core.DoConnect(static_cast<int>(fcn_int_at(lbl, 2)));
        } else if (kind == "reorg") {
            int b = static_cast<int>(fcn_int_at(lbl, 2));
            bool inv = fcn_bool_at(lbl, 3);
            tlac_v add_v = 0;
            bool add_to_mp = fcn_try_get_int(lbl, 4, &add_v) ? as_bool(add_v) : true;
            if (inv) {
                core.DoReorgInv(b, add_to_mp);
            } else {
                core.DoReorgAbc(b);
            }
        } else if (kind == "resume") {
            core.DoResume();
        } else if (kind == "prio") {
            core.DoPrio(static_cast<int>(fcn_int_at(lbl, 2)), fcn_int_at(lbl, 3));
        } else if (kind == "decay") {
            core.DoDecay();
        } else if (kind == "expire") {
            core.DoExpire();
        } else {
            std::fprintf(stderr, "unexpected mempool label: %s\n", lkey.c_str());
            return TLAC_BFS_CB_STOP;
        }

        c->pending_core = core.Observe();
        c->macro_lab = lkey;
        c->in_macro = true;
    }

    if (!is_quiet) {
        return TLAC_BFS_CB_OK;
    }

    c->in_macro = false;
    ObsState m_obs = extract_model_obs(vs.data());
    c->compared++;
    if (c->pending_core == m_obs) return TLAC_BFS_CB_OK;
    std::fprintf(stderr, "mempool mismatch step %zu (%s): core_mp=%zu model_mp=%zu core_mf=%lld model_mf=%lld core_dl=%zu\n",
                 step_idx, c->macro_lab.c_str(), c->pending_core.mp.size(), m_obs.mp.size(),
                 (long long)c->pending_core.mf, (long long)m_obs.mf, c->pending_core.dl.size());
    return c->on_mismatch();
}

size_t bfs_save_cb(void* raw, void** buf)
{
    auto* c = static_cast<BfsCtx*>(raw);
    if (g_core) {
        c->pkg_checks += g_core->pkg_checks;
        c->eph_reject_hits += g_core->eph_reject_hits;
        c->eph_accept_hits += g_core->eph_accept_hits;
        c->eph_single_reject_hits += g_core->eph_single_reject_hits;
    }
    cleanup_core();
    return c->save_ext(buf);
}

int bfs_merge_cb(void* raw, const void* buf, size_t len)
{
    return static_cast<BfsCtx*>(raw)->merge_ext(buf, len);
}

int run_bfs_mode()
{
    g_ran_bfs = true;
    (void)tlac_common::init_pid_tmp("mempool_tlac");
    tlac_bfs_opts opts{};
    tlac_common::parse_bfs_opts_from_env(opts);

    auto t0 = std::chrono::steady_clock::now();

    BfsCtx ctx{};
    ctx.init_from_env();

    opts.save = bfs_save_cb;
    opts.merge = bfs_merge_cb;
    tlac_bfs_stats st{};
    int rc = tlac_bfs_replay(&opts, bfs_reset_cb, bfs_step_cb, &ctx, &st);
    if (g_core) {
        ctx.pkg_checks += g_core->pkg_checks;
        ctx.eph_reject_hits += g_core->eph_reject_hits;
        ctx.eph_accept_hits += g_core->eph_accept_hits;
        ctx.eph_single_reject_hits += g_core->eph_single_reject_hits;
    }
    cleanup_core();
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    if (tlac_common::env_flag("TLAC_STATS", false)) {
        std::printf("mempool-wtxid: pkg_checks=%llu eph_reject=%llu eph_accept=%llu eph_single_reject=%llu\n",
                    (unsigned long long)ctx.pkg_checks, (unsigned long long)ctx.eph_reject_hits,
                    (unsigned long long)ctx.eph_accept_hits, (unsigned long long)ctx.eph_single_reject_hits);
    }

    return tlac_common::print_bfs_summary(st, ctx.compared, ctx.mismatches, rc, secs);
}

void advance_reorg_to_quiet()
{
    using namespace tlac_common;
    for (int guard = 0; guard < 64; ++guard) {
        std::array<tlac_v, 32> cur{};
        read_cur_vars(cur.data(), static_cast<int>(cur.size()));
        std::string rp = as_str(cur[g_v.rp]);
        if (rp == "idle" || rp == "gap") return;
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        if (tlac_fuzz_next_count() != 1) std::abort();
        if (tlac_fuzz_select_next(0) != TLAC_OK) std::abort();
    }
    std::abort();
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    using namespace tlac_common;
    Harness& core = get_core();
    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();
    core.Reset();

    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    if (!rank_ok(vs.data(), core)) std::abort();
    ObsState c_obs = core.Observe();
    ObsState m_obs = extract_model_obs(vs.data());
    if (!(c_obs == m_obs)) std::abort();

    size_t reached = 0;
    size_t steps = size < MAX_STEPS ? size : MAX_STEPS;
    for (size_t step = 0; step < steps; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        size_t n_succ = tlac_fuzz_next_count();
        if (n_succ == 0) break;

        size_t pick = data[step] % n_succ;
        if (tlac_fuzz_succ_vars(pick, vs.data(), g_nvars) != g_nvars) std::abort();
        tlac_v lbl = vs[g_v.lbl];
        std::string kind = tuple_str_opt(lbl, 1);
        std::string lkey = label_key(lbl);

        if (kind == "atmp") {
            core.DoAtmp(static_cast<int>(fcn_int_at(lbl, 2)));
        } else if (kind == "pkg") {
            core.DoPkg(static_cast<int>(fcn_int_at(lbl, 2)), static_cast<int>(fcn_int_at(lbl, 3)));
        } else if (kind == "pkg3") {
            core.DoPkgVec({static_cast<int>(fcn_int_at(lbl, 2)), static_cast<int>(fcn_int_at(lbl, 3)), static_cast<int>(fcn_int_at(lbl, 4))});
        } else if (kind == "connect") {
            core.DoConnect(static_cast<int>(fcn_int_at(lbl, 2)));
        } else if (kind == "reorg") {
            int b = static_cast<int>(fcn_int_at(lbl, 2));
            bool inv = fcn_bool_at(lbl, 3);
            tlac_v add_v = 0;
            bool add_to_mp = fcn_try_get_int(lbl, 4, &add_v) ? as_bool(add_v) : true;
            if (inv) {
                core.DoReorgInv(b, add_to_mp);
            } else {
                core.DoReorgAbc(b);
            }
        } else if (kind == "resume") {
            core.DoResume();
        } else if (kind == "prio") {
            core.DoPrio(static_cast<int>(fcn_int_at(lbl, 2)), fcn_int_at(lbl, 3));
        } else if (kind == "decay") {
            core.DoDecay();
        } else if (kind == "expire") {
            core.DoExpire();
        } else {
            std::fprintf(stderr, "unexpected mempool label: %s\n", lkey.c_str());
            std::abort();
        }

        c_obs = core.Observe();

        if (kind == "reorg" || kind == "resume") {
            if (tlac_fuzz_select_next(pick) != TLAC_OK) std::abort();
            advance_reorg_to_quiet();
            read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            m_obs = extract_model_obs(vs.data());
            if (!(c_obs == m_obs)) {
                std::fprintf(stderr, "mempool reorg mismatch step %zu (%s)\n", step + 1, lkey.c_str());
                std::abort();
            }
        } else {
            size_t matched = n_succ;
            if (extract_model_obs(vs.data()) == c_obs) {
                matched = pick;
            } else {
                for (size_t i = 0; i < n_succ; ++i) {
                    if (tlac_fuzz_succ_vars(i, vs.data(), g_nvars) != g_nvars) std::abort();
                    if (label_key(vs[g_v.lbl]) == lkey && extract_model_obs(vs.data()) == c_obs) {
                        matched = i;
                        break;
                    }
                }
            }
            if (matched == n_succ) {
                std::fprintf(stderr, "mempool mismatch step %zu (%s): core_mp=%zu core_mf=%lld\n",
                             step + 1, lkey.c_str(), c_obs.mp.size(), (long long)c_obs.mf);
                std::abort();
            }
            if (tlac_fuzz_select_next(matched) != TLAC_OK) std::abort();
        }
        reached = step + 1;
    }
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
