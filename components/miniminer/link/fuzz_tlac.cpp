#include "../../../tools/fuzz_tlac_common.h"

#include <consensus/amount.h>
#include <kernel/cs_main.h>
#include <node/mini_miner.h>
#include <policy/feerate.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <sync.h>
#include <test/util/txmempool.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/check.h>
#include <util/translation.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

extern const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
extern const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"miniminer_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr size_t MAX_STEPS = 64;
constexpr int MAX_IDS = 8;

struct OutpointKey {
    int tx{0};
    int vout{0};
    auto operator<=>(const OutpointKey&) const = default;
};

struct ObsState {
    std::string phase;
    bool ready{true};
    std::string mode;
    std::set<int> in_block;
    std::map<int, int> inc_order;
    std::map<OutpointKey, int64_t> bump_fees;
    bool has_total_bump{false};
    int64_t total_bump{0};
    bool rechecked{false};
    bool recheck_empty{false};
    bool operator==(const ObsState&) const = default;
};

struct VarIdx {
    int mp{-1};
    int fee{-1};
    int sz{-1};
    int parents{-1};
    int clusterOverLimit{-1};
    int hasTarget{-1};
    int targetRate{-1};
    int reqOps{-1};
    int reqTxsInit{-1};
    int act{-1};
    int obs{-1};
};

VarIdx g_v;

const std::vector<std::vector<CTransactionRef>>& GetFillerClusters()
{
    static const std::vector<std::vector<CTransactionRef>> clusters = []() {
        std::vector<std::vector<CTransactionRef>> res;
        res.reserve(10);
        for (int c = 0; c < 10; ++c) {
            std::vector<CTransactionRef> chain;
            chain.reserve(51);
            uint256 seed = uint256::ONE;
            seed.begin()[1] = static_cast<uint8_t>(c + 1);
            COutPoint prev{Txid::FromUint256(seed), 0};
            for (int i = 0; i < 51; ++i) {
                CMutableTransaction mtx;
                mtx.version = 2;
                mtx.vin.emplace_back(prev);
                mtx.vout.emplace_back(COIN, CScript{} << OP_11 << OP_EQUAL);
                CTransactionRef tx = MakeTransactionRef(mtx);
                prev = COutPoint{tx->GetHash(), 0};
                chain.push_back(std::move(tx));
            }
            res.push_back(std::move(chain));
        }
        return res;
    }();
    return clusters;
}

CTransactionRef MakeTxExact(int id, const std::vector<COutPoint>& inputs, int64_t target_vsize)
{
    CMutableTransaction mtx;
    mtx.version = 2;
    if (inputs.empty()) {
        mtx.vin.emplace_back(COutPoint{Txid::FromUint256(uint256::ONE), static_cast<uint32_t>(id)});
    } else {
        for (const auto& inp : inputs) {
            mtx.vin.emplace_back(inp);
        }
    }
    for (int i = 0; i < 5; ++i) {
        mtx.vout.emplace_back(COIN, CScript{} << OP_11 << OP_EQUAL);
    }
    int64_t cur = GetVirtualTransactionSize(CTransaction{mtx});
    int64_t rem = target_vsize - cur;
    Assert(rem >= 12);
    while (rem > 98) {
        mtx.vout.emplace_back(0, CScript{} << OP_RETURN << std::vector<unsigned char>(75, 0));
        rem -= 86;
    }
    if (rem > 86) {
        mtx.vout.emplace_back(0, CScript{} << OP_RETURN << std::vector<unsigned char>(40, 0));
        rem -= 51;
    }
    Assert(rem >= 12 && rem <= 86);
    mtx.vout.emplace_back(0, CScript{} << OP_RETURN << std::vector<unsigned char>(static_cast<size_t>(rem - 11), 0));
    Assert(GetVirtualTransactionSize(CTransaction{mtx}) == target_vsize);
    const uint8_t lo = static_cast<uint8_t>((id - 1) * 64);
    const uint8_t hi = static_cast<uint8_t>(id * 64);
    for (uint32_t lt = 0;; ++lt) {
        mtx.nLockTime = lt;
        CTransactionRef tx = MakeTransactionRef(mtx);
        uint8_t b0 = std::to_integer<uint8_t>(tx->GetHash().data()[0]);
        if (b0 >= lo && (id == 4 || b0 < hi)) {
            return tx;
        }
    }
}

std::vector<OutpointKey> ExtractOutpointSet(tlac_v v)
{
    std::vector<OutpointKey> out;
    size_t n = tlac_v_len(v);
    out.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        tlac_v p = tlac_v_set_elem(v, i);
        out.push_back(OutpointKey{as_i32(fcn_get_int(p, 1)), as_i32(fcn_get_int(p, 2))});
    }
    std::sort(out.begin(), out.end());
    return out;
}

ObsState ExtractModelObs(const tlac_v* vs)
{
    tlac_v o = vs[g_v.obs];
    ObsState st;
    st.phase = rec_str(o, "phase");
    st.ready = rec_bool(o, "ready");
    st.mode = rec_str(o, "mode");
    for (int64_t x : to_int_set(rec_get(o, "inBlock"))) {
        st.in_block.insert(static_cast<int>(x));
    }
    tlac_v io = rec_get(o, "incOrder");
    for (size_t i = 0, n = tlac_v_len(io); i < n; ++i) {
        int k = as_i32(tlac_v_fcn_key(io, i));
        int v = as_i32(tlac_v_fcn_val(io, i));
        if (v >= 0) st.inc_order[k] = v;
    }
    tlac_v bf = rec_get(o, "bumpFees");
    for (size_t i = 0, n = tlac_v_len(bf); i < n; ++i) {
        tlac_v k = tlac_v_fcn_key(bf, i);
        OutpointKey op{as_i32(fcn_get_int(k, 1)), as_i32(fcn_get_int(k, 2))};
        st.bump_fees[op] = as_int(tlac_v_fcn_val(bf, i));
    }
    st.has_total_bump = rec_bool(o, "hasTotalBump");
    st.total_bump = rec_int(o, "totalBump");
    st.rechecked = rec_bool(o, "rechecked");
    st.recheck_empty = rec_bool(o, "recheckEmpty");
    return st;
}

struct CoreHarness {
    std::unique_ptr<CTxMemPool> pool;
    std::map<int, CTransactionRef> txs;
    std::map<Txid, int> txid_to_id;
    std::map<COutPoint, OutpointKey> outpoint_to_key;
    std::unique_ptr<node::MiniMiner> miner;
    bool filler_added{false};
    bool has_result{false};
    std::map<int, int> inc_order;
    std::map<OutpointKey, int64_t> bump_fees;
    bool has_total_bump{false};
    int64_t total_bump{0};
    bool rechecked{false};
    bool recheck_empty{false};

    void Reset()
    {
        bilingual_str err;
        pool = std::make_unique<CTxMemPool>(CTxMemPool::Options{}, err);
        Assert(err.empty());
        txs.clear();
        txid_to_id.clear();
        outpoint_to_key.clear();
        miner.reset();
        filler_added = false;
        has_result = false;
        inc_order.clear();
        bump_fees.clear();
        has_total_bump = false;
        total_bump = 0;
        rechecked = false;
        recheck_empty = false;
    }

    void AddTxById(int id, int64_t f, int64_t s, const std::set<int64_t>& pars)
    {
        std::vector<COutPoint> inputs;
        for (int64_t p : pars) {
            auto it = txs.find(static_cast<int>(p));
            Assert(it != txs.end());
            inputs.emplace_back(it->second->GetHash(), static_cast<uint32_t>(id));
        }
        CTransactionRef tx = MakeTxExact(id, inputs, s);
        LOCK2(::cs_main, pool->cs);
        TestMemPoolEntryHelper entry;
        if (f >= 0) {
            TryAddToMempool(*pool, entry.Fee(f).FromTx(tx));
        } else {
            const CAmount base_fee = 1000;
            TryAddToMempool(*pool, entry.Fee(base_fee).FromTx(tx));
            pool->PrioritiseTransaction(tx->GetHash(), f - base_fee);
        }
        Assert(pool->exists(tx->GetHash()));
        txs[id] = tx;
        txid_to_id[tx->GetHash()] = id;
    }

    void AddFillerClusters()
    {
        if (filler_added) return;
        filler_added = true;
        LOCK2(::cs_main, pool->cs);
        TestMemPoolEntryHelper entry;
        for (const auto& chain : GetFillerClusters()) {
            for (const auto& tx : chain) {
                TryAddToMempool(*pool, entry.Fee(1000).FromTx(tx));
            }
        }
    }

    COutPoint KeyToOutpoint(const OutpointKey& k) const
    {
        if (k.tx == 0) {
            return COutPoint{Txid::FromUint256(uint256::ZERO), static_cast<uint32_t>(k.vout)};
        }
        auto it = txs.find(k.tx);
        Assert(it != txs.end());
        return COutPoint{it->second->GetHash(), static_cast<uint32_t>(k.vout)};
    }

    void InitMinerMempool(const std::vector<OutpointKey>& keys, bool over_limit, bool req_txs_nonempty)
    {
        outpoint_to_key.clear();
        std::vector<COutPoint> ops;
        for (const auto& k : keys) {
            COutPoint op = KeyToOutpoint(k);
            ops.push_back(op);
            outpoint_to_key[op] = k;
        }
        if (over_limit && req_txs_nonempty) {
            for (const auto& chain : GetFillerClusters()) {
                ops.emplace_back(chain.back()->GetHash(), 0);
            }
        }
        miner = std::make_unique<node::MiniMiner>(*pool, ops);
        has_result = false;
        inc_order.clear();
        bump_fees.clear();
        has_total_bump = false;
        total_bump = 0;
        rechecked = false;
        recheck_empty = false;
    }

    void InitMinerManual()
    {
        outpoint_to_key.clear();
        std::vector<node::MiniMinerMempoolEntry> manual_entries;
        std::map<Txid, std::set<Txid>> desc_caches;
        {
            LOCK(pool->cs);
            for (const auto& [id, tx] : txs) {
                auto iter = pool->GetIter(tx->GetHash()).value();
                auto [anc_cnt, anc_sz, anc_fee] = pool->CalculateAncestorData(*iter);
                (void)anc_cnt;
                manual_entries.emplace_back(tx, iter->GetTxSize(), static_cast<int64_t>(anc_sz),
                                            iter->GetModifiedFee(), anc_fee);
                CTxMemPool::setEntries descs;
                pool->CalculateDescendants(iter, descs);
                std::set<Txid> dset;
                for (const auto& d : descs) {
                    dset.insert(d->GetTx().GetHash());
                }
                desc_caches.emplace(tx->GetHash(), std::move(dset));
            }
        }
        miner = std::make_unique<node::MiniMiner>(manual_entries, desc_caches);
        has_result = false;
        inc_order.clear();
        bump_fees.clear();
        has_total_bump = false;
        total_bump = 0;
        rechecked = false;
        recheck_empty = false;
    }

    void ExecuteFinal(const std::string& mode, bool has_target, int64_t target_rate)
    {
        Assert(miner != nullptr);
        if (has_result) return;
        has_result = true;
        if (mode == "template") {
            std::optional<CFeeRate> rate;
            if (has_target) rate = CFeeRate{target_rate};
            miner->BuildMockTemplate(rate);
        } else if (mode == "linearize") {
            auto seqs = miner->Linearize();
            for (const auto& [txid, seq] : seqs) {
                auto it = txid_to_id.find(txid);
                if (it != txid_to_id.end()) inc_order[it->second] = static_cast<int>(seq);
            }
        } else if (mode == "bump") {
            auto bfs = miner->CalculateBumpFees(CFeeRate{target_rate});
            for (const auto& [op, amt] : bfs) {
                auto it = outpoint_to_key.find(op);
                if (it != outpoint_to_key.end()) bump_fees[it->second] = amt;
            }
        } else if (mode == "total_bump") {
            auto res = miner->CalculateTotalBumpFees(CFeeRate{target_rate});
            has_total_bump = res.has_value();
            total_bump = res.value_or(0);
        }
    }

    void ExecuteRequery(const std::string& mode, int64_t target_rate)
    {
        Assert(miner != nullptr);
        rechecked = true;
        if (mode == "bump") {
            auto bfs = miner->CalculateBumpFees(CFeeRate{target_rate});
            recheck_empty = bfs.empty();
        } else if (mode == "total_bump") {
            auto res = miner->CalculateTotalBumpFees(CFeeRate{target_rate});
            recheck_empty = !res.has_value();
        }
    }

    std::set<int> GetInBlockIds() const
    {
        std::set<int> res;
        if (!miner) return res;
        for (const auto& txid : miner->GetMockTemplateTxids()) {
            auto it = txid_to_id.find(txid);
            if (it != txid_to_id.end()) res.insert(it->second);
        }
        return res;
    }

    bool CheckObs(const ObsState& m, size_t step_idx, const char* act_name, bool abort_on_fail) const
    {
        if (m.phase == "ready") {
            Assert(miner != nullptr);
            if (miner->IsReadyToCalculate() != m.ready) {
                return mismatch(abort_on_fail, "miniminer ready mismatch step %zu (%s): core=%d model=%d",
                                step_idx, act_name, miner->IsReadyToCalculate() ? 1 : 0, m.ready ? 1 : 0);
            }
            return true;
        }
        if (m.phase != "done") return true;
        Assert(miner != nullptr);
        if (miner->IsReadyToCalculate() != m.ready) {
            return mismatch(abort_on_fail, "miniminer done ready mismatch step %zu (%s): core=%d model=%d",
                            step_idx, act_name, miner->IsReadyToCalculate() ? 1 : 0, m.ready ? 1 : 0);
        }
        std::set<int> c_in_block = GetInBlockIds();
        if (c_in_block != m.in_block) {
            return mismatch(abort_on_fail, "miniminer inBlock mismatch step %zu (%s): core=%zu model=%zu",
                            step_idx, act_name, c_in_block.size(), m.in_block.size());
        }
        if (m.mode == "linearize" && inc_order != m.inc_order) {
            return mismatch(abort_on_fail, "miniminer incOrder mismatch step %zu (%s)", step_idx, act_name);
        }
        if (m.mode == "bump" && bump_fees != m.bump_fees) {
            return mismatch(abort_on_fail, "miniminer bumpFees mismatch step %zu (%s): core=%zu model=%zu",
                            step_idx, act_name, bump_fees.size(), m.bump_fees.size());
        }
        if (m.mode == "total_bump" && (has_total_bump != m.has_total_bump || (has_total_bump && total_bump != m.total_bump))) {
            return mismatch(abort_on_fail, "miniminer totalBump mismatch step %zu (%s): core=(%d,%lld) model=(%d,%lld)",
                            step_idx, act_name, has_total_bump ? 1 : 0, static_cast<long long>(total_bump),
                            m.has_total_bump ? 1 : 0, static_cast<long long>(m.total_bump));
        }
        if (m.rechecked && (rechecked != m.rechecked || recheck_empty != m.recheck_empty)) {
            return mismatch(abort_on_fail, "miniminer requery mismatch step %zu (%s): core=%d model=%d",
                            step_idx, act_name, recheck_empty ? 1 : 0, m.recheck_empty ? 1 : 0);
        }
        return true;
    }
};

CoreHarness* g_core = nullptr;

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
}

CoreHarness& get_core()
{
    if (!g_core) g_core = new CoreHarness();
    return *g_core;
}

bool ApplyStep(CoreHarness& h, const tlac_v* vs, size_t step_idx, bool abort_on_fail)
{
    const std::string act = as_str(vs[g_v.act]);
    const ObsState m_obs = ExtractModelObs(vs);
    if (act == "add_tx" || act == "load_diamond") {
        std::set<int64_t> mp = to_int_set(vs[g_v.mp]);
        for (int64_t tid : mp) {
            int id = static_cast<int>(tid);
            if (!h.txs.contains(id)) {
                int64_t f = fcn_int_at(vs[g_v.fee], id);
                int64_t s = fcn_int_at(vs[g_v.sz], id);
                std::set<int64_t> pars = to_int_set(fcn_get_int(vs[g_v.parents], id));
                h.AddTxById(id, f, s, pars);
            }
        }
    } else if (act == "mark_cluster_limit") {
        h.AddFillerClusters();
    } else if (act == "init_mempool") {
        auto ops = ExtractOutpointSet(vs[g_v.reqOps]);
        bool over = as_bool(vs[g_v.clusterOverLimit]);
        bool req_ne = tlac_v_len(vs[g_v.reqTxsInit]) > 0;
        h.InitMinerMempool(ops, over, req_ne);
    } else if (act == "init_manual") {
        h.InitMinerManual();
    } else if (act == "start_template" || act == "start_linearize" || act == "start_bump" || act == "start_total_bump") {
        if (m_obs.phase == "done") {
            h.ExecuteFinal(m_obs.mode, as_bool(vs[g_v.hasTarget]), as_int(vs[g_v.targetRate]));
        }
    } else if (act == "step_build") {
    } else if (act == "finish_calc") {
        h.ExecuteFinal(m_obs.mode, as_bool(vs[g_v.hasTarget]), as_int(vs[g_v.targetRate]));
    } else if (act == "requery") {
        h.ExecuteRequery(m_obs.mode, as_int(vs[g_v.targetRate]));
    } else {
        std::fprintf(stderr, "miniminer unknown act: %s\n", act.c_str());
        std::abort();
    }
    return h.CheckObs(m_obs, step_idx, act.c_str(), abort_on_fail);
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    std::atexit(cleanup_all);
    init_model();
    g_v.mp = var_index("mp");
    g_v.fee = var_index("fee");
    g_v.sz = var_index("sz");
    g_v.parents = var_index("parents");
    g_v.clusterOverLimit = var_index("clusterOverLimit");
    g_v.hasTarget = var_index("hasTarget");
    g_v.targetRate = var_index("targetRate");
    g_v.reqOps = var_index("reqOps");
    g_v.reqTxsInit = var_index("reqTxsInit");
    g_v.act = var_index("act");
    g_v.obs = var_index("obs");
}

int run_bfs_mode()
{
    auto on_reset = [](size_t) -> bool {
        CoreHarness& h = get_core();
        h.Reset();
        return true;
    };
    auto on_step = [](const char*, size_t step_idx) -> bool {
        std::array<tlac_v, 64> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        return ApplyStep(get_core(), vs.data(), step_idx, false);
    };
    return run_bfs(on_reset, on_step, cleanup_all);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    CoreHarness& h = get_core();
    auto on_reset = [&](size_t) {
        h.Reset();
    };
    auto on_step = [&](const char*, size_t step_idx) -> bool {
        std::array<tlac_v, 64> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        return ApplyStep(h, vs.data(), step_idx, true);
    };
    return run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
