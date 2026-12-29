#include <chain.h>
#include <consensus/params.h>
#include <deploymentstatus.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <versionbits.h>
#include <versionbits_impl.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <limits>
#include <string>
#include <vector>

extern "C" {
lean_object* initialize_versionbits_VersionBits_Ffi(uint8_t builtin);
lean_object* lean_vb_state(lean_object* rec);
lean_object* lean_vb_since(lean_object* rec);
lean_object* lean_vb_stats(lean_object* rec);
lean_object* lean_vb_cache_forks(lean_object* rec);
lean_object* lean_deploy_status(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_ignore_min_activation = false;
bool g_cal_since_off_by_one = false;
bool g_cal_stats_bad_threshold = false;
bool g_cal_cache_wrong_period = false;
bool g_cal_buried_off_by_one = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_versionbits_VersionBits_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({
            "vb_state",
            "vb_since",
            "vb_stats",
            "vb_cache_forks",
            "deploy_status",
        });
        g_cal_ignore_min_activation = lean_fuzz::cal_eq("ignore_min_activation");
        g_cal_since_off_by_one = lean_fuzz::cal_eq("since_off_by_one");
        g_cal_stats_bad_threshold = lean_fuzz::cal_eq("stats_bad_threshold");
        g_cal_cache_wrong_period = lean_fuzz::cal_eq("cache_wrong_period");
        g_cal_buried_off_by_one = lean_fuzz::cal_eq("buried_off_by_one");
    });
}

struct Wr : lean_fuzz::Wr {
    void stats(const BIP9Stats& st)
    {
        u32(st.period);
        u32(st.threshold);
        u32(st.elapsed);
        u32(st.count);
        bl(st.possible);
    }
};

uint8_t encode_state(ThresholdState st)
{
    switch (st) {
    case ThresholdState::DEFINED: return 0;
    case ThresholdState::STARTED: return 1;
    case ThresholdState::LOCKED_IN: return 2;
    case ThresholdState::ACTIVE: return 3;
    case ThresholdState::FAILED: return 4;
    }
    std::abort();
}

struct BlockTree {
    std::deque<CBlockIndex> nodes;
    std::vector<int32_t> parents;
    std::vector<int64_t> mtps;
    uint32_t max_height{0};
    int64_t min_mtp{0};
    int64_t max_mtp{0};
};

int32_t fuzz_block_version(FuzzIn& in, int bit, uint8_t sig_bias)
{
    uint32_t mask = uint32_t{1} << bit;
    uint8_t r = in.u8();
    if (r < sig_bias) {
        uint32_t extra = (in.u8() & 3) == 0 ? (in.u32() & 0x1fffffffU) : 0U;
        return static_cast<int32_t>(static_cast<uint32_t>(VERSIONBITS_TOP_BITS) | mask | extra);
    }
    uint8_t kind = in.u8() % 8;
    if (kind == 0) return VERSIONBITS_TOP_BITS;
    if (kind == 1) return static_cast<int32_t>((static_cast<uint32_t>(VERSIONBITS_TOP_BITS) | (in.u32() & 0x1fffffffU)) & ~mask);
    if (kind == 2) return VERSIONBITS_LAST_OLD_BLOCK_VERSION;
    if (kind == 3) return static_cast<int32_t>(0x40000000U | mask);
    if (kind == 4) return static_cast<int32_t>(0xE0000000U | mask);
    if (kind == 5) return static_cast<int32_t>(0x00000000U | mask);
    if (kind == 6) return -1;
    return in.i32();
}

BlockTree fuzz_block_tree(FuzzIn& in, int bit, bool force_forks)
{
    BlockTree tree;
    uint32_t count = force_forks ? (6 + (in.u8() % 45)) : (1 + (in.u8() % 48));
    bool use_forks = force_forks || ((in.u8() & 1) != 0);
    uint32_t base_time = 1000000U + (in.u32() % 5000000U);
    uint8_t global_sig_bias = in.u8();

    std::vector<uint8_t> node_bias(count, global_sig_bias);
    std::vector<uint32_t> tips;

    for (uint32_t i = 0; i < count; ++i) {
        tree.nodes.emplace_back();
        CBlockIndex& blk = tree.nodes.back();
        blk.pskip = nullptr;
        if (i == 0) {
            blk.nHeight = 0;
            blk.pprev = nullptr;
            blk.nTime = base_time;
            blk.nVersion = fuzz_block_version(in, bit, global_sig_bias);
            tree.parents.push_back(-1);
            tips.push_back(0);
        } else {
            uint32_t parent_idx = i - 1;
            if (use_forks) {
                uint8_t pm = in.u8() % 10;
                if (pm < 6) {
                    parent_idx = tips[in.u8() % tips.size()];
                } else if (pm < 9) {
                    parent_idx = in.u8() % i;
                } else {
                    parent_idx = 0;
                }
            }
            const CBlockIndex& pblk = tree.nodes[parent_idx];
            blk.nHeight = pblk.nHeight + 1;
            blk.pprev = &tree.nodes[parent_idx];

            uint8_t bias = node_bias[parent_idx];
            if (use_forks && parent_idx != i - 1 && (in.u8() & 1) == 0) {
                bias = in.u8();
            } else if ((in.u8() % 12) == 0) {
                bias = in.u8();
            }
            node_bias[i] = bias;

            int32_t dt = 300 + static_cast<int32_t>(in.u16() % 1200);
            if ((in.u8() % 16) == 0) {
                dt = -static_cast<int32_t>(in.u8() % 200);
            }
            int64_t nt = static_cast<int64_t>(pblk.nTime) + dt;
            if (nt < 1) nt = 1;
            if (nt > 0x7fffffffLL) nt = 0x7fffffffLL;
            blk.nTime = static_cast<uint32_t>(nt);
            blk.nVersion = fuzz_block_version(in, bit, bias);
            blk.BuildSkip();
            tree.parents.push_back(static_cast<int32_t>(parent_idx));

            auto it = std::find(tips.begin(), tips.end(), parent_idx);
            if (it != tips.end() && tips.size() >= 4) {
                *it = i;
            } else {
                tips.push_back(i);
                if (tips.size() > 6) {
                    tips.erase(tips.begin());
                }
            }
        }
        int64_t mtp = blk.GetMedianTimePast();
        tree.mtps.push_back(mtp);
        if (i == 0) {
            tree.min_mtp = mtp;
            tree.max_mtp = mtp;
        } else {
            tree.min_mtp = std::min(tree.min_mtp, mtp);
            tree.max_mtp = std::max(tree.max_mtp, mtp);
        }
        tree.max_height = std::max(tree.max_height, static_cast<uint32_t>(blk.nHeight));
    }
    return tree;
}

Consensus::BIP9Deployment fuzz_deployment(FuzzIn& in, const BlockTree& tree, int bit)
{
    Consensus::BIP9Deployment dep;
    dep.bit = bit;

    uint8_t pm = in.u8() % 10;
    if (pm == 0) dep.period = 1;
    else if (pm <= 6) dep.period = 2 + (in.u8() % 6);
    else dep.period = 1 + (in.u8() % 16);

    uint8_t tm = in.u8() % 6;
    if (tm == 0) dep.threshold = 0;
    else if (tm == 1) dep.threshold = 1;
    else if (tm == 2) dep.threshold = dep.period;
    else if (tm == 3) dep.threshold = (dep.period + 1) / 2;
    else dep.threshold = in.u8() % (dep.period + 1);

    int64_t span = std::max<int64_t>(1, tree.max_mtp - tree.min_mtp);
    uint8_t sm = in.u8() % 12;
    if (sm == 0) dep.nStartTime = Consensus::BIP9Deployment::ALWAYS_ACTIVE;
    else if (sm == 1) dep.nStartTime = Consensus::BIP9Deployment::NEVER_ACTIVE;
    else if (sm == 2) dep.nStartTime = 0;
    else if (sm == 3) dep.nStartTime = tree.min_mtp - 1;
    else if (sm == 4) dep.nStartTime = tree.min_mtp;
    else if (sm == 5) dep.nStartTime = tree.max_mtp + 1;
    else if (sm <= 9) {
        size_t idx = in.u8() % tree.mtps.size();
        dep.nStartTime = tree.mtps[idx] + static_cast<int64_t>(in.u8() % 3) - 1;
    } else {
        dep.nStartTime = tree.min_mtp + static_cast<int64_t>(in.u32() % static_cast<uint32_t>(std::min<int64_t>(span + 1000, 100000000LL)));
    }

    uint8_t em = in.u8() % 10;
    if (em == 0) dep.nTimeout = Consensus::BIP9Deployment::NO_TIMEOUT;
    else if (em == 1) dep.nTimeout = 0;
    else if (em == 2) dep.nTimeout = dep.nStartTime;
    else if (em == 3) dep.nTimeout = tree.max_mtp + 100000;
    else if (em <= 7) {
        size_t idx = in.u8() % tree.mtps.size();
        dep.nTimeout = tree.mtps[idx] + static_cast<int64_t>(in.u8() % 3) - 1;
    } else {
        dep.nTimeout = tree.min_mtp + static_cast<int64_t>(in.u32() % static_cast<uint32_t>(std::min<int64_t>(span + 5000, 100000000LL)));
    }

    uint8_t mm = in.u8() % 8;
    if (mm == 0) dep.min_activation_height = 0;
    else if (mm == 1) dep.min_activation_height = static_cast<int>(tree.max_height + dep.period + 2);
    else if (mm <= 4) {
        uint32_t k = 1 + (in.u8() % 8);
        int delta = static_cast<int>(in.u8() % 3) - 1;
        dep.min_activation_height = std::max(0, static_cast<int>(k * dep.period) + delta);
    } else {
        dep.min_activation_height = static_cast<int>(in.u8() % (tree.max_height + 10));
    }

    return dep;
}

void write_params(Wr& w, const Consensus::BIP9Deployment& dep)
{
    w.u32(dep.period);
    w.u32(dep.threshold);
    w.i64(dep.nStartTime);
    w.i64(dep.nTimeout);
    w.u32(static_cast<uint32_t>(dep.min_activation_height));
    w.u8(static_cast<uint8_t>(dep.bit));
}

void write_block_tree(Wr& w, const BlockTree& tree)
{
    w.u32(static_cast<uint32_t>(tree.nodes.size()));
    for (size_t i = 0; i < tree.nodes.size(); ++i) {
        const CBlockIndex& blk = tree.nodes[i];
        w.u32(static_cast<uint32_t>(i));
        w.u32(static_cast<uint32_t>(blk.nHeight));
        w.i64(tree.mtps[i]);
        w.u32(static_cast<uint32_t>(blk.nVersion));
        w.i32(tree.parents[i]);
    }
}

int32_t fuzz_opt_node_id(FuzzIn& in, size_t n)
{
    uint8_t m = in.u8() % 10;
    if (m == 0) return -1;
    if (m == 1) return 0;
    if (m == 2) return static_cast<int32_t>(n - 1);
    return static_cast<int32_t>(in.u8() % n);
}

const CBlockIndex* node_ptr(const BlockTree& tree, int32_t id)
{
    if (id < 0) return nullptr;
    return &tree.nodes[static_cast<size_t>(id)];
}

void fuzz_vb_state(FuzzIn& in)
{
    int bit = static_cast<int>(in.u8() % 29);
    BlockTree tree = fuzz_block_tree(in, bit, false);
    Consensus::BIP9Deployment dep = fuzz_deployment(in, tree, bit);
    Consensus::BIP9Deployment core_dep = dep;
    if (g_cal_ignore_min_activation) core_dep.min_activation_height = 0;
    VersionBitsConditionChecker checker(core_dep);

    uint32_t qCount = 1 + (in.u8() % 16);
    std::vector<int32_t> queries(qCount);
    for (uint32_t i = 0; i < qCount; ++i) {
        queries[i] = fuzz_opt_node_id(in, tree.nodes.size());
    }

    Wr rec;
    write_params(rec, dep);
    write_block_tree(rec, tree);
    rec.u32(qCount);
    for (int32_t q : queries) rec.i32(q);

    Wr core;
    for (int32_t q : queries) {
        ThresholdConditionCache fresh_cache;
        ThresholdState st = checker.GetStateFor(node_ptr(tree, q), fresh_cache);
        core.u8(encode_state(st));
    }

    check_eq("vb_state", core.b, call(lean_vb_state, rec));
}

void fuzz_vb_since(FuzzIn& in)
{
    int bit = static_cast<int>(in.u8() % 29);
    BlockTree tree = fuzz_block_tree(in, bit, false);
    Consensus::BIP9Deployment dep = fuzz_deployment(in, tree, bit);
    VersionBitsConditionChecker checker(dep);

    uint32_t qCount = 1 + (in.u8() % 16);
    std::vector<int32_t> queries(qCount);
    for (uint32_t i = 0; i < qCount; ++i) {
        queries[i] = fuzz_opt_node_id(in, tree.nodes.size());
    }

    Wr rec;
    write_params(rec, dep);
    write_block_tree(rec, tree);
    rec.u32(qCount);
    for (int32_t q : queries) rec.i32(q);

    Wr core;
    for (int32_t q : queries) {
        ThresholdConditionCache fresh_cache;
        int since_h = checker.GetStateSinceHeightFor(node_ptr(tree, q), fresh_cache);
        if (g_cal_since_off_by_one && since_h > 0) since_h -= 1;
        core.i32(static_cast<int32_t>(since_h));
    }

    check_eq("vb_since", core.b, call(lean_vb_since, rec));
}

void fuzz_vb_stats(FuzzIn& in)
{
    int bit = static_cast<int>(in.u8() % 29);
    BlockTree tree = fuzz_block_tree(in, bit, false);
    Consensus::BIP9Deployment dep = fuzz_deployment(in, tree, bit);
    Consensus::BIP9Deployment core_dep = dep;
    if (g_cal_stats_bad_threshold && dep.period > 1) core_dep.threshold = dep.period + 1;
    VersionBitsConditionChecker checker(core_dep);

    uint32_t qCount = 1 + (in.u8() % 16);
    std::vector<int32_t> queries(qCount);
    for (uint32_t i = 0; i < qCount; ++i) {
        queries[i] = fuzz_opt_node_id(in, tree.nodes.size());
    }

    Wr rec;
    write_params(rec, dep);
    write_block_tree(rec, tree);
    rec.u32(qCount);
    for (int32_t q : queries) rec.i32(q);

    Wr core;
    for (int32_t q : queries) {
        const CBlockIndex* qp = node_ptr(tree, q);
        std::vector<bool> sig_blocks;
        BIP9Stats st = checker.GetStateStatisticsFor(qp, &sig_blocks);
        BIP9Stats st_null = checker.GetStateStatisticsFor(qp, nullptr);
        if (st.period != st_null.period || st.threshold != st_null.threshold ||
            st.elapsed != st_null.elapsed || st.count != st_null.count ||
            st.possible != st_null.possible) {
            std::fprintf(stderr, "MISMATCH in vb_stats: nullptr vs vector stats differ\n");
            std::abort();
        }
        if (sig_blocks.size() != st.elapsed) {
            std::fprintf(stderr, "MISMATCH in vb_stats: sig_blocks.size()=%zu != elapsed=%u\n",
                         sig_blocks.size(), st.elapsed);
            std::abort();
        }
        uint32_t sig_true = 0;
        const CBlockIndex* cur = qp;
        const uint32_t bit_mask = uint32_t{1} << dep.bit;
        for (uint32_t k = st.elapsed; k > 0; --k) {
            if (!cur) std::abort();
            bool exp_sig = ((cur->nVersion & VERSIONBITS_TOP_MASK) == VERSIONBITS_TOP_BITS) &&
                           ((static_cast<uint32_t>(cur->nVersion) & bit_mask) != 0);
            if (sig_blocks[k - 1] != exp_sig) {
                std::fprintf(stderr, "MISMATCH in vb_stats: sig_blocks[%u]=%d != expected=%d\n",
                             k - 1, (int)sig_blocks[k - 1], (int)exp_sig);
                std::abort();
            }
            if (sig_blocks[k - 1]) ++sig_true;
            cur = cur->pprev;
        }
        if (sig_true != st.count) {
            std::fprintf(stderr, "MISMATCH in vb_stats: sig_true=%u != count=%u\n", sig_true, st.count);
            std::abort();
        }
        core.stats(st);
    }

    check_eq("vb_stats", core.b, call(lean_vb_stats, rec));
}

void fuzz_vb_cache_forks(FuzzIn& in)
{
    int bit = static_cast<int>(in.u8() % 29);
    BlockTree tree = fuzz_block_tree(in, bit, true);
    Consensus::BIP9Deployment dep = fuzz_deployment(in, tree, bit);

    Consensus::Params params{};
    Consensus::BIP9Deployment core_dep = dep;
    if (g_cal_cache_wrong_period) core_dep.period = dep.period + 1;
    params.vDeployments[Consensus::DEPLOYMENT_TESTDUMMY] = core_dep;
    VersionBitsConditionChecker checker(params, Consensus::DEPLOYMENT_TESTDUMMY);
    ThresholdConditionCache raw_cache;
    VersionBitsCache vb_cache;

    uint32_t opCount = 4 + (in.u8() % 24);
    Wr rec;
    write_params(rec, dep);
    write_block_tree(rec, tree);
    rec.u32(opCount);

    Wr core;
    for (uint32_t i = 0; i < opCount; ++i) {
        uint8_t opKind = in.u8() % 6;
        rec.u8(opKind);
        switch (opKind) {
        case 0: {
            int32_t prev = fuzz_opt_node_id(in, tree.nodes.size());
            rec.i32(prev);
            ThresholdState st = checker.GetStateFor(node_ptr(tree, prev), raw_cache);
            core.u8(encode_state(st));
            break;
        }
        case 1: {
            int32_t prev = fuzz_opt_node_id(in, tree.nodes.size());
            rec.i32(prev);
            int since_h = checker.GetStateSinceHeightFor(node_ptr(tree, prev), raw_cache);
            core.i32(static_cast<int32_t>(since_h));
            break;
        }
        case 2: {
            int32_t pidx = fuzz_opt_node_id(in, tree.nodes.size());
            rec.i32(pidx);
            BIP9Stats st = checker.GetStateStatisticsFor(node_ptr(tree, pidx));
            core.stats(st);
            break;
        }
        case 3: {
            int32_t prev = fuzz_opt_node_id(in, tree.nodes.size());
            rec.i32(prev);
            bool act = vb_cache.IsActiveAfter(node_ptr(tree, prev), params, Consensus::DEPLOYMENT_TESTDUMMY);
            core.bl(act);
            break;
        }
        case 4: {
            uint32_t blkId = in.u8() % static_cast<uint32_t>(tree.nodes.size());
            rec.u32(blkId);
            BIP9Info info = vb_cache.Info(tree.nodes[blkId], params, Consensus::DEPLOYMENT_TESTDUMMY);
            core.str(info.current_state);
            core.str(info.next_state);
            core.i32(static_cast<int32_t>(info.since));
            core.bl(info.stats.has_value());
            if (info.stats.has_value()) {
                core.stats(*info.stats);
            }
            core.bl(info.active_since.has_value());
            if (info.active_since.has_value()) {
                core.i32(static_cast<int32_t>(*info.active_since));
            }
            break;
        }
        default: {
            raw_cache.clear();
            vb_cache.Clear();
            core.u8(0xCC);
            break;
        }
        }
    }

    check_eq("vb_cache_forks", core.b, call(lean_vb_cache_forks, rec));
}

int fuzz_buried_height(FuzzIn& in, uint32_t max_h)
{
    uint8_t m = in.u8() % 10;
    if (m == 0) return std::numeric_limits<int>::max();
    if (m == 1) return 0;
    if (m == 2) return 1;
    if (m == 3) return -1;
    if (m == 4) return static_cast<int>(max_h);
    if (m == 5) return static_cast<int>(max_h + 1);
    if (m == 6) return static_cast<int>(max_h + 2);
    return static_cast<int>(in.u8() % (max_h + 6));
}

Consensus::BuriedDeployment fuzz_valid_buried(FuzzIn& in)
{
    static constexpr Consensus::BuriedDeployment kValid[] = {
        Consensus::DEPLOYMENT_HEIGHTINCB,
        Consensus::DEPLOYMENT_CLTV,
        Consensus::DEPLOYMENT_DERSIG,
        Consensus::DEPLOYMENT_CSV,
        Consensus::DEPLOYMENT_SEGWIT,
    };
    return kValid[in.u8() % 5];
}

int16_t fuzz_any_buried_i16(FuzzIn& in)
{
    uint8_t m = in.u8() % 12;
    if (m == 0) return std::numeric_limits<int16_t>::min();
    if (m == 1) return static_cast<int16_t>(Consensus::DEPLOYMENT_CLTV);
    if (m == 2) return static_cast<int16_t>(Consensus::DEPLOYMENT_DERSIG);
    if (m == 3) return static_cast<int16_t>(Consensus::DEPLOYMENT_CSV);
    if (m == 4) return static_cast<int16_t>(Consensus::DEPLOYMENT_SEGWIT);
    if (m == 5) return static_cast<int16_t>(Consensus::DEPLOYMENT_SEGWIT + 1);
    if (m == 6) return -1;
    if (m == 7) return 0;
    if (m == 8) return 1;
    if (m == 9) return std::numeric_limits<int16_t>::max();
    return static_cast<int16_t>(in.u16());
}

uint16_t fuzz_any_bip9_u16(FuzzIn& in)
{
    uint8_t m = in.u8() % 6;
    if (m == 0) return 0;
    if (m == 1) return static_cast<uint16_t>(Consensus::MAX_VERSION_BITS_DEPLOYMENTS);
    if (m == 2) return static_cast<uint16_t>(Consensus::MAX_VERSION_BITS_DEPLOYMENTS + 1);
    if (m == 3) return std::numeric_limits<uint16_t>::max();
    return in.u16();
}

void fuzz_deploy_status(FuzzIn& in)
{
    int bit = static_cast<int>(in.u8() % 29);
    BlockTree tree = fuzz_block_tree(in, bit, true);
    Consensus::BIP9Deployment dep = fuzz_deployment(in, tree, bit);

    Consensus::Params params{};
    params.BIP34Height = fuzz_buried_height(in, tree.max_height);
    params.BIP65Height = fuzz_buried_height(in, tree.max_height);
    params.BIP66Height = fuzz_buried_height(in, tree.max_height);
    params.CSVHeight = fuzz_buried_height(in, tree.max_height);
    params.SegwitHeight = fuzz_buried_height(in, tree.max_height);
    params.vDeployments[Consensus::DEPLOYMENT_TESTDUMMY] = dep;

    VersionBitsCache vb_cache;
    uint32_t opCount = 6 + (in.u8() % 24);

    Wr rec;
    rec.i32(static_cast<int32_t>(params.BIP34Height));
    rec.i32(static_cast<int32_t>(params.BIP65Height));
    rec.i32(static_cast<int32_t>(params.BIP66Height));
    rec.i32(static_cast<int32_t>(params.CSVHeight));
    rec.i32(static_cast<int32_t>(params.SegwitHeight));
    write_params(rec, dep);
    rec.u32(static_cast<uint32_t>(Consensus::MAX_VERSION_BITS_DEPLOYMENTS));
    write_block_tree(rec, tree);
    rec.u32(opCount);

    Consensus::Params core_params = params;
    if (g_cal_buried_off_by_one) {
        auto bump = [](int& h) {
            if (h < std::numeric_limits<int>::max()) ++h;
        };
        bump(core_params.BIP34Height);
        bump(core_params.BIP65Height);
        bump(core_params.BIP66Height);
        bump(core_params.CSVHeight);
        bump(core_params.SegwitHeight);
    }

    Wr core;
    for (uint32_t i = 0; i < opCount; ++i) {
        uint8_t opKind = in.u8() % 9;
        rec.u8(opKind);
        switch (opKind) {
        case 0: {
            int16_t raw = fuzz_any_buried_i16(in);
            rec.i32(static_cast<int32_t>(raw));
            bool ok = Consensus::ValidDeployment(static_cast<Consensus::BuriedDeployment>(raw));
            core.bl(ok);
            break;
        }
        case 1: {
            uint16_t raw = fuzz_any_bip9_u16(in);
            rec.u32(static_cast<uint32_t>(raw));
            bool ok = Consensus::ValidDeployment(static_cast<Consensus::DeploymentPos>(raw));
            core.bl(ok);
            break;
        }
        case 2: {
            int16_t raw = fuzz_any_buried_i16(in);
            rec.i32(static_cast<int32_t>(raw));
            int h = core_params.DeploymentHeight(static_cast<Consensus::BuriedDeployment>(raw));
            core.i32(static_cast<int32_t>(h));
            break;
        }
        case 3: {
            Consensus::BuriedDeployment bdep = fuzz_valid_buried(in);
            rec.i32(static_cast<int32_t>(bdep));
            bool en = DeploymentEnabled(core_params, bdep);
            core.bl(en);
            break;
        }
        case 4: {
            bool en = DeploymentEnabled(core_params, Consensus::DEPLOYMENT_TESTDUMMY);
            core.bl(en);
            break;
        }
        case 5: {
            Consensus::BuriedDeployment bdep = fuzz_valid_buried(in);
            int32_t prev = fuzz_opt_node_id(in, tree.nodes.size());
            rec.i32(static_cast<int32_t>(bdep));
            rec.i32(prev);
            bool act = DeploymentActiveAfter(node_ptr(tree, prev), core_params, bdep, vb_cache);
            core.bl(act);
            break;
        }
        case 6: {
            Consensus::BuriedDeployment bdep = fuzz_valid_buried(in);
            uint32_t blkId = in.u8() % static_cast<uint32_t>(tree.nodes.size());
            rec.i32(static_cast<int32_t>(bdep));
            rec.u32(blkId);
            bool act = DeploymentActiveAt(tree.nodes[blkId], core_params, bdep, vb_cache);
            core.bl(act);
            break;
        }
        case 7: {
            int32_t prev = fuzz_opt_node_id(in, tree.nodes.size());
            rec.i32(prev);
            bool act = DeploymentActiveAfter(node_ptr(tree, prev), core_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
            core.bl(act);
            break;
        }
        default: {
            uint32_t blkId = in.u8() % static_cast<uint32_t>(tree.nodes.size());
            rec.u32(blkId);
            bool act = DeploymentActiveAt(tree.nodes[blkId], core_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
            core.bl(act);
            break;
        }
        }
    }

    check_eq("deploy_status", core.b, call(lean_deploy_status, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 5);
    switch (mode) {
    case 0: fuzz_vb_state(in); break;
    case 1: fuzz_vb_since(in); break;
    case 2: fuzz_vb_stats(in); break;
    case 3: fuzz_vb_cache_forks(in); break;
    case 4: fuzz_deploy_status(in); break;
    }
    return 0;
}
