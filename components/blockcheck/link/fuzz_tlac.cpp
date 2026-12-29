#include "../../../tools/fuzz_tlac_common.h"
#include "blockcheck_cfg.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cstring>
#include <functional>
#include <memory>
#include <set>
#include <string>
#include <vector>

#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/consensus.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <crypto/sha256.h>
#include <hash.h>
#include <kernel/caches.h>
#include <kernel/mempool_options.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <util/time.h>
#include <validation.h>
#include "../../../tools/fuzz_core_node_env.h"

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"blockcheck_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr size_t MAX_FUZZ_STEPS{24};
constexpr int64_t T0{1600000000};

CScript MakeP2WSHTrue(CScript& witness_script_out)
{
    witness_script_out = CScript() << OP_TRUE;
    uint256 h;
    CSHA256().Write(witness_script_out.data(), witness_script_out.size()).Finalize(h.begin());
    return CScript() << OP_0 << ToByteVector(h);
}

int64_t ModelMtp(int b, const std::vector<int>& par, const std::vector<int64_t>& btime, const std::vector<int64_t>& base_times)
{
    std::vector<int64_t> win;
    int cur = b;
    while (cur != 0 && win.size() < 11) {
        win.push_back(btime[cur]);
        cur = par[cur];
    }
    size_t need = 11 - win.size();
    for (size_t i = base_times.size() - need; i < base_times.size(); ++i) {
        win.push_back(base_times[i]);
    }
    std::sort(win.begin(), win.end());
    return win[win.size() / 2];
}

CAmount ModelSubsidy(int height, int interval)
{
    int halvings = height / interval;
    if (halvings >= 64) return 0;
    int64_t btc = 50;
    int64_t sat = 0;
    for (int i = 0; i < halvings && (btc > 0 || sat > 0); ++i) {
        int64_t total_sat = (btc % 2) * COIN + sat;
        btc /= 2;
        sat = total_sat / 2;
    }
    return btc * COIN + sat;
}

std::shared_ptr<const CBlock> FreshBlock(const std::shared_ptr<const CBlock>& src)
{
    auto copy = std::make_shared<CBlock>(*src);
    copy->fChecked = false;
    copy->m_checked_merkle_root = false;
    copy->m_checked_witness_commitment = false;
    return copy;
}

struct Fixtures {
    fs::path root;
    fs::path template_dir;
    std::vector<int> par;
    std::vector<int64_t> btime;
    std::vector<int64_t> base_times;
    std::vector<int> heights;
    std::vector<uint256> hashes;
    std::vector<std::shared_ptr<const CBlock>> honest;
    std::vector<std::shared_ptr<const CBlock>> mut_merkle;
    std::vector<std::shared_ptr<const CBlock>> bad_wit;
    std::vector<std::shared_ptr<const CBlock>> bad_hdr;
};

void BuildFixtures(Fixtures& fx, const fs::path& base_tmp)
{
    fx.root = base_tmp / fs::PathFromString("bc_fx_" + std::to_string(::getpid()));
    fs::create_directories(fx.root);
    fx.template_dir = fx.root / "template";

    fx.par = bc_par();
    fx.btime = bc_blk_time();
    fx.base_times = bc_base_times();
    const auto bver = bc_blk_ver();
    const auto pow_ok = bc_pow_ok();
    const auto cb_ok = bc_cb_ok();
    const auto wit_ok = bc_wit_ok();
    const auto wt_ok = bc_wt_ok();

    SetMockTime(std::chrono::seconds{T0 + fx.base_times.back()});

    tlac_core_env::DiskTestingSetup setup;
    ChainstateManager& cm = *Assert(setup.m_node.chainman);
    const Consensus::Params& consensus = cm.GetParams().GetConsensus();
    Assert(consensus.nSubsidyHalvingInterval == BC_HALVING_INTERVAL);

    for (int h : {0, 1, 149, 150, 300, 150 * 32, 150 * 33, 150 * 64, 150 * 65}) {
        Assert(GetBlockSubsidy(h, consensus) == ModelSubsidy(h, BC_HALVING_INTERVAL));
    }

    CScript wit_script;
    CScript p2wsh_true = MakeP2WSHTrue(wit_script);
    std::vector<Txid> coinbase_txids(BC_BASE_HEIGHT + 1);

    uint256 prev_hash;
    {
        LOCK(::cs_main);
        prev_hash = cm.ActiveTip()->GetBlockHash();
    }

    const int tail_start = BC_BASE_HEIGHT - static_cast<int>(fx.base_times.size()) + 1;
    for (int h = 1; h <= BC_BASE_HEIGHT; ++h) {
        CBlock blk;
        blk.nVersion = 4;
        blk.hashPrevBlock = prev_hash;
        if (h < tail_start) {
            blk.nTime = static_cast<uint32_t>(T0 - 1000 + h * 10);
        } else {
            blk.nTime = static_cast<uint32_t>(T0 + fx.base_times[h - tail_start]);
        }
        blk.nBits = 0x207fffff;
        blk.nNonce = 0;

        CMutableTransaction cb;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << h << OP_0;
        cb.vout.resize(1);
        cb.vout[0].nValue = GetBlockSubsidy(h, consensus);
        cb.vout[0].scriptPubKey = p2wsh_true;

        CTransactionRef cb_ref = MakeTransactionRef(std::move(cb));
        coinbase_txids[h] = cb_ref->GetHash();
        blk.vtx.push_back(cb_ref);
        blk.hashMerkleRoot = BlockMerkleRoot(blk);
        while (!CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) {
            ++blk.nNonce;
        }
        if (h == 1) {
            Assert(GetWitnessCommitmentIndex(blk) == NO_WITNESS_COMMITMENT);
        }
        auto pblk = std::make_shared<const CBlock>(blk);
        bool new_blk = false;
        Assert(cm.ProcessNewBlock(pblk, true, true, &new_blk));
        prev_hash = blk.GetHash();
    }

    {
        LOCK(::cs_main);
        const CBlockIndex* tip0 = cm.ActiveTip();
        Assert(tip0 != nullptr && tip0->nHeight == BC_BASE_HEIGHT);
        Assert(tip0->GetMedianTimePast() == T0 + ModelMtp(0, fx.par, fx.btime, fx.base_times));
        cm.ActiveChainstate().ForceFlushStateToDisk();
    }
    tlac_core_env::copy_dir(cm.m_options.datadir, fx.template_dir);

    fx.heights.resize(BC_N + 1, BC_BASE_HEIGHT);
    fx.hashes.resize(BC_N + 1);
    fx.hashes[0] = prev_hash;
    fx.honest.resize(BC_N + 1);
    fx.mut_merkle.resize(BC_N + 1);
    fx.bad_wit.resize(BC_N + 1);
    fx.bad_hdr.resize(BC_N + 1);

    const std::vector<unsigned char> nonce(32, 0x00);

    for (int b = 1; b <= BC_N; ++b) {
        int p = fx.par[b];
        int height = fx.heights[p] + 1;
        fx.heights[b] = height;

        CMutableTransaction tx1;
        tx1.vin.resize(1);
        tx1.vin[0].prevout = COutPoint(coinbase_txids[2 * b - 1], 0);
        std::vector<std::vector<unsigned char>> tx1_stack;
        tx1_stack.emplace_back(wit_script.begin(), wit_script.end());
        if (wt_ok.count(b) == 0) {
            for (int k = 0; k < 41; ++k) {
                tx1_stack.emplace_back(100000, static_cast<unsigned char>(k + 1));
            }
        }
        tx1.vin[0].scriptWitness = CScriptWitness{std::move(tx1_stack)};
        tx1.vout.resize(1);
        tx1.vout[0].nValue = 49 * COIN;
        tx1.vout[0].scriptPubKey = CScript() << OP_TRUE;

        CMutableTransaction tx2;
        tx2.vin.resize(1);
        tx2.vin[0].prevout = COutPoint(coinbase_txids[2 * b], 0);
        tx2.vin[0].scriptWitness = CScriptWitness{{std::vector<unsigned char>(wit_script.begin(), wit_script.end())}};
        tx2.vout.resize(1);
        tx2.vout[0].nValue = 49 * COIN;
        tx2.vout[0].scriptPubKey = CScript() << OP_TRUE;

        CMutableTransaction cb;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        int cb_h = cb_ok.count(b) ? height : (height + 99);
        cb.vin[0].scriptSig = CScript() << cb_h << b << OP_0;
        cb.vin[0].scriptWitness = CScriptWitness{{nonce}};
        cb.vout.resize(1);
        cb.vout[0].nValue = GetBlockSubsidy(height, consensus) + 2 * COIN;
        cb.vout[0].scriptPubKey = CScript() << OP_TRUE;

        CBlock blk;
        blk.vtx.push_back(MakeTransactionRef(cb));
        blk.vtx.push_back(MakeTransactionRef(std::move(tx1)));
        blk.vtx.push_back(MakeTransactionRef(std::move(tx2)));

        uint256 wroot = BlockWitnessMerkleRoot(blk);
        uint256 commit;
        CHash256().Write(wroot).Write(nonce).Finalize(commit);
        if (wit_ok.count(b) == 0) {
            commit.begin()[0] ^= 0xFF;
        }

        CTxOut dummy_out;
        dummy_out.nValue = 0;
        dummy_out.scriptPubKey.resize(MINIMUM_WITNESS_COMMITMENT);
        dummy_out.scriptPubKey[0] = OP_RETURN;
        dummy_out.scriptPubKey[1] = 0x24;
        dummy_out.scriptPubKey[2] = 0xaa;
        dummy_out.scriptPubKey[3] = 0x21;
        dummy_out.scriptPubKey[4] = 0xa9;
        dummy_out.scriptPubKey[5] = 0xed;
        std::memset(&dummy_out.scriptPubKey[6], 0x55, 32);

        CTxOut wit_out;
        wit_out.nValue = 0;
        wit_out.scriptPubKey.resize(MINIMUM_WITNESS_COMMITMENT);
        wit_out.scriptPubKey[0] = OP_RETURN;
        wit_out.scriptPubKey[1] = 0x24;
        wit_out.scriptPubKey[2] = 0xaa;
        wit_out.scriptPubKey[3] = 0x21;
        wit_out.scriptPubKey[4] = 0xa9;
        wit_out.scriptPubKey[5] = 0xed;
        std::memcpy(&wit_out.scriptPubKey[6], commit.begin(), 32);

        if (b == 1) {
            cb.vout.push_back(dummy_out);
            cb.vout.push_back(wit_out);
        } else {
            cb.vout.push_back(wit_out);
        }
        blk.vtx[0] = MakeTransactionRef(std::move(cb));
        Assert(GetWitnessCommitmentIndex(blk) == (b == 1 ? 2 : 1));

        blk.nVersion = bver[b];
        blk.hashPrevBlock = fx.hashes[p];
        blk.nTime = static_cast<uint32_t>(T0 + fx.btime[b]);
        blk.nBits = 0x207fffff;
        blk.nNonce = 0;

        bool merkle_mut = false;
        blk.hashMerkleRoot = BlockMerkleRoot(blk, &merkle_mut);
        Assert(!merkle_mut);

        if (pow_ok.count(b) != 0) {
            while (!CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) ++blk.nNonce;
        } else {
            while (CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) ++blk.nNonce;
        }

        if (wt_ok.count(b) == 0) {
            Assert(GetBlockWeight(blk) > MAX_BLOCK_WEIGHT);
            Assert(::GetSerializeSize(TX_NO_WITNESS(blk)) * WITNESS_SCALE_FACTOR <= MAX_BLOCK_WEIGHT);
        }

        fx.hashes[b] = blk.GetHash();
        fx.honest[b] = std::make_shared<const CBlock>(blk);

        CBlock m = blk;
        m.vtx.push_back(m.vtx.back());
        bool fmut = false;
        uint256 mroot = BlockMerkleRoot(m, &fmut);
        Assert(fmut && mroot == blk.hashMerkleRoot && m.GetHash() == blk.GetHash());
        Assert(IsBlockMutated(m, true));
        fx.mut_merkle[b] = std::make_shared<const CBlock>(m);

        CBlock w = blk;
        CMutableTransaction mcb(*w.vtx[0]);
        std::vector<unsigned char> bad_nonce = nonce;
        bad_nonce[0] ^= 0x01;
        mcb.vin[0].scriptWitness = CScriptWitness{{bad_nonce}};
        w.vtx[0] = MakeTransactionRef(std::move(mcb));
        Assert(w.GetHash() == blk.GetHash());
        Assert(IsBlockMutated(w, true));
        fx.bad_wit[b] = std::make_shared<const CBlock>(w);

        CBlock bh = blk;
        ++bh.nNonce;
        while (CheckProofOfWork(bh.GetHash(), bh.nBits, consensus)) ++bh.nNonce;
        fx.bad_hdr[b] = std::make_shared<const CBlock>(bh);
    }
}

tlac_core_env::NodeEnvOptions bc_node_opts()
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.use_global_args = true;
    opts.create_blocks_dir = false;
    opts.use_xor = true;
    opts.check_blocks = -1;
    opts.activate_best_chain = false;
    return opts;
}

std::string ClassifyState(bool ok, const BlockValidationState& state)
{
    if (ok) return "ok";
    switch (state.GetResult()) {
    case BlockValidationResult::BLOCK_MUTATED:
        return "mutated_drop";
    case BlockValidationResult::BLOCK_CONSENSUS:
    case BlockValidationResult::BLOCK_CACHED_INVALID:
        return "invalid_poison";
    case BlockValidationResult::BLOCK_INVALID_HEADER:
    case BlockValidationResult::BLOCK_TIME_FUTURE:
    case BlockValidationResult::BLOCK_MISSING_PREV:
    case BlockValidationResult::BLOCK_INVALID_PREV:
    case BlockValidationResult::BLOCK_HEADER_LOW_WORK:
        return "header_reject";
    default:
        return "other";
    }
}

struct ObsState {
    uint32_t hdr_mask{0};
    uint32_t valid_data_mask{0};
    uint32_t poisoned_mask{0};
    uint32_t is_valid_tree_mask{0};
    uint32_t is_valid_tx_mask{0};
    std::string out{"ok"};

    bool operator==(const ObsState&) const = default;
};

struct CoreHarness {
    std::string tmpdir;
    Fixtures fx;
    fs::path work_dir;
    tlac_core_env::CoreNodeEnv env;

    CoreHarness()
    {
        tmpdir = init_pid_tmp("bc_fuzz_tlac");
        BuildFixtures(fx, fs::PathFromString(tmpdir));
        work_dir = fx.root / "work";
    }

    ~CoreHarness()
    {
        env.Stop();
        cleanup_pid_tmp();
    }

    void Reset()
    {
        SetMockTime(std::chrono::seconds{T0 + fx.base_times.back()});
        env.Stop();
        tlac_core_env::copy_dir(fx.template_dir, work_dir);
        Assert(env.Start(work_dir, bc_node_opts()));
    }

    ObsState Observe(const std::string& out)
    {
        ChainstateManager& cm = *Assert(env.ctx.chainman);
        const Consensus::Params& consensus = cm.GetParams().GetConsensus();
        LOCK(::cs_main);
        ObsState o;
        o.out = out;
        for (int b = 0; b <= BC_N; ++b) {
            const CBlockIndex* p = cm.m_blockman.LookupBlockIndex(fx.hashes[b]);
            if (p != nullptr) {
                o.hdr_mask |= (1u << b);
                if ((p->nStatus & BLOCK_HAVE_DATA) && ((p->nStatus & BLOCK_VALID_MASK) >= BLOCK_VALID_TRANSACTIONS)) {
                    o.valid_data_mask |= (1u << b);
                }
                if (p->nStatus & BLOCK_FAILED_VALID) {
                    o.poisoned_mask |= (1u << b);
                }
                if (p->IsValid(BLOCK_VALID_TREE)) {
                    o.is_valid_tree_mask |= (1u << b);
                }
                if (p->IsValid(BLOCK_VALID_TRANSACTIONS) && (p->nStatus & BLOCK_HAVE_DATA)) {
                    o.is_valid_tx_mask |= (1u << b);
                }
                Assert(p->GetMedianTimePast() == T0 + ModelMtp(b, fx.par, fx.btime, fx.base_times));
                Assert(GetBlockSubsidy(p->nHeight, consensus) == ModelSubsidy(p->nHeight, BC_HALVING_INTERVAL));
            }
        }
        return o;
    }

    ObsState Step(const std::string& op, int blk, const std::string& mode)
    {
        ChainstateManager& cm = *Assert(env.ctx.chainman);
        SetMockTime(std::chrono::seconds{T0 + fx.base_times.back()});

        if (op == "hdr") {
            const CBlockHeader& hdr = (mode == "bad_header") ? static_cast<const CBlockHeader&>(*fx.bad_hdr[blk])
                                                             : static_cast<const CBlockHeader&>(*fx.honest[blk]);
            BlockValidationState state;
            std::array<CBlockHeader, 1> hdrs{hdr};
            bool ok = cm.ProcessNewBlockHeaders(hdrs, true, state);
            return Observe(ClassifyState(ok, state));
        }

        if (op == "blk") {
            std::shared_ptr<const CBlock> chosen;
            if (mode == "honest") chosen = FreshBlock(fx.honest[blk]);
            else if (mode == "mutated_merkle") chosen = FreshBlock(fx.mut_merkle[blk]);
            else if (mode == "bad_witness_commit") chosen = FreshBlock(fx.bad_wit[blk]);
            else if (mode == "bad_header") chosen = FreshBlock(fx.bad_hdr[blk]);
            else std::abort();

            if (mode == "mutated_merkle") {
                BlockValidationState cb_state;
                bool cb_ok = CheckBlock(*FreshBlock(chosen), cb_state, cm.GetParams().GetConsensus());
                Assert(!cb_ok && cb_state.GetResult() == BlockValidationResult::BLOCK_MUTATED);
            }

            BlockValidationState state;
            bool ok = false;
            {
                LOCK(::cs_main);
                CBlockIndex* pindex = nullptr;
                ok = cm.AcceptBlock(chosen, state, &pindex, true, nullptr, nullptr, true);
            }
            if (ok && mode == "honest") {
                bool pnb_ok = cm.ProcessNewBlock(FreshBlock(chosen), true, true, nullptr);
                Assert(pnb_ok);
            }
            return Observe(ClassifyState(ok, state));
        }

        if (op == "reconsider") {
            {
                LOCK(::cs_main);
                CBlockIndex* pindex = cm.m_blockman.LookupBlockIndex(fx.hashes[blk]);
                Assert(pindex != nullptr);
                cm.ActiveChainstate().ResetBlockFailureFlags(pindex);
                cm.RecalculateBestHeader();
            }
            return Observe("ok");
        }

        std::abort();
    }
};

struct VarIdx {
    int hdrOk, validData, invalidPoisoned;
    int evOp, evBlk, evMode, evOut;
};

CoreHarness* g_core = nullptr;
VarIdx g_v;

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

ObsState ExtractModel(const tlac_v* vs)
{
    ObsState o;
    o.hdr_mask = to_int_mask32(vs[g_v.hdrOk]);
    o.valid_data_mask = to_int_mask32(vs[g_v.validData]);
    o.poisoned_mask = to_int_mask32(vs[g_v.invalidPoisoned]);
    o.is_valid_tree_mask = o.hdr_mask & ~o.poisoned_mask;
    o.is_valid_tx_mask = o.valid_data_mask & ~o.poisoned_mask;
    o.out = as_str(vs[g_v.evOut]);
    return o;
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    std::atexit(cleanup_all);
    init_model();
    g_v.hdrOk = var_index("hdrOk");
    g_v.validData = var_index("validData");
    g_v.invalidPoisoned = var_index("invalidPoisoned");
    g_v.evOp = var_index("evOp");
    g_v.evBlk = var_index("evBlk");
    g_v.evMode = var_index("evMode");
    g_v.evOut = var_index("evOut");
}

int run_bfs_mode()
{
    auto on_reset = [&](size_t) -> bool {
        CoreHarness& h = get_core();
        h.Reset();
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState c_obs = h.Observe("ok");
        ObsState m_obs = ExtractModel(vs.data());
        if (!(c_obs == m_obs)) return mismatch(false, "blockcheck init mismatch");
        return true;
    };
    auto on_step = [&](const char* act_name, size_t step_idx) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        std::string op = as_str(vs[g_v.evOp]);
        int blk = as_i32(vs[g_v.evBlk]);
        std::string mode = as_str(vs[g_v.evMode]);
        ObsState c_obs = get_core().Step(op, blk, mode);
        ObsState m_obs = ExtractModel(vs.data());
        if (!(c_obs == m_obs)) {
            return mismatch(false,
                            "blockcheck mismatch step %zu (%s op=%s blk=%d mode=%s): "
                            "core=(hdr=0x%x vd=0x%x p=0x%x vt=0x%x vtx=0x%x out=%s) "
                            "model=(hdr=0x%x vd=0x%x p=0x%x vt=0x%x vtx=0x%x out=%s)",
                            step_idx, act_name ? act_name : "?", op.c_str(), blk, mode.c_str(),
                            c_obs.hdr_mask, c_obs.valid_data_mask, c_obs.poisoned_mask, c_obs.is_valid_tree_mask, c_obs.is_valid_tx_mask, c_obs.out.c_str(),
                            m_obs.hdr_mask, m_obs.valid_data_mask, m_obs.poisoned_mask, m_obs.is_valid_tree_mask, m_obs.is_valid_tx_mask, m_obs.out.c_str());
        }
        return true;
    };
    return run_bfs(on_reset, on_step, cleanup_all);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    CoreHarness& h = get_core();
    auto on_reset = [&](size_t) {
        h.Reset();
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        if (!(h.Observe("ok") == ExtractModel(vs.data()))) std::abort();
    };
    auto on_step = [&](const char* act_name, size_t step_idx) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        std::string op = as_str(vs[g_v.evOp]);
        int blk = as_i32(vs[g_v.evBlk]);
        std::string mode = as_str(vs[g_v.evMode]);
        ObsState c_obs = h.Step(op, blk, mode);
        ObsState m_obs = ExtractModel(vs.data());
        if (!(c_obs == m_obs)) {
            mismatch(true, "blockcheck fuzz mismatch step %zu (%s op=%s blk=%d mode=%s)",
                     step_idx, act_name ? act_name : "?", op.c_str(), blk, mode.c_str());
        }
        return true;
    };
    return run_fuzz_trace(data, size, MAX_FUZZ_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
