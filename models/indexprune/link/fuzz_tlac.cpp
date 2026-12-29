#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

#include <blockfilter.h>
#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <crypto/muhash.h>
#include <flatfile.h>
#include <interfaces/chain.h>
#include <kernel/caches.h>
#include <kernel/coinstats.h>
#include <kernel/mempool_options.h>
#include <kernel/types.h>
#include <logging.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <sync.h>
#include <txmempool.h>
#include <uint256.h>
#include <undo.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <util/task_runner.h>
#include <validationinterface.h>

#define private public
#define protected public
#include <dbwrapper.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <validation.h>
#include <index/base.h>
#include <index/blockfilterindex.h>
#include <index/coinstatsindex.h>
#include <index/txindex.h>
#include <index/txospenderindex.h>
#undef protected
#undef private

#include "../../../tools/fuzz_index_fixtures.h"

extern const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
extern const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"indexprune_fuzz_tlac"};
};

#ifndef IP_PRUNE_MODE
#define IP_PRUNE_MODE 1
#endif
#ifndef IP_BASE_H
#define IP_BASE_H 300
#endif
#ifndef IP_INIT_CKPT
#define IP_INIT_CKPT 0
#endif

namespace {

using namespace tlac_common;

constexpr bool CFG_PRUNE = (IP_PRUNE_MODE != 0);
constexpr int CFG_BASE_H = IP_BASE_H;
constexpr bool CFG_INIT_CKPT = (IP_INIT_CKPT != 0);
constexpr int CFG_N = 5;
constexpr int CKPT_H = 23;
constexpr size_t MAX_STEPS = 24;
constexpr CAmount HALF_COIN = COIN / 2;

class SignalProbe final : public CValidationInterface
{
public:
    bool hit{false};
    int kind{0};
    uint256 blk_hash{};

    void ResetHit()
    {
        hit = false;
        kind = 0;
        blk_hash = uint256{};
    }

protected:
    void BlockConnected(const kernel::ChainstateRole& role, const std::shared_ptr<const CBlock>&, const CBlockIndex* pindex) override
    {
        if (!role.validated) return;
        hit = true;
        kind = 1;
        blk_hash = pindex ? pindex->GetBlockHash() : uint256{};
    }

    void ChainStateFlushed(const kernel::ChainstateRole& role, const CBlockLocator&) override
    {
        if (!role.validated) return;
        hit = true;
        kind = 2;
        blk_hash = uint256{};
    }
};

tlac_core_env::NodeEnvOptions ip_node_opts(bool prune, bool use_step_runner, SignalProbe* probe)
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.reset_interrupt = true;
    opts.signals = use_step_runner ? tlac_core_env::SignalMode::MANUAL : tlac_core_env::SignalMode::IMMEDIATE;
    opts.register_interface = use_step_runner ? probe : nullptr;
    opts.worker_threads_num = 0;
    opts.prune_target = prune ? node::BlockManager::PRUNE_TARGET_MANUAL : 0;
    opts.fast_prune = prune;
    opts.block_tree_cache_bytes = 512 * 1024;
    opts.coins_cache_bytes = 4_MiB;
    opts.prune = prune;
    opts.clear_runner_after_load = use_step_runner;
    opts.sync_signals_after_load = !use_step_runner;
    return opts;
}

struct BlockFixtures : tlac_index_fx::IndexBlockSet<CFG_N> {
    std::array<Txid, CFG_N> key_txids;
    std::array<uint256, CFG_N> filter_headers;
    std::array<uint256, CFG_N> muhashes;
    uint256 ckpt_hash{};
    COutPoint outpoint_0;
    COutPoint outpoint_1;
    Coin coin_0;
    Coin coin_1;

    void Build(
        const std::shared_ptr<const CBlock>& base_tip,
        const COutPoint& op0,
        const Coin& c0,
        const COutPoint& op1,
        const Coin& c1,
        const uint256& base_filter_hdr,
        const MuHash3072& base_muhash,
        const uint256& ckpt_h,
        const Consensus::Params& consensus)
    {
        const CScript spk = CScript() << OP_TRUE;
        outpoint_0 = op0;
        outpoint_1 = op1;
        coin_0 = c0;
        coin_1 = c1;
        ckpt_hash = ckpt_h;
        blocks[0] = base_tip;
        key_txids[0] = base_tip->vtx[0]->GetHash();

        CMutableTransaction m1;
        m1.nLockTime = 1;
        m1.vin.emplace_back(outpoint_0);
        m1.vout.emplace_back(49 * COIN, spk);
        CTransactionRef tx1 = MakeTransactionRef(std::move(m1));
        blocks[1] = tlac_core_env::make_regtest_block(*blocks[0], CFG_BASE_H + 1, {tx1}, 1 * COIN, 11, spk, consensus);
        key_txids[1] = tx1->GetHash();

        CMutableTransaction m2;
        m2.nLockTime = 2;
        m2.vin.emplace_back(outpoint_1);
        m2.vout.emplace_back(49 * COIN, spk);
        CTransactionRef tx2 = MakeTransactionRef(std::move(m2));
        blocks[2] = tlac_core_env::make_regtest_block(*blocks[1], CFG_BASE_H + 2, {tx2}, 1 * COIN, 12, spk, consensus);
        key_txids[2] = tx2->GetHash();

        CMutableTransaction m3;
        m3.nLockTime = 3;
        m3.vin.emplace_back(outpoint_1);
        m3.vout.emplace_back(49 * COIN, spk);
        CTransactionRef tx3 = MakeTransactionRef(std::move(m3));
        blocks[3] = tlac_core_env::make_regtest_block(*blocks[1], CFG_BASE_H + 2, {tx3}, 1 * COIN, 21, spk, consensus);
        key_txids[3] = tx3->GetHash();

        blocks[4] = tlac_core_env::make_regtest_block(*blocks[3], CFG_BASE_H + 3, {}, 0, 22, spk, consensus);
        key_txids[4] = blocks[4]->vtx[0]->GetHash();

        PopulateHashMap();

        filter_headers[0] = base_filter_hdr;
        auto compute_hdr = [&](int b, int parent, const Coin* spent_coin) {
            CBlockUndo undo;
            if (spent_coin) {
                CTxUndo txu;
                txu.vprevout.push_back(*spent_coin);
                undo.vtxundo.push_back(std::move(txu));
            }
            BlockFilter f(BlockFilterType::BASIC, *blocks[b], undo);
            filter_headers[b] = f.ComputeHeader(filter_headers[parent]);
        };
        compute_hdr(1, 0, &coin_0);
        compute_hdr(2, 1, &coin_1);
        compute_hdr(3, 1, &coin_1);
        compute_hdr(4, 3, nullptr);

        auto apply_mh = [&](MuHash3072 mh, int b, const COutPoint* spent_op, const Coin* spent_coin) -> MuHash3072 {
            const CBlock& blk = *blocks[b];
            const int h = CFG_BASE_H + (b == 4 ? 3 : (b >= 2 ? 2 : (b == 1 ? 1 : 0)));
            for (size_t i = 0; i < blk.vtx.size(); ++i) {
                const auto& tx = blk.vtx[i];
                bool is_cb = tx->IsCoinBase();
                for (uint32_t j = 0; j < tx->vout.size(); ++j) {
                    const CTxOut& out = tx->vout[j];
                    if (out.scriptPubKey.IsUnspendable()) continue;
                    kernel::ApplyCoinHash(mh, COutPoint(tx->GetHash(), j), Coin(out, h, is_cb));
                }
            }
            if (spent_op && spent_coin) {
                kernel::RemoveCoinHash(mh, *spent_op, *spent_coin);
            }
            return mh;
        };

        MuHash3072 mh0 = base_muhash;
        mh0.Finalize(muhashes[0]);
        MuHash3072 mh1 = apply_mh(mh0, 1, &outpoint_0, &coin_0);
        mh1.Finalize(muhashes[1]);
        MuHash3072 mh2 = apply_mh(mh1, 2, &outpoint_1, &coin_1);
        mh2.Finalize(muhashes[2]);
        MuHash3072 mh3 = apply_mh(mh1, 3, &outpoint_1, &coin_1);
        mh3.Finalize(muhashes[3]);
        MuHash3072 mh4 = apply_mh(mh3, 4, nullptr, nullptr);
        mh4.Finalize(muhashes[4]);
    }
};

struct VarIdx {
    int started{-1};
    int haveData{-1};
    int haveUndo{-1};
    int activeTip{-1};
    int flushedTip{-1};
    int filePruned{-1};
    int havePruned{-1};
    int readErr{-1};
    int vsQ{-1};
    int bfiEnabled{-1};
    int bfiInitFailed{-1};
    int bfiSynced{-1};
    int bfiBest{-1};
    int bfiDbBest{-1};
    int bfiAtCkpt{-1};
    int bfiDbAtCkpt{-1};
    int bfiLock{-1};
    int csiEnabled{-1};
    int csiSynced{-1};
    int csiBest{-1};
    int csiDbBest{-1};
    int csiAmount{-1};
    int csiUnspendables{-1};
    int csiSubsidy{-1};
    int csiLock{-1};
    int txiEnabled{-1};
    int txiRejected{-1};
    int txiSynced{-1};
    int txiBest{-1};
    int txiDbBest{-1};
    int tsiEnabled{-1};
    int tsiRejected{-1};
    int tsiSynced{-1};
    int tsiBest{-1};
    int tsiDbBest{-1};
    int tsiSpender1{-1};
};

struct CoreHarness {
    fs::path root;
    fs::path tpl_base;
    fs::path template_dir;
    fs::path run_base;
    fs::path run_net;
    SignalProbe probe;
    tlac_core_env::CoreNodeEnv node;
    std::unique_ptr<BlockFilterIndex> bfi;
    std::unique_ptr<CoinStatsIndex> csi;
    std::unique_ptr<TxIndex> txi;
    std::unique_ptr<TxoSpenderIndex> tsi;
    BlockFixtures fx;
    bool base_ready{false};
    bool started{false};
    bool bfi_init_failed{false};
    bool txi_rejected{false};
    bool tsi_rejected{false};

    ~CoreHarness()
    {
        Teardown();
        cleanup_pid_tmp();
    }

    void EnsureInit()
    {
        if (base_ready) return;
        base_ready = true;
        LogInstance().DisableLogging();
        SelectParams(ChainType::REGTEST);
        root = fs::PathFromString(init_pid_tmp("ip_tlac"));
        tpl_base = root / "tpl";
        template_dir = tpl_base / "regtest";
        run_base = root / "run";
        run_net = run_base / "regtest";
        tlac_core_env::create_dirs(tpl_base);
        tlac_core_env::create_dirs(run_base);

        gArgs.ForceSetArg("-datadir", fs::PathToString(tpl_base));
        gArgs.ClearPathCache();

        tlac_core_env::CoreNodeEnv init_node;
        if (!init_node.Start(template_dir, ip_node_opts(CFG_PRUNE, false, nullptr))) std::abort();
        const auto& consensus = init_node.params->GetConsensus();
        const CScript spk = CScript() << OP_TRUE;
        std::shared_ptr<const CBlock> cur = std::make_shared<const CBlock>(init_node.params->GenesisBlock());

        uint256 bfi_hdr{};
        {
            BlockFilter gf(BlockFilterType::BASIC, *cur, CBlockUndo{});
            bfi_hdr = gf.ComputeHeader(uint256{});
        }
        MuHash3072 base_mh;
        COutPoint op0, op1;
        Coin c0, c1;
        uint256 ckpt_hash{};

        for (int h = 1; h <= CFG_BASE_H; ++h) {
            int pad_chunks = 0;
            size_t chunk_bytes = 0;
            if (CFG_PRUNE) {
                if (h == 1 || h == 2 || h == 3 || h == 13) {
                    pad_chunks = 4;
                    chunk_bytes = 7500;
                } else if (h == 14) {
                    pad_chunks = 2;
                    chunk_bytes = 6000;
                }
            }
            cur = tlac_core_env::make_regtest_block(*cur, h, {}, 0, 0, spk, consensus, pad_chunks, chunk_bytes);
            if (!init_node.ctx.chainman->ProcessNewBlock(cur, true, true, nullptr)) std::abort();

            BlockFilter f(BlockFilterType::BASIC, *cur, CBlockUndo{});
            bfi_hdr = f.ComputeHeader(bfi_hdr);

            const auto& cb = cur->vtx[0];
            Coin cb_coin(cb->vout[0], h, true);
            COutPoint cb_op(cb->GetHash(), 0);
            kernel::ApplyCoinHash(base_mh, cb_op, cb_coin);
            if (h == 1) {
                op0 = cb_op;
                c0 = cb_coin;
            } else if (h == 2) {
                op1 = cb_op;
                c1 = cb_coin;
            }
            if (h == CKPT_H) {
                ckpt_hash = cur->GetHash();
                if (CFG_INIT_CKPT) {
                    {
                        LOCK(::cs_main);
                        init_node.ctx.chainman->ActiveChainstate().ForceFlushStateToDisk();
                    }
                    init_node.ctx.validation_signals->SyncWithValidationInterfaceQueue();
                    auto ckpt_bfi = std::make_unique<BlockFilterIndex>(
                        interfaces::MakeChain(init_node.ctx),
                        BlockFilterType::BASIC,
                        1 << 16,
                        false,
                        true);
                    if (!ckpt_bfi->Init()) std::abort();
                    ckpt_bfi->Sync();
                    ckpt_bfi->Interrupt();
                    ckpt_bfi->Stop();
                    ckpt_bfi.reset();
                    {
                        LOCK(::cs_main);
                        init_node.ctx.chainman->m_blockman.DeletePruneLock("basic block filter index");
                    }
                }
            }
        }

        if (CFG_PRUNE) {
            LOCK(::cs_main);
            const auto& bm = init_node.ctx.chainman->m_blockman;
            if (bm.MaxBlockfileNum() < 2 ||
                bm.m_blockfile_info[0].nHeightFirst != 0 || bm.m_blockfile_info[0].nHeightLast != 2 ||
                bm.m_blockfile_info[1].nHeightFirst != 3 || bm.m_blockfile_info[1].nHeightLast != 13 ||
                bm.m_blockfile_info[2].nHeightFirst != 14) {
                std::fprintf(stderr, "Unexpected blockfile layout: max=%d f0=[%u,%u] f1=[%u,%u] f2=[%u,%u]\n",
                             bm.MaxBlockfileNum(),
                             bm.m_blockfile_info[0].nHeightFirst, bm.m_blockfile_info[0].nHeightLast,
                             bm.m_blockfile_info[1].nHeightFirst, bm.m_blockfile_info[1].nHeightLast,
                             bm.m_blockfile_info[2].nHeightFirst, bm.m_blockfile_info[2].nHeightLast);
                std::abort();
            }
        }

        fx.Build(cur, op0, c0, op1, c1, bfi_hdr, base_mh, ckpt_hash, consensus);
        init_node.Stop(true);

        gArgs.ForceSetArg("-datadir", fs::PathToString(run_base));
        gArgs.ClearPathCache();
    }

    void StopIndexes()
    {
        tlac_index_fx::stop_index(tsi);
        tlac_index_fx::stop_index(txi);
        tlac_index_fx::stop_index(csi);
        tlac_index_fx::stop_index(bfi);
    }

    void Teardown()
    {
        StopIndexes();
        node.Stop(false);
    }

    void Reset()
    {
        EnsureInit();
        Teardown();
        tlac_core_env::copy_dir(template_dir, run_net);
        probe.ResetHit();
        if (!node.Start(run_net, ip_node_opts(CFG_PRUNE, true, &probe))) std::abort();
        probe.ResetHit();
        started = false;
        bfi_init_failed = false;
        txi_rejected = false;
        tsi_rejected = false;
    }

    bool Step(const char* act)
    {
        if (std::strncmp(act, "Link", 4) == 0) act += 4;
        else if (std::strncmp(act, "Reorg", 5) == 0) act += 5;

        if (std::strcmp(act, "StartupInit") == 0) {
            const bool prune_mode = node.ctx.chainman->m_blockman.IsPruneMode();
            bfi = std::make_unique<BlockFilterIndex>(
                interfaces::MakeChain(node.ctx), BlockFilterType::BASIC, 1 << 16, false, !CFG_INIT_CKPT);
            if (!bfi->Init()) {
                bfi_init_failed = true;
                bfi->Stop();
            }

            csi = std::make_unique<CoinStatsIndex>(
                interfaces::MakeChain(node.ctx), 1 << 16, false, true);
            if (!csi->Init()) std::abort();

            auto cand_txi = std::make_unique<TxIndex>(
                interfaces::MakeChain(node.ctx), 1 << 16, false, true);
            if (prune_mode && !cand_txi->AllowPrune()) {
                txi_rejected = true;
                cand_txi.reset();
            } else {
                txi = std::move(cand_txi);
                if (!txi->Init()) std::abort();
            }

            auto cand_tsi = std::make_unique<TxoSpenderIndex>(
                interfaces::MakeChain(node.ctx), 1 << 16, false, true);
            if (prune_mode && !cand_tsi->AllowPrune()) {
                tsi_rejected = true;
                cand_tsi.reset();
            } else {
                tsi = std::move(cand_tsi);
                if (!tsi->Init()) std::abort();
            }

            started = true;
            return true;
        }
        if (std::strcmp(act, "SyncBFI") == 0) {
            if (!bfi) return false;
            bfi->Sync();
            return true;
        }
        if (std::strcmp(act, "SyncCSI") == 0) {
            if (!csi) return false;
            csi->Sync();
            return true;
        }
        if (std::strcmp(act, "SyncTXI") == 0) {
            if (!txi) return false;
            txi->Sync();
            return true;
        }
        if (std::strcmp(act, "SyncTSI") == 0) {
            if (!tsi) return false;
            tsi->Sync();
            return true;
        }
        if (std::strncmp(act, "Connect", 7) == 0) {
            int b = std::atoi(act + 7);
            if (b < 1 || b >= CFG_N) return false;
            node.ctx.chainman->ProcessNewBlock(fx.blocks[b], true, true, nullptr);
            return true;
        }
        if (std::strcmp(act, "FlushChainstate") == 0) {
            LOCK(::cs_main);
            node.ctx.chainman->ActiveChainstate().ForceFlushStateToDisk();
            return true;
        }
        if (std::strcmp(act, "VsDispatch") == 0) {
            if (!node.runner) return false;
            probe.ResetHit();
            while (!probe.hit && node.runner->step_one()) {
            }
            return probe.hit;
        }
        if (std::strcmp(act, "ManualPrune") == 0) {
            PruneBlockFilesManual(node.ctx.chainman->ActiveChainstate(), 20);
            return true;
        }
        if (std::strcmp(act, "Restart") == 0) {
            const bool had_bfi = (bfi != nullptr);
            const bool had_csi = (csi != nullptr);
            const bool had_txi = (txi != nullptr);
            const bool had_tsi = (tsi != nullptr);
            StopIndexes();
            node.Stop(true);
            probe.ResetHit();
            if (!node.Start(run_net, ip_node_opts(CFG_PRUNE, true, &probe))) std::abort();
            probe.ResetHit();
            if (had_bfi) {
                bfi = std::make_unique<BlockFilterIndex>(
                    interfaces::MakeChain(node.ctx), BlockFilterType::BASIC, 1 << 16, false, false);
                if (!bfi->Init()) {
                    bfi_init_failed = true;
                    bfi->Stop();
                } else {
                    bfi_init_failed = false;
                }
            }
            if (had_csi) {
                csi = std::make_unique<CoinStatsIndex>(
                    interfaces::MakeChain(node.ctx), 1 << 16, false, false);
                if (!csi->Init()) std::abort();
            }
            if (had_txi) {
                txi = std::make_unique<TxIndex>(
                    interfaces::MakeChain(node.ctx), 1 << 16, false, false);
                if (!txi->Init()) std::abort();
            }
            if (had_tsi) {
                tsi = std::make_unique<TxoSpenderIndex>(
                    interfaces::MakeChain(node.ctx), 1 << 16, false, false);
                if (!tsi->Init()) std::abort();
            }
            return true;
        }
        return false;
    }
};

VarIdx g_v;
std::unique_ptr<CoreHarness> g_core;

CoreHarness& get_core()
{
    if (!g_core) g_core = std::make_unique<CoreHarness>();
    return *g_core;
}

void cleanup_core() { g_core.reset(); }

void init_once()
{
    init_model();
    g_v.started = var_index("started");
    g_v.haveData = var_index("haveData");
    g_v.haveUndo = var_index("haveUndo");
    g_v.activeTip = var_index("activeTip");
    g_v.flushedTip = var_index("flushedTip");
    g_v.filePruned = var_index("filePruned");
    g_v.havePruned = var_index("havePruned");
    g_v.readErr = var_index("readErr");
    g_v.vsQ = var_index("vsQ");
    g_v.bfiEnabled = var_index("bfiEnabled");
    g_v.bfiInitFailed = var_index("bfiInitFailed");
    g_v.bfiSynced = var_index("bfiSynced");
    g_v.bfiBest = var_index("bfiBest");
    g_v.bfiDbBest = var_index("bfiDbBest");
    g_v.bfiAtCkpt = var_index("bfiAtCkpt");
    g_v.bfiDbAtCkpt = var_index("bfiDbAtCkpt");
    g_v.bfiLock = var_index("bfiLock");
    g_v.csiEnabled = var_index("csiEnabled");
    g_v.csiSynced = var_index("csiSynced");
    g_v.csiBest = var_index("csiBest");
    g_v.csiDbBest = var_index("csiDbBest");
    g_v.csiAmount = var_index("csiAmount");
    g_v.csiUnspendables = var_index("csiUnspendables");
    g_v.csiSubsidy = var_index("csiSubsidy");
    g_v.csiLock = var_index("csiLock");
    g_v.txiEnabled = var_index("txiEnabled");
    g_v.txiRejected = var_index("txiRejected");
    g_v.txiSynced = var_index("txiSynced");
    g_v.txiBest = var_index("txiBest");
    g_v.txiDbBest = var_index("txiDbBest");
    g_v.tsiEnabled = var_index("tsiEnabled");
    g_v.tsiRejected = var_index("tsiRejected");
    g_v.tsiSynced = var_index("tsiSynced");
    g_v.tsiBest = var_index("tsiBest");
    g_v.tsiDbBest = var_index("tsiDbBest");
    g_v.tsiSpender1 = var_index("tsiSpender1");
}

int read_db_best(const BaseIndex* idx, const BlockFixtures& fx, bool* is_ckpt = nullptr)
{
    return tlac_index_fx::read_db_best(idx, fx, is_ckpt ? &fx.ckpt_hash : nullptr, is_ckpt);
}

bool verify_refinement(CoreHarness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    tlac_v vs[64];
    read_cur_vars(vs, 64);

    auto& cm = *h.node.ctx.chainman;
    auto& bm = cm.m_blockman;

    uint32_t c_data = 0;
    uint32_t c_undo = 0;
    int c_tip = -1;
    int c_flushed = -1;
    bool c_f0_pruned = false;
    bool c_f1_pruned = false;
    bool c_have_pruned = false;
    int c_bfi_lock = -1;
    int c_csi_lock = -1;
    {
        LOCK(::cs_main);
        for (int b = 0; b < CFG_N; ++b) {
            const CBlockIndex* p = bm.LookupBlockIndex(h.fx.hashes[b]);
            if (p && (p->nStatus & BLOCK_HAVE_DATA)) c_data |= (1u << static_cast<unsigned>(b));
            if (b > 0 && p && (p->nStatus & BLOCK_HAVE_UNDO)) c_undo |= (1u << static_cast<unsigned>(b));
        }
        const CBlockIndex* gen = cm.ActiveChain().Genesis();
        if (gen && (gen->nStatus & BLOCK_HAVE_UNDO)) {
            return mismatch(abort_on_mismatch, "genesis unexpectedly has undo step %zu (%s)", step, act);
        }
        c_tip = h.fx.MapIndex(cm.ActiveTip());
        c_flushed = h.fx.MapIndex(cm.ActiveChainstate().GetLastFlushedBlock());
        if (CFG_PRUNE) {
            c_f0_pruned = (bm.m_blockfile_info[0].nSize == 0);
            c_f1_pruned = (bm.m_blockfile_info[1].nSize == 0);
        }
        c_have_pruned = bm.m_have_pruned;
        if (auto it = bm.m_prune_locks.find("basic block filter index"); it != bm.m_prune_locks.end()) {
            c_bfi_lock = it->second.height_first;
        }
        if (auto it = bm.m_prune_locks.find("coinstatsindex"); it != bm.m_prune_locks.end()) {
            c_csi_lock = it->second.height_first;
        }
    }

    const bool c_read_err = (h.node.ctx.exit_status != 0);
    const size_t m_qlen = tlac_v_len(vs[g_v.vsQ]);
    if (m_qlen == 0 && h.node.runner) {
        h.probe.ResetHit();
        while (h.node.runner->step_one()) {
            if (h.probe.hit) {
                return mismatch(abort_on_mismatch, "unexpected queued index event (kind=%d) when vsQ empty step %zu (%s)",
                                h.probe.kind, step, act);
            }
        }
    }

    const uint32_t m_data = to_int_mask32(vs[g_v.haveData]);
    const uint32_t m_undo = to_int_mask32(vs[g_v.haveUndo]);
    const int m_tip = as_i32(vs[g_v.activeTip]);
    const int m_flushed = as_i32(vs[g_v.flushedTip]);
    const bool m_f0 = fcn_bool_at(vs[g_v.filePruned], 0);
    const bool m_f1 = fcn_bool_at(vs[g_v.filePruned], 1);
    const bool m_have_pruned = as_bool(vs[g_v.havePruned]);
    const bool m_read_err = as_bool(vs[g_v.readErr]);

    if (h.started != as_bool(vs[g_v.started]) ||
        c_data != m_data || c_undo != m_undo ||
        c_tip != m_tip || c_flushed != m_flushed ||
        c_f0_pruned != m_f0 || c_f1_pruned != m_f1 ||
        c_have_pruned != m_have_pruned || c_read_err != m_read_err) {
        return mismatch(abort_on_mismatch,
                        "chain/prune mismatch step %zu (%s): core(start=%d data=%u undo=%u tip=%d fl=%d f0=%d f1=%d hp=%d err=%d) "
                        "model(start=%d data=%u undo=%u tip=%d fl=%d f0=%d f1=%d hp=%d err=%d)",
                        step, act,
                        (int)h.started, c_data, c_undo, c_tip, c_flushed, (int)c_f0_pruned, (int)c_f1_pruned, (int)c_have_pruned, (int)c_read_err,
                        (int)as_bool(vs[g_v.started]), m_data, m_undo, m_tip, m_flushed, (int)m_f0, (int)m_f1, (int)m_have_pruned, (int)m_read_err);
    }

    const bool c_bfi_en = (h.bfi != nullptr);
    const bool c_bfi_synced = h.bfi && h.bfi->m_synced.load();
    const CBlockIndex* bfi_p = h.bfi ? h.bfi->m_best_block_index.load() : nullptr;
    const bool c_bfi_ckpt = (bfi_p != nullptr && bfi_p->GetBlockHash() == h.fx.ckpt_hash);
    const int c_bfi_best = c_bfi_ckpt ? -1 : h.fx.MapIndex(bfi_p);
    bool c_bfi_db_ckpt = false;
    const int c_bfi_db = read_db_best(h.bfi.get(), h.fx, &c_bfi_db_ckpt);
    if (!c_bfi_en) c_bfi_db_ckpt = CFG_INIT_CKPT;

    const bool m_bfi_en = as_bool(vs[g_v.bfiEnabled]);
    const bool m_bfi_fail = as_bool(vs[g_v.bfiInitFailed]);
    const bool m_bfi_synced = as_bool(vs[g_v.bfiSynced]);
    const int m_bfi_best = as_i32(vs[g_v.bfiBest]);
    const int m_bfi_db = as_i32(vs[g_v.bfiDbBest]);
    const bool m_bfi_ckpt = as_bool(vs[g_v.bfiAtCkpt]);
    const bool m_bfi_db_ckpt = as_bool(vs[g_v.bfiDbAtCkpt]);
    const int m_bfi_lock = as_i32(vs[g_v.bfiLock]);

    if (c_bfi_en != m_bfi_en || h.bfi_init_failed != m_bfi_fail ||
        c_bfi_synced != m_bfi_synced || c_bfi_best != m_bfi_best ||
        c_bfi_db != m_bfi_db ||
        (c_bfi_en && (c_bfi_ckpt != m_bfi_ckpt || c_bfi_db_ckpt != m_bfi_db_ckpt)) ||
        c_bfi_lock != m_bfi_lock) {
        return mismatch(abort_on_mismatch,
                        "bfi mismatch step %zu (%s): core(en=%d fail=%d syn=%d best=%d db=%d ck=%d dbck=%d lk=%d) "
                        "model(en=%d fail=%d syn=%d best=%d db=%d ck=%d dbck=%d lk=%d)",
                        step, act,
                        (int)c_bfi_en, (int)h.bfi_init_failed, (int)c_bfi_synced, c_bfi_best, c_bfi_db, (int)c_bfi_ckpt, (int)c_bfi_db_ckpt, c_bfi_lock,
                        (int)m_bfi_en, (int)m_bfi_fail, (int)m_bfi_synced, m_bfi_best, m_bfi_db, (int)m_bfi_ckpt, (int)m_bfi_db_ckpt, m_bfi_lock);
    }

    if (h.bfi && c_bfi_synced && m_qlen == 0 && c_tip >= 0) {
        const CBlockIndex* ptip = WITH_LOCK(::cs_main, return bm.LookupBlockIndex(h.fx.hashes[c_tip]));
        uint256 hdr{};
        if (!ptip || !h.bfi->LookupFilterHeader(ptip, hdr) || hdr != h.fx.filter_headers[c_tip]) {
            return mismatch(abort_on_mismatch, "bfi LookupFilterHeader mismatch step %zu (%s) tip=%d", step, act, c_tip);
        }
    }

    const bool c_csi_en = (h.csi != nullptr);
    const bool c_csi_synced = h.csi && h.csi->m_synced.load();
    const int c_csi_best = h.csi ? h.fx.MapIndex(h.csi->m_best_block_index.load()) : -1;
    const int c_csi_db = read_db_best(h.csi.get(), h.fx);
    const int64_t c_csi_amt = h.csi ? (h.csi->m_total_amount / HALF_COIN) : 0;
    const int64_t c_csi_unsp = h.csi ? ((h.csi->m_total_unspendables_genesis_block +
                                         h.csi->m_total_unspendables_bip30 +
                                         h.csi->m_total_unspendables_scripts +
                                         h.csi->m_total_unspendables_unclaimed_rewards) / HALF_COIN) : 0;
    const int64_t c_csi_sub = h.csi ? (h.csi->m_total_subsidy / HALF_COIN) : 0;

    if (c_csi_en != as_bool(vs[g_v.csiEnabled]) ||
        c_csi_synced != as_bool(vs[g_v.csiSynced]) ||
        c_csi_best != as_i32(vs[g_v.csiBest]) ||
        c_csi_db != as_i32(vs[g_v.csiDbBest]) ||
        c_csi_lock != as_i32(vs[g_v.csiLock]) ||
        (!c_read_err && (c_csi_amt != as_int(vs[g_v.csiAmount]) ||
                         c_csi_unsp != as_int(vs[g_v.csiUnspendables]) ||
                         c_csi_sub != as_int(vs[g_v.csiSubsidy])))) {
        return mismatch(abort_on_mismatch,
                        "csi mismatch step %zu (%s): core(en=%d syn=%d best=%d db=%d lk=%d amt=%lld unsp=%lld sub=%lld) "
                        "model(en=%d syn=%d best=%d db=%d lk=%d amt=%lld unsp=%lld sub=%lld)",
                        step, act,
                        (int)c_csi_en, (int)c_csi_synced, c_csi_best, c_csi_db, c_csi_lock,
                        (long long)c_csi_amt, (long long)c_csi_unsp, (long long)c_csi_sub,
                        (int)as_bool(vs[g_v.csiEnabled]), (int)as_bool(vs[g_v.csiSynced]),
                        as_i32(vs[g_v.csiBest]), as_i32(vs[g_v.csiDbBest]), as_i32(vs[g_v.csiLock]),
                        (long long)as_int(vs[g_v.csiAmount]), (long long)as_int(vs[g_v.csiUnspendables]), (long long)as_int(vs[g_v.csiSubsidy]));
    }

    if (h.csi && c_csi_best >= 0 && !c_read_err) {
        uint256 mh_out{};
        MuHash3072 mh_copy = h.csi->m_muhash;
        mh_copy.Finalize(mh_out);
        if (mh_out != h.fx.muhashes[c_csi_best]) {
            return mismatch(abort_on_mismatch, "csi MuHash mismatch step %zu (%s) best=%d", step, act, c_csi_best);
        }
        if (c_csi_synced && m_qlen == 0 && c_tip >= 0) {
            const CBlockIndex* ptip = WITH_LOCK(::cs_main, return bm.LookupBlockIndex(h.fx.hashes[c_tip]));
            auto st = ptip ? h.csi->LookUpStats(*ptip) : std::nullopt;
            if (!st.has_value() || !st->total_amount.has_value() || st->hashSerialized != h.fx.muhashes[c_tip] || (*st->total_amount / HALF_COIN) != as_int(vs[g_v.csiAmount])) {
                return mismatch(abort_on_mismatch, "csi LookUpStats mismatch step %zu (%s) tip=%d", step, act, c_tip);
            }
        }
    }

    const bool c_txi_en = (h.txi != nullptr);
    const bool c_txi_synced = h.txi && h.txi->m_synced.load();
    const int c_txi_best = h.txi ? h.fx.MapIndex(h.txi->m_best_block_index.load()) : -1;
    const int c_txi_db = read_db_best(h.txi.get(), h.fx);

    if (c_txi_en != as_bool(vs[g_v.txiEnabled]) ||
        h.txi_rejected != as_bool(vs[g_v.txiRejected]) ||
        c_txi_synced != as_bool(vs[g_v.txiSynced]) ||
        c_txi_best != as_i32(vs[g_v.txiBest]) ||
        c_txi_db != as_i32(vs[g_v.txiDbBest])) {
        return mismatch(abort_on_mismatch,
                        "txi mismatch step %zu (%s): core(en=%d rej=%d syn=%d best=%d db=%d) "
                        "model(en=%d rej=%d syn=%d best=%d db=%d)",
                        step, act,
                        (int)c_txi_en, (int)h.txi_rejected, (int)c_txi_synced, c_txi_best, c_txi_db,
                        (int)as_bool(vs[g_v.txiEnabled]), (int)as_bool(vs[g_v.txiRejected]),
                        (int)as_bool(vs[g_v.txiSynced]), as_i32(vs[g_v.txiBest]), as_i32(vs[g_v.txiDbBest]));
    }

    if (h.txi && c_txi_synced && m_qlen == 0 && c_tip > 0) {
        auto res = h.txi->FindTx(h.fx.key_txids[c_tip]);
        if (!res.has_value() || res->block_hash != h.fx.hashes[c_tip]) {
            return mismatch(abort_on_mismatch, "txi FindTx mismatch step %zu (%s) tip=%d", step, act, c_tip);
        }
    }

    const bool c_tsi_en = (h.tsi != nullptr);
    const bool c_tsi_synced = h.tsi && h.tsi->m_synced.load();
    const int c_tsi_best = h.tsi ? h.fx.MapIndex(h.tsi->m_best_block_index.load()) : -1;
    const int c_tsi_db = read_db_best(h.tsi.get(), h.fx);

    if (c_tsi_en != as_bool(vs[g_v.tsiEnabled]) ||
        h.tsi_rejected != as_bool(vs[g_v.tsiRejected]) ||
        c_tsi_synced != as_bool(vs[g_v.tsiSynced]) ||
        c_tsi_best != as_i32(vs[g_v.tsiBest]) ||
        c_tsi_db != as_i32(vs[g_v.tsiDbBest])) {
        return mismatch(abort_on_mismatch,
                        "tsi mismatch step %zu (%s): core(en=%d rej=%d syn=%d best=%d db=%d) "
                        "model(en=%d rej=%d syn=%d best=%d db=%d)",
                        step, act,
                        (int)c_tsi_en, (int)h.tsi_rejected, (int)c_tsi_synced, c_tsi_best, c_tsi_db,
                        (int)as_bool(vs[g_v.tsiEnabled]), (int)as_bool(vs[g_v.tsiRejected]),
                        (int)as_bool(vs[g_v.tsiSynced]), as_i32(vs[g_v.tsiBest]), as_i32(vs[g_v.tsiDbBest]));
    }

    if (h.tsi && c_tsi_synced && m_qlen == 0) {
        auto sp = h.tsi->FindSpender(h.fx.outpoint_1);
        if (!sp.has_value()) {
            return mismatch(abort_on_mismatch, "tsi FindSpender error step %zu (%s): %s", step, act, sp.error().c_str());
        }
        int c_sp1 = sp->has_value() ? h.fx.MapHash(sp->value().block_hash) : -1;
        int m_sp1 = as_i32(vs[g_v.tsiSpender1]);
        if (c_sp1 != m_sp1) {
            return mismatch(abort_on_mismatch, "tsi FindSpender(op1) mismatch step %zu (%s): core=%d model=%d",
                            step, act, c_sp1, m_sp1);
        }
    }

    return true;
}

int run_bfs_mode()
{
    return tlac_index_fx::run_index_bfs(get_core, cleanup_core, verify_refinement, "indexprune");
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    return tlac_index_fx::run_index_fuzz(data, size, MAX_STEPS, get_core, verify_refinement, "indexprune");
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
