#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <vector>

#include <arith_uint256.h>
#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <crypto/muhash.h>
#include <index/db_key.h>
#include <interfaces/chain.h>
#include <kernel/coinstats.h>
#include <node/context.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <sync.h>
#include <uint256.h>
#include <undo.h>
#include <util/check.h>
#include <util/fs.h>
#include <validationinterface.h>

#define private public
#define protected public
#include <node/blockstorage.h>
#include <validation.h>
#include <index/base.h>
#include <index/coinstatsindex.h>
#undef protected
#undef private

#include <test/util/setup_common.h>
#include "../../../tools/fuzz_index_fixtures.h"

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"coinstatsindex_fuzz_tlac"};
};

#ifndef CSI_N
#define CSI_N 5
#endif

#ifndef CSI_BASE_H
#define CSI_BASE_H 0
#endif

namespace {

using namespace tlac_common;

constexpr int CFG_N = CSI_N;
constexpr int CFG_BASE_H = CSI_BASE_H;
constexpr int CFG_MAX_H = 3;
constexpr size_t MAX_STEPS = 24;
constexpr uint8_t DB_MUHASH_KEY{'M'};
constexpr int NUM_COINS = (CFG_BASE_H > 0) ? 14 : ((CFG_N == 6) ? 7 : 6);
constexpr uint64_t BASE_RESET_PERIOD = 500;

struct LocalDBVal {
    uint256 muhash{uint256::ZERO};
    uint64_t transaction_output_count{0};
    uint64_t bogo_size{0};
    CAmount total_amount{0};
    CAmount total_subsidy{0};
    arith_uint256 total_prevout_spent_amount{0};
    arith_uint256 total_new_outputs_ex_coinbase_amount{0};
    arith_uint256 total_coinbase_amount{0};
    CAmount total_unspendables_genesis_block{0};
    CAmount total_unspendables_bip30{0};
    CAmount total_unspendables_scripts{0};
    CAmount total_unspendables_unclaimed_rewards{0};

    SERIALIZE_METHODS(LocalDBVal, obj)
    {
        uint256 prevout_spent, new_outputs, coinbase;
        SER_WRITE(obj, prevout_spent = ArithToUint256(obj.total_prevout_spent_amount));
        SER_WRITE(obj, new_outputs = ArithToUint256(obj.total_new_outputs_ex_coinbase_amount));
        SER_WRITE(obj, coinbase = ArithToUint256(obj.total_coinbase_amount));

        READWRITE(obj.muhash);
        READWRITE(obj.transaction_output_count);
        READWRITE(obj.bogo_size);
        READWRITE(obj.total_amount);
        READWRITE(obj.total_subsidy);
        READWRITE(prevout_spent);
        READWRITE(new_outputs);
        READWRITE(coinbase);
        READWRITE(obj.total_unspendables_genesis_block);
        READWRITE(obj.total_unspendables_bip30);
        READWRITE(obj.total_unspendables_scripts);
        READWRITE(obj.total_unspendables_unclaimed_rewards);

        SER_READ(obj, obj.total_prevout_spent_amount = UintToArith256(prevout_spent));
        SER_READ(obj, obj.total_new_outputs_ex_coinbase_amount = UintToArith256(new_outputs));
        SER_READ(obj, obj.total_coinbase_amount = UintToArith256(coinbase));
    }
};

tlac_index_fx::BlockSpec GetTreeSpec(int i)
{
    if constexpr (CFG_N == 6) {
        return tlac_index_fx::TREE_6[i];
    } else {
        return tlac_index_fx::TREE_5[i];
    }
}

CScript ScriptSpend51()
{
    return CScript() << OP_TRUE;
}

CScript ScriptSpend53()
{
    return CScript() << OP_TRUE << OP_DROP << OP_TRUE;
}

CScript ScriptUnspend52(int op_tag)
{
    return CScript() << OP_RETURN << (OP_1 + (op_tag % 16));
}

struct BlockFixtures : tlac_index_fx::IndexBlockSet<CFG_N> {
    std::vector<std::shared_ptr<const CBlock>> base_blocks;
    MuHash3072 base_rest_mh;
    LocalDBVal base_tip_val;
    MuHash3072 base_tip_mh;

    std::array<LocalDBVal, CFG_N> expected_vals;
    std::array<COutPoint, NUM_COINS> coin_outpoints;
    std::array<Coin, NUM_COINS> coin_vals;
    bool base_ready{false};
    bool fork_ready{false};

    void RecordCoin(int cid, const CTransactionRef& tx, uint32_t vout_idx, int height, bool is_cb)
    {
        coin_outpoints[cid] = COutPoint(tx->GetHash(), vout_idx);
        coin_vals[cid] = Coin(tx->vout[vout_idx], height, is_cb);
    }

    void ApplyBlockToStats(LocalDBVal& val, MuHash3072& mh, const CBlock& blk, int height,
                           const std::vector<int>& spent_cids)
    {
        const CAmount block_subsidy = 50 * COIN;
        val.total_subsidy += block_subsidy;
        if (height == 0) {
            val.total_unspendables_genesis_block += block_subsidy;
        } else {
            for (size_t i = 0; i < blk.vtx.size(); ++i) {
                const auto& tx = blk.vtx[i];
                bool is_cb = tx->IsCoinBase();
                for (uint32_t j = 0; j < tx->vout.size(); ++j) {
                    const CTxOut& out = tx->vout[j];
                    Coin coin(out, height, is_cb);
                    COutPoint op(tx->GetHash(), j);
                    if (out.scriptPubKey.IsUnspendable()) {
                        val.total_unspendables_scripts += out.nValue;
                        continue;
                    }
                    kernel::ApplyCoinHash(mh, op, coin);
                    if (is_cb) {
                        val.total_coinbase_amount += out.nValue;
                    } else {
                        val.total_new_outputs_ex_coinbase_amount += out.nValue;
                    }
                    ++val.transaction_output_count;
                    val.total_amount += out.nValue;
                    val.bogo_size += kernel::GetBogoSize(out.scriptPubKey);
                }
            }
            for (int sc : spent_cids) {
                const Coin& coin = coin_vals[sc];
                kernel::RemoveCoinHash(mh, coin_outpoints[sc], coin);
                val.total_prevout_spent_amount += coin.out.nValue;
                --val.transaction_output_count;
                val.total_amount -= coin.out.nValue;
                val.bogo_size -= kernel::GetBogoSize(coin.out.scriptPubKey);
            }
        }
        const CAmount temp_unsp = val.total_unspendables_genesis_block +
                                  val.total_unspendables_bip30 +
                                  val.total_unspendables_scripts +
                                  val.total_unspendables_unclaimed_rewards;
        const arith_uint256 unclaimed =
            (val.total_prevout_spent_amount + val.total_subsidy) -
            (val.total_new_outputs_ex_coinbase_amount + val.total_coinbase_amount + temp_unsp);
        val.total_unspendables_unclaimed_rewards += static_cast<CAmount>(unclaimed.GetLow64());
        mh.Finalize(val.muhash);
    }

    void EnsureBase(const CChainParams& params)
    {
        if (base_ready) return;
        const auto& consensus = params.GetConsensus();
        base_blocks.clear();
        base_blocks.push_back(std::make_shared<const CBlock>(params.GenesisBlock()));
        base_rest_mh = MuHash3072{};
        base_tip_val = LocalDBVal{};
        base_tip_mh = MuHash3072{};
        ApplyBlockToStats(base_tip_val, base_tip_mh, *base_blocks[0], 0, {});

        for (int h = 1; h <= CFG_BASE_H; ++h) {
            auto cb = tlac_core_env::make_coinbase(h, 1000 + h, {CTxOut(50 * COIN, ScriptSpend51())});
            auto blk = tlac_core_env::mine_block(*base_blocks.back(), 60, {cb}, consensus);
            base_blocks.push_back(blk);
            if (h == 1) {
                RecordCoin(1, cb, 0, h, true);
            } else if (h == 2) {
                RecordCoin(2, cb, 0, h, true);
            } else {
                COutPoint op(cb->GetHash(), 0);
                Coin coin(cb->vout[0], h, true);
                kernel::ApplyCoinHash(base_rest_mh, op, coin);
            }
            ApplyBlockToStats(base_tip_val, base_tip_mh, *blk, h, {});
        }
        base_ready = true;
    }

    void BuildForks(const CChainParams& params, int beh_tag)
    {
        EnsureBase(params);
        if (CFG_BASE_H == 0 && fork_ready) return;
        const auto& consensus = params.GetConsensus();
        hash_to_id.clear();

        blocks[0] = base_blocks[CFG_BASE_H];
        expected_vals[0] = base_tip_val;
        std::array<MuHash3072, CFG_N> mhs;
        mhs[0] = base_tip_mh;

        if constexpr (CFG_BASE_H > 0) {
            int base_t = beh_tag * 16 + 1;
            auto cb1 = tlac_core_env::make_coinbase(101, base_t, {
                CTxOut(52 * COIN, ScriptSpend51()),
                CTxOut(1 * COIN, ScriptUnspend52(2)),
            });
            auto tx1 = tlac_index_fx::make_spend_tx({coin_outpoints[1]}, {
                CTxOut(40 * COIN, ScriptSpend53()),
                CTxOut(5 * COIN, ScriptUnspend52(1)),
            });
            blocks[1] = tlac_core_env::mine_block(*blocks[0], 71, {cb1, tx1}, consensus);
            RecordCoin(3, tx1, 0, 101, false);
            RecordCoin(4, tx1, 1, 101, false);
            RecordCoin(5, cb1, 0, 101, true);
            RecordCoin(6, cb1, 1, 101, true);
            expected_vals[1] = expected_vals[0];
            mhs[1] = mhs[0];
            ApplyBlockToStats(expected_vals[1], mhs[1], *blocks[1], 101, {1});

            auto cb2 = tlac_core_env::make_coinbase(102, base_t + 1, {
                CTxOut(55 * COIN, ScriptSpend51()),
            });
            auto tx2 = tlac_index_fx::make_spend_tx({coin_outpoints[2], coin_outpoints[3]}, {
                CTxOut(85 * COIN, ScriptSpend51()),
            });
            blocks[2] = tlac_core_env::mine_block(*blocks[1], 72, {cb2, tx2}, consensus);
            RecordCoin(7, tx2, 0, 102, false);
            RecordCoin(8, cb2, 0, 102, true);
            expected_vals[2] = expected_vals[1];
            mhs[2] = mhs[1];
            ApplyBlockToStats(expected_vals[2], mhs[2], *blocks[2], 102, {2, 3});

            auto cb3 = tlac_core_env::make_coinbase(102, base_t + 2, {
                CTxOut(54 * COIN, ScriptSpend51()),
            });
            auto tx3 = tlac_index_fx::make_spend_tx({coin_outpoints[3]}, {
                CTxOut(36 * COIN, ScriptSpend53()),
            });
            blocks[3] = tlac_core_env::mine_block(*blocks[1], 81, {cb3, tx3}, consensus);
            RecordCoin(9, tx3, 0, 102, false);
            RecordCoin(10, cb3, 0, 102, true);
            expected_vals[3] = expected_vals[1];
            mhs[3] = mhs[1];
            ApplyBlockToStats(expected_vals[3], mhs[3], *blocks[3], 102, {3});

            auto cb4 = tlac_core_env::make_coinbase(103, base_t + 3, {
                CTxOut(52 * COIN, ScriptSpend51()),
            });
            auto tx4 = tlac_index_fx::make_spend_tx({coin_outpoints[2], coin_outpoints[9]}, {
                CTxOut(80 * COIN, ScriptSpend51()),
                CTxOut(3 * COIN, ScriptUnspend52(3)),
            });
            blocks[4] = tlac_core_env::mine_block(*blocks[3], 82, {cb4, tx4}, consensus);
            RecordCoin(11, tx4, 0, 103, false);
            RecordCoin(12, tx4, 1, 103, false);
            RecordCoin(13, cb4, 0, 103, true);
            expected_vals[4] = expected_vals[3];
            mhs[4] = mhs[3];
            ApplyBlockToStats(expected_vals[4], mhs[4], *blocks[4], 103, {2, 9});
        } else if constexpr (CFG_N == 6) {
            auto cb1 = tlac_core_env::make_coinbase(1, 11, {
                CTxOut(45 * COIN, ScriptSpend51()),
                CTxOut(3 * COIN, ScriptUnspend52(1)),
            });
            blocks[1] = tlac_core_env::mine_block(*blocks[0], 71, {cb1}, consensus);
            RecordCoin(0, cb1, 0, 1, true);
            RecordCoin(1, cb1, 1, 1, true);
            expected_vals[1] = expected_vals[0];
            mhs[1] = mhs[0];
            ApplyBlockToStats(expected_vals[1], mhs[1], *blocks[1], 1, {});

            auto cb2 = tlac_core_env::make_coinbase(2, 12, {CTxOut(50 * COIN, ScriptSpend53())});
            blocks[2] = tlac_core_env::mine_block(*blocks[1], 72, {cb2}, consensus);
            RecordCoin(2, cb2, 0, 2, true);
            expected_vals[2] = expected_vals[1];
            mhs[2] = mhs[1];
            ApplyBlockToStats(expected_vals[2], mhs[2], *blocks[2], 2, {});

            auto cb3 = tlac_core_env::make_coinbase(1, 21, {CTxOut(48 * COIN, ScriptSpend51())});
            blocks[3] = tlac_core_env::mine_block(*blocks[0], 81, {cb3}, consensus);
            RecordCoin(3, cb3, 0, 1, true);
            expected_vals[3] = expected_vals[0];
            mhs[3] = mhs[0];
            ApplyBlockToStats(expected_vals[3], mhs[3], *blocks[3], 1, {});

            auto cb4 = tlac_core_env::make_coinbase(2, 22, {
                CTxOut(40 * COIN, ScriptSpend51()),
                CTxOut(10 * COIN, ScriptUnspend52(2)),
            });
            blocks[4] = tlac_core_env::mine_block(*blocks[3], 82, {cb4}, consensus);
            RecordCoin(4, cb4, 0, 2, true);
            RecordCoin(5, cb4, 1, 2, true);
            expected_vals[4] = expected_vals[3];
            mhs[4] = mhs[3];
            ApplyBlockToStats(expected_vals[4], mhs[4], *blocks[4], 2, {});

            auto cb5 = tlac_core_env::make_coinbase(3, 23, {CTxOut(49 * COIN, ScriptSpend51())});
            blocks[5] = tlac_core_env::mine_block(*blocks[4], 83, {cb5}, consensus);
            RecordCoin(6, cb5, 0, 3, true);
            expected_vals[5] = expected_vals[4];
            mhs[5] = mhs[4];
            ApplyBlockToStats(expected_vals[5], mhs[5], *blocks[5], 3, {});
        } else {
            auto cb1 = tlac_core_env::make_coinbase(1, 11, {
                CTxOut(45 * COIN, ScriptSpend51()),
                CTxOut(3 * COIN, ScriptUnspend52(1)),
            });
            blocks[1] = tlac_core_env::mine_block(*blocks[0], 71, {cb1}, consensus);
            RecordCoin(0, cb1, 0, 1, true);
            RecordCoin(1, cb1, 1, 1, true);
            expected_vals[1] = expected_vals[0];
            mhs[1] = mhs[0];
            ApplyBlockToStats(expected_vals[1], mhs[1], *blocks[1], 1, {});

            auto cb2 = tlac_core_env::make_coinbase(2, 12, {CTxOut(50 * COIN, ScriptSpend53())});
            blocks[2] = tlac_core_env::mine_block(*blocks[1], 72, {cb2}, consensus);
            RecordCoin(2, cb2, 0, 2, true);
            expected_vals[2] = expected_vals[1];
            mhs[2] = mhs[1];
            ApplyBlockToStats(expected_vals[2], mhs[2], *blocks[2], 2, {});

            auto cb3 = tlac_core_env::make_coinbase(2, 21, {CTxOut(48 * COIN, ScriptSpend51())});
            blocks[3] = tlac_core_env::mine_block(*blocks[1], 81, {cb3}, consensus);
            RecordCoin(3, cb3, 0, 2, true);
            expected_vals[3] = expected_vals[1];
            mhs[3] = mhs[1];
            ApplyBlockToStats(expected_vals[3], mhs[3], *blocks[3], 2, {});

            auto cb4 = tlac_core_env::make_coinbase(3, 22, {
                CTxOut(40 * COIN, ScriptSpend51()),
                CTxOut(10 * COIN, ScriptUnspend52(2)),
            });
            blocks[4] = tlac_core_env::mine_block(*blocks[3], 82, {cb4}, consensus);
            RecordCoin(4, cb4, 0, 3, true);
            RecordCoin(5, cb4, 1, 3, true);
            expected_vals[4] = expected_vals[3];
            mhs[4] = mhs[3];
            ApplyBlockToStats(expected_vals[4], mhs[4], *blocks[4], 3, {});
        }

        PopulateHashMap();
        fork_ready = true;
    }

    uint256 ComputeModelMuHash(uint64_t mask) const
    {
        MuHash3072 mh;
        int start_c = 0;
        if constexpr (CFG_BASE_H > 0) {
            if (mask & 1ull) mh *= base_rest_mh;
            start_c = 1;
        }
        for (int c = start_c; c < NUM_COINS; ++c) {
            if ((mask >> static_cast<unsigned>(c)) & 1ull) {
                kernel::ApplyCoinHash(mh, coin_outpoints[c], coin_vals[c]);
            }
        }
        uint256 out;
        mh.Finalize(out);
        return out;
    }

    int MapHash(const uint256& h) const
    {
        return tlac_index_fx::IndexBlockSet<CFG_N>::MapHash(h, -2);
    }

    int MapIndex(const CBlockIndex* p) const
    {
        return tlac_index_fx::IndexBlockSet<CFG_N>::MapIndex(p, -2);
    }
};

struct VarIdx {
    int chainBlocks = -1;
    int chainTip = -1;
    int flushedTip = -1;
    int initialized = -1;
    int initFailed = -1;
    int revertFailed = -1;
    int synced = -1;
    int bestBlock = -1;
    int dbBestBlock = -1;
    int pruneLock = -1;
    int restarts = -1;
    int muhash = -1;
    int currentBlockHash = -1;
    int txoutCount = -1;
    int bogoSize = -1;
    int totalAmount = -1;
    int totalSubsidy = -1;
    int prevoutSpent = -1;
    int newOutputsExCb = -1;
    int coinbaseAmt = -1;
    int unspGenesis = -1;
    int unspBip30 = -1;
    int unspScripts = -1;
    int unspUnclaimed = -1;
    int heightIdx = -1;
    int hashIdx = -1;
    int dbMuHash = -1;
};

struct CoreHarness {
    std::unique_ptr<TestingSetup> setup;
    std::unique_ptr<CoinStatsIndex> idx;
    BlockFixtures fx;
    bool init_failed{false};
    int restarts{0};
    uint64_t beh_counter{0};
    uint64_t reuse_count{0};
    bool fork1_connected{false};

    CoreHarness()
    {
        init_pid_tmp("csi_tlac");
    }

    ~CoreHarness()
    {
        Teardown();
        cleanup_pid_tmp();
    }

    void TeardownIdx()
    {
        tlac_index_fx::stop_index(idx);
    }

    void Teardown()
    {
        TeardownIdx();
        setup.reset();
        reuse_count = 0;
        fork1_connected = false;
    }

    void CreateFreshSetup()
    {
        Teardown();
        setup = tlac_index_fx::make_index_testing_setup();
        setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        fx.EnsureBase(setup->m_node.chainman->GetParams());
        for (int h = 1; h <= CFG_BASE_H; ++h) {
            bool ok = setup->m_node.chainman->ProcessNewBlock(fx.base_blocks[h], true, true, nullptr);
            if (!ok) std::abort();
        }
        setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        if constexpr (CFG_BASE_H > 0) {
            LOCK(::cs_main);
            setup->m_node.chainman->ActiveChainstate().ForceFlushStateToDisk();
            setup->m_node.chainman->ActiveChainstate().m_last_flushed_block = nullptr;
        }
        setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        reuse_count = 0;
        fork1_connected = false;
    }

    void Reset()
    {
        ++beh_counter;
        if constexpr (CFG_BASE_H > 0) {
            if (!setup || reuse_count >= BASE_RESET_PERIOD ||
                setup->m_node.exit_status.load() != EXIT_SUCCESS) {
                CreateFreshSetup();
            } else {
                TeardownIdx();
                ChainstateManager& cm = *Assert(setup->m_node.chainman);
                if (fork1_connected) {
                    CBlockIndex* p1 = nullptr;
                    {
                        LOCK(::cs_main);
                        p1 = cm.m_blockman.LookupBlockIndex(fx.hashes[1]);
                    }
                    if (p1) {
                        BlockValidationState bstate;
                        cm.ActiveChainstate().InvalidateBlock(bstate, p1);
                        cm.ActiveChainstate().ActivateBestChain(bstate);
                    }
                    fork1_connected = false;
                }
                {
                    LOCK(::cs_main);
                    cm.ActiveChainstate().ForceFlushStateToDisk();
                    cm.ActiveChainstate().m_last_flushed_block = nullptr;
                    cm.m_blockman.m_prune_locks.erase("coinstatsindex");
                }
                setup->m_node.exit_status.store(EXIT_SUCCESS);
                setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
                ++reuse_count;
            }
            fx.BuildForks(setup->m_node.chainman->GetParams(), static_cast<int>(beh_counter));
        } else {
            CreateFreshSetup();
            fx.BuildForks(setup->m_node.chainman->GetParams(), 1);
        }

        idx = std::make_unique<CoinStatsIndex>(
            interfaces::MakeChain(setup->m_node),
            1 << 16,
            false,
            true);
        init_failed = false;
        restarts = 0;
    }

    bool Step(const char* act)
    {
        if (std::strcmp(act, "InitIndex") == 0) {
            bool ok = idx->Init();
            init_failed = !ok;
            return true;
        }
        if (std::strcmp(act, "SyncIndex") == 0) {
            idx->Sync();
            return true;
        }
        if (std::strncmp(act, "ConnectBlock_", 13) == 0) {
            int b = std::atoi(act + 13);
            if (b < 1 || b >= CFG_N) return false;
            tlac_index_fx::connect_block_and_sync(setup->m_node, fx.blocks[b]);
            if (b == 1) fork1_connected = true;
            return true;
        }
        if (std::strcmp(act, "FlushChainState") == 0) {
            tlac_index_fx::flush_chainstate_and_sync(setup->m_node);
            return true;
        }
        if (std::strcmp(act, "RestartIndex") == 0) {
            tlac_index_fx::stop_index(idx);
            idx = std::make_unique<CoinStatsIndex>(
                interfaces::MakeChain(setup->m_node),
                1 << 16,
                false,
                false);
            bool ok = idx->Init();
            init_failed = !ok;
            ++restarts;
            return true;
        }
        return false;
    }
};

CoreHarness* g_core = nullptr;
VarIdx g_v;
bool g_initialized = false;

void cleanup_core()
{
    delete g_core;
    g_core = nullptr;
}

CoreHarness& get_core()
{
    if (!g_core) g_core = new CoreHarness();
    return *g_core;
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    std::atexit(cleanup_core);
    init_model();
    g_v.chainBlocks = var_index("chainBlocks");
    g_v.chainTip = var_index("chainTip");
    g_v.flushedTip = var_index("flushedTip");
    g_v.initialized = var_index("initialized");
    g_v.initFailed = var_index("initFailed");
    g_v.revertFailed = var_index("revertFailed");
    g_v.synced = var_index("synced");
    g_v.bestBlock = var_index("bestBlock");
    g_v.dbBestBlock = var_index("dbBestBlock");
    g_v.pruneLock = var_index("pruneLock");
    g_v.restarts = var_index("restarts");
    g_v.muhash = var_index("muhash");
    g_v.currentBlockHash = var_index("currentBlockHash");
    g_v.txoutCount = var_index("txoutCount");
    g_v.bogoSize = var_index("bogoSize");
    g_v.totalAmount = var_index("totalAmount");
    g_v.totalSubsidy = var_index("totalSubsidy");
    g_v.prevoutSpent = var_index("prevoutSpent");
    g_v.newOutputsExCb = var_index("newOutputsExCb");
    g_v.coinbaseAmt = var_index("coinbaseAmt");
    g_v.unspGenesis = var_index("unspGenesis");
    g_v.unspBip30 = var_index("unspBip30");
    g_v.unspScripts = var_index("unspScripts");
    g_v.unspUnclaimed = var_index("unspUnclaimed");
    g_v.heightIdx = var_index("heightIdx");
    g_v.hashIdx = var_index("hashIdx");
    g_v.dbMuHash = var_index("dbMuHash");
}

bool stats_equal(const kernel::CCoinsStats& a, const LocalDBVal& b, int exp_h, const uint256& exp_hash)
{
    return a.index_used &&
           a.nHeight == exp_h &&
           a.hashBlock == exp_hash &&
           a.hashSerialized == b.muhash &&
           a.nTransactionOutputs == b.transaction_output_count &&
           a.nBogoSize == b.bogo_size &&
           a.total_amount.has_value() &&
           *a.total_amount == b.total_amount &&
           a.total_subsidy == b.total_subsidy &&
           a.total_prevout_spent_amount == b.total_prevout_spent_amount &&
           a.total_new_outputs_ex_coinbase_amount == b.total_new_outputs_ex_coinbase_amount &&
           a.total_coinbase_amount == b.total_coinbase_amount &&
           a.total_unspendables_genesis_block == b.total_unspendables_genesis_block &&
           a.total_unspendables_bip30 == b.total_unspendables_bip30 &&
           a.total_unspendables_scripts == b.total_unspendables_scripts &&
           a.total_unspendables_unclaimed_rewards == b.total_unspendables_unclaimed_rewards;
}

bool check_refinement(CoreHarness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    ChainstateManager& cm = *Assert(h.setup->m_node.chainman);
    const std::string idx_name = h.idx->GetName();
    auto snap = tlac_index_fx::observe_chain<CFG_N>(cm, h.fx, &idx_name);
    int c_chain_tip = snap.chain_tip;
    int c_flushed_tip = snap.flushed_tip;
    int c_prune_lock = snap.prune_lock;
    auto& pindices = snap.pindices;
    uint32_t c_chain_blocks = snap.chain_blocks;

    bool c_init = h.idx->m_init.load();
    bool c_init_fail = h.init_failed;
    bool c_revert_fail = (h.setup->m_node.exit_status.load() != EXIT_SUCCESS);
    bool c_synced = h.idx->m_synced.load();
    int c_best = h.fx.MapIndex(h.idx->m_best_block_index.load());
    int c_db_best = tlac_index_fx::read_db_best(h.idx.get(), h.fx);
    int c_cur_hash = h.fx.MapHash(h.idx->m_current_block_hash);

    uint256 c_mh;
    {
        MuHash3072 mh_copy = h.idx->m_muhash;
        mh_copy.Finalize(c_mh);
    }

    uint256 c_db_mh;
    {
        MuHash3072 db_mh;
        if (!h.idx->m_db->Read(DB_MUHASH_KEY, db_mh)) {
            db_mh = MuHash3072{};
        }
        db_mh.Finalize(c_db_mh);
    }

    std::array<int, CFG_MAX_H + 1> c_hidx{};
    for (int ht = 0; ht <= CFG_MAX_H; ++ht) {
        std::pair<uint256, LocalDBVal> val;
        if (h.idx->m_db->Read(index_util::DBHeightKey(CFG_BASE_H + ht), val)) {
            c_hidx[ht] = h.fx.MapHash(val.first);
        } else {
            c_hidx[ht] = -1;
        }
    }

    uint32_t c_hash_idx = 0;
    for (int b = 0; b < CFG_N; ++b) {
        if (h.idx->m_db->Exists(index_util::DBHashKey(h.fx.hashes[b]))) {
            c_hash_idx |= (1u << static_cast<unsigned>(b));
        }
    }

    uint32_t m_chain_blocks = to_int_mask32(vs[g_v.chainBlocks]);
    int m_chain_tip = as_i32(vs[g_v.chainTip]);
    int m_flushed_tip = as_i32(vs[g_v.flushedTip]);
    bool m_init = as_bool(vs[g_v.initialized]);
    bool m_init_fail = as_bool(vs[g_v.initFailed]);
    bool m_revert_fail = as_bool(vs[g_v.revertFailed]);
    bool m_synced = as_bool(vs[g_v.synced]);
    int m_best = as_i32(vs[g_v.bestBlock]);
    int m_db_best = as_i32(vs[g_v.dbBestBlock]);
    int m_prune_lock = as_i32(vs[g_v.pruneLock]);
    int m_restarts = as_i32(vs[g_v.restarts]);
    uint64_t m_muhash_mask = to_int_mask64(vs[g_v.muhash]);
    int m_cur_hash = as_i32(vs[g_v.currentBlockHash]);
    uint64_t m_tc = static_cast<uint64_t>(as_int(vs[g_v.txoutCount]));
    uint64_t m_bs = static_cast<uint64_t>(as_int(vs[g_v.bogoSize]));
    CAmount m_ta = static_cast<CAmount>(as_int(vs[g_v.totalAmount])) * COIN;
    CAmount m_ts = static_cast<CAmount>(as_int(vs[g_v.totalSubsidy])) * COIN;
    arith_uint256 m_ps(static_cast<uint64_t>(as_int(vs[g_v.prevoutSpent])) * static_cast<uint64_t>(COIN));
    arith_uint256 m_ne(static_cast<uint64_t>(as_int(vs[g_v.newOutputsExCb])) * static_cast<uint64_t>(COIN));
    arith_uint256 m_cb(static_cast<uint64_t>(as_int(vs[g_v.coinbaseAmt])) * static_cast<uint64_t>(COIN));
    CAmount m_ug = static_cast<CAmount>(as_int(vs[g_v.unspGenesis])) * COIN;
    CAmount m_ub = static_cast<CAmount>(as_int(vs[g_v.unspBip30])) * COIN;
    CAmount m_us = static_cast<CAmount>(as_int(vs[g_v.unspScripts])) * COIN;
    CAmount m_uu = static_cast<CAmount>(as_int(vs[g_v.unspUnclaimed])) * COIN;
    uint32_t m_hash_idx = to_int_mask32(vs[g_v.hashIdx]);
    uint64_t m_db_muhash_mask = to_int_mask64(vs[g_v.dbMuHash]);

    uint256 exp_mh = h.fx.ComputeModelMuHash(m_muhash_mask);
    uint256 exp_db_mh = h.fx.ComputeModelMuHash(m_db_muhash_mask);

    bool ctrl_mismatch = (c_chain_blocks != m_chain_blocks || c_chain_tip != m_chain_tip ||
                          c_flushed_tip != m_flushed_tip || c_init != m_init ||
                          c_init_fail != m_init_fail || c_revert_fail != m_revert_fail ||
                          c_synced != m_synced || c_best != m_best ||
                          c_db_best != m_db_best || c_prune_lock != m_prune_lock ||
                          h.restarts != m_restarts || c_cur_hash != m_cur_hash ||
                          c_hash_idx != m_hash_idx);
    if (ctrl_mismatch) {
        return mismatch(abort_on_mismatch,
                        "csi ctrl mismatch step %zu (%s): core=(cb=%u tip=%d fl=%d in=%d if=%d rf=%d sy=%d bb=%d db=%d pl=%d rs=%d ch=%d hx=%u) "
                        "model=(cb=%u tip=%d fl=%d in=%d if=%d rf=%d sy=%d bb=%d db=%d pl=%d rs=%d ch=%d hx=%u)",
                        step, act,
                        c_chain_blocks, c_chain_tip, c_flushed_tip, (int)c_init, (int)c_init_fail, (int)c_revert_fail,
                        (int)c_synced, c_best, c_db_best, c_prune_lock, h.restarts, c_cur_hash, c_hash_idx,
                        m_chain_blocks, m_chain_tip, m_flushed_tip, (int)m_init, (int)m_init_fail, (int)m_revert_fail,
                        (int)m_synced, m_best, m_db_best, m_prune_lock, m_restarts, m_cur_hash, m_hash_idx);
    }

    if (c_mh != exp_mh || c_db_mh != exp_db_mh) {
        return mismatch(abort_on_mismatch,
                        "csi muhash mismatch step %zu (%s): mh_eq=%d db_mh_eq=%d",
                        step, act, (int)(c_mh == exp_mh), (int)(c_db_mh == exp_db_mh));
    }

    bool stats_mismatch = (h.idx->m_transaction_output_count != m_tc ||
                           h.idx->m_bogo_size != m_bs ||
                           h.idx->m_total_amount != m_ta ||
                           h.idx->m_total_subsidy != m_ts ||
                           h.idx->m_total_prevout_spent_amount != m_ps ||
                           h.idx->m_total_new_outputs_ex_coinbase_amount != m_ne ||
                           h.idx->m_total_coinbase_amount != m_cb ||
                           h.idx->m_total_unspendables_genesis_block != m_ug ||
                           h.idx->m_total_unspendables_bip30 != m_ub ||
                           h.idx->m_total_unspendables_scripts != m_us ||
                           h.idx->m_total_unspendables_unclaimed_rewards != m_uu);
    if (stats_mismatch) {
        return mismatch(abort_on_mismatch,
                        "csi stats mismatch step %zu (%s): core=(tc=%llu bs=%llu ta=%lld ts=%lld ug=%lld ub=%lld us=%lld uu=%lld) "
                        "model=(tc=%llu bs=%llu ta=%lld ts=%lld ug=%lld ub=%lld us=%lld uu=%lld)",
                        step, act,
                        (unsigned long long)h.idx->m_transaction_output_count,
                        (unsigned long long)h.idx->m_bogo_size,
                        (long long)h.idx->m_total_amount,
                        (long long)h.idx->m_total_subsidy,
                        (long long)h.idx->m_total_unspendables_genesis_block,
                        (long long)h.idx->m_total_unspendables_bip30,
                        (long long)h.idx->m_total_unspendables_scripts,
                        (long long)h.idx->m_total_unspendables_unclaimed_rewards,
                        (unsigned long long)m_tc,
                        (unsigned long long)m_bs,
                        (long long)m_ta,
                        (long long)m_ts,
                        (long long)m_ug,
                        (long long)m_ub,
                        (long long)m_us,
                        (long long)m_uu);
    }

    std::array<int, CFG_MAX_H + 1> m_hidx{};
    for (int ht = 0; ht <= CFG_MAX_H; ++ht) {
        m_hidx[ht] = static_cast<int>(fcn_int_at(vs[g_v.heightIdx], ht));
        if (c_hidx[ht] != m_hidx[ht]) {
            return mismatch(abort_on_mismatch, "csi heightIdx[%d] mismatch step %zu (%s): core=%d model=%d",
                            ht, step, act, c_hidx[ht], m_hidx[ht]);
        }
    }

    if (c_init && !c_init_fail && !c_revert_fail && c_best != -1 && c_flushed_tip == c_best) {
        auto ustats = kernel::ComputeUTXOStats(kernel::CoinStatsHashType::MUHASH,
                                               cm.ActiveChainstate().CoinsDB(),
                                               cm.m_blockman);
        if (!ustats.has_value() ||
            ustats->hashSerialized != c_mh ||
            ustats->nTransactionOutputs != h.idx->m_transaction_output_count ||
            ustats->nBogoSize != h.idx->m_bogo_size ||
            !ustats->total_amount.has_value() ||
            *ustats->total_amount != h.idx->m_total_amount) {
            return mismatch(abort_on_mismatch, "csi ComputeUTXOStats mismatch step %zu (%s) at best=%d",
                            step, act, c_best);
        }
    }

    for (int b = 0; b < CFG_N; ++b) {
        if (!pindices[b]) continue;
        int ht = GetTreeSpec(b).height;
        bool m_can_lookup = (m_hidx[ht] != -1) &&
                            (m_hidx[ht] == b || (((m_hash_idx >> static_cast<unsigned>(b)) & 1u) != 0));
        auto c_st = h.idx->LookUpStats(*pindices[b]);
        if (c_st.has_value() != m_can_lookup) {
            return mismatch(abort_on_mismatch, "csi LookUpStats(%d) presence mismatch step %zu (%s): core=%d model=%d",
                            b, step, act, (int)c_st.has_value(), (int)m_can_lookup);
        }
        if (c_st.has_value() && !stats_equal(*c_st, h.fx.expected_vals[b], CFG_BASE_H + ht, h.fx.hashes[b])) {
            return mismatch(abort_on_mismatch, "csi LookUpStats(%d) value mismatch step %zu (%s)", b, step, act);
        }
    }

    return true;
}

int run_bfs_mode()
{
    return tlac_index_fx::run_index_bfs(get_core, cleanup_core, check_refinement, "csi");
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    return tlac_index_fx::run_index_fuzz(data, size, MAX_STEPS, get_core, check_refinement, "csi");
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
