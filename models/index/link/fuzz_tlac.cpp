#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <functional>
#include <iosfwd>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

#include <attributes.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/merkle.h>
#include <dbwrapper.h>
#include <flatfile.h>
#include <index/base.h>
#include <interfaces/chain.h>
#include <interfaces/types.h>
#include <kernel/blockmanager_opts.h>
#include <kernel/chainparams.h>
#include <kernel/cs_main.h>
#include <kernel/messagestartchars.h>
#include <kernel/types.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <sync.h>
#include <uint256.h>
#include <util/byte_units.h>
#include <util/expected.h>
#include <util/fs.h>
#include <util/hasher.h>
#include <util/obfuscation.h>
#include <util/signalinterrupt.h>
#include <util/task_runner.h>

#define private public
#include <node/blockstorage.h>
#undef private

#include <test/util/setup_common.h>
#include <validation.h>
#include <validationinterface.h>
#include "../../../tools/fuzz_core_node_env.h"

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"index_fuzz_tlac"};
};

#ifndef INDEX_MAX_B
#define INDEX_MAX_B 4
#endif
#ifndef INDEX_PARENTS
#define INDEX_PARENTS 0, 1, 1, 3
#endif
#ifndef INDEX_INIT_TIP
#define INDEX_INIT_TIP 2
#endif
#ifndef INDEX_INIT_FLUSHED
#define INDEX_INIT_FLUSHED -1
#endif
#ifndef INDEX_ASYNC
#define INDEX_ASYNC 0
#endif
#ifndef INDEX_MODE_RESTART
#define INDEX_MODE_RESTART 0
#endif
#ifndef INDEX_MODE_PRUNE
#define INDEX_MODE_PRUNE 0
#endif
#ifndef INDEX_MODE_LOCATOR
#define INDEX_MODE_LOCATOR 0
#endif
#ifndef INDEX_MODE_DUP_GENESIS
#define INDEX_MODE_DUP_GENESIS 0
#endif

namespace {

constexpr size_t MAX_STEPS = 16;
constexpr uint8_t DB_INDEXED{'I'};

class TestIndex final : public BaseIndex
{
public:
    class SharedIndexDB final : public BaseIndex::DB
    {
    public:
        SharedIndexDB() : BaseIndex::DB("", 1 << 20, true, true) {}
    };

private:
    std::shared_ptr<SharedIndexDB> m_db;
    const std::map<uint256, int>& m_hash_to_id;
    bool m_use_real_signals;
    bool m_allow_prune;
    bool m_use_custom_opts;

    bool AllowPrune() const override { return m_allow_prune; }
    BaseIndex::DB& GetDB() const override { return *m_db; }

    interfaces::Chain::NotifyOptions CustomOptions() override
    {
        if (!m_use_custom_opts) return {};
        interfaces::Chain::NotifyOptions opts;
        opts.connect_undo_data = true;
        opts.disconnect_data = true;
        opts.disconnect_undo_data = true;
        return opts;
    }

    void BlockConnected(const kernel::ChainstateRole& role, const std::shared_ptr<const CBlock>& block, const CBlockIndex* pindex) override
    {
        if (m_use_real_signals) BaseIndex::BlockConnected(role, block, pindex);
    }

    void ChainStateFlushed(const kernel::ChainstateRole& role, const CBlockLocator& locator) override
    {
        if (m_use_real_signals) BaseIndex::ChainStateFlushed(role, locator);
    }

    bool CustomInit(const std::optional<interfaces::BlockRef>&) override
    {
        indexed.clear();
        std::vector<int64_t> stored;
        if (m_db->Read(DB_INDEXED, stored)) {
            indexed.insert(stored.begin(), stored.end());
        }
        return true;
    }

    bool CustomCommit(CDBBatch& batch) override
    {
        batch.Write(DB_INDEXED, std::vector<int64_t>(indexed.begin(), indexed.end()));
        return true;
    }

    bool CustomAppend(const interfaces::BlockInfo& block) override
    {
        if (!block.data) {
            return false;
        }
        if (m_use_custom_opts != (block.undo_data != nullptr)) {
            return false;
        }
        auto it = m_hash_to_id.find(block.hash);
        if (it != m_hash_to_id.end()) {
            indexed.insert(it->second);
            if (interrupt_at_block >= 0 && it->second == interrupt_at_block) {
                this->Interrupt();
            }
        }
        return true;
    }

    bool CustomRemove(const interfaces::BlockInfo& block) override
    {
        if (m_use_custom_opts != (block.data != nullptr)) {
            return false;
        }
        if ((m_use_custom_opts && block.height > 0) != (block.undo_data != nullptr)) {
            return false;
        }
        auto it = m_hash_to_id.find(block.hash);
        if (it != m_hash_to_id.end()) {
            indexed.erase(it->second);
        }
        return true;
    }

public:
    std::set<int64_t> indexed;
    int interrupt_at_block{-1};

    TestIndex(std::unique_ptr<interfaces::Chain> chain,
              std::shared_ptr<SharedIndexDB> db,
              const std::map<uint256, int>& hash_to_id,
              bool use_real_signals,
              bool allow_prune,
              bool use_custom_opts)
        : BaseIndex(std::move(chain), "testindex", "testindex"),
          m_db(std::move(db)),
          m_hash_to_id(hash_to_id),
          m_use_real_signals(use_real_signals),
          m_allow_prune(allow_prune),
          m_use_custom_opts(use_custom_opts) {}

    void CallBlockConnected(const kernel::ChainstateRole& role,
                            const std::shared_ptr<const CBlock>& block,
                            const CBlockIndex* pindex)
    {
        BaseIndex::BlockConnected(role, block, pindex);
    }

    void CallChainStateFlushed(const kernel::ChainstateRole& role, const CBlockLocator& locator)
    {
        BaseIndex::ChainStateFlushed(role, locator);
    }
};

struct CoreObs {
    int active_tip = -1;
    int flushed_tip = -1;
    int summary_best = -1;
    int summary_height = 0;
    int db_best = -1;
    bool synced = false;
    bool chain_empty = false;
    std::set<int64_t> indexed;
    size_t q_len = 0;
    bool async_busy = false;
    bool barrier_null_deref = false;
    int prune_lock = -1;
    bool init_failed = false;
    bool fatal_err = false;
    bool genesis_rewind_null = false;
    bool until_synced_ok = true;
};

struct CoreEnv {
    std::unique_ptr<TestingSetup> setup;
    std::unique_ptr<ValidationSignals> orig_signals;
    tlac_core_env::ManualTaskRunner* step_runner{nullptr};
    std::vector<int> parent;
    std::vector<int> heights;
    std::vector<CBlockIndex*> blocks;
    std::vector<std::shared_ptr<const CBlock>> block_ptrs;
    std::map<uint256, int> h2i;
    std::shared_ptr<TestIndex::SharedIndexDB> db;
    std::unique_ptr<TestIndex> idx;
    bool barrier_null_deref{false};
    bool signals_stopped{false};
    bool init_failed{false};
    bool genesis_rewind_null{false};
    std::deque<int> q_blk_ids;
    int in_flight_blk_id{-1};

    CoreEnv()
    {
        parent = {INDEX_PARENTS};
        int max_b = static_cast<int>(parent.size());
        heights.assign(max_b + 1, 0);
        for (int i = 1; i <= max_b; ++i) {
            heights[i] = heights[parent[i - 1]] + 1;
        }

        setup = std::make_unique<TestingSetup>(ChainType::REGTEST);
        auto& chainman = *setup->m_node.chainman;
        auto& cs = chainman.ActiveChainstate();
        const auto& consensus = chainman.GetParams().GetConsensus();

        blocks.assign(max_b + 1, nullptr);
        block_ptrs.resize(max_b + 1);

        {
            LOCK(cs_main);
            blocks[0] = cs.m_chain.Genesis();
        }
        {
            CBlock gen;
            if (!cs.m_blockman.ReadBlock(gen, *blocks[0])) std::abort();
            block_ptrs[0] = std::make_shared<const CBlock>(gen);
            h2i[blocks[0]->GetBlockHash()] = 0;
        }

        for (int i = 1; i <= max_b; ++i) {
            const CBlockIndex* prev = blocks[parent[i - 1]];
            CBlock blk;
            blk.nVersion = 0x20000000;
            blk.hashPrevBlock = prev->GetBlockHash();
            blk.nTime = prev->GetBlockTime() + 1;
            blk.nBits = prev->nBits;
            blk.nNonce = 0;

            CMutableTransaction cb;
            cb.vin.resize(1);
            cb.vin[0].scriptSig = CScript() << (prev->nHeight + 1) << i << OP_0;
            cb.vout.resize(1);
            cb.vout[0].nValue = 50 * COIN;
            cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
            blk.vtx.push_back(MakeTransactionRef(std::move(cb)));
            blk.hashMerkleRoot = BlockMerkleRoot(blk);

            while (!CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) {
                ++blk.nNonce;
            }
            auto ptr = std::make_shared<const CBlock>(blk);
            bool new_block = false;
            if (!chainman.ProcessNewBlock(ptr, true, true, &new_block) || !new_block) std::abort();
            CBlockIndex* pindex = WITH_LOCK(cs_main, return chainman.m_blockman.LookupBlockIndex(blk.GetHash()));
            if (!pindex) std::abort();
            blocks[i] = pindex;
            block_ptrs[i] = ptr;
            h2i[pindex->GetBlockHash()] = i;
        }
        setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();

        if (INDEX_ASYNC != 0) {
            orig_signals = std::move(setup->m_node.validation_signals);
            auto tr = std::make_unique<tlac_core_env::ManualTaskRunner>();
            step_runner = tr.get();
            setup->m_node.validation_signals = std::make_unique<ValidationSignals>(std::move(tr));
        }
    }

    void stop_index()
    {
        if (!idx) return;
        idx->Interrupt();
        idx->Stop();
        if (step_runner) {
            step_runner->clear();
        } else if (setup && setup->m_node.validation_signals) {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        q_blk_ids.clear();
        in_flight_blk_id = -1;
        idx.reset();
    }

    ~CoreEnv()
    {
        stop_index();
        db.reset();
        if (orig_signals && setup) {
            step_runner = nullptr;
            setup->m_node.validation_signals = std::move(orig_signals);
        }
        setup.reset();
    }

    int id_of(const CBlockIndex* p) const
    {
        if (!p) return -1;
        auto it = h2i.find(p->GetBlockHash());
        return it == h2i.end() ? -1 : it->second;
    }

    void set_flushed(int f)
    {
        auto& cs = setup->m_node.chainman->ActiveChainstate();
        {
            LOCK(cs_main);
            cs.CoinsTip().SetBestBlock(f >= 0 ? blocks[f]->GetBlockHash() : uint256{1});
        }
        cs.ForceFlushStateToDisk();
        if (orig_signals) {
            orig_signals->SyncWithValidationInterfaceQueue();
        } else {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
    }

    void reset_index()
    {
        stop_index();
        barrier_null_deref = false;
        signals_stopped = false;
        init_failed = false;
        genesis_rewind_null = false;
        q_blk_ids.clear();
        in_flight_blk_id = -1;
        setup->m_node.exit_status.store(EXIT_SUCCESS);
        if (setup->m_node.shutdown_signal) {
            (void)setup->m_node.shutdown_signal->reset();
        }
        if (setup->m_node.warnings) {
            setup->m_node.warnings->Unset(node::Warning::FATAL_INTERNAL_ERROR);
        }
        auto& cs = setup->m_node.chainman->ActiveChainstate();
        {
            LOCK(cs_main);
            cs.m_blockman.DeletePruneLock("testindex");
            if (INDEX_INIT_TIP < 0) {
                std::destroy_at(&cs.m_chain);
                std::construct_at(&cs.m_chain);
            } else {
                cs.m_chain.SetTip(*blocks[INDEX_INIT_TIP]);
            }
        }
        set_flushed(INDEX_INIT_FLUSHED);
        db = std::make_shared<TestIndex::SharedIndexDB>();
        idx = std::make_unique<TestIndex>(interfaces::MakeChain(setup->m_node), db, h2i, INDEX_ASYNC != 0, INDEX_MODE_LOCATOR == 0, INDEX_MODE_PRUNE != 0);
        if (INDEX_MODE_LOCATOR == 0) {
            if (!idx->Init()) std::abort();
        }
    }

    CoreObs observe() const
    {
        auto& cs = setup->m_node.chainman->ActiveChainstate();
        CoreObs o{};
        bool chain_empty = false;
        {
            LOCK(cs_main);
            const CBlockIndex* tip = cs.m_chain.Tip();
            chain_empty = (tip == nullptr);
            o.active_tip = id_of(tip);
            o.flushed_tip = id_of(cs.GetLastFlushedBlock());
            auto pit = cs.m_blockman.m_prune_locks.find(idx->GetName());
            if (pit != cs.m_blockman.m_prune_locks.end()) {
                o.prune_lock = pit->second.height_first;
            }
        }
        o.chain_empty = chain_empty;
        if (!chain_empty) {
            auto summary = idx->GetSummary();
            auto best_it = h2i.find(summary.best_block_hash);
            o.summary_best = best_it == h2i.end() ? -1 : best_it->second;
            o.summary_height = summary.best_block_height;
            o.synced = summary.synced;
        } else {
            o.summary_best = 0;
            o.summary_height = 0;
            o.synced = true;
        }
        if (!chain_empty && (!o.synced || !step_runner)) {
            o.until_synced_ok = idx->BlockUntilSyncedToCurrentChain() == o.synced;
        }
        auto loc = db->ReadBestBlock();
        if (!loc.IsNull() && !loc.vHave.empty()) {
            auto it = h2i.find(loc.vHave.at(0));
            o.db_best = it == h2i.end() ? -1 : it->second;
        }
        o.indexed = idx->indexed;
        if (step_runner) {
            o.q_len = setup->m_node.validation_signals->CallbacksPending();
            o.async_busy = static_cast<bool>(step_runner->in_flight);
        }
        o.barrier_null_deref = barrier_null_deref;
        o.init_failed = init_failed;
        o.fatal_err = (setup->m_node.exit_status.load() != EXIT_SUCCESS);
        o.genesis_rewind_null = genesis_rewind_null;
        return o;
    }
};

struct VarIdx {
    int activeTip = -1;
    int flushedTip = -1;
    int best = -1;
    int dbBest = -1;
    int synced = -1;
    int indexed = -1;
    int vsQ = -1;
    int vsActiveEv = -1;
    int barrierNullDeref = -1;
    int pruneLock = -1;
    int initFailed = -1;
    int fatalErr = -1;
    int genesisRewindNull = -1;
};

VarIdx g_v;
bool g_initialized = false;
CoreEnv* g_core = nullptr;

void cleanup_core_and_tmp()
{
    if (g_core) {
        delete g_core;
        g_core = nullptr;
    }
    tlac_common::cleanup_pid_tmp();
}

void ensure_core()
{
    if (g_core && tlac_common::global_tmp().owner_pid == ::getpid()) return;
    tlac_common::global_tmp().ensure("index_tlac");
    if (!g_core) g_core = new CoreEnv();
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    std::atexit(cleanup_core_and_tmp);
    tlac_common::init_model();
    g_v.activeTip = tlac_common::var_index("activeTip");
    g_v.flushedTip = tlac_common::var_index("flushedTip");
    g_v.best = tlac_common::var_index("best");
    g_v.dbBest = tlac_common::var_index("dbBest");
    g_v.synced = tlac_common::var_index("synced");
    g_v.indexed = tlac_common::var_index("indexed");
    g_v.vsQ = tlac_common::var_index("vsQ");
    g_v.vsActiveEv = tlac_common::var_index("vsActiveEv");
    g_v.barrierNullDeref = tlac_common::var_index("barrierNullDeref");
    g_v.pruneLock = tlac_common::var_index("pruneLock");
    g_v.initFailed = tlac_common::var_index("initFailed");
    g_v.fatalErr = tlac_common::var_index("fatalErr");
    g_v.genesisRewindNull = tlac_common::var_index("genesisRewindNull");
}

bool compare_state(const CoreObs& c, size_t step, const char* act, bool abort_on_mismatch)
{
    int m_active = tlac_common::as_i32(tlac_common::cur_var(g_v.activeTip));
    int m_flushed = tlac_common::as_i32(tlac_common::cur_var(g_v.flushedTip));
    int m_best_raw = tlac_common::as_i32(tlac_common::cur_var(g_v.best));
    int m_best = (m_best_raw == -1) ? 0 : m_best_raw;
    int m_height = (m_best_raw == -1) ? 0 : g_core->heights[m_best_raw];
    int m_db = tlac_common::as_i32(tlac_common::cur_var(g_v.dbBest));
    bool m_synced = tlac_common::as_bool(tlac_common::cur_var(g_v.synced));
    std::set<int64_t> m_idx = tlac_common::to_int_set(tlac_common::cur_var(g_v.indexed));
    size_t m_qlen = tlac_v_len(tlac_common::cur_var(g_v.vsQ));
    bool m_busy = (tlac_common::rec_str(tlac_common::cur_var(g_v.vsActiveEv), "kind") != "none");
    bool m_null_deref = tlac_common::as_bool(tlac_common::cur_var(g_v.barrierNullDeref));
    int m_prune = tlac_common::as_i32(tlac_common::cur_var(g_v.pruneLock));
    bool m_init_failed = tlac_common::as_bool(tlac_common::cur_var(g_v.initFailed));
    bool m_fatal_err = tlac_common::as_bool(tlac_common::cur_var(g_v.fatalErr));
    bool m_gen_null = tlac_common::as_bool(tlac_common::cur_var(g_v.genesisRewindNull));

    bool async_mismatch = false;
    if (INDEX_ASYNC != 0) {
        if (m_qlen != c.q_len || m_busy != c.async_busy || m_null_deref != c.barrier_null_deref) {
            async_mismatch = true;
        }
    }
    bool extra_mismatch = !c.until_synced_ok;
    if (INDEX_MODE_LOCATOR == 0) {
        if (m_prune != c.prune_lock) extra_mismatch = true;
    } else if (c.prune_lock != -1) {
        extra_mismatch = true;
    }
    if (INDEX_MODE_LOCATOR != 0) {
        if (m_init_failed != c.init_failed || m_fatal_err != c.fatal_err) extra_mismatch = true;
    }
    if (INDEX_MODE_DUP_GENESIS != 0) {
        if (m_gen_null != c.genesis_rewind_null) extra_mismatch = true;
    }

    if (m_active != c.active_tip || m_flushed != c.flushed_tip ||
        m_best != c.summary_best || m_height != c.summary_height ||
        m_db != c.db_best || m_synced != c.synced || m_idx != c.indexed ||
        async_mismatch || extra_mismatch) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "step %zu (%s): mismatch model=(tip=%d flush=%d best=%d h=%d db=%d sync=%d idx=%zu q=%zu busy=%d nd=%d prune=%d ifail=%d ferr=%d gnull=%d) core=(tip=%d flush=%d best=%d h=%d db=%d sync=%d idx=%zu q=%zu busy=%d nd=%d prune=%d ifail=%d ferr=%d gnull=%d usok=%d)",
            step, act,
            m_active, m_flushed, m_best, m_height, m_db, m_synced ? 1 : 0, m_idx.size(), m_qlen, m_busy ? 1 : 0, m_null_deref ? 1 : 0,
            m_prune, m_init_failed ? 1 : 0, m_fatal_err ? 1 : 0, m_gen_null ? 1 : 0,
            c.active_tip, c.flushed_tip, c.summary_best, c.summary_height, c.db_best, c.synced ? 1 : 0, c.indexed.size(), c.q_len, c.async_busy ? 1 : 0, c.barrier_null_deref ? 1 : 0,
            c.prune_lock, c.init_failed ? 1 : 0, c.fatal_err ? 1 : 0, c.genesis_rewind_null ? 1 : 0, c.until_synced_ok ? 1 : 0);
    }
    return true;
}

bool apply_action(const char* act)
{
    auto& cs = g_core->setup->m_node.chainman->ActiveChainstate();
    if (std::strcmp(act, "SyncToTip") == 0) {
        if (INDEX_MODE_RESTART != 0) {
            if (!g_core->idx->StartBackgroundSync()) return false;
            while (!g_core->idx->GetSummary().synced) {
                std::this_thread::yield();
            }
            return true;
        }
        g_core->idx->Sync();
        return true;
    }
    if (std::strcmp(act, "InterruptSync") == 0) {
        int target_b = tlac_common::as_i32(tlac_common::cur_var(g_v.best));
        g_core->idx->interrupt_at_block = target_b;
        g_core->idx->Sync();
        g_core->idx->interrupt_at_block = -1;
        return true;
    }
    if (std::strcmp(act, "StopIndex") == 0) {
        g_core->idx->Interrupt();
        g_core->idx->Stop();
        return true;
    }
    if (std::strcmp(act, "InitIndex") == 0) {
        return g_core->idx->Init();
    }
    if (std::strcmp(act, "InitMissingLocator") == 0) {
        CDBBatch batch(*g_core->db);
        g_core->db->WriteBestBlock(batch, CBlockLocator{{uint256{42}}});
        g_core->db->WriteBatch(batch);
        bool ok = g_core->idx->Init();
        g_core->init_failed = !ok;
        return true;
    }
    if (std::strcmp(act, "InitEmptyForLocator") == 0) {
        CBlockIndex* saved_tip = nullptr;
        {
            LOCK(cs_main);
            saved_tip = cs.m_chain.Tip();
            std::destroy_at(&cs.m_chain);
            std::construct_at(&cs.m_chain);
        }
        bool ok = g_core->idx->Init();
        if (saved_tip) {
            LOCK(cs_main);
            cs.m_chain.SetTip(*saved_tip);
        }
        g_core->init_failed = !ok;
        return ok;
    }
    if (std::strcmp(act, "VsConnectValidated") == 0) {
        int b = tlac_common::as_i32(tlac_common::cur_var(g_v.activeTip));
        size_t cur_qlen = tlac_v_len(tlac_common::cur_var(g_v.vsQ));
        size_t before_qlen = g_core->setup->m_node.validation_signals->CallbacksPending();
        bool do_flush = (cur_qlen >= before_qlen + 2);
        {
            LOCK(cs_main);
            cs.m_chain.SetTip(*g_core->blocks[b]);
        }
        auto role = WITH_LOCK(cs_main, return cs.GetRole());
        if (do_flush) {
            g_core->set_flushed(b);
            g_core->setup->m_node.validation_signals->ChainStateFlushed(role, CBlockLocator{{g_core->blocks[b]->GetBlockHash()}});
            g_core->q_blk_ids.push_back(-1);
        }
        g_core->setup->m_node.validation_signals->BlockConnected(role, g_core->block_ptrs[b], g_core->blocks[b]);
        g_core->q_blk_ids.push_back(b);
        return true;
    }
    if (std::strcmp(act, "VsFlushOnly") == 0) {
        int tip = WITH_LOCK(cs_main, return g_core->id_of(cs.m_chain.Tip()));
        g_core->set_flushed(tip);
        auto role = WITH_LOCK(cs_main, return cs.GetRole());
        g_core->setup->m_node.validation_signals->ChainStateFlushed(role, CBlockLocator{{g_core->blocks[tip]->GetBlockHash()}});
        g_core->q_blk_ids.push_back(-1);
        return true;
    }
    if (std::strcmp(act, "VsDispatchStart") == 0) {
        bool ok = g_core->step_runner && g_core->step_runner->pop_start();
        if (ok) {
            if (!g_core->q_blk_ids.empty()) {
                g_core->in_flight_blk_id = g_core->q_blk_ids.front();
                g_core->q_blk_ids.pop_front();
            } else {
                g_core->in_flight_blk_id = -1;
            }
        }
        return ok;
    }
    if (std::strcmp(act, "VsDispatchFinish") == 0) {
        int blk_id = g_core->in_flight_blk_id;
        g_core->in_flight_blk_id = -1;
        if (INDEX_MODE_DUP_GENESIS != 0 && blk_id == 0 && g_core->step_runner && g_core->step_runner->in_flight) {
            bool chain_empty = WITH_LOCK(cs_main, return cs.m_chain.Tip() == nullptr);
            if (!chain_empty && !g_core->idx->indexed.empty()) {
                auto summary = g_core->idx->GetSummary();
                if (summary.synced) {
                    auto best_it = g_core->h2i.find(summary.best_block_hash);
                    if (best_it != g_core->h2i.end()) {
                        const CBlockIndex* best_pindex = g_core->blocks[best_it->second];
                        const CBlockIndex* pindex = g_core->blocks[0];
                        if (best_pindex->GetAncestor(pindex->nHeight - 1) == pindex->pprev &&
                            best_pindex != pindex->pprev && pindex->pprev == nullptr) {
                            g_core->genesis_rewind_null = true;
                            g_core->step_runner->in_flight = nullptr;
                            return true;
                        }
                    }
                }
            }
        }
        return g_core->step_runner && g_core->step_runner->run_finish();
    }
    if (std::strcmp(act, "BlockUntilSynced") == 0) {
        const CBlockIndex* tip = WITH_LOCK(cs_main, return cs.m_chain.Tip());
        bool best_is_null = g_core->idx->indexed.empty();
        if (!tip || best_is_null) {
            bool is_synced = tip ? g_core->idx->GetSummary().synced : true;
            if (is_synced) {
                g_core->barrier_null_deref = true;
            }
            return true;
        }
        if (g_core->step_runner) g_core->step_runner->auto_flush = true;
        bool ok = g_core->idx->BlockUntilSyncedToCurrentChain();
        if (g_core->step_runner) g_core->step_runner->auto_flush = false;
        if (g_core->setup->m_node.validation_signals->CallbacksPending() == 0) g_core->q_blk_ids.clear();
        return ok;
    }
    if (std::strcmp(act, "VsLimitQueue") == 0) {
        if (!g_core->step_runner) return false;
        g_core->step_runner->auto_flush = true;
        g_core->setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        g_core->step_runner->auto_flush = false;
        g_core->q_blk_ids.clear();
        return true;
    }
    if (std::strcmp(act, "VsStopSignals") == 0) {
        g_core->signals_stopped = true;
        return true;
    }
    if (std::strncmp(act, "BlockConnected_", 15) == 0) {
        int b = std::atoi(act + 15);
        if (b < 0 || b >= static_cast<int>(g_core->blocks.size())) return false;
        auto role = WITH_LOCK(cs_main, return cs.GetRole());
        g_core->idx->CallBlockConnected(role, g_core->block_ptrs[b], g_core->blocks[b]);
        return true;
    }
    if (std::strcmp(act, "FlushChainstate") == 0) {
        int tip = WITH_LOCK(cs_main, return g_core->id_of(cs.m_chain.Tip()));
        g_core->set_flushed(tip);
        return true;
    }
    if (std::strcmp(act, "ChainStateFlushed") == 0) {
        auto role = WITH_LOCK(cs_main, return cs.GetRole());
        uint256 loc_hash = g_core->idx->GetSummary().best_block_hash;
        if (loc_hash.IsNull()) {
            loc_hash = WITH_LOCK(cs_main, return cs.m_chain.Tip()->GetBlockHash());
        }
        g_core->idx->CallChainStateFlushed(role, CBlockLocator{{loc_hash}});
        return true;
    }
    if (std::strncmp(act, "SetActiveTip_", 13) == 0) {
        int t = std::atoi(act + 13);
        if (t < 0 || t >= static_cast<int>(g_core->blocks.size())) return false;
        LOCK(cs_main);
        cs.m_chain.SetTip(*g_core->blocks[t]);
        return true;
    }
    if (std::strcmp(act, "CrashRestart") == 0) {
        g_core->stop_index();
        g_core->idx = std::make_unique<TestIndex>(interfaces::MakeChain(g_core->setup->m_node), g_core->db, g_core->h2i, INDEX_ASYNC != 0, INDEX_MODE_LOCATOR == 0, INDEX_MODE_PRUNE != 0);
        if (!g_core->idx->Init()) std::abort();
        return true;
    }
    return false;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            ensure_core();
            g_core->reset_index();
            return compare_state(g_core->observe(), 0, "Init", false);
        },
        [](const char* act, size_t step_idx) {
            if (!apply_action(act)) return tlac_common::mismatch(false, "unknown action: %s", act);
            return compare_state(g_core->observe(), step_idx, act, false);
        },
        cleanup_core_and_tmp);
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    ensure_core();
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            g_core->reset_index();
            compare_state(g_core->observe(), 0, "Init", true);
        },
        [](const char* act, size_t step_idx) {
            if (!apply_action(act)) tlac_common::mismatch(true, "unknown action: %s", act);
            compare_state(g_core->observe(), step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
