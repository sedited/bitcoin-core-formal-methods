#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <cstring>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <crypto/sha256.h>
#include <crypto/siphash.h>
#include <dbwrapper.h>
#include <flatfile.h>
#include <hash.h>
#include <index/disktxpos.h>
#include <index/txindex_key.h>
#include <interfaces/chain.h>
#include <node/context.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <sync.h>
#include <uint256.h>
#include <util/check.h>
#include <util/fs.h>
#include <validationinterface.h>

#define private public
#define protected public
#include <node/blockstorage.h>
#include <validation.h>
#include <index/base.h>
#include <index/txindex.h>
#undef protected
#undef private

#include <test/util/setup_common.h>
#include "../../../tools/fuzz_index_fixtures.h"

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"txindex_fuzz_tlac"};
};

#ifndef TXI_N
#define TXI_N 5
#endif

#ifndef TXI_LEGACY
#define TXI_LEGACY -1
#endif

namespace {

using namespace tlac_common;

constexpr int CFG_N = TXI_N;
constexpr int CFG_LEGACY = TXI_LEGACY;
constexpr int BASE_H = 100;
constexpr int NUM_TXS = 8;
constexpr size_t MAX_STEPS = 24;
constexpr uint8_t DB_BEST_LEGACY_KEY{'B'};

CTransactionRef MakeWitnessSpend(const CTransactionRef& prev_cb, int salt)
{
    CScript redeem = CScript() << OP_TRUE;
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(prev_cb->GetHash(), 0);
    tx.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{
        std::vector<unsigned char>(redeem.begin(), redeem.end())}};
    tx.vout.resize(2);
    tx.vout[0].nValue = 49 * COIN;
    tx.vout[0].scriptPubKey = CScript() << OP_TRUE;
    tx.vout[1].nValue = 0;
    tx.vout[1].scriptPubKey = CScript() << OP_RETURN << salt;
    return MakeTransactionRef(std::move(tx));
}

std::shared_ptr<const CBlock> MakeBlock(
    const CBlock& prev,
    int height,
    int tag,
    const std::vector<CTransactionRef>& extra_txs,
    const CScript& cb_spk,
    const Consensus::Params& consensus)
{
    CMutableTransaction cb;
    cb.vin.resize(1);
    cb.vin[0].prevout.SetNull();
    cb.vin[0].scriptSig = CScript() << height << tag << OP_0;
    cb.vout.emplace_back(50 * COIN + static_cast<CAmount>(extra_txs.size()) * COIN, cb_spk);
    if (!extra_txs.empty()) {
        cb.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{
            std::vector<unsigned char>(32, 0x00)}};
    }

    CBlock blk;
    blk.vtx.push_back(MakeTransactionRef(cb));
    for (const auto& tx : extra_txs) blk.vtx.push_back(tx);
    if (!extra_txs.empty()) {
        tlac_index_fx::append_witness_commitment(blk, cb);
    }
    return tlac_core_env::mine_block(prev, static_cast<uint32_t>(60 + tag), std::move(blk.vtx), consensus);
}

struct BlockFixtures : tlac_index_fx::IndexBlockSet<CFG_N> {
    std::array<std::shared_ptr<const CBlock>, BASE_H + 1> base_blocks;
    std::array<uint256, BASE_H + 1> base_hashes;
    std::array<Txid, NUM_TXS> txids;
    uint256 genesis_hash;
    bool ready{false};

    void EnsureBuilt(const CChainParams& params)
    {
        if (ready) return;
        const Consensus::Params& consensus = params.GetConsensus();
        CScript p2wsh = tlac_index_fx::make_p2wsh_op_true();
        CScript op_true = CScript() << OP_TRUE;

        base_blocks[0] = std::make_shared<const CBlock>(params.GenesisBlock());
        base_hashes[0] = base_blocks[0]->GetHash();
        genesis_hash = base_hashes[0];

        for (int h = 1; h <= BASE_H; ++h) {
            const CScript& spk = (h <= 4) ? p2wsh : op_true;
            base_blocks[h] = MakeBlock(*base_blocks[h - 1], h, h, {}, spk, consensus);
            base_hashes[h] = base_blocks[h]->GetHash();
        }

        blocks[0] = base_blocks[BASE_H];
        txids[0] = base_blocks[0]->vtx[0]->GetHash();

        if constexpr (CFG_N == 5) {
            CTransactionRef tx_w1 = MakeWitnessSpend(base_blocks[1]->vtx[0], 101);
            CTransactionRef tx_shared = MakeWitnessSpend(base_blocks[2]->vtx[0], 202);
            CTransactionRef tx_w4 = MakeWitnessSpend(base_blocks[3]->vtx[0], 303);

            blocks[1] = MakeBlock(*blocks[0], BASE_H + 1, 11, {tx_w1}, op_true, consensus);
            blocks[2] = MakeBlock(*blocks[1], BASE_H + 2, 12, {tx_shared}, op_true, consensus);
            blocks[3] = MakeBlock(*blocks[1], BASE_H + 2, 21, {tx_shared}, op_true, consensus);
            blocks[4] = MakeBlock(*blocks[3], BASE_H + 3, 22, {tx_w4}, op_true, consensus);

            txids[1] = blocks[1]->vtx[0]->GetHash();
            txids[2] = blocks[2]->vtx[0]->GetHash();
            txids[3] = blocks[3]->vtx[0]->GetHash();
            txids[4] = blocks[4]->vtx[0]->GetHash();
            txids[5] = tx_w1->GetHash();
            txids[6] = tx_shared->GetHash();
            txids[7] = tx_w4->GetHash();
        } else {
            CTransactionRef tx_shared = MakeWitnessSpend(base_blocks[1]->vtx[0], 401);
            CTransactionRef tx_w5 = MakeWitnessSpend(base_blocks[2]->vtx[0], 402);

            blocks[1] = MakeBlock(*blocks[0], BASE_H + 1, 31, {tx_shared}, op_true, consensus);
            blocks[2] = MakeBlock(*blocks[0], BASE_H + 1, 41, {tx_shared}, op_true, consensus);
            blocks[3] = MakeBlock(*blocks[2], BASE_H + 2, 42, {}, op_true, consensus);
            blocks[4] = MakeBlock(*blocks[1], BASE_H + 2, 32, {}, op_true, consensus);
            blocks[5] = MakeBlock(*blocks[4], BASE_H + 3, 33, {tx_w5}, op_true, consensus);

            txids[1] = blocks[1]->vtx[0]->GetHash();
            txids[2] = blocks[2]->vtx[0]->GetHash();
            txids[3] = blocks[3]->vtx[0]->GetHash();
            txids[4] = blocks[4]->vtx[0]->GetHash();
            txids[5] = blocks[5]->vtx[0]->GetHash();
            txids[6] = tx_shared->GetHash();
            txids[7] = tx_w5->GetHash();
        }

        PopulateHashMap();
        ready = true;
    }
};

struct VarIdx {
    int chainBlocks = -1;
    int chainTip = -1;
    int flushedTip = -1;
    int haveData = -1;
    int initialized = -1;
    int synced = -1;
    int bestBlock = -1;
    int restarts = -1;
    int dbBestV2 = -1;
    int dbBestLegacy = -1;
    int hasLegacy = -1;
    int nextBlockSeq = -1;
    int blockHashToSeq = -1;
    int blockSeqToHash = -1;
    int hashedEntries = -1;
    int txLookup = -1;
    int corruptErr = -1;
};

struct CoreHarness {
    std::unique_ptr<TestingSetup> setup;
    std::unique_ptr<TxIndex> idx;
    BlockFixtures fx;
    int restarts{0};

    CoreHarness()
    {
        init_pid_tmp("txi_tlac");
    }

    ~CoreHarness()
    {
        Teardown();
        cleanup_pid_tmp();
    }

    void Teardown()
    {
        tlac_index_fx::stop_index(idx);
        setup.reset();
    }

    void SeedLegacyDb(int legacy_blk)
    {
        ChainstateManager& cm = *Assert(setup->m_node.chainman);
        FlatFilePos block_pos;
        CBlockLocator locator;
        {
            LOCK(::cs_main);
            const CBlockIndex* pindex = Assert(cm.m_blockman.LookupBlockIndex(fx.hashes[legacy_blk]));
            block_pos = FlatFilePos{pindex->nFile, pindex->nDataPos};
            locator = GetLocator(pindex);
        }
        fs::path db_dir = gArgs.GetDataDirNet() / "indexes" / "txindex";
        CDBWrapper db{DBParams{.path = db_dir, .cache_bytes = 1 << 16, .memory_only = false, .wipe_data = true}};
        db.Write(DB_BEST_LEGACY_KEY, locator);
        uint32_t tx_off = static_cast<uint32_t>(GetSizeOfCompactSize(fx.blocks[legacy_blk]->vtx.size()));
        for (const auto& tx : fx.blocks[legacy_blk]->vtx) {
            db.Write(txindex::LegacyTxKey(tx->GetHash()), CDiskTxPos{block_pos, tx_off});
            tx_off += static_cast<uint32_t>(tx->ComputeTotalSize());
        }
    }

    void Reset()
    {
        Teardown();
        setup = tlac_index_fx::make_index_testing_setup();
        fx.EnsureBuilt(setup->m_node.chainman->GetParams());

        for (int h = 1; h <= BASE_H; ++h) {
            setup->m_node.chainman->ProcessNewBlock(fx.base_blocks[h], true, true, nullptr);
        }

        if constexpr (CFG_LEGACY >= 1) {
            setup->m_node.chainman->ProcessNewBlock(fx.blocks[CFG_LEGACY], true, true, nullptr);
            {
                LOCK(::cs_main);
                setup->m_node.chainman->ActiveChainstate().ForceFlushStateToDisk();
            }
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            SeedLegacyDb(CFG_LEGACY);
            idx = std::make_unique<TxIndex>(
                interfaces::MakeChain(setup->m_node),
                1 << 16,
                false,
                false);
        } else {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            idx = std::make_unique<TxIndex>(
                interfaces::MakeChain(setup->m_node),
                1 << 16,
                false,
                true);
        }
        restarts = 0;
    }

    bool Step(const char* act)
    {
        if (std::strcmp(act, "InitIndex") == 0) {
            return idx->Init();
        }
        if (std::strcmp(act, "SyncIndex") == 0) {
            idx->Sync();
            return true;
        }
        if (std::strncmp(act, "ConnectBlock_", 13) == 0) {
            int b = std::atoi(act + 13);
            if (b < 1 || b >= CFG_N) return false;
            tlac_index_fx::connect_block_and_sync(setup->m_node, fx.blocks[b]);
            return true;
        }
        if (std::strcmp(act, "FlushChainState") == 0) {
            tlac_index_fx::flush_chainstate_and_sync(setup->m_node);
            return true;
        }
        if (std::strcmp(act, "RestartIndex") == 0) {
            tlac_index_fx::stop_index(idx);
            idx = std::make_unique<TxIndex>(
                interfaces::MakeChain(setup->m_node),
                1 << 16,
                false,
                false);
            if (!idx->Init()) return false;
            ++restarts;
            return true;
        }
        if (std::strncmp(act, "DropInactiveBlockData_", 22) == 0) {
            int b = std::atoi(act + 22);
            if (b < 1 || b >= CFG_N) return false;
            ChainstateManager& cm = *Assert(setup->m_node.chainman);
            {
                LOCK(::cs_main);
                CBlockIndex* pindex = cm.m_blockman.LookupBlockIndex(fx.hashes[b]);
                if (!pindex) return false;
                if (cm.ActiveChain().Contains(*pindex)) return false;
                pindex->nStatus &= ~BLOCK_HAVE_DATA;
                pindex->nStatus &= ~BLOCK_HAVE_UNDO;
                pindex->nFile = 0;
                pindex->nDataPos = 0;
                pindex->nUndoPos = 0;
                cm.m_blockman.m_have_pruned = true;
                cm.m_blockman.m_dirty_blockindex.insert(pindex);
                auto range = cm.m_blockman.m_blocks_unlinked.equal_range(pindex->pprev);
                while (range.first != range.second) {
                    auto it = range.first++;
                    if (it->second == pindex) {
                        cm.m_blockman.m_blocks_unlinked.erase(it);
                    }
                }
            }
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
    g_v.haveData = var_index("haveData");
    g_v.initialized = var_index("initialized");
    g_v.synced = var_index("synced");
    g_v.bestBlock = var_index("bestBlock");
    g_v.restarts = var_index("restarts");
    g_v.dbBestV2 = var_index("dbBestV2");
    g_v.dbBestLegacy = var_index("dbBestLegacy");
    g_v.hasLegacy = var_index("hasLegacy");
    g_v.nextBlockSeq = var_index("nextBlockSeq");
    g_v.blockHashToSeq = var_index("blockHashToSeq");
    g_v.blockSeqToHash = var_index("blockSeqToHash");
    g_v.hashedEntries = var_index("hashedEntries");
    g_v.txLookup = var_index("txLookup");
    g_v.corruptErr = var_index("corruptErr");
}

bool db_has_legacy_key(CDBWrapper& db)
{
    std::unique_ptr<CDBIterator> it{db.NewIterator()};
    it->Seek(txindex::DB_TXINDEX);
    if (!it->Valid()) return false;
    uint8_t k = 0;
    return it->GetKey(k) && k == txindex::DB_TXINDEX;
}

bool verify_state(CoreHarness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    if (h.idx->AllowPrune()) {
        return mismatch(abort_on_mismatch, "txi AllowPrune unexpectedly true at step %zu (%s)", step, act);
    }

    ChainstateManager& cm = *Assert(h.setup->m_node.chainman);
    auto snap = tlac_index_fx::observe_chain<CFG_N>(cm, h.fx);
    int c_chain_tip = snap.chain_tip;
    int c_flushed_tip = snap.flushed_tip;
    uint32_t c_chain_blocks = snap.chain_blocks;
    uint32_t c_have_data = snap.have_data;

    bool c_init = h.idx->m_init.load();
    bool c_synced = h.idx->m_synced.load();
    int c_best = h.fx.MapIndex(h.idx->m_best_block_index.load());

    CDBWrapper& db = h.idx->GetDB();
    int c_db_v2 = -1;
    {
        CBlockLocator loc;
        if (db.Read(txindex::DB_BEST_BLOCK_V2, loc) && !loc.IsNull() && !loc.vHave.empty()) {
            c_db_v2 = h.fx.MapHash(loc.vHave.at(0));
        }
    }
    int c_db_leg = -1;
    {
        CBlockLocator loc;
        if (db.Read(DB_BEST_LEGACY_KEY, loc) && !loc.IsNull() && !loc.vHave.empty()) {
            c_db_leg = h.fx.MapHash(loc.vHave.at(0));
        }
    }
    bool c_has_legacy = db_has_legacy_key(db);

    int base_seq_count = 0;
    for (int bh = 1; bh <= BASE_H; ++bh) {
        if (db.Exists(txindex::BlockHashKey{h.fx.base_hashes[bh]})) {
            ++base_seq_count;
        }
    }
    bool c_genesis_indexed = db.Exists(txindex::BlockHashKey{h.fx.genesis_hash});

    uint32_t raw_next_seq = 0;
    db.Read(txindex::DB_NEXT_BLOCK_SEQ, raw_next_seq);
    int c_next_seq = static_cast<int>(raw_next_seq) - base_seq_count;

    uint32_t m_chain_blocks = to_int_mask32(vs[g_v.chainBlocks]);
    int m_chain_tip = as_i32(vs[g_v.chainTip]);
    int m_flushed_tip = as_i32(vs[g_v.flushedTip]);
    uint32_t m_have_data = to_int_mask32(vs[g_v.haveData]);
    bool m_init = as_bool(vs[g_v.initialized]);
    bool m_synced = as_bool(vs[g_v.synced]);
    int m_best = as_i32(vs[g_v.bestBlock]);
    int m_restarts = as_i32(vs[g_v.restarts]);
    int m_db_v2 = as_i32(vs[g_v.dbBestV2]);
    int m_db_leg = as_i32(vs[g_v.dbBestLegacy]);
    bool m_has_legacy = as_bool(vs[g_v.hasLegacy]);
    int m_next_seq = as_i32(vs[g_v.nextBlockSeq]);
    bool m_corrupt = as_bool(vs[g_v.corruptErr]);

    bool m_genesis_indexed = (fcn_int_at(vs[g_v.blockHashToSeq], 0) != -1);

    if (c_chain_blocks != m_chain_blocks || c_chain_tip != m_chain_tip ||
        c_flushed_tip != m_flushed_tip || c_have_data != m_have_data ||
        c_init != m_init || c_synced != m_synced || c_best != m_best ||
        h.restarts != m_restarts || c_db_v2 != m_db_v2 || c_db_leg != m_db_leg ||
        c_has_legacy != m_has_legacy || c_next_seq != m_next_seq ||
        c_genesis_indexed != m_genesis_indexed) {
        return mismatch(
            abort_on_mismatch,
            "txi mismatch step %zu (%s): core=(cb=%u tip=%d fl=%d hd=%u in=%d sy=%d bb=%d rs=%d v2=%d lg=%d hl=%d ns=%d gi=%d) "
            "model=(cb=%u tip=%d fl=%d hd=%u in=%d sy=%d bb=%d rs=%d v2=%d lg=%d hl=%d ns=%d gi=%d)",
            step, act,
            c_chain_blocks, c_chain_tip, c_flushed_tip, c_have_data, (int)c_init, (int)c_synced,
            c_best, h.restarts, c_db_v2, c_db_leg, (int)c_has_legacy, c_next_seq, (int)c_genesis_indexed,
            m_chain_blocks, m_chain_tip, m_flushed_tip, m_have_data, (int)m_init, (int)m_synced,
            m_best, m_restarts, m_db_v2, m_db_leg, (int)m_has_legacy, m_next_seq, (int)m_genesis_indexed);
    }

    for (int b = 1; b < CFG_N; ++b) {
        uint32_t seq_val = 0;
        int c_seq = db.Read(txindex::BlockHashKey{h.fx.hashes[b]}, seq_val)
                        ? static_cast<int>(seq_val) - base_seq_count
                        : -1;
        int m_seq = static_cast<int>(fcn_int_at(vs[g_v.blockHashToSeq], b));
        if (c_seq != m_seq) {
            return mismatch(abort_on_mismatch, "txi blockHashToSeq[%d] mismatch step %zu (%s): core=%d model=%d",
                            b, step, act, c_seq, m_seq);
        }
    }

    for (int s = 0; s < m_next_seq; ++s) {
        uint256 bhash;
        int c_blk = db.Read(txindex::BlockSeqKey{static_cast<uint32_t>(base_seq_count + s)}, bhash)
                        ? h.fx.MapHash(bhash)
                        : -1;
        int m_blk = static_cast<int>(fcn_int_at(vs[g_v.blockSeqToHash], s));
        if (c_blk != m_blk) {
            return mismatch(abort_on_mismatch, "txi blockSeqToHash[%d] mismatch step %zu (%s): core=%d model=%d",
                            s, step, act, c_blk, m_blk);
        }
    }

    std::pair<uint64_t, uint64_t> salt{};
    if (!db.Read(txindex::DB_TXID_HASH_SALT, salt)) {
        return mismatch(abort_on_mismatch, "txi missing hash salt at step %zu (%s)", step, act);
    }
    SipHasher13UJ hasher{salt.first, salt.second};
    std::set<std::pair<int, int>> c_entries;
    for (int t = 0; t < NUM_TXS; ++t) {
        const auto prefix = txindex::CreateKeyPrefix(hasher, h.fx.txids[t]);
        std::unique_ptr<CDBIterator> it{db.NewIterator()};
        txindex::DBKey key{prefix, {}};
        for (it->Seek(key); it->Valid() && it->GetKey(key) && key.hash_prefix == prefix; it->Next()) {
            int rel_seq = static_cast<int>(key.pos.block_seq) - base_seq_count;
            if (rel_seq >= 0) {
                c_entries.emplace(rel_seq, t);
            }
        }
    }
    std::set<std::pair<int, int>> m_entries;
    tlac_v mv_ents = vs[g_v.hashedEntries];
    size_t n_ents = tlac_v_len(mv_ents);
    for (size_t i = 0; i < n_ents; ++i) {
        tlac_v rec = tlac_v_set_elem(mv_ents, i);
        m_entries.emplace(static_cast<int>(rec_int(rec, "seq")), static_cast<int>(rec_int(rec, "tx")));
    }
    if (c_entries != m_entries) {
        return mismatch(abort_on_mismatch, "txi hashedEntries mismatch step %zu (%s): core_sz=%zu model_sz=%zu",
                        step, act, c_entries.size(), m_entries.size());
    }

    if (c_init) {
        bool c_corrupt = false;
        for (int t = 0; t < NUM_TXS; ++t) {
            std::optional<TxIndexResult> res;
            try {
                res = h.idx->FindTx(h.fx.txids[t]);
            } catch (const std::runtime_error&) {
                c_corrupt = true;
            }
            int c_blk = -1;
            if (res) {
                if (!res->tx || res->tx->GetHash() != h.fx.txids[t]) {
                    return mismatch(abort_on_mismatch, "txi FindTx(%d) wrong txid at step %zu (%s)", t, step, act);
                }
                c_blk = h.fx.MapHash(res->block_hash);
            }
            int m_blk = static_cast<int>(fcn_int_at(vs[g_v.txLookup], t));
            if (c_blk != m_blk) {
                return mismatch(abort_on_mismatch, "txi FindTx(%d) mismatch step %zu (%s): core=%d model=%d",
                                t, step, act, c_blk, m_blk);
            }
        }
        if (c_corrupt != m_corrupt) {
            return mismatch(abort_on_mismatch, "txi corruptErr mismatch step %zu (%s): core=%d model=%d",
                            step, act, (int)c_corrupt, (int)m_corrupt);
        }
    }

    return true;
}

int run_bfs_mode()
{
    return tlac_index_fx::run_index_bfs(get_core, cleanup_core, verify_state, "txi");
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    return tlac_index_fx::run_index_fuzz(data, size, MAX_STEPS, get_core, verify_state, "txi");
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
