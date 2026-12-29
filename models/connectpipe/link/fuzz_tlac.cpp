#include "../../../tools/fuzz_tlac_common.h"

#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <kernel/chainstatemanager_opts.h>
#include <kernel/disconnected_transactions.h>
#include <node/block_template_manager.h>
#include <node/kernel_notifications.h>
#include <node/blockstorage.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <txdb.h>
#include <txmempool.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>
#include <versionbits.h>

#include <algorithm>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct ConnectedBlock {
    const CBlockIndex* pindex;
    std::shared_ptr<const CBlock> pblock;
};

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{"-nodebuglogfile", "-nodebug", "-loglevel=error"};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"connectpipe_fuzz_tlac"};
};

#ifndef CONNECTPIPE_SCENARIO
#define CONNECTPIPE_SCENARIO "basic"
#endif
#ifndef CONNECTPIPE_FW
#define CONNECTPIPE_FW 0
#endif
#ifndef CONNECTPIPE_CW
#define CONNECTPIPE_CW 0
#endif

namespace {

constexpr size_t MAX_STEPS = 128;
constexpr int PREFIX_BLOCKS = 101;
const std::set<std::string> CORE_ERRS{"DisconnectUnclean", "FreshMisapplied", "OverwriteUnspent"};

std::string g_mut;

struct InjectedException : std::runtime_error {
    InjectedException() : std::runtime_error("injected") {}
};

struct Thrower final : CValidationInterface {
    bool armed{false};
    void BlockChecked(const std::shared_ptr<const CBlock>&, const BlockValidationState&) override
    {
        if (armed) {
            armed = false;
            throw InjectedException{};
        }
    }
};

Thrower& thrower()
{
    static Thrower* t = new Thrower();
    return *t;
}

struct CacheMap : CCoinsViewCache {
    static CCoinsMap& Of(CCoinsViewCache& c)
    {
        CCoinsMap CCoinsViewCache::* p = &CacheMap::cacheCoins;
        return c.*p;
    }
};

struct ChainstateAccess : Chainstate {
    static bool ConnectTipOf(Chainstate& cs, CBlockIndex* pindex, const std::shared_ptr<const CBlock>& block, BlockValidationState& state)
    {
        LOCK(cs_main);
        LOCK((cs.*(&ChainstateAccess::m_mempool))->cs);
        std::vector<ConnectedBlock> connected;
        DisconnectedBlockTransactions disconnectpool{MAX_DISCONNECTED_TX_POOL_BYTES};
        return (cs.*(&ChainstateAccess::ConnectTip))(state, pindex, block, connected, disconnectpool);
    }
    static bool ConnectBlockNoFlush(Chainstate& cs, CBlockIndex* pindex, const std::shared_ptr<const CBlock>& block, BlockValidationState& state)
    {
        LOCK(cs_main);
        CoinsViewOverlay& view{*(cs.*(&ChainstateAccess::m_coins_views))->m_connect_block_view};
        const auto reset_guard{view.StartFetching(*block)};
        return cs.ConnectBlock(*block, state, pindex, view);
    }
    static bool DisconnectTipOf(Chainstate& cs, BlockValidationState& state)
    {
        LOCK(cs_main);
        LOCK((cs.*(&ChainstateAccess::m_mempool))->cs);
        return cs.DisconnectTip(state, nullptr);
    }
};

struct TxSpec {
    bool cb{false};
    std::vector<std::string> ins;
    std::vector<std::string> outs;
};

struct BlockSpec {
    std::string parent;
    std::vector<TxSpec> txs;
};

std::map<std::string, BlockSpec> scenario_blocks(const std::string& sc)
{
    if (sc == "basic") {
        return {
            {"B1", {"G", {{true, {}, {"c1"}}, {false, {"a"}, {"d"}}}}},
            {"B2", {"B1", {{true, {}, {"c2"}}, {false, {"d", "b"}, {"e"}}, {false, {"e"}, {"f"}}}}},
        };
    }
    if (sc == "reorg") {
        return {
            {"B1", {"G", {{true, {}, {"c1"}}, {false, {"a"}, {"d"}}}}},
            {"B2", {"B1", {{true, {}, {"c2"}}, {false, {"d", "b"}, {"e"}}}}},
            {"B3", {"B1", {{true, {}, {"c3"}}, {false, {"d", "b"}, {"e"}}, {false, {"e"}, {"f"}}}}},
        };
    }
    if (sc == "bad") {
        return {
            {"B1", {"G", {{true, {}, {"c1"}}, {false, {"a"}, {"d"}}}}},
            {"B2", {"B1", {{true, {}, {"c2"}}, {false, {"b"}, {"e"}}, {false, {"b"}, {"f"}}}}},
            {"B3", {"B1", {{true, {}, {"c3"}}, {false, {"f"}, {"g"}}, {false, {"b"}, {"f"}}}}},
            {"B4", {"B1", {{true, {}, {"c4"}}, {false, {"d", "e"}, {"g"}}}}},
        };
    }
    if (sc == "txidgap") {
        return {
            {"B1", {"G", {{true, {}, {"c1"}}, {false, {"a"}, {"d"}}, {false, {"b", "d1"}, {"e"}}}}},
            {"B2", {"G", {{true, {}, {"c2"}}, {false, {"a"}, {"d"}}, {false, {"d", "b"}, {"e"}}}}},
        };
    }
    throw std::runtime_error("unknown scenario");
}

using InjSet = std::set<std::vector<int>>;

CScript op_script(int idx)
{
    return CScript() << int64_t{1000 + idx} << OP_DROP << OP_TRUE;
}

struct Setup : ChainTestingSetup {
    Setup() : ChainTestingSetup(ChainType::REGTEST)
    {
        m_node.block_template_manager.reset();
        m_node.chainman.reset();
        ChainstateManager::Options chainman_opts{
            .chainparams = Params(),
            .datadir = m_args.GetDataDirNet(),
            .check_block_index = 0,
            .notifications = *m_node.notifications,
            .signals = m_node.validation_signals.get(),
            .worker_threads_num = CONNECTPIPE_CW,
            .prevoutfetch_threads_num = CONNECTPIPE_FW,
        };
        const node::BlockManager::Options blockman_opts{
            .chainparams = chainman_opts.chainparams,
            .blocks_dir = m_args.GetBlocksDirPath(),
            .notifications = chainman_opts.notifications,
            .block_tree_db_params = DBParams{
                .path = m_args.GetDataDirNet() / "blocks" / "index",
                .cache_bytes = m_kernel_cache_sizes.block_tree_db,
                .memory_only = true,
            },
        };
        m_node.chainman = std::make_unique<ChainstateManager>(*Assert(m_node.shutdown_signal), chainman_opts, blockman_opts);
        LoadVerifyActivateChainstate();
        m_node.validation_signals->RegisterValidationInterface(&thrower());
    }
    ~Setup()
    {
        m_node.validation_signals->UnregisterValidationInterface(&thrower());
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
    }
};

struct Env {
    std::string scenario{CONNECTPIPE_SCENARIO};
    std::map<std::string, BlockSpec> blocks;
    std::vector<std::string> ops;
    std::map<std::string, int> op_idx;
    std::map<std::string, COutPoint> outpoints;
    std::map<std::string, CAmount> values;
    std::map<std::string, std::vector<CMutableTransaction>> txs;
    std::map<std::string, int> depth;

    std::unique_ptr<Setup> setup;
    CBlockIndex* g_index{nullptr};
    int g_height{0};
    std::map<std::pair<std::string, InjSet>, std::pair<CBlockIndex*, std::shared_ptr<const CBlock>>> variants;
    std::map<const CBlockIndex*, std::string> index_name;
    std::set<std::string> err;
    bool broken{false};

    Env()
    {
        blocks = scenario_blocks(scenario);
        std::set<std::string> op_set{"a", "b"};
        for (const auto& [_, bs] : blocks) {
            for (const auto& tx : bs.txs) {
                op_set.insert(tx.ins.begin(), tx.ins.end());
                op_set.insert(tx.outs.begin(), tx.outs.end());
            }
        }
        ops.assign(op_set.begin(), op_set.end());
        for (size_t i = 0; i < ops.size(); ++i) op_idx[ops[i]] = static_cast<int>(i);
        depth["G"] = 0;
        for (int pass = 0; pass < 4; ++pass) {
            for (const auto& [name, bs] : blocks) {
                if (depth.contains(bs.parent)) depth[name] = depth[bs.parent] + 1;
            }
        }
        build();
    }

    ~Env()
    {
        variants.clear();
        setup.reset();
    }

    ChainstateManager& chainman() { return *setup->m_node.chainman; }
    Chainstate& cs()
    {
        LOCK(cs_main);
        return chainman().ActiveChainstate();
    }

    std::shared_ptr<CBlock> mine(const CBlockIndex* prev, std::vector<CTransactionRef> body, CScript tag, std::vector<CTxOut> cb_outs)
    {
        auto b = std::make_shared<CBlock>();
        b->nVersion = VERSIONBITS_TOP_BITS;
        b->hashPrevBlock = prev->GetBlockHash();
        b->nTime = prev->GetBlockTime() + 1;
        b->nBits = prev->nBits;
        CMutableTransaction cb;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << (prev->nHeight + 1);
        cb.vin[0].scriptSig.insert(cb.vin[0].scriptSig.end(), tag.begin(), tag.end());
        cb.vout = std::move(cb_outs);
        b->vtx.push_back(MakeTransactionRef(std::move(cb)));
        for (auto& t : body) b->vtx.push_back(std::move(t));
        chainman().GenerateCoinbaseCommitment(*b, prev);
        b->hashMerkleRoot = BlockMerkleRoot(*b);
        while (!CheckProofOfWork(b->GetHash(), b->nBits, Params().GetConsensus())) ++b->nNonce;
        return b;
    }

    void build()
    {
        ensure_tmp();
        setup = std::make_unique<Setup>();
        SetMockTime(std::chrono::seconds{Params().GenesisBlock().nTime + 100000});
        const CScript op_true = CScript() << OP_TRUE;
        CTransactionRef first_cb;
        for (int h = 0; h < PREFIX_BLOCKS; ++h) {
            const CBlockIndex* tip = WITH_LOCK(cs_main, return chainman().ActiveChain().Tip());
            auto b = mine(tip, {}, CScript() << OP_0, {CTxOut{50 * COIN, op_true}});
            if (!first_cb) first_cb = b->vtx[0];
            bool new_block = false;
            if (!chainman().ProcessNewBlock(b, true, true, &new_block)) throw std::runtime_error("prefix block rejected");
        }
        CMutableTransaction fund;
        fund.version = 2;
        fund.vin.emplace_back(COutPoint{first_cb->GetHash(), 0});
        fund.vout.emplace_back(10 * COIN, op_script(op_idx["a"]));
        fund.vout.emplace_back(10 * COIN, op_script(op_idx["b"]));
        CTransactionRef fund_ref = MakeTransactionRef(fund);
        outpoints["a"] = COutPoint{fund_ref->GetHash(), 0};
        outpoints["b"] = COutPoint{fund_ref->GetHash(), 1};
        values["a"] = 10 * COIN;
        values["b"] = 10 * COIN;
        {
            const CBlockIndex* tip = WITH_LOCK(cs_main, return chainman().ActiveChain().Tip());
            auto g = mine(tip, {fund_ref}, CScript() << OP_0, {CTxOut{COIN, op_true}});
            bool new_block = false;
            if (!chainman().ProcessNewBlock(g, true, true, &new_block)) throw std::runtime_error("G block rejected");
        }
        {
            LOCK(cs_main);
            g_index = chainman().ActiveChain().Tip();
            g_height = g_index->nHeight;
        }
        index_name[g_index] = "G";
        cs().ForceFlushStateToDisk();

        std::vector<std::string> order;
        for (const auto& [name, _] : blocks) order.push_back(name);
        if (scenario == "txidgap") std::reverse(order.begin(), order.end());
        for (const auto& name : order) {
            const auto& bs = blocks.at(name);
            std::vector<CMutableTransaction> v;
            int bi = static_cast<int>(std::distance(blocks.begin(), blocks.find(name)));
            for (const auto& ts : bs.txs) {
                CMutableTransaction m;
                m.version = 2;
                CAmount in_sum = 0;
                if (ts.cb) {
                    m.vin.resize(1);
                    m.vin[0].prevout.SetNull();
                    m.vout.emplace_back(COIN / 100 * (bi + 1), op_script(op_idx[ts.outs[0]]));
                } else {
                    for (const auto& in : ts.ins) {
                        if (!outpoints.contains(in)) {
                            if (in != "d1") throw std::runtime_error("undefined input " + in);
                            outpoints[in] = COutPoint{outpoints.at("d").hash, 1};
                            values[in] = 0;
                        }
                        m.vin.emplace_back(outpoints.at(in));
                        in_sum += values.at(in);
                    }
                    m.vout.emplace_back(in_sum - 1000, op_script(op_idx[ts.outs[0]]));
                }
                v.push_back(m);
                if (!ts.cb) {
                    Txid h = CTransaction(m).GetHash();
                    for (size_t k = 0; k < ts.outs.size(); ++k) {
                        if (!outpoints.contains(ts.outs[k])) {
                            outpoints[ts.outs[k]] = COutPoint{h, static_cast<uint32_t>(k)};
                            values[ts.outs[k]] = m.vout[k].nValue;
                        }
                    }
                }
            }
            txs[name] = std::move(v);
        }
    }

    void ensure_tmp() { tlac_common::init_pid_tmp("connectpipe_tlac"); }

    std::pair<CBlockIndex*, std::shared_ptr<const CBlock>> variant(const std::string& name, const InjSet& inj)
    {
        auto key = std::make_pair(name, inj);
        if (auto it = variants.find(key); it != variants.end()) return it->second;
        const auto& bs = blocks.at(name);
        std::vector<CMutableTransaction> m = txs.at(name);
        for (const auto& item : inj) {
            auto& tx = m.at(item[1] - 1);
            if (item[0] == 0) {
                CAmount in_sum = 0;
                for (const auto& in : bs.txs[item[1] - 1].ins) in_sum += values.at(in);
                tx.vout[0].nValue = in_sum + 1;
            } else {
                tx.vin.at(item[2] - 1).scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{{0x01}}};
            }
        }
        CBlockIndex* prev = nullptr;
        if (bs.parent == "G") {
            prev = g_index;
        } else {
            for (const auto& [k, v] : variants) {
                if (k.first == bs.parent && k.second.empty()) prev = v.first;
            }
        }
        if (!prev) throw std::runtime_error("parent not accepted");
        CMutableTransaction cbm = m[0];
        std::vector<CTransactionRef> body;
        for (size_t i = 1; i < m.size(); ++i) body.push_back(MakeTransactionRef(m[i]));
        int bi = static_cast<int>(std::distance(blocks.begin(), blocks.find(name)));
        auto blk = mine(prev, body, CScript() << int64_t{bi + 1}, cbm.vout);
        BlockValidationState state;
        CBlockIndex* pindex = nullptr;
        bool new_block = false;
        {
            LOCK(cs_main);
            if (!chainman().AcceptBlock(blk, state, &pindex, true, nullptr, &new_block, true) || !pindex) {
                throw std::runtime_error("AcceptBlock failed: " + state.ToString());
            }
        }
        if (inj.empty()) {
            outpoints[bs.txs[0].outs[0]] = COutPoint{blk->vtx[0]->GetHash(), 0};
            for (size_t i = 1; i < blk->vtx.size(); ++i) {
                if (blk->vtx[i]->GetHash() != CTransaction(txs.at(name)[i]).GetHash()) throw std::runtime_error("txid drift");
            }
        }
        index_name[pindex] = name;
        variants[key] = {pindex, blk};
        return variants[key];
    }

    void record_logic_err(const std::exception& e)
    {
        std::string msg = e.what();
        if (msg.find("FRESH") != std::string::npos) {
            err.insert("FreshMisapplied");
        } else if (msg.find("overwrite") != std::string::npos) {
            err.insert("OverwriteUnspent");
        } else {
            err.insert(msg);
        }
        broken = true;
    }

    void connect(const std::string& name, const InjSet& inj, bool throw_exc)
    {
        auto [pindex, blk] = variant(name, inj);
        BlockValidationState state;
        thrower().armed = throw_exc;
        try {
            if (g_mut == "skipflush") {
                (void)ChainstateAccess::ConnectBlockNoFlush(cs(), pindex, blk, state);
            } else {
                (void)ChainstateAccess::ConnectTipOf(cs(), pindex, blk, state);
            }
        } catch (const InjectedException&) {
        } catch (const std::exception& e) {
            record_logic_err(e);
        }
        thrower().armed = false;
    }

    void disconnect()
    {
        BlockValidationState state;
        try {
            if (!ChainstateAccess::DisconnectTipOf(cs(), state)) {
                err.insert("DisconnectUnclean");
                broken = true;
            }
        } catch (const std::exception& e) {
            record_logic_err(e);
        }
    }

    void reset()
    {
        if (!broken) {
            try {
                while (WITH_LOCK(cs_main, return chainman().ActiveChain().Tip()) != g_index) {
                    BlockValidationState state;
                    if (!ChainstateAccess::DisconnectTipOf(cs(), state)) {
                        broken = true;
                        break;
                    }
                }
            } catch (const std::exception&) {
                broken = true;
            }
        }
        if (broken) {
            variants.clear();
            index_name.clear();
            outpoints.clear();
            values.clear();
            txs.clear();
            setup.reset();
            build();
            broken = false;
        } else {
            LOCK(cs_main);
            for (auto& [_, v] : variants) {
                if (v.first->nStatus & BLOCK_FAILED_VALID) cs().ResetBlockFailureFlags(v.first);
            }
        }
        {
            LOCK(cs_main);
            cs().CoinsTip().Flush();
        }
        err.clear();
    }

    std::string dname(int height) const { return std::to_string(height - g_height); }

    std::string obs()
    {
        LOCK(cs_main);
        std::ostringstream o;
        const CBlockIndex* tip = chainman().ActiveChain().Tip();
        auto nit = index_name.find(tip);
        o << (nit == index_name.end() ? std::string{"?"} : nit->second) << " | ";
        std::set<std::string> inv;
        for (const auto& [k, v] : variants) {
            if (v.first->nStatus & BLOCK_FAILED_VALID) inv.insert(k.first);
        }
        if (inv.empty()) {
            o << "-";
        } else {
            bool first = true;
            for (const auto& b : inv) {
                o << (first ? "" : ",") << b;
                first = false;
            }
        }
        o << " |";
        CCoinsViewDB& db = cs().CoinsDB();
        for (const auto& name : ops) {
            auto op = outpoints.find(name);
            auto c = op == outpoints.end() ? std::nullopt : db.GetCoin(op->second);
            o << " " << (c ? dname(c->nHeight) : std::string{"-"});
        }
        o << " |";
        CCoinsMap& map = CacheMap::Of(cs().CoinsTip());
        for (const auto& name : ops) {
            auto op = outpoints.find(name);
            auto it = op == outpoints.end() ? map.end() : map.find(op->second);
            if (it == map.end()) {
                o << " -";
            } else {
                const auto& e = it->second;
                o << " " << (e.coin.IsSpent() ? std::string{"spent"} : dname(e.coin.nHeight))
                  << (e.IsDirty() ? "D" : "") << (e.IsFresh() ? "F" : "");
            }
        }
        o << " | ";
        if (err.empty()) {
            o << "-";
        } else {
            bool first = true;
            for (const auto& e : err) {
                o << (first ? "" : ",") << e;
                first = false;
            }
        }
        return o.str();
    }
};

struct VarIdx {
    int pc = -1;
    int tipB = -1;
    int cur = -1;
    int invalid = -1;
    int db = -1;
    int tip = -1;
    int err = -1;
    int inj = -1;
    int exc = -1;
    int uo = -1;
};

VarIdx g_v;
bool g_initialized = false;
Env* g_env = nullptr;

void cleanup_env()
{
    if (g_env) {
        delete g_env;
        g_env = nullptr;
    }
    tlac_common::cleanup_pid_tmp();
}

void ensure_env()
{
    if (!g_env) g_env = new Env();
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    std::atexit(cleanup_env);
    g_mut = tlac_common::env_str("CONNECTPIPE_LINK_MUT");
    tlac_common::init_model();

    g_v.pc = tlac_common::var_index("pc");
    g_v.tipB = tlac_common::var_index("tipB");
    g_v.cur = tlac_common::var_index("cur");
    g_v.invalid = tlac_common::var_index("invalid");
    g_v.db = tlac_common::var_index("db");
    g_v.tip = tlac_common::var_index("tip");
    g_v.err = tlac_common::var_index("err");
    g_v.inj = tlac_common::var_index("inj");
    g_v.uo = tlac_common::var_index("uo");
    g_v.exc = tlac_common::var_index("exc");
}

std::map<std::string, tlac_v> str_fcn_to_map(tlac_v fn)
{
    std::map<std::string, tlac_v> m;
    size_t n = tlac_v_len(fn);
    for (size_t i = 0; i < n; ++i) {
        m[tlac_common::as_cstr(tlac_v_fcn_key(fn, i))] = tlac_v_fcn_val(fn, i);
    }
    return m;
}

std::string gen_depth(const Env& env, const std::string& gen)
{
    if (gen == "-" || gen == "spent") return gen;
    return std::to_string(env.depth.at(gen));
}

std::string model_obs(const Env& env)
{
    std::ostringstream o;
    o << tlac_common::as_cstr(tlac_common::cur_var(g_v.tipB)) << " | ";

    std::set<std::string> inv_set = tlac_common::to_str_set(tlac_common::cur_var(g_v.invalid));
    if (inv_set.empty()) {
        o << "-";
    } else {
        bool first = true;
        for (const auto& s : inv_set) {
            o << (first ? "" : ",") << s;
            first = false;
        }
    }

    auto db_map = str_fcn_to_map(tlac_common::cur_var(g_v.db));
    o << " |";
    for (const auto& name : env.ops) {
        o << " " << gen_depth(env, tlac_common::rec_str(db_map.at(name), "gen"));
    }

    auto tip_map = str_fcn_to_map(tlac_common::cur_var(g_v.tip));
    o << " |";
    for (const auto& name : env.ops) {
        tlac_v e = tip_map.at(name);
        if (!tlac_common::rec_bool(e, "p")) {
            o << " -";
        } else {
            std::string gen = tlac_common::rec_str(tlac_common::rec_get(e, "c"), "gen");
            o << " " << gen_depth(env, gen) << (tlac_common::rec_bool(e, "d") ? "D" : "") << (tlac_common::rec_bool(e, "f") ? "F" : "");
        }
    }

    std::set<std::string> err_set;
    for (const auto& s : tlac_common::to_str_set(tlac_common::cur_var(g_v.err))) {
        if (CORE_ERRS.contains(s)) err_set.insert(s);
    }
    o << " | ";
    if (err_set.empty()) {
        o << "-";
    } else {
        bool first = true;
        for (const auto& s : err_set) {
            o << (first ? "" : ",") << s;
            first = false;
        }
    }
    return o.str();
}

InjSet read_inj()
{
    InjSet r;
    tlac_v s = tlac_common::cur_var(g_v.inj);
    size_t n = tlac_v_len(s);
    for (size_t i = 0; i < n; ++i) {
        tlac_v item = tlac_v_set_elem(s, i);
        const char* ts = tlac_common::as_cstr(tlac_common::fcn_get_int(item, 1));
        int v2 = static_cast<int>(tlac_common::fcn_int_at(item, 2));
        if (std::strcmp(ts, "tx") == 0) {
            r.insert({0, v2});
        } else {
            r.insert({1, v2, static_cast<int>(tlac_common::fcn_int_at(item, 3))});
        }
    }
    return r;
}

enum class PendingKind { None, Connect, Disconnect };

struct TrackState {
    PendingKind pending = PendingKind::None;
    std::string pending_block;
    InjSet pending_inj;
};

bool check_obs(size_t step, const char* act, bool abort_on_mismatch)
{
    std::string m = model_obs(*g_env);
    std::string c = g_env->obs();
    if (m != c) {
        return tlac_common::mismatch(abort_on_mismatch, "step %zu (%s): mismatch\n  model: %s\n  core:  %s",
                                     step, act, m.c_str(), c.c_str());
    }
    return true;
}

bool apply_step(TrackState& ts, const char* act, size_t step, bool abort_on_mismatch)
{
    bool ok = true;
    if (std::strcmp(act, "Begin") == 0) {
        ts.pending = PendingKind::Connect;
        ts.pending_block = tlac_common::as_str(tlac_common::cur_var(g_v.cur));
        ts.pending_inj = read_inj();
    } else if (std::strcmp(act, "DiscBegin") == 0) {
        ts.pending = PendingKind::Disconnect;
    } else if (std::strcmp(act, "Stop2") == 0 && ts.pending == PendingKind::Connect) {
        bool exc = tlac_common::as_bool(tlac_common::cur_var(g_v.exc));
        g_env->connect(ts.pending_block, ts.pending_inj, exc);
        ts.pending = PendingKind::None;
        ok = check_obs(step, act, abort_on_mismatch);
    } else if (std::strcmp(act, "DiscStep") == 0 &&
               std::strcmp(tlac_common::as_cstr(tlac_common::cur_var(g_v.pc)), "idle") == 0 &&
               ts.pending == PendingKind::Disconnect) {
        g_env->disconnect();
        ts.pending = PendingKind::None;
        ok = check_obs(step, act, abort_on_mismatch);
    } else if (std::strcmp(act, "Flush") == 0) {
        g_env->cs().ForceFlushStateToDisk(true);
        ok = check_obs(step, act, abort_on_mismatch);
    } else if (std::strcmp(act, "Sync") == 0) {
        g_env->cs().ForceFlushStateToDisk(false);
        ok = check_obs(step, act, abort_on_mismatch);
    } else if (std::strcmp(act, "Uncache") == 0) {
        LOCK(cs_main);
        g_env->cs().CoinsTip().Uncache(g_env->outpoints.at(tlac_common::as_str(tlac_common::cur_var(g_v.uo))));
        ok = check_obs(step, act, abort_on_mismatch);
    }
    return ok;
}

int run_bfs_mode()
{
    TrackState ts;
    return tlac_common::run_bfs(
        [&](size_t) {
            ensure_env();
            g_env->reset();
            ts.pending = PendingKind::None;
            return check_obs(0, "Init", false);
        },
        [&](const char* act, size_t step_idx) {
            return apply_step(ts, act, step_idx, false);
        },
        cleanup_env);
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    ensure_env();
    TrackState ts{};
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            g_env->reset();
            ts.pending = PendingKind::None;
            check_obs(0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            apply_step(ts, act, step_idx, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
