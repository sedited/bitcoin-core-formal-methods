#ifndef TOOLS_FUZZ_INDEX_FIXTURES_H
#define TOOLS_FUZZ_INDEX_FIXTURES_H

#include "fuzz_tlac_common.h"
#include "fuzz_core_node_env.h"

#include <array>
#include <cstdint>
#include <cstring>
#include <map>
#include <memory>
#include <vector>

#include <chain.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <crypto/sha256.h>
#include <hash.h>
#include <index/base.h>
#include <node/context.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <sync.h>
#include <uint256.h>
#include <validation.h>
#include <validationinterface.h>

namespace tlac_index_fx {

struct BlockSpec {
    int parent;
    int height;
    int tag;
};

inline constexpr std::array<BlockSpec, 5> TREE_5{{
    {0, 0, 0},
    {0, 1, 11},
    {1, 2, 12},
    {1, 2, 21},
    {3, 3, 22},
}};

inline constexpr std::array<BlockSpec, 6> TREE_6{{
    {0, 0, 0},
    {0, 1, 11},
    {1, 2, 12},
    {0, 1, 21},
    {3, 2, 22},
    {4, 3, 23},
}};

template <int N>
struct IndexBlockSet {
    std::array<std::shared_ptr<const CBlock>, N> blocks;
    std::array<uint256, N> hashes;
    std::map<uint256, int> hash_to_id;

    void PopulateHashMap()
    {
        hash_to_id.clear();
        for (int i = 0; i < N; ++i) {
            hashes[i] = blocks[i]->GetHash();
            hash_to_id[hashes[i]] = i;
        }
    }

    int MapHash(const uint256& h, int unknown = -1) const
    {
        if (h.IsNull()) return -1;
        auto it = hash_to_id.find(h);
        return (it == hash_to_id.end()) ? unknown : it->second;
    }

    int MapIndex(const CBlockIndex* p, int unknown = -1) const
    {
        if (!p) return -1;
        return MapHash(p->GetBlockHash(), unknown);
    }
};

inline CScript make_p2wsh_op_true()
{
    CScript redeem = CScript() << OP_TRUE;
    uint256 wsh;
    CSHA256().Write(redeem.data(), redeem.size()).Finalize(wsh.begin());
    return CScript() << OP_0 << ToByteVector(wsh);
}

inline CTransactionRef make_spend_tx(const std::vector<COutPoint>& inputs, std::vector<CTxOut> vout)
{
    CMutableTransaction tx;
    tx.vin.resize(inputs.size());
    for (size_t i = 0; i < inputs.size(); ++i) {
        tx.vin[i].prevout = inputs[i];
        tx.vin[i].scriptSig = CScript();
    }
    tx.vout = std::move(vout);
    return MakeTransactionRef(std::move(tx));
}

inline void append_witness_commitment(CBlock& blk, CMutableTransaction& cb)
{
    uint256 witnessroot = BlockWitnessMerkleRoot(blk);
    std::vector<unsigned char> nonce(32, 0x00);
    CHash256().Write(witnessroot).Write(nonce).Finalize(witnessroot);
    CTxOut commit_out;
    commit_out.nValue = 0;
    commit_out.scriptPubKey.resize(MINIMUM_WITNESS_COMMITMENT);
    commit_out.scriptPubKey[0] = OP_RETURN;
    commit_out.scriptPubKey[1] = 0x24;
    commit_out.scriptPubKey[2] = 0xaa;
    commit_out.scriptPubKey[3] = 0x21;
    commit_out.scriptPubKey[4] = 0xa9;
    commit_out.scriptPubKey[5] = 0xed;
    std::memcpy(&commit_out.scriptPubKey[6], witnessroot.begin(), 32);
    cb.vout.push_back(std::move(commit_out));
    blk.vtx[0] = MakeTransactionRef(std::move(cb));
}

template <typename Idx>
inline void stop_index(std::unique_ptr<Idx>& idx)
{
    if (idx) {
        idx->Interrupt();
        idx->Stop();
        idx.reset();
    }
}

template <typename Fx>
inline int read_db_best(const BaseIndex* idx, const Fx& fx, const uint256* ckpt_hash = nullptr, bool* is_ckpt = nullptr)
{
    if (is_ckpt) *is_ckpt = false;
    if (!idx) return -1;
    CBlockLocator loc = idx->GetDB().ReadBestBlock();
    if (loc.IsNull() || loc.vHave.empty()) return -1;
    if (ckpt_hash && is_ckpt && loc.vHave[0] == *ckpt_hash) {
        *is_ckpt = true;
        return -1;
    }
    return fx.MapHash(loc.vHave.at(0));
}

inline bool connect_block_and_sync(node::NodeContext& node, const std::shared_ptr<const CBlock>& blk)
{
    bool ok = node.chainman->ProcessNewBlock(blk, true, true, nullptr);
    node.validation_signals->SyncWithValidationInterfaceQueue();
    return ok;
}

inline void flush_chainstate_and_sync(node::NodeContext& node)
{
    {
        LOCK(::cs_main);
        node.chainman->ActiveChainstate().ForceFlushStateToDisk();
    }
    node.validation_signals->SyncWithValidationInterfaceQueue();
}

template <int N>
struct ChainSnapshot {
    int chain_tip{-1};
    int flushed_tip{-1};
    int prune_lock{0};
    bool has_prune_lock{false};
    uint32_t chain_blocks{0};
    uint32_t have_data{0};
    std::array<const CBlockIndex*, N> pindices{};
};

template <int N, typename Fx>
inline ChainSnapshot<N> observe_chain(ChainstateManager& cm, const Fx& fx, const std::string* prune_lock_name = nullptr)
{
    ChainSnapshot<N> out{};
    LOCK(::cs_main);
    out.chain_tip = fx.MapIndex(cm.ActiveTip());
    out.flushed_tip = fx.MapIndex(cm.ActiveChainstate().GetLastFlushedBlock());
    if (prune_lock_name) {
        auto pit = cm.m_blockman.m_prune_locks.find(*prune_lock_name);
        if (pit != cm.m_blockman.m_prune_locks.end()) {
            out.has_prune_lock = true;
            out.prune_lock = static_cast<int>(pit->second.height_first);
        }
    }
    for (int b = 0; b < N; ++b) {
        out.pindices[b] = cm.m_blockman.LookupBlockIndex(fx.hashes[b]);
        if (out.pindices[b]) {
            out.chain_blocks |= (1u << static_cast<unsigned>(b));
            if (out.pindices[b]->nStatus & BLOCK_HAVE_DATA) {
                out.have_data |= (1u << static_cast<unsigned>(b));
            }
        }
    }
    return out;
}

#ifdef BITCOIN_TEST_UTIL_SETUP_COMMON_H

inline std::unique_ptr<TestingSetup> make_index_testing_setup()
{
    TestOpts opts{};
    opts.extra_args = {"-nodebuglogfile"};
    opts.coins_db_in_memory = true;
    opts.block_tree_db_in_memory = true;
    opts.setup_net = false;
    opts.min_validation_cache = true;
    return std::make_unique<TestingSetup>(ChainType::REGTEST, opts);
}

#endif

template <typename Harness, typename CheckFn>
inline int run_index_bfs(Harness& (*get_fn)(), void (*cleanup_fn)(), CheckFn check_fn, const char* tag)
{
    auto on_reset = [get_fn, check_fn](size_t) -> bool {
        Harness& h = get_fn();
        h.Reset();
        return check_fn(h, 0, "Init", false);
    };
    auto on_step = [get_fn, check_fn, tag](const char* act, size_t step_idx) -> bool {
        Harness& h = get_fn();
        if (!h.Step(act)) return tlac_common::mismatch(false, "%s unknown action: %s", tag, act);
        return check_fn(h, step_idx, act, false);
    };
    return tlac_common::run_bfs(on_reset, on_step, cleanup_fn);
}

template <typename Harness, typename CheckFn>
inline int run_index_fuzz(
    const uint8_t* data,
    size_t size,
    size_t max_steps,
    Harness& (*get_fn)(),
    CheckFn check_fn,
    const char* tag)
{
    Harness& h = get_fn();
    auto on_reset = [&](size_t) {
        h.Reset();
        check_fn(h, 0, "Init", true);
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        if (!h.Step(act)) tlac_common::mismatch(true, "%s unknown action: %s", tag, act);
        check_fn(h, step_idx, act, true);
        return true;
    };
    return tlac_common::run_fuzz_trace(data, size, max_steps, false, on_reset, on_step);
}

}

#endif
