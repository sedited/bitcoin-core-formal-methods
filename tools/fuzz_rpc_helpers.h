#ifndef TOOLS_FUZZ_RPC_HELPERS_H
#define TOOLS_FUZZ_RPC_HELPERS_H

#include "fuzz_tlac_common.h"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include <consensus/amount.h>
#include <key.h>
#include <node/context.h>
#include <primitives/transaction.h>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <univalue.h>

namespace tlac_rpc {

struct RpcInvoker {
    CRPCTable table;

    void MarkWarmupFinished() const
    {
        SetRPCWarmupFinished();
    }

    UniValue Call(const node::NodeContext& node, const std::string& method, const UniValue& params) const
    {
        JSONRPCRequest req;
        req.context = const_cast<node::NodeContext*>(&node);
        req.strMethod = method;
        req.params = params;
        return table.execute(req);
    }

    UniValue CallEmpty(const node::NodeContext& node, const std::string& method) const
    {
        UniValue params(UniValue::VARR);
        return Call(node, method, params);
    }
};

inline CTransactionRef make_signed_fund_tx(
    const CTransactionRef& cb,
    const CScript& out_spk,
    const std::vector<CAmount>& out_vals,
    const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(cb->GetHash(), 0);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    for (CAmount v : out_vals) {
        tx.vout.emplace_back(v, out_spk);
    }
    uint256 sighash = SignatureHash(
        cb->vout[0].scriptPubKey, tx, 0, SIGHASH_ALL, cb->vout[0].nValue, SigVersion::BASE);
    std::vector<unsigned char> sig;
    if (!key.Sign(sighash, sig)) std::abort();
    sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
    tx.vin[0].scriptSig = CScript() << sig;
    return MakeTransactionRef(tx);
}

inline CTransactionRef make_p2wsh_tx(
    const std::vector<std::pair<CTransactionRef, uint32_t>>& inputs,
    const CScript& p2wsh_spk,
    const std::vector<CAmount>& out_vals,
    const CScript& witness_script,
    CAmount burn_val = 0)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    tx.vin.resize(inputs.size());
    std::vector<unsigned char> wit_bytes(witness_script.begin(), witness_script.end());
    for (size_t i = 0; i < inputs.size(); ++i) {
        tx.vin[i].prevout = COutPoint(inputs[i].first->GetHash(), inputs[i].second);
        tx.vin[i].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
        tx.vin[i].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{wit_bytes}};
    }
    for (CAmount v : out_vals) {
        tx.vout.emplace_back(v, p2wsh_spk);
    }
    if (burn_val > 0) {
        CScript opret = CScript() << OP_RETURN << std::vector<unsigned char>{0x42};
        tx.vout.emplace_back(burn_val, opret);
    }
    return MakeTransactionRef(tx);
}

inline CTransactionRef make_p2wsh_tx(
    const CTransactionRef& parent,
    uint32_t out_idx,
    const CScript& p2wsh_spk,
    CAmount out_val,
    const CScript& witness_script)
{
    return make_p2wsh_tx({{parent, out_idx}}, p2wsh_spk, {out_val}, witness_script, 0);
}

inline std::string format_str_set(const std::set<std::string>& s)
{
    std::string out = "{";
    bool first = true;
    for (const auto& x : s) {
        if (!first) out += ",";
        out += x;
        first = false;
    }
    out += "}";
    return out;
}

inline std::string format_int_set(const std::set<int64_t>& s)
{
    std::string out = "{";
    bool first = true;
    for (int64_t x : s) {
        if (!first) out += ",";
        out += std::to_string(x);
        first = false;
    }
    out += "}";
    return out;
}

inline std::string format_str_vec(const std::vector<std::string>& v)
{
    std::string out = "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i > 0) out += ",";
        out += v[i];
    }
    out += "]";
    return out;
}

template <typename CheckInnerFn>
inline bool check_state_catching_rpc(CheckInnerFn&& fn, bool abort_on_fail)
{
    try {
        return fn();
    } catch (const UniValue& err) {
        return tlac_common::mismatch(abort_on_fail, "unexpected RPC error in CheckState: %s", err.write().c_str());
    }
}

template <typename Harness, typename ReadActFn, typename ReadObsFn>
inline int run_rpc_bfs(ReadActFn read_act, ReadObsFn read_obs)
{
    struct Ctx : tlac_common::BfsStats {
        Harness harness;
        ReadActFn read_act;
        ReadObsFn read_obs;
        Ctx(ReadActFn ra, ReadObsFn ro) : read_act(ra), read_obs(ro) {}
    };
    auto reset_cb = [](void* ud, size_t) -> int {
        auto* c = static_cast<Ctx*>(ud);
        c->harness.Reset();
        return c->record_check(c->harness.CheckState(c->read_obs(), false));
    };
    auto step_cb = [](void* ud, const char* act, size_t, size_t) -> int {
        auto* c = static_cast<Ctx*>(ud);
        auto a = c->read_act();
        if ("Do" + a.k != act) {
            tlac_common::mismatch(false, "action mismatch: record=%s step=%s", a.k.c_str(), act);
            return TLAC_BFS_CB_STOP;
        }
        if (!c->harness.Apply(a)) {
            tlac_common::mismatch(false, "unknown action: %s", a.k.c_str());
            return TLAC_BFS_CB_STOP;
        }
        return c->record_check(c->harness.CheckState(c->read_obs(), false));
    };
    Ctx ctx(read_act, read_obs);
    return tlac_common::run_bfs_ctx(reset_cb, step_cb, ctx);
}

template <typename Harness, typename ReadActFn, typename ReadObsFn>
inline int run_rpc_fuzz(
    const uint8_t* data,
    size_t size,
    size_t max_steps,
    ReadActFn read_act,
    ReadObsFn read_obs)
{
    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();
    static Harness harness;
    harness.Reset();
    harness.CheckState(read_obs(), true);

    size_t steps = std::min(size, max_steps);
    for (size_t step = 0; step < steps; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        size_t n_succ = tlac_fuzz_next_count();
        if (n_succ == 0) break;
        if (tlac_fuzz_select_next(data[step] % n_succ) != TLAC_OK) std::abort();
        auto a = read_act();
        if (!harness.Apply(a)) {
            tlac_common::mismatch(true, "unknown action: %s", a.k.c_str());
        }
        harness.CheckState(read_obs(), true);
    }
    return 0;
}

}

#endif
