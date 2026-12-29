#include "../../../tools/fuzz_tlac_common.h"
#include "../../../tools/fuzz_rpc_helpers.h"

#include <addresstype.h>
#include <chain.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <core_io.h>
#include <node/block_template_manager.h>
#include <node/context.h>
#include <node/miner.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <rpc/protocol.h>
#include <rpc/register.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <script/script.h>
#include <script/solver.h>
#include <streams.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <univalue.h>
#include <util/strencodings.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <utility>
#include <vector>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"rpcmining_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 200;
constexpr int64_t MODEL_SUBSIDY = 100000;

int v_act = -1;
int v_obs = -1;

struct ModelAct {
    std::string k;
    std::string tx;
    int64_t delta{0};
    std::string arg;
};

struct ModelObs {
    std::set<int64_t> hdrs;
    std::set<int64_t> blks;
    int64_t tip{0};
    std::set<std::string> mp;
    std::set<std::string> confirmed;
    std::map<std::string, int64_t> deltas;
    int64_t cache_tip{0};
    std::vector<std::string> cache_txs;
    int64_t cache_cb_val{0};
    bool cache_tx_dirty{false};
    bool cache_aged{false};
    bool gbt_rebuilt{false};
    std::string res;
    int64_t blocks{0};
    int64_t pooled_tx{0};
    int64_t next_height{0};
    int64_t cur_blk_tx{0};
};

void init_once()
{
    tlac_common::init_model();
    v_act = tlac_common::var_index("act");
    v_obs = tlac_common::var_index("obs");
}

ModelAct read_model_act()
{
    tlac_v a = tlac_common::cur_var(v_act);
    ModelAct out;
    out.k = tlac_common::rec_str(a, "k");
    out.tx = tlac_common::rec_str(a, "tx");
    out.delta = tlac_common::rec_int(a, "delta");
    out.arg = tlac_common::rec_str(a, "arg");
    return out;
}

ModelObs read_model_obs()
{
    tlac_v o = tlac_common::cur_var(v_obs);
    ModelObs out;
    out.hdrs = tlac_common::to_int_set(tlac_common::rec_get(o, "hdrs"));
    out.blks = tlac_common::to_int_set(tlac_common::rec_get(o, "blks"));
    out.tip = tlac_common::rec_int(o, "tip");
    out.mp = tlac_common::to_str_set(tlac_common::rec_get(o, "mp"));
    out.confirmed = tlac_common::to_str_set(tlac_common::rec_get(o, "confirmed"));
    tlac_v d = tlac_common::rec_get(o, "deltas");
    size_t dn = tlac_v_len(d);
    for (size_t i = 0; i < dn; ++i) {
        std::string k = tlac_common::as_str(tlac_v_fcn_key(d, i));
        int64_t v = tlac_common::as_int(tlac_v_fcn_val(d, i));
        out.deltas[k] = v;
    }
    out.cache_tip = tlac_common::rec_int(o, "cacheTip");
    out.cache_txs = tlac_common::to_str_vec(tlac_common::rec_get(o, "cacheTxs"));
    out.cache_cb_val = tlac_common::rec_int(o, "cacheCbVal");
    out.cache_tx_dirty = tlac_common::rec_bool(o, "cacheTxDirty");
    out.cache_aged = tlac_common::rec_bool(o, "cacheAged");
    out.gbt_rebuilt = tlac_common::rec_bool(o, "gbtRebuilt");
    out.res = tlac_common::rec_str(o, "res");
    out.blocks = tlac_common::rec_int(o, "blocks");
    out.pooled_tx = tlac_common::rec_int(o, "pooledTx");
    out.next_height = tlac_common::rec_int(o, "nextHeight");
    out.cur_blk_tx = tlac_common::rec_int(o, "curBlkTx");
    return out;
}

std::string EncodeBlockHex(const CBlock& block)
{
    DataStream ss;
    ss << TX_WITH_WITNESS(block);
    return HexStr(ss);
}

std::string EncodeHeaderHex(const CBlockHeader& hdr)
{
    DataStream ss;
    ss << hdr;
    return HexStr(ss);
}

struct RpcMiningHarness final : TestChain100Setup {
    tlac_rpc::RpcInvoker rpc;
    CScript coinbase_spk;
    CScript witness_script;
    CScript p2wsh_spk;
    CTransactionRef fund_tx;

    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    int base_height{0};

    std::map<std::string, CTransactionRef> txs;
    std::map<std::string, CAmount> tx_base_fee;
    std::map<std::string, std::string> txid_to_name;

    int64_t cur_time{0};
    uint32_t block_tag{1};

    CBlock b1_blk;
    CBlock b_hdr_blk;
    uint256 b1_hash;
    uint256 b_hdr_hash;
    CBlockIndex* b1_idx{nullptr};
    CBlockIndex* b_hdr_idx{nullptr};

    std::string last_gbt_lp;
    std::string last_gbt_prev_hash;
    int64_t last_gbt_height{0};
    CAmount last_gbt_cb_val{0};
    std::vector<std::string> last_gbt_txs;
    bool last_gbt_rebuilt{false};
    std::string last_res{"none"};

    RpcMiningHarness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{
            .extra_args = {
                "-minrelaytxfee=0.00000100",
                "-incrementalrelayfee=0.00000100",
                "-blockmintxfee=0.00005000",
                "-nodebuglogfile",
            },
            .setup_net = false,
            .setup_validation_interface = true}}
    {
        RegisterMiningRPCCommands(rpc.table);
        rpc.MarkWarmupFinished();

        coinbase_spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        witness_script = CScript() << OP_TRUE;
        p2wsh_spk = GetScriptForDestination(WitnessV0ScriptHash(witness_script));

        fund_tx = tlac_rpc::make_signed_fund_tx(m_coinbase_txns[0], p2wsh_spk,
                                                {10 * COIN, 10 * COIN}, coinbaseKey);
        CreateAndProcessBlock({CMutableTransaction{*fund_tx}}, coinbase_spk, true);
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
            base_height = base_tip->nHeight;
        }
        cur_time = base_tip->GetBlockTime() + 100;

        auto tx_l = tlac_rpc::make_p2wsh_tx(fund_tx, 0, p2wsh_spk, 10 * COIN - 200, witness_script);
        auto tx_h = tlac_rpc::make_p2wsh_tx(fund_tx, 1, p2wsh_spk, 10 * COIN - 10000, witness_script);
        txs["tL"] = tx_l;
        txs["tH"] = tx_h;
        tx_base_fee["tL"] = 200;
        tx_base_fee["tH"] = 10000;
        txid_to_name[tx_l->GetHash().GetHex()] = "tL";
        txid_to_name[tx_h->GetHash().GetHex()] = "tH";

        Reset();
    }

    UniValue CallRpc(const std::string& method, const UniValue& params) const
    {
        return rpc.Call(m_node, method, params);
    }

    CBlock BuildBlockOn(const CBlockIndex* parent,
                        const std::vector<std::string>& tx_names,
                        CAmount extra_cb = 0,
                        bool solve_pow = true,
                        bool corrupt_merkle = false,
                        bool unknown_prev = false)
    {
        const auto& consensus = m_node.chainman->GetConsensus();
        CBlock block;
        block.nVersion = parent->nVersion;
        if (unknown_prev) {
            uint256 fake = parent->GetBlockHash();
            *fake.begin() ^= 0x5a;
            *(fake.begin() + 1) ^= static_cast<unsigned char>(block_tag & 0xff);
            block.hashPrevBlock = fake;
        } else {
            block.hashPrevBlock = parent->GetBlockHash();
        }
        block.nTime = static_cast<uint32_t>(std::max<int64_t>(parent->GetMedianTimePast() + 1, cur_time));
        block.nBits = parent->nBits;
        block.nNonce = 0;

        CAmount total_fees = 0;
        for (const auto& name : tx_names) {
            total_fees += tx_base_fee.at(name);
        }

        CMutableTransaction cb;
        cb.version = 2;
        cb.vin.resize(1);
        cb.vin[0].scriptSig = CScript() << static_cast<int64_t>(parent->nHeight + 1)
                                        << static_cast<int64_t>(block_tag++) << OP_0;
        cb.vout.emplace_back(GetBlockSubsidy(parent->nHeight + 1, consensus) + total_fees + extra_cb, coinbase_spk);
        block.vtx.push_back(MakeTransactionRef(cb));
        for (const auto& name : tx_names) {
            block.vtx.push_back(txs.at(name));
        }

        if (!unknown_prev) {
            m_node.chainman->GenerateCoinbaseCommitment(block, parent);
        }
        block.hashMerkleRoot = BlockMerkleRoot(block);
        if (corrupt_merkle) {
            *block.hashMerkleRoot.begin() ^= 0xff;
        }

        if (solve_pow) {
            while (!CheckProofOfWork(block.GetHash(), block.nBits, consensus)) {
                ++block.nNonce;
            }
        } else {
            while (CheckProofOfWork(block.GetHash(), block.nBits, consensus)) {
                ++block.nNonce;
            }
        }
        return block;
    }

    bool ParseGbtResponse(const UniValue& res, std::vector<std::string>& out_txs,
                          std::string& out_lp, std::string& out_prev,
                          int64_t& out_height, CAmount& out_cb_val,
                          std::string& err_msg) const
    {
        out_prev = res.find_value("previousblockhash").get_str();
        out_height = res.find_value("height").getInt<int64_t>();
        out_cb_val = res.find_value("coinbasevalue").getInt<int64_t>();
        out_lp = res.find_value("longpollid").get_str();

        const UniValue& caps = res.find_value("capabilities");
        bool has_proposal = false;
        for (size_t i = 0; i < caps.size(); ++i) {
            if (caps[i].get_str() == "proposal") has_proposal = true;
        }
        if (!has_proposal) {
            err_msg = "missing proposal capability";
            return false;
        }

        const UniValue& rules = res.find_value("rules");
        bool has_segwit = false;
        for (size_t i = 0; i < rules.size(); ++i) {
            if (rules[i].get_str() == "!segwit") has_segwit = true;
        }
        if (!has_segwit) {
            err_msg = "missing !segwit rule";
            return false;
        }

        out_txs.clear();
        const UniValue& tx_arr = res.find_value("transactions");
        for (size_t i = 0; i < tx_arr.size(); ++i) {
            const UniValue& entry = tx_arr[i];
            std::string txid = entry.find_value("txid").get_str();
            auto it = txid_to_name.find(txid);
            if (it == txid_to_name.end()) {
                err_msg = "unknown txid in gbt: " + txid;
                return false;
            }
            CAmount fee = entry.find_value("fee").getInt<int64_t>();
            if (fee != tx_base_fee.at(it->second)) {
                err_msg = "gbt tx fee mismatch for " + it->second;
                return false;
            }
            out_txs.push_back(it->second);
        }
        return true;
    }

    void Reset()
    {
        bool had_blocks = (b1_idx != nullptr || b_hdr_idx != nullptr);
        if (had_blocks) {
            if (m_node.validation_signals) {
                m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            BlockValidationState state;
            for (CBlockIndex* idx : {b1_idx, b_hdr_idx}) {
                if (idx != nullptr) {
                    m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
                }
            }
            if (m_node.validation_signals) {
                m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
        }
        bool need_new_hdr = (b_hdr_idx != nullptr || b_hdr_hash.IsNull());
        b1_idx = nullptr;
        b_hdr_idx = nullptr;
        b1_hash.SetNull();

        {
            LOCK2(cs_main, m_node.mempool->cs);
            for (const auto& [name, tx] : txs) {
                if (m_node.mempool->exists(tx->GetHash())) {
                    m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::EXPIRY);
                }
                m_node.mempool->ClearPrioritisation(tx->GetHash());
            }
        }

        cur_time += 10;
        SetMockTime(std::chrono::seconds{cur_time});
        m_node.mempool->AddTransactionsUpdated(1);

        UniValue req_obj(UniValue::VOBJ);
        UniValue rules_arr(UniValue::VARR);
        rules_arr.push_back("segwit");
        req_obj.pushKV("rules", std::move(rules_arr));
        UniValue params(UniValue::VARR);
        params.push_back(std::move(req_obj));
        UniValue gbt_res = CallRpc("getblocktemplate", params);
        std::string err_msg;
        if (!ParseGbtResponse(gbt_res, last_gbt_txs, last_gbt_lp, last_gbt_prev_hash,
                              last_gbt_height, last_gbt_cb_val, err_msg)) {
            std::fprintf(stderr, "Reset GBT failed: %s\n", err_msg.c_str());
            std::abort();
        }
        last_gbt_rebuilt = false;
        last_res = "none";

        if (need_new_hdr) {
            b_hdr_blk = BuildBlockOn(base_tip, {}, 0, true, false, false);
            b_hdr_hash = b_hdr_blk.GetHash();
        }
    }

    uint256 HashOfId(int64_t id) const
    {
        if (id == 0) return base_hash;
        if (id == 1) return b1_hash;
        if (id == 2) return b_hdr_hash;
        return uint256{};
    }

    int64_t IdOfHash(const uint256& h) const
    {
        if (h == base_hash) return 0;
        if (!b1_hash.IsNull() && h == b1_hash) return 1;
        if (!b_hdr_hash.IsNull() && h == b_hdr_hash) return 2;
        return -1;
    }

    bool Apply(const ModelAct& act)
    {
        last_gbt_rebuilt = false;

        if (act.k == "EnterMempool") {
            LOCK(cs_main);
            auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), txs.at(act.tx),
                                          cur_time, false, false);
            if (res.m_result_type != MempoolAcceptResult::ResultType::VALID) {
                if (res.m_state.GetRejectReason() == "min relay fee not met") {
                    last_res = "err_minrelay";
                } else {
                    last_res = "err_mp:" + res.m_state.ToString();
                }
            } else {
                last_res = "ok";
            }
            return true;
        }

        if (act.k == "Prioritise") {
            UniValue params(UniValue::VARR);
            params.push_back(txs.at(act.tx)->GetHash().GetHex());
            params.push_back(0);
            params.push_back(act.delta);
            UniValue r = CallRpc("prioritisetransaction", params);
            last_res = r.get_bool() ? "ok" : "err_prio";
            return true;
        }

        if (act.k == "PrioritiseBadDummy") {
            UniValue params(UniValue::VARR);
            params.push_back(txs.at(act.tx)->GetHash().GetHex());
            params.push_back(1);
            params.push_back(5000);
            try {
                (void)CallRpc("prioritisetransaction", params);
                last_res = "ok";
            } catch (const UniValue& err) {
                int code = err.find_value("code").getInt<int>();
                last_res = (code == RPC_INVALID_PARAMETER) ? "err_dummy" : "err_other";
            }
            return true;
        }

        if (act.k == "AdvanceTime") {
            cur_time += 6;
            SetMockTime(std::chrono::seconds{cur_time});
            last_res = "ok";
            return true;
        }

        if (act.k == "GetBlockTemplate") {
            UniValue req_obj(UniValue::VOBJ);
            UniValue rules_arr(UniValue::VARR);
            if (act.arg == "segwit") {
                rules_arr.push_back("segwit");
            }
            req_obj.pushKV("rules", std::move(rules_arr));
            UniValue params(UniValue::VARR);
            params.push_back(std::move(req_obj));
            std::string prev_lp = last_gbt_lp;
            try {
                UniValue r = CallRpc("getblocktemplate", params);
                std::string err_msg;
                if (!ParseGbtResponse(r, last_gbt_txs, last_gbt_lp, last_gbt_prev_hash,
                                      last_gbt_height, last_gbt_cb_val, err_msg)) {
                    last_res = "err_parse:" + err_msg;
                } else {
                    last_gbt_rebuilt = (last_gbt_lp != prev_lp);
                    last_res = "ok";
                }
            } catch (const UniValue& err) {
                int code = err.find_value("code").getInt<int>();
                std::string msg = err.find_value("message").get_str();
                if (code == RPC_INVALID_PARAMETER && msg.find("segwit") != std::string::npos) {
                    last_res = "err_rules";
                } else {
                    last_res = "err_other:" + msg;
                }
            }
            return true;
        }

        if (act.k == "SubmitBlockMine") {
            CBlockIndex* tip_idx = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
            std::vector<std::string> inc_txs;
            if (last_gbt_prev_hash == tip_idx->GetBlockHash().GetHex()) {
                inc_txs = last_gbt_txs;
            }
            CBlock blk = BuildBlockOn(tip_idx, inc_txs, 0, true, false, false);
            UniValue params(UniValue::VARR);
            params.push_back(EncodeBlockHex(blk));
            UniValue r = CallRpc("submitblock", params);
            if (m_node.validation_signals) {
                m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            last_res = r.isNull() ? "ok" : r.get_str();
            if (r.isNull()) {
                CBlockIndex* new_idx = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(blk.GetHash()));
                b1_blk = blk;
                b1_hash = blk.GetHash();
                b1_idx = new_idx;
            }
            return true;
        }

        if (act.k == "SubmitBlockDup") {
            CBlockIndex* tip_idx = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
            const CBlock* target = nullptr;
            if (tip_idx->GetBlockHash() == b1_hash) target = &b1_blk;
            else if (tip_idx->GetBlockHash() == b_hdr_hash) target = &b_hdr_blk;
            if (!target) return false;
            UniValue params(UniValue::VARR);
            params.push_back(EncodeBlockHex(*target));
            UniValue r = CallRpc("submitblock", params);
            last_res = r.isNull() ? "ok" : r.get_str();
            return true;
        }

        if (act.k == "SubmitBlockHdr") {
            UniValue params(UniValue::VARR);
            params.push_back(EncodeBlockHex(b_hdr_blk));
            UniValue r = CallRpc("submitblock", params);
            if (m_node.validation_signals) {
                m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            b_hdr_idx = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(b_hdr_hash));
            last_res = r.isNull() ? "ok" : r.get_str();
            return true;
        }

        if (act.k == "SubmitBlockInvalid") {
            CBlockIndex* tip_idx = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
            std::vector<std::string> inc_txs;
            if (act.arg == "bad_cb_amt" && last_gbt_prev_hash == tip_idx->GetBlockHash().GetHex()) {
                inc_txs = last_gbt_txs;
            }
            CBlock blk = BuildBlockOn(
                tip_idx,
                inc_txs,
                act.arg == "bad_cb_amt" ? 5000 : 0,
                act.arg != "bad_pow",
                act.arg == "bad_merkle",
                act.arg == "bad_prev");
            UniValue params(UniValue::VARR);
            params.push_back(EncodeBlockHex(blk));
            UniValue r = CallRpc("submitblock", params);
            if (m_node.validation_signals) {
                m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            last_res = r.isNull() ? "ok" : r.get_str();
            return true;
        }

        if (act.k == "SubmitHeader") {
            CBlockIndex* tip_idx = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
            CBlockHeader hdr;
            if (act.arg == "hdr_blk") {
                hdr = b_hdr_blk;
            } else if (act.arg == "bad_pow") {
                hdr = BuildBlockOn(tip_idx, {}, 0, false, false, false);
            } else {
                hdr = BuildBlockOn(tip_idx, {}, 0, true, false, true);
            }
            UniValue params(UniValue::VARR);
            params.push_back(EncodeHeaderHex(hdr));
            try {
                UniValue r = CallRpc("submitheader", params);
                last_res = r.isNull() ? "ok" : r.get_str();
                if (act.arg == "hdr_blk") {
                    b_hdr_idx = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(b_hdr_hash));
                }
            } catch (const UniValue& err) {
                std::string msg = err.find_value("message").get_str();
                if (msg.find("high-hash") != std::string::npos) {
                    last_res = "high-hash";
                } else if (msg.find("Must submit previous header") != std::string::npos) {
                    last_res = "prev-blk-not-found";
                } else {
                    last_res = "err_hdr:" + msg;
                }
            }
            return true;
        }

        if (act.k == "Proposal") {
            CBlockIndex* tip_idx = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
            CBlock blk;
            if (act.arg == "hdr_blk") {
                blk = b_hdr_blk;
            } else {
                std::vector<std::string> inc_txs;
                if (last_gbt_prev_hash == tip_idx->GetBlockHash().GetHex()) {
                    inc_txs = last_gbt_txs;
                }
                blk = BuildBlockOn(
                    tip_idx,
                    inc_txs,
                    act.arg == "bad_cb_amt" ? 5000 : 0,
                    act.arg != "valid_nopow",
                    act.arg == "bad_merkle",
                    false);
            }
            UniValue req_obj(UniValue::VOBJ);
            req_obj.pushKV("mode", "proposal");
            req_obj.pushKV("data", EncodeBlockHex(blk));
            UniValue params(UniValue::VARR);
            params.push_back(std::move(req_obj));
            UniValue r = CallRpc("getblocktemplate", params);
            last_res = r.isNull() ? "ok" : r.get_str();
            return true;
        }

        if (act.k == "QueryHashPS") {
            UniValue params(UniValue::VARR);
            if (act.arg == "bad_nblocks") {
                params.push_back(0);
            } else if (act.arg == "bad_height") {
                int h = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Height());
                params.push_back(120);
                params.push_back(h + 5);
            }
            try {
                UniValue r = CallRpc("getnetworkhashps", params);
                last_res = (r.isNum() && r.get_real() >= 0.0) ? "ok" : "err_val";
            } catch (const UniValue& err) {
                int code = err.find_value("code").getInt<int>();
                last_res = (code == RPC_INVALID_PARAMETER) ? "err_param" : "err_other";
            }
            return true;
        }

        return false;
    }

    bool CheckState(const ModelObs& m, bool abort_on_fail) const
    {
        return tlac_rpc::check_state_catching_rpc([&]() { return CheckStateInner(m, abort_on_fail); }, abort_on_fail);
    }

    bool CheckStateInner(const ModelObs& m, bool abort_on_fail) const
    {
        if (last_res != m.res) {
            return tlac_common::mismatch(abort_on_fail, "res mismatch: model=%s core=%s",
                m.res.c_str(), last_res.c_str());
        }
        if (last_gbt_rebuilt != m.gbt_rebuilt) {
            return tlac_common::mismatch(abort_on_fail, "gbtRebuilt mismatch: model=%d core=%d",
                static_cast<int>(m.gbt_rebuilt), static_cast<int>(last_gbt_rebuilt));
        }

        std::set<int64_t> c_hdrs;
        std::set<int64_t> c_blks;
        int64_t c_tip = -1;
        uint256 active_tip_hash;
        int active_height = 0;
        {
            LOCK(cs_main);
            const CBlockIndex* tip_idx = m_node.chainman->ActiveChain().Tip();
            active_tip_hash = tip_idx->GetBlockHash();
            active_height = tip_idx->nHeight;
            c_tip = IdOfHash(active_tip_hash);
            for (int64_t id = 0; id < 3; ++id) {
                uint256 h = HashOfId(id);
                if (h.IsNull()) continue;
                const CBlockIndex* idx = m_node.chainman->m_blockman.LookupBlockIndex(h);
                if (idx != nullptr) {
                    c_hdrs.insert(id);
                    if (idx->nStatus & BLOCK_HAVE_DATA) {
                        c_blks.insert(id);
                    }
                }
            }
        }

        if (c_hdrs != m.hdrs) {
            return tlac_common::mismatch(abort_on_fail, "hdrs mismatch: model=%s core=%s",
                tlac_rpc::format_int_set(m.hdrs).c_str(), tlac_rpc::format_int_set(c_hdrs).c_str());
        }
        if (c_blks != m.blks) {
            return tlac_common::mismatch(abort_on_fail, "blks mismatch: model=%s core=%s",
                tlac_rpc::format_int_set(m.blks).c_str(), tlac_rpc::format_int_set(c_blks).c_str());
        }
        if (c_tip != m.tip) {
            return tlac_common::mismatch(abort_on_fail, "tip mismatch: model=%lld core=%lld",
                static_cast<long long>(m.tip), static_cast<long long>(c_tip));
        }

        std::set<std::string> c_mp;
        {
            LOCK(m_node.mempool->cs);
            for (const auto& [name, tx] : txs) {
                if (m_node.mempool->exists(tx->GetHash())) {
                    c_mp.insert(name);
                }
            }
        }
        if (c_mp != m.mp) {
            return tlac_common::mismatch(abort_on_fail, "mp mismatch: model=%s core=%s",
                tlac_rpc::format_str_set(m.mp).c_str(), tlac_rpc::format_str_set(c_mp).c_str());
        }

        UniValue empty_params(UniValue::VARR);
        UniValue prio_res = CallRpc("getprioritisedtransactions", empty_params);
        std::map<std::string, int64_t> c_deltas;
        for (const auto& [name, _] : m.deltas) {
            c_deltas[name] = 0;
        }
        for (const auto& key : prio_res.getKeys()) {
            auto it = txid_to_name.find(key);
            if (it == txid_to_name.end()) {
                return tlac_common::mismatch(abort_on_fail, "unknown prioritised txid: %s", key.c_str());
            }
            const UniValue& entry = prio_res.find_value(key);
            int64_t fd = entry.find_value("fee_delta").getInt<int64_t>();
            bool in_mp = entry.find_value("in_mempool").get_bool();
            bool expect_in_mp = m.mp.count(it->second) > 0;
            if (in_mp != expect_in_mp) {
                return tlac_common::mismatch(abort_on_fail, "prio in_mempool mismatch for %s", it->second.c_str());
            }
            const UniValue& mf = entry.find_value("modified_fee");
            if (in_mp) {
                if (mf.isNull() || mf.getInt<int64_t>() != tx_base_fee.at(it->second) + fd) {
                    return tlac_common::mismatch(abort_on_fail, "prio modified_fee mismatch for %s", it->second.c_str());
                }
            } else if (!mf.isNull()) {
                return tlac_common::mismatch(abort_on_fail, "unexpected modified_fee when not in mempool for %s", it->second.c_str());
            }
            c_deltas[it->second] = fd;
        }
        if (c_deltas != m.deltas) {
            return tlac_common::mismatch(abort_on_fail, "deltas mismatch");
        }

        std::string expect_cache_prev = HashOfId(m.cache_tip).GetHex();
        if (last_gbt_prev_hash != expect_cache_prev) {
            return tlac_common::mismatch(abort_on_fail, "cacheTip mismatch: model=%lld core_prev=%s",
                static_cast<long long>(m.cache_tip), last_gbt_prev_hash.c_str());
        }
        if (last_gbt_txs != m.cache_txs) {
            return tlac_common::mismatch(abort_on_fail, "cacheTxs mismatch: model=%s core=%s",
                tlac_rpc::format_str_vec(m.cache_txs).c_str(), tlac_rpc::format_str_vec(last_gbt_txs).c_str());
        }
        CAmount c_subsidy = GetBlockSubsidy(static_cast<int>(last_gbt_height), m_node.chainman->GetConsensus());
        CAmount expect_cb_val = c_subsidy + (m.cache_cb_val - MODEL_SUBSIDY);
        if (last_gbt_cb_val != expect_cb_val) {
            return tlac_common::mismatch(abort_on_fail, "cacheCbVal mismatch: model_fee=%lld core_fee=%lld",
                static_cast<long long>(m.cache_cb_val - MODEL_SUBSIDY),
                static_cast<long long>(last_gbt_cb_val - c_subsidy));
        }

        if (last_gbt_lp.size() <= 64 || last_gbt_lp.substr(0, 64) != expect_cache_prev) {
            return tlac_common::mismatch(abort_on_fail, "longpollid prefix mismatch: lp=%s", last_gbt_lp.c_str());
        }
        if (m.gbt_rebuilt) {
            std::string expect_lp = active_tip_hash.GetHex() + std::to_string(m_node.mempool->GetTransactionsUpdated());
            if (last_gbt_lp != expect_lp) {
                return tlac_common::mismatch(abort_on_fail, "longpollid mismatch after rebuild: expect=%s got=%s",
                    expect_lp.c_str(), last_gbt_lp.c_str());
            }
        }

        UniValue info = CallRpc("getmininginfo", empty_params);
        int64_t info_blocks = info.find_value("blocks").getInt<int64_t>();
        std::string info_best = info.find_value("bestblockhash").get_str();
        int64_t info_pooled = info.find_value("pooledtx").getInt<int64_t>();
        int64_t info_next_h = info.find_value("next").find_value("height").getInt<int64_t>();
        int64_t info_cur_tx = info.find_value("currentblocktx").getInt<int64_t>();
        double info_hashps = info.find_value("networkhashps").get_real();
        double direct_hashps = CallRpc("getnetworkhashps", empty_params).get_real();

        if (info_blocks != base_height + m.blocks ||
            info_blocks != active_height ||
            info_best != active_tip_hash.GetHex() ||
            info_pooled != m.pooled_tx ||
            info_next_h != base_height + m.next_height ||
            info_cur_tx != m.cur_blk_tx ||
            info_hashps != direct_hashps) {
            return tlac_common::mismatch(abort_on_fail,
                "getmininginfo mismatch: blocks=%lld/%lld pooled=%lld/%lld next=%lld/%lld curtx=%lld/%lld",
                static_cast<long long>(info_blocks), static_cast<long long>(base_height + m.blocks),
                static_cast<long long>(info_pooled), static_cast<long long>(m.pooled_tx),
                static_cast<long long>(info_next_h), static_cast<long long>(base_height + m.next_height),
                static_cast<long long>(info_cur_tx), static_cast<long long>(m.cur_blk_tx));
        }

        return true;
    }
};

int run_bfs_mode()
{
    return tlac_rpc::run_rpc_bfs<RpcMiningHarness>(read_model_act, read_model_obs);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    return tlac_rpc::run_rpc_fuzz<RpcMiningHarness>(data, size, MAX_STEPS, read_model_act, read_model_obs);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
