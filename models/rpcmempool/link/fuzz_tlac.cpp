#include "../../../tools/fuzz_tlac_common.h"
#include "../../../tools/fuzz_rpc_helpers.h"

#include <addresstype.h>
#include <consensus/amount.h>
#include <core_io.h>
#include <net.h>
#include <net_processing.h>
#include <node/context.h>
#include <node/types.h>
#include <primitives/transaction.h>
#include <rpc/protocol.h>
#include <rpc/register.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <script/script.h>
#include <script/solver.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <univalue.h>
#include <util/moneystr.h>
#include <validation.h>

#include <algorithm>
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
    return std::string{"rpcmempool_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 200;

int v_act = -1;
int v_obs = -1;

struct ModelAct {
    std::string k;
    std::string tx;
    std::vector<std::string> pkg;
    std::string mf;
    std::string mb;
};

struct ModelObs {
    std::set<std::string> mp;
    std::set<std::string> unbroadcast;
    std::set<std::string> bcast;
    std::string res;
    int64_t size{0};
    int64_t bytes{0};
    int64_t total_fee{0};
    int64_t unbroadcast_count{0};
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
    out.pkg = tlac_common::to_str_vec(tlac_common::rec_get(a, "pkg"));
    out.mf = tlac_common::rec_str(a, "mf");
    out.mb = tlac_common::rec_str(a, "mb");
    return out;
}

ModelObs read_model_obs()
{
    tlac_v o = tlac_common::cur_var(v_obs);
    ModelObs out;
    out.mp = tlac_common::to_str_set(tlac_common::rec_get(o, "mp"));
    out.unbroadcast = tlac_common::to_str_set(tlac_common::rec_get(o, "unbroadcast"));
    out.bcast = tlac_common::to_str_set(tlac_common::rec_get(o, "bcast"));
    out.res = tlac_common::rec_str(o, "res");
    out.size = tlac_common::rec_int(o, "size");
    out.bytes = tlac_common::rec_int(o, "bytes");
    out.total_fee = tlac_common::rec_int(o, "totalFee");
    out.unbroadcast_count = tlac_common::rec_int(o, "unbroadcastCount");
    return out;
}

class RecordingPeerManager final : public PeerManager {
public:
    std::set<Wtxid> broadcast_wtxids;

    void ClearRecorded() { broadcast_wtxids.clear(); }

    util::Expected<void, std::string> FetchBlock(NodeId, const CBlockIndex&) override { return {}; }
    void StartScheduledTasks(CScheduler&) override {}
    bool GetNodeStateStats(NodeId, CNodeStateStats&) const override { return false; }
    std::vector<node::TxOrphanage::OrphanInfo> GetOrphanTransactions() override { return {}; }
    PeerManagerInfo GetInfo() const override { return {}; }
    std::vector<PrivateBroadcast::TxBroadcastInfo> GetPrivateBroadcastInfo() const override { return {}; }
    std::vector<CTransactionRef> AbortPrivateBroadcast(const uint256&) override { return {}; }
    void InitiateTxBroadcastToAll(const Wtxid& wtxid) override { broadcast_wtxids.insert(wtxid); }
    node::TransactionError InitiateTxBroadcastPrivate(const CTransactionRef&) override { return node::TransactionError::OK; }
    void SendPings() override {}
    void SetBestBlock(int, std::chrono::seconds) override {}
    void UnitTestMisbehaving(NodeId) override {}
    void CheckForStaleTipAndEvictPeers() override {}
    void UpdateLastBlockAnnounceTime(NodeId, NodeClock::time_point) override {}
    ServiceFlags GetDesirableServiceFlags(ServiceFlags) const override { return NODE_NONE; }

    void InitializeNode(const CNode&, ServiceFlags) override {}
    void FinalizeNode(const CNode&) override {}
    bool HasAllDesirableServiceFlags(ServiceFlags) const override { return false; }
    bool ProcessMessages(CNode&, std::atomic<bool>&) override { return false; }
    bool SendMessages(CNode&) override { return false; }
};

struct RpcMempoolHarness final : TestChain100Setup {
    tlac_rpc::RpcInvoker rpc;
    RecordingPeerManager* rec_peerman{nullptr};
    CScript coinbase_spk;
    CScript witness_script;
    CScript p2wsh_spk;
    CTransactionRef fund_tx;

    std::map<std::string, CTransactionRef> txs;
    std::map<std::string, std::string> tx_hex;
    std::map<std::string, std::string> txid_to_name;
    std::map<Wtxid, std::string> wtxid_to_name;
    std::vector<std::string> tx_order;
    std::string last_res{"none"};

    RpcMempoolHarness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{
            .extra_args = {
                "-minrelaytxfee=0.00000100",
                "-incrementalrelayfee=0.00000100",
                "-nodebuglogfile",
            },
            .setup_net = false,
            .setup_validation_interface = false}}
    {
        auto pm = std::make_unique<RecordingPeerManager>();
        rec_peerman = pm.get();
        m_node.peerman = std::move(pm);
        RegisterMempoolRPCCommands(rpc.table);
        rpc.MarkWarmupFinished();

        coinbase_spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        witness_script = CScript() << OP_TRUE;
        p2wsh_spk = GetScriptForDestination(WitnessV0ScriptHash(witness_script));

        fund_tx = tlac_rpc::make_signed_fund_tx(m_coinbase_txns[0], p2wsh_spk,
                                                {10 * COIN, 10 * COIN, 10 * COIN}, coinbaseKey);
        CreateAndProcessBlock({CMutableTransaction{*fund_tx}}, coinbase_spk, true);

        auto add_tx = [&](const std::string& name, CTransactionRef tx) {
            tx_order.push_back(name);
            tx_hex[name] = EncodeHexTx(*tx);
            txid_to_name[tx->GetHash().GetHex()] = name;
            wtxid_to_name[tx->GetWitnessHash()] = name;
            txs[name] = std::move(tx);
        };

        auto p1 = tlac_rpc::make_p2wsh_tx({{fund_tx, 0}}, p2wsh_spk,
                                          {3 * COIN, 3 * COIN, 4 * COIN - 200}, witness_script);
        auto p2 = tlac_rpc::make_p2wsh_tx({{fund_tx, 1}}, p2wsh_spk,
                                          {10 * COIN - 200}, witness_script);
        auto c = tlac_rpc::make_p2wsh_tx({{p1, 0}, {p2, 0}}, p2wsh_spk,
                                         {13 * COIN - 600}, witness_script);
        auto p1_alt = tlac_rpc::make_p2wsh_tx({{fund_tx, 0}}, p2wsh_spk,
                                              {10 * COIN - 200}, witness_script);
        auto p_low = tlac_rpc::make_p2wsh_tx({{fund_tx, 2}}, p2wsh_spk,
                                             {10 * COIN}, witness_script);
        auto c_cpfp = tlac_rpc::make_p2wsh_tx({{p_low, 0}}, p2wsh_spk,
                                              {10 * COIN - 500}, witness_script);
        auto c_hi = tlac_rpc::make_p2wsh_tx({{p1, 1}}, p2wsh_spk,
                                            {3 * COIN - 50000}, witness_script);
        auto c_burn = tlac_rpc::make_p2wsh_tx({{p1, 2}}, p2wsh_spk,
                                              {4 * COIN - 1400}, witness_script, 1000);
        auto p2_dep = tlac_rpc::make_p2wsh_tx({{p1, 1}}, p2wsh_spk,
                                              {3 * COIN - 200}, witness_script);
        auto c_dep = tlac_rpc::make_p2wsh_tx({{p1, 0}, {p2_dep, 0}}, p2wsh_spk,
                                             {6 * COIN - 600}, witness_script);
        auto c_conf = tlac_rpc::make_p2wsh_tx({{p1, 0}, {p1_alt, 0}}, p2wsh_spk,
                                              {13 * COIN - 600}, witness_script);

        add_tx("p1", p1);
        add_tx("p2", p2);
        add_tx("c", c);
        add_tx("p1_alt", p1_alt);
        add_tx("p_low", p_low);
        add_tx("c_cpfp", c_cpfp);
        add_tx("c_hi", c_hi);
        add_tx("c_burn", c_burn);
        add_tx("p2_dep", p2_dep);
        add_tx("c_dep", c_dep);
        add_tx("c_conf", c_conf);
        Reset();
    }

    UniValue CallRpc(const std::string& method, const UniValue& params) const
    {
        return rpc.Call(m_node, method, params);
    }

    void Reset()
    {
        {
            LOCK2(cs_main, m_node.mempool->cs);
            for (const auto& name : tx_order) {
                const auto& tx = txs.at(name);
                if (m_node.mempool->exists(tx->GetHash())) {
                    m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::EXPIRY);
                }
            }
        }
        rec_peerman->ClearRecorded();
        last_res = "none";
    }

    static std::string MaxFeeParam(const std::string& mf)
    {
        return (mf == "zero") ? "0" : "0.00010000";
    }

    static std::string MaxBurnParam(const std::string& mb)
    {
        return (mb == "allow") ? "0.00010000" : "0";
    }

    static std::string ClassifySendRawErr(const UniValue& err)
    {
        int code = err.find_value("code").getInt<int>();
        std::string msg = err.find_value("message").get_str();
        if (msg.find("maxburnamount") != std::string::npos) return "err_burn";
        if (msg.find("maxfeerate") != std::string::npos) return "err_maxfee";
        if (msg.find("bad-txns-inputs-missingorspent") != std::string::npos ||
            msg.find("Inputs missing or spent") != std::string::npos) return "err_missing";
        if (code == RPC_TRANSACTION_REJECTED) return "err_tx";
        return "err_other:" + std::to_string(code) + ":" + msg;
    }

    static std::string ClassifySubmitPkgErr(const UniValue& err)
    {
        std::string msg = err.find_value("message").get_str();
        if (msg.find("maxburnamount") != std::string::npos) return "err_burn";
        if (msg.find("package topology disallowed") != std::string::npos) return "err_topo";
        return "err_other:" + msg;
    }

    bool Apply(const ModelAct& act)
    {
        rec_peerman->ClearRecorded();
        if (act.k == "SendRaw") {
            UniValue params(UniValue::VARR);
            params.push_back(tx_hex.at(act.tx));
            params.push_back(MaxFeeParam(act.mf));
            params.push_back(MaxBurnParam(act.mb));
            try {
                (void)CallRpc("sendrawtransaction", params);
                last_res = "ok";
            } catch (const UniValue& err) {
                last_res = ClassifySendRawErr(err);
            }
            return true;
        }
        if (act.k == "SubmitPkg") {
            UniValue pkg_arr(UniValue::VARR);
            for (const auto& name : act.pkg) {
                pkg_arr.push_back(tx_hex.at(name));
            }
            UniValue params(UniValue::VARR);
            params.push_back(std::move(pkg_arr));
            params.push_back(MaxFeeParam(act.mf));
            params.push_back(MaxBurnParam(act.mb));
            try {
                UniValue res = CallRpc("submitpackage", params);
                std::string pmsg = res.find_value("package_msg").get_str();
                if (pmsg == "success") {
                    last_res = "ok";
                } else if (pmsg == "conflict-in-package") {
                    last_res = "err_conflict";
                } else if (pmsg == "package-contains-duplicates" || pmsg == "package-not-sorted") {
                    last_res = "err_topo";
                } else {
                    bool any_ok = false;
                    const UniValue& txres = res.find_value("tx-results");
                    for (const auto& k : txres.getKeys()) {
                        const UniValue& entry = txres.find_value(k);
                        if (entry.find_value("error").isNull()) {
                            any_ok = true;
                            break;
                        }
                    }
                    last_res = any_ok ? "partial" : "err_tx";
                }
            } catch (const UniValue& err) {
                last_res = ClassifySubmitPkgErr(err);
            }
            return true;
        }
        if (act.k == "TestAccept") {
            UniValue pkg_arr(UniValue::VARR);
            for (const auto& name : act.pkg) {
                pkg_arr.push_back(tx_hex.at(name));
            }
            UniValue params(UniValue::VARR);
            params.push_back(std::move(pkg_arr));
            params.push_back(MaxFeeParam(act.mf));
            UniValue res = CallRpc("testmempoolaccept", params);
            bool has_pkg_err = false;
            bool all_allowed = res.size() > 0;
            for (size_t i = 0; i < res.size(); ++i) {
                const UniValue& el = res[i];
                if (!el.find_value("package-error").isNull()) {
                    has_pkg_err = true;
                }
                const UniValue& allowed = el.find_value("allowed");
                if (allowed.isNull() || !allowed.get_bool()) {
                    all_allowed = false;
                }
            }
            if (has_pkg_err) {
                last_res = "test_pkg_err";
            } else if (all_allowed) {
                last_res = "test_ok";
            } else {
                last_res = "test_fail";
            }
            return true;
        }
        if (act.k == "Ack") {
            const auto& tx = txs.at(act.tx);
            m_node.mempool->RemoveUnbroadcastTx(tx->GetHash(), true);
            last_res = "ok";
            return true;
        }
        if (act.k == "Expire") {
            const auto& tx = txs.at(act.tx);
            LOCK2(cs_main, m_node.mempool->cs);
            if (m_node.mempool->exists(tx->GetHash())) {
                m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::EXPIRY);
            }
            last_res = "ok";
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
        UniValue empty_params(UniValue::VARR);
        UniValue info = CallRpc("getmempoolinfo", empty_params);
        int64_t c_size = info.find_value("size").getInt<int64_t>();
        int64_t c_bytes = info.find_value("bytes").getInt<int64_t>();
        CAmount c_total_fee = AmountFromValue(info.find_value("total_fee"));
        int64_t c_unb_cnt = info.find_value("unbroadcastcount").getInt<int64_t>();

        UniValue raw_params(UniValue::VARR);
        raw_params.push_back(false);
        UniValue raw_mp = CallRpc("getrawmempool", raw_params);
        std::set<std::string> c_mp;
        for (size_t i = 0; i < raw_mp.size(); ++i) {
            const std::string& h = raw_mp[i].get_str();
            auto it = txid_to_name.find(h);
            if (it == txid_to_name.end()) {
                return tlac_common::mismatch(abort_on_fail, "unknown txid in getrawmempool: %s", h.c_str());
            }
            c_mp.insert(it->second);
        }

        std::set<std::string> c_unb;
        int64_t sum_vsize = 0;
        CAmount sum_fee = 0;
        for (const auto& name : c_mp) {
            UniValue ep(UniValue::VARR);
            ep.push_back(txs.at(name)->GetHash().GetHex());
            UniValue entry = CallRpc("getmempoolentry", ep);
            sum_vsize += entry.find_value("vsize_adjusted").getInt<int64_t>();
            sum_fee += AmountFromValue(entry.find_value("fees").find_value("base"));
            if (entry.find_value("unbroadcast").get_bool()) {
                c_unb.insert(name);
            }

            UniValue anc = CallRpc("getmempoolancestors", ep);
            UniValue desc = CallRpc("getmempooldescendants", ep);
            int64_t anc_cnt = entry.find_value("ancestorcount").getInt<int64_t>();
            int64_t desc_cnt = entry.find_value("descendantcount").getInt<int64_t>();
            if (static_cast<int64_t>(anc.size()) + 1 != anc_cnt ||
                static_cast<int64_t>(desc.size()) + 1 != desc_cnt) {
                return tlac_common::mismatch(abort_on_fail, "anc/desc mismatch for %s", name.c_str());
            }
        }

        if (c_bytes != sum_vsize || c_total_fee != sum_fee || c_size != static_cast<int64_t>(c_mp.size())) {
            return tlac_common::mismatch(abort_on_fail,
                "getmempoolinfo internal inconsistency: size=%lld/%zu bytes=%lld/%lld fee=%lld/%lld",
                static_cast<long long>(c_size), c_mp.size(),
                static_cast<long long>(c_bytes), static_cast<long long>(sum_vsize),
                static_cast<long long>(c_total_fee), static_cast<long long>(sum_fee));
        }

        std::set<std::string> c_bcast;
        for (const auto& w : rec_peerman->broadcast_wtxids) {
            auto it = wtxid_to_name.find(w);
            if (it == wtxid_to_name.end()) {
                return tlac_common::mismatch(abort_on_fail, "unknown broadcast wtxid");
            }
            c_bcast.insert(it->second);
        }

        if (c_mp != m.mp) {
            return tlac_common::mismatch(abort_on_fail, "mp mismatch: model=%s core=%s",
                tlac_rpc::format_str_set(m.mp).c_str(), tlac_rpc::format_str_set(c_mp).c_str());
        }
        if (c_unb != m.unbroadcast) {
            return tlac_common::mismatch(abort_on_fail, "unbroadcast mismatch: model=%s core=%s",
                tlac_rpc::format_str_set(m.unbroadcast).c_str(), tlac_rpc::format_str_set(c_unb).c_str());
        }
        if (c_bcast != m.bcast) {
            return tlac_common::mismatch(abort_on_fail, "bcast mismatch: model=%s core=%s",
                tlac_rpc::format_str_set(m.bcast).c_str(), tlac_rpc::format_str_set(c_bcast).c_str());
        }
        if (last_res != m.res) {
            return tlac_common::mismatch(abort_on_fail, "res mismatch: model=%s core=%s",
                m.res.c_str(), last_res.c_str());
        }
        if (c_size != m.size || c_bytes != m.bytes || c_total_fee != m.total_fee || c_unb_cnt != m.unbroadcast_count) {
            return tlac_common::mismatch(abort_on_fail,
                "info mismatch: size=%lld/%lld bytes=%lld/%lld fee=%lld/%lld unb=%lld/%lld",
                static_cast<long long>(m.size), static_cast<long long>(c_size),
                static_cast<long long>(m.bytes), static_cast<long long>(c_bytes),
                static_cast<long long>(m.total_fee), static_cast<long long>(c_total_fee),
                static_cast<long long>(m.unbroadcast_count), static_cast<long long>(c_unb_cnt));
        }
        return true;
    }
};

int run_bfs_mode()
{
    return tlac_rpc::run_rpc_bfs<RpcMempoolHarness>(read_model_act, read_model_obs);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    return tlac_rpc::run_rpc_fuzz<RpcMempoolHarness>(data, size, MAX_STEPS, read_model_act, read_model_obs);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
