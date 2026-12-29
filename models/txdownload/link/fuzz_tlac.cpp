#include "../../../tools/fuzz_tlac_common.h"
#include "txdl_cfg.h"

#include <coins.h>
#include <consensus/validation.h>
#include <crypto/sha256.h>
#include <kernel/mempool_removal_reason.h>
#include <node/txdownloadman.h>
#include <node/txdownloadman_impl.h>
#include <policy/packages.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <random.h>
#include <script/script.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <txrequest.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <cstring>
#include <functional>
#include <map>
#include <memory>

#include <unistd.h>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() { return std::vector<const char*>{}; };
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() { return "txdownload_fuzz_tlac_" + std::to_string(getpid()); };

namespace {

using node::TxDownloadManagerImpl;

constexpr size_t MAX_STEPS = 24;
constexpr int kMaxT = TXDL_MAX_T;
constexpr int kInterval = TXDL_INTERVAL;
constexpr int kSlots = TXDL_SLOTS;
constexpr int kFill = node::MAX_PEER_TX_ANNOUNCEMENTS - TXDL_MAX_PEER_ANN;
static_assert(kFill >= 0);
constexpr std::chrono::seconds kFillTime{4000000000};
constexpr CAmount kCoin = 1000000;

uint256 Num(uint8_t n)
{
    uint256 u;
    *u.begin() = n;
    return u;
}

const CScript& WitnessScript()
{
    static const CScript script = CScript() << OP_DROP;
    return script;
}

CScript OutputScript()
{
    uint256 h;
    CSHA256().Write(WitnessScript().data(), WitnessScript().size()).Finalize(h.begin());
    return CScript() << OP_0 << std::vector<unsigned char>(h.begin(), h.end());
}

struct Spend {
    COutPoint prevout;
    CAmount value;
};

CMutableTransaction MakeTx(const std::vector<Spend>& spends, size_t outputs, CAmount fee)
{
    CMutableTransaction m;
    m.version = 2;
    CAmount total = -fee;
    for (const auto& spend : spends) {
        m.vin.emplace_back(spend.prevout);
        total += spend.value;
    }
    for (size_t i = 0; i < outputs; ++i) m.vout.emplace_back(total / static_cast<CAmount>(outputs), OutputScript());
    return m;
}

void SetWitness(CMutableTransaction& m, bool valid, uint32_t nonce)
{
    std::vector<unsigned char> salt(sizeof(nonce));
    std::memcpy(salt.data(), &nonce, sizeof(nonce));
    const auto& script = WitnessScript();
    for (auto& in : m.vin) {
        in.scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{
            valid ? std::vector<unsigned char>{1} : std::vector<unsigned char>{}, salt, {script.begin(), script.end()}}};
    }
}

bool RankedAsConfigured(const std::string& name, const uint256& hash)
{
    static const TxRequestTracker tracker{true};
    static const std::set<std::string> h_first = TXDL_HFIRST;
    const bool h_wins = tracker.ComputePriority(hash, 0, false) > tracker.ComputePriority(hash, 1, false);
    return h_wins == h_first.contains(name);
}

int64_t tmap(int64_t now, size_t step)
{
    if (now >= kMaxT + kSlots) return 1000000 + 86400 + 1000 * static_cast<int64_t>(step);
    return 1000000 + 2 * ((now / kSlots) * kInterval + now % kSlots);
}

uint256 Seed(uint32_t n)
{
    uint256 u;
    std::memcpy(u.begin(), &n, sizeof(n));
    return u;
}

uint256 SeedFor(const std::vector<std::pair<int64_t, int64_t>>& picks)
{
    static std::map<std::vector<std::pair<int64_t, int64_t>>, uint256> cache;
    if (auto it = cache.find(picks); it != cache.end()) return it->second;
    for (uint32_t n = 1; n < 1000000; ++n) {
        FastRandomContext probe{Seed(n)};
        bool ok = true;
        for (const auto& [range, want] : picks) {
            if (probe.randrange(range) != want) {
                ok = false;
                break;
            }
        }
        if (ok) return cache[picks] = Seed(n);
    }
    std::abort();
}

struct TxEnv {
    std::string scen;
    std::map<std::string, CTransactionRef> tx;
    std::map<std::string, std::string> hash_name;
    std::map<std::string, uint256> name_hash;
    std::vector<std::pair<COutPoint, CTxOut>> funding;

    Spend Fund(uint8_t n)
    {
        COutPoint out{Txid::FromUint256(Num(n)), 0};
        funding.emplace_back(out, CTxOut{kCoin, OutputScript()});
        return {out, kCoin};
    }

    Spend Output(const std::string& name, uint32_t n) const { return {COutPoint{tx.at(name)->GetHash(), n}, tx.at(name)->vout.at(n).nValue}; }

    void AddVersions(const std::string& id, CMutableTransaction m, const std::vector<std::pair<std::string, bool>>& versions)
    {
        while (!RankedAsConfigured("t" + id, m.GetHash().ToUint256())) ++m.nLockTime;
        uint32_t nonce = 0;
        for (const auto& [name, valid] : versions) {
            do SetWitness(m, valid, nonce++);
            while (!RankedAsConfigured("w" + name, CTransaction{m}.GetWitnessHash().ToUint256()));
            Add(name, id, MakeTransactionRef(m));
        }
    }

    void AddPairs()
    {
        for (const auto& [parent, p] : tx) {
            for (const auto& [child, c] : tx) {
                if (std::none_of(c->vin.begin(), c->vin.end(), [&](const CTxIn& in) { return in.prevout.hash == p->GetHash(); })) continue;
                const std::string name = "p" + parent + "_" + child;
                name_hash[name] = GetPackageHash({p, c});
                hash_name[name_hash[name].ToString()] = name;
            }
        }
    }

    void Add(const std::string& name, const std::string& id, CTransactionRef t)
    {
        tx[name] = t;
        name_hash["t" + id] = t->GetHash().ToUint256();
        name_hash["w" + name] = t->GetWitnessHash().ToUint256();
        hash_name[t->GetHash().ToUint256().ToString()] = "t" + id;
        hash_name[t->GetWitnessHash().ToUint256().ToString()] = "w" + name;
    }

    explicit TxEnv(const std::string& s) : scen(s)
    {
        constexpr CAmount fee{10000};
        const auto versions = [&](const std::string& name) {
            std::vector<std::pair<std::string, bool>> out{{name, true}};
            if ((name == "T" && s == "malleate") || (name == "C" && (s == "orphan" || s == "twins")) || (name == "P" && s == "twins")) out.emplace_back(name + "m", false);
            return out;
        };
        if (s == "malleate") {
            AddVersions("T", MakeTx({Fund(1)}, 1, fee), versions("T"));
            return;
        }
        if (s == "stripped") {
            CMutableTransaction m = MakeTx({Fund(1)}, 1, fee);
            AddVersions("T", m, {{"T", true}});
            CMutableTransaction stripped{*tx.at("T")};
            for (auto& in : stripped.vin) in.scriptWitness = CScriptWitness{};
            tx["Ts"] = MakeTransactionRef(std::move(stripped));
            return;
        }
        const bool parent_pays = s == "orphan" || s == "parents";
        AddVersions("P", MakeTx({Fund(2)}, 4, parent_pays ? fee : 0), versions("P"));
        if (s == "stripped_cpfp") {
            CMutableTransaction stripped{*tx.at("P")};
            for (auto& in : stripped.vin) in.scriptWitness = CScriptWitness{};
            tx["Ps"] = MakeTransactionRef(std::move(stripped));
        }
        std::vector<Spend> spends{Output("P", 0)};
        if (s == "parents" || s == "parents_low") {
            AddVersions("Q", MakeTx({Fund(3)}, 2, fee), versions("Q"));
            spends.push_back(Output("Q", 0));
            spends.push_back(Output("P", 2));
        }
        AddVersions("C", MakeTx(spends, 1, fee), versions("C"));
        if (s == "siblings" || s == "twins") AddVersions("D", MakeTx({Output("P", 1)}, 1, s == "twins" ? fee : 0), versions("D"));
        AddPairs();
    }

    std::string Name(const uint256& h) const
    {
        auto it = hash_name.find(h.ToString());
        return it == hash_name.end() ? "?" + h.ToString() : it->second;
    }

    std::string TxName(const CTransactionRef& t) const
    {
        for (const auto& [n, ref] : tx) {
            if (ref->GetWitnessHash() == t->GetWitnessHash()) return n;
        }
        return "?";
    }

    GenTxid Gen(const std::string& h, bool is_wtxid) const
    {
        const uint256& u = name_hash.at(h);
        if (is_wtxid) return GenTxid{Wtxid::FromUint256(u)};
        return GenTxid{Txid::FromUint256(u)};
    }

    GenTxid Gen(const std::string& h) const
    {
        return Gen(h, !h.empty() && h[0] == 'w');
    }
};

using Trace = std::vector<std::vector<std::string>>;

struct Input {
    std::string kind;
    NodeId peer{0};
    std::string hash;
    std::string tx;
    bool ann_ret{false};
    bool is_wtxid{false};
    Trace val;
    std::vector<std::string> block;
    uint256 seed;
    int64_t ts{0};
};

using WorkLists = std::array<std::vector<std::string>, 2>;
using KidLists = std::array<std::vector<std::string>, 4>;

struct ModelObs {
    int64_t t{0};
    std::vector<std::string> mp;
    std::vector<std::string> orph;
    std::map<std::string, std::set<std::string>> announcers;
    WorkLists ws;
    std::array<int64_t, 6> cnt{};
    KidLists kids;
    std::array<std::vector<std::string>, 3> filters;
};

struct CoreObs {
    std::vector<std::string> mp;
    std::vector<std::string> orph;
    std::array<bool, 2> work{};
    std::array<int64_t, 6> cnt{};
    KidLists kids;
    std::array<std::vector<std::string>, 3> filters;
};

struct Harness {
    TxEnv env{TXDL_SCENARIO};
    TestingSetup setup{ChainType::REGTEST, {.extra_args = {"-nodebuglogfile", "-debug=0"}, .setup_net = false, .setup_validation_interface = false}};
    CTxMemPool& pool{*setup.m_node.mempool};
    std::unique_ptr<TxDownloadManagerImpl> dl;
    std::chrono::microseconds now{0};
    Trace trace;

    Chainstate& ActiveChain() const EXCLUSIVE_LOCKS_REQUIRED(cs_main) { return setup.m_node.chainman->ActiveChainstate(); }

    void ResetCoins() EXCLUSIVE_LOCKS_REQUIRED(cs_main, pool.cs)
    {
        for (const auto& [name, t] : env.tx) pool.removeRecursive(*t, MemPoolRemovalReason::REPLACED);
        if (pool.size() != 0) std::abort();
        auto& coins = ActiveChain().CoinsTip();
        for (const auto& [name, t] : env.tx) {
            for (uint32_t i = 0; i < t->vout.size(); ++i) coins.SpendCoin(COutPoint{t->GetHash(), i});
        }
        for (const auto& [out, coin] : env.funding) coins.AddCoin(out, Coin{coin, 0, false}, true);
    }

    void Reset()
    {
        WITH_LOCK(cs_main, LOCK(pool.cs); ResetCoins());
        auto old = std::move(dl);
        dl = std::make_unique<TxDownloadManagerImpl>(node::TxDownloadOptions{pool, true});
        for (auto filter : {&TxDownloadManagerImpl::m_lazy_recent_rejects, &TxDownloadManagerImpl::m_lazy_recent_rejects_reconsiderable,
                            &TxDownloadManagerImpl::m_lazy_recent_confirmed_transactions}) {
            if (old && ((*old).*filter)) {
                ((*dl).*filter) = std::move((*old).*filter);
                ((*dl).*filter)->reset();
            }
        }
        dl->ConnectedPeer(0, {.m_preferred = (TXDL_PREF_H != 0), .m_relay_permissions = false, .m_wtxid_relay = (TXDL_HWTXID != 0)});
        dl->ConnectedPeer(1, {.m_preferred = (TXDL_PREF_A != 0), .m_relay_permissions = false, .m_wtxid_relay = true});
        now = std::chrono::microseconds{0};
        for (NodeId p : {NodeId{0}, NodeId{1}}) {
            for (int i = 0; i < kFill; ++i) dl->m_txrequest.ReceivedInv(p, Filler(p, i), false, kFillTime);
        }
    }

    static GenTxid Filler(NodeId p, int i)
    {
        uint256 u;
        std::memcpy(u.begin(), &i, sizeof(i));
        *(u.begin() + 30) = static_cast<uint8_t>(p + 1);
        *(u.begin() + 31) = 0xff;
        return GenTxid{Wtxid::FromUint256(u)};
    }

    int64_t FillOf(NodeId p) const { return dl->m_peer_info.contains(p) ? kFill : 0; }

    static std::string Name(const MempoolAcceptResult& r)
    {
        if (r.m_result_type == MempoolAcceptResult::ResultType::VALID) return "accept";
        if (r.m_result_type == MempoolAcceptResult::ResultType::DIFFERENT_WITNESS) return "known";
        if (r.m_result_type != MempoolAcceptResult::ResultType::INVALID) return "?entry";
        switch (r.m_state.GetResult()) {
        case TxValidationResult::TX_MISSING_INPUTS: return "missing";
        case TxValidationResult::TX_RECONSIDERABLE: return "recon";
        case TxValidationResult::TX_CONFLICT: return "conflict";
        case TxValidationResult::TX_WITNESS_STRIPPED: return "stripped";
        case TxValidationResult::TX_NOT_STANDARD: return "invalid";
        default: return "?" + r.m_state.ToString();
        }
    }

    void Package(const node::PackageToValidate& pkg)
    {
        const auto res = WITH_LOCK(cs_main, return ProcessNewPackage(ActiveChain(), pool, pkg.m_txns, false, std::nullopt));
        const auto of = [&](const CTransactionRef& t) {
            const auto it = res.m_tx_results.find(t->GetWitnessHash());
            return it == res.m_tx_results.end() ? std::string{"?none"} : Name(it->second);
        };
        const auto& parent = pkg.m_txns.front();
        const auto& child = pkg.m_txns.back();
        trace.push_back({"pkg", env.TxName(parent), env.TxName(child), res.m_state.IsValid() ? "ok" : "fail", of(parent), of(child)});
        if (res.m_state.IsInvalid()) dl->MempoolRejectedPackage(pkg.m_txns);
        for (size_t i = pkg.m_txns.size(); i-- > 0;) {
            const auto it = res.m_tx_results.find(pkg.m_txns[i]->GetWitnessHash());
            if (it == res.m_tx_results.end()) continue;
            if (it->second.m_result_type == MempoolAcceptResult::ResultType::VALID) {
                dl->MempoolAcceptedTx(pkg.m_txns[i]);
            } else if (it->second.m_result_type == MempoolAcceptResult::ResultType::INVALID &&
                       it->second.m_state.GetResult() != TxValidationResult::TX_RECONSIDERABLE) {
                dl->MempoolRejectedTx(pkg.m_txns[i], it->second.m_state, pkg.m_senders[i], false);
            }
        }
    }

    void Validate(NodeId p, const CTransactionRef& tx, bool first)
    {
        const auto res = WITH_LOCK(cs_main, return setup.m_node.chainman->ProcessTransaction(tx));
        const size_t idx = trace.size();
        trace.push_back({"tx", env.TxName(tx), Name(res), "0"});
        if (res.m_result_type == MempoolAcceptResult::ResultType::VALID) {
            dl->MempoolAcceptedTx(tx);
        } else if (first || res.m_state.GetResult() != TxValidationResult::TX_MISSING_INPUTS) {
            const auto todo = dl->MempoolRejectedTx(tx, res.m_state, p, first);
            trace[idx][3] = todo.m_should_add_extra_compact_tx ? "1" : "0";
            if (todo.m_package_to_validate) Package(*todo.m_package_to_validate);
        }
    }

    void Receive(NodeId p, const std::string& x)
    {
        const auto [validate, pkg] = dl->ReceivedTx(p, env.tx.at(x));
        if (validate) Validate(p, env.tx.at(x), true);
        if (pkg) Package(*pkg);
    }

    bool Local(const std::vector<std::string>& xs)
    {
        LOCK(cs_main);
        if (xs.size() == 1) return setup.m_node.chainman->ProcessTransaction(env.tx.at(xs[0])).m_result_type == MempoolAcceptResult::ResultType::VALID;
        return ProcessNewPackage(ActiveChain(), pool, {env.tx.at(xs.at(0)), env.tx.at(xs.at(1))}, false, std::nullopt).m_state.IsValid();
    }

    void Block(const std::vector<std::string>& txs)
    {
        CBlock block;
        for (const auto& x : txs) block.vtx.push_back(env.tx.at(x));
        {
            LOCK2(cs_main, pool.cs);
            pool.removeForBlock(block.vtx);
            auto& coins = ActiveChain().CoinsTip();
            for (const auto& t : block.vtx) {
                for (const auto& in : t->vin) {
                    if (!coins.SpendCoin(in.prevout)) std::abort();
                }
                AddCoins(coins, *t, 1);
            }
        }
        dl->BlockConnected(std::make_shared<const CBlock>(block));
    }

    bool Apply(const Input& in, std::vector<std::string>& reqs)
    {
        SetMockTime(std::chrono::seconds{in.ts});
        now = std::chrono::seconds{in.ts};
        dl->m_rng.Reseed(in.seed);
        trace.clear();
        bool ok = true;
        if (in.kind == "ann") {
            ok = (dl->AddTxAnnouncement(in.peer, env.Gen(in.hash, in.is_wtxid), now) == in.ann_ret);
        } else if (in.kind == "getreq") {
            for (const auto& g : dl->GetRequestsToSend(in.peer, now)) reqs.push_back(env.Name(g.ToUint256()));
            std::sort(reqs.begin(), reqs.end());
        } else if (in.kind == "hans") {
            if (in.tx.empty()) {
                dl->ReceivedNotFound(0, {env.Gen(in.hash)});
            } else {
                Receive(0, in.tx);
            }
        } else if (in.kind == "anf") {
            dl->ReceivedNotFound(1, {env.Gen(in.hash)});
        } else if (in.kind == "hnf") {
            dl->ReceivedNotFound(0, {env.Gen(in.hash)});
        } else if (in.kind == "asend") {
            Receive(1, in.tx);
        } else if (in.kind == "recon") {
            auto tx = dl->GetTxToReconsider(in.peer);
            ok = tx && env.TxName(tx) == in.tx;
            if (tx) Validate(in.peer, tx, false);
        } else if (in.kind == "disc") {
            dl->DisconnectedPeer(in.peer);
        } else if (in.kind == "block") {
            Block(in.block);
        } else if (in.kind == "tip") {
            dl->ActiveTipChange();
        } else if (in.kind == "local") {
            ok = Local(in.block);
        } else if (in.kind == "fprej") {
            dl->RecentRejectsFilter().insert(env.name_hash.at(in.hash));
        } else if (in.kind == "fprec") {
            dl->RecentRejectsReconsiderableFilter().insert(env.name_hash.at(in.hash));
        } else if (in.kind == "fpconf") {
            dl->RecentConfirmedTransactionsFilter().insert(env.name_hash.at(in.hash));
        } else if (in.kind != "tick") {
            return false;
        }
        return ok && trace == in.val;
    }

    CoreObs Observe() const
    {
        CoreObs o;
        for (const auto& [name, ref] : env.tx) {
            if (pool.exists(ref->GetWitnessHash())) o.mp.push_back(name);
        }
        for (const auto& info : dl->GetOrphanTransactions()) {
            std::string s = env.TxName(info.tx) + ":";
            for (NodeId a : info.announcers) s += (a == 0 ? "H" : "A");
            o.orph.push_back(std::move(s));
        }
        std::sort(o.orph.begin(), o.orph.end());
        o.work[0] = dl->HaveMoreWork(0);
        o.work[1] = dl->HaveMoreWork(1);
        o.cnt[0] = static_cast<int64_t>(dl->m_txrequest.Count(0)) - FillOf(0);
        o.cnt[1] = static_cast<int64_t>(dl->m_txrequest.CountInFlight(0));
        o.cnt[2] = static_cast<int64_t>(dl->m_txrequest.CountCandidates(0)) - FillOf(0);
        o.cnt[3] = static_cast<int64_t>(dl->m_txrequest.Count(1)) - FillOf(1);
        o.cnt[4] = static_cast<int64_t>(dl->m_txrequest.CountInFlight(1));
        o.cnt[5] = static_cast<int64_t>(dl->m_txrequest.CountCandidates(1)) - FillOf(1);
        size_t list = 0;
        for (const char* parent : {"P", "Q"}) {
            for (NodeId p : {NodeId{0}, NodeId{1}}) {
                auto& kids = o.kids[list++];
                if (!env.tx.contains(parent)) continue;
                for (const auto& c : dl->m_orphanage->GetChildrenFromSamePeer(env.tx.at(parent), p)) kids.push_back(env.TxName(c));
                std::reverse(kids.begin(), kids.end());
            }
        }
        const std::array<const CRollingBloomFilter*, 3> filters{
            dl->m_lazy_recent_rejects.get(), dl->m_lazy_recent_rejects_reconsiderable.get(), dl->m_lazy_recent_confirmed_transactions.get()};
        for (size_t i = 0; i < filters.size(); ++i) {
            if (!filters[i]) continue;
            for (const auto& [name, hash] : env.name_hash) {
                if (filters[i]->contains(hash)) o.filters[i].push_back(name);
            }
        }
        return o;
    }
};

WorkLists DrainAndReplay(Harness& h, const std::vector<Input>& log)
{
    WorkLists out;
    for (NodeId p : {NodeId{0}, NodeId{1}}) {
        while (auto tx = h.dl->GetTxToReconsider(p)) out[p].push_back(h.env.TxName(tx));
    }
    h.Reset();
    std::vector<std::string> reqs;
    for (const auto& in : log) h.Apply(in, reqs);
    return out;
}

struct VarIdx {
    int lbl{-1};
    int obs{-1};
};

VarIdx g_v;
Harness* g_core = nullptr;

std::string tuple_str(tlac_v tup, int64_t idx1)
{
    tlac_v elem = 0;
    if (!tlac_common::fcn_try_get_int(tup, idx1, &elem)) return {};
    return tlac_common::as_str(elem);
}

std::vector<std::string> str_seq(tlac_v seq)
{
    std::vector<std::string> out;
    for (int64_t i = 1;; ++i) {
        tlac_v e = 0;
        if (!tlac_common::fcn_try_get_int(seq, i, &e)) break;
        out.push_back(tlac_common::as_str(e));
    }
    return out;
}

ModelObs extract_model_obs()
{
    ModelObs m;
    tlac_v vo = tlac_common::cur_var(g_v.obs);
    tlac_v ft = 0, fmp = 0, forph = 0, fws = 0, fcnt = 0, fkids = 0;
    if (tlac_common::rec_try_get(vo, "t", &ft)) m.t = tlac_common::as_int(ft);
    if (tlac_common::rec_try_get(vo, "mp", &fmp)) {
        m.mp = tlac_common::to_str_vec(fmp);
        std::sort(m.mp.begin(), m.mp.end());
    }
    if (tlac_common::rec_try_get(vo, "orph", &forph)) {
        size_t n = tlac_v_len(forph);
        for (size_t i = 0; i < n; ++i) {
            tlac_v pair = tlac_v_set_elem(forph, i);
            std::string x = tuple_str(pair, 1);
            tlac_v ps = 0;
            std::set<std::string> pset;
            if (tlac_common::fcn_try_get_int(pair, 2, &ps)) pset = tlac_common::to_str_set(ps);
            std::string tag = x + ":";
            if (pset.count("H")) tag += "H";
            if (pset.count("A")) tag += "A";
            m.orph.push_back(std::move(tag));
            m.announcers[x] = std::move(pset);
        }
        std::sort(m.orph.begin(), m.orph.end());
    }
    if (tlac_common::rec_try_get(vo, "ws", &fws)) {
        for (int p = 0; p < 2; ++p) {
            tlac_v seq = 0;
            if (tlac_common::fcn_try_get_int(fws, p + 1, &seq)) m.ws[p] = str_seq(seq);
        }
    }
    if (tlac_common::rec_try_get(vo, "cnt", &fcnt)) {
        for (int p = 0; p < 2; ++p) {
            tlac_v pc = 0;
            if (tlac_common::fcn_try_get_int(fcnt, p + 1, &pc)) {
                for (int k = 0; k < 3; ++k) {
                    tlac_v v = 0;
                    if (tlac_common::fcn_try_get_int(pc, k + 1, &v)) m.cnt[p * 3 + k] = tlac_common::as_int(v);
                }
            }
        }
    }
    if (tlac_common::rec_try_get(vo, "kids", &fkids)) {
        for (size_t i = 0; i < m.kids.size(); ++i) {
            tlac_v seq = 0;
            if (tlac_common::fcn_try_get_int(fkids, static_cast<int64_t>(i) + 1, &seq)) m.kids[i] = str_seq(seq);
        }
    }
    size_t filter = 0;
    for (const char* name : {"rj", "rc", "cf"}) {
        tlac_v f = 0;
        if (tlac_common::rec_try_get(vo, name, &f)) m.filters[filter] = tlac_common::to_str_vec(f);
        std::sort(m.filters[filter].begin(), m.filters[filter].end());
        ++filter;
    }
    return m;
}

Trace decode_val(tlac_v seq)
{
    Trace out;
    for (int64_t i = 1;; ++i) {
        tlac_v e = 0;
        if (!tlac_common::fcn_try_get_int(seq, i, &e)) break;
        out.push_back(str_seq(e));
    }
    return out;
}

NodeId peer_id(const std::string& p) { return p == "H" ? 0 : 1; }

uint256 seed_for_step(const TxEnv& env, const ModelObs& prev, const ModelObs& cur)
{
    std::set<std::string> had;
    for (const auto& l : prev.ws) had.insert(l.begin(), l.end());
    std::vector<std::pair<std::pair<uint32_t, Wtxid>, std::pair<int64_t, int64_t>>> marks;
    for (int p = 0; p < 2; ++p) {
        for (const auto& x : cur.ws[p]) {
            if (had.contains(x)) continue;
            std::vector<NodeId> ann;
            auto it = cur.announcers.find(x);
            if (it != cur.announcers.end()) {
                for (const auto& a : it->second) ann.push_back(peer_id(a));
            }
            std::sort(ann.begin(), ann.end());
            auto pos = std::find(ann.begin(), ann.end(), NodeId{p});
            marks.push_back({{env.tx.at(x)->vin[0].prevout.n, env.tx.at(x)->GetWitnessHash()}, {static_cast<int64_t>(ann.size()), pos - ann.begin()}});
        }
    }
    std::sort(marks.begin(), marks.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    std::vector<std::pair<int64_t, int64_t>> picks;
    for (const auto& m : marks) picks.push_back(m.second);
    return SeedFor(picks);
}

Input decode_input(const TxEnv& env, const ModelObs& prev, const ModelObs& cur, size_t step)
{
    tlac_v lbl = tlac_common::cur_var(g_v.lbl);
    Input in;
    in.kind = tuple_str(lbl, 1);
    in.ts = tmap(prev.t, step);
    in.seed = seed_for_step(env, prev, cur);
    tlac_v f = 0;
    if (in.kind == "ann" || in.kind == "getreq") {
        in.peer = peer_id(tuple_str(lbl, 2));
        if (in.kind == "ann") {
            in.hash = tuple_str(lbl, 3);
            if (tlac_common::fcn_try_get_int(lbl, 4, &f)) in.ann_ret = tlac_common::as_bool(f);
            if (tlac_common::fcn_try_get_int(lbl, 5, &f)) in.is_wtxid = tlac_common::as_bool(f);
            else in.is_wtxid = !in.hash.empty() && in.hash[0] == 'w';
        }
    } else if (in.kind == "hans") {
        in.hash = tuple_str(lbl, 2);
        in.tx = tuple_str(lbl, 3);
        if (tlac_common::fcn_try_get_int(lbl, 4, &f)) in.val = decode_val(f);
    } else if (in.kind == "anf") {
        in.peer = 1;
        in.hash = tuple_str(lbl, 2);
    } else if (in.kind == "hnf") {
        in.peer = 0;
        in.hash = tuple_str(lbl, 2);
    } else if (in.kind == "fprej" || in.kind == "fprec" || in.kind == "fpconf") {
        in.hash = tuple_str(lbl, 2);
    } else if (in.kind == "asend") {
        in.tx = tuple_str(lbl, 2);
        if (tlac_common::fcn_try_get_int(lbl, 3, &f)) in.val = decode_val(f);
    } else if (in.kind == "recon") {
        in.peer = peer_id(tuple_str(lbl, 2));
        in.tx = tuple_str(lbl, 3);
        if (tlac_common::fcn_try_get_int(lbl, 4, &f)) in.val = decode_val(f);
    } else if (in.kind == "disc") {
        const std::string p = tuple_str(lbl, 2);
        in.peer = p.empty() ? 1 : peer_id(p);
    } else if (in.kind == "local") {
        if (tlac_common::fcn_try_get_int(lbl, 2, &f)) in.block = str_seq(f);
    } else if (in.kind == "block") {
        if (tlac_common::fcn_try_get_int(lbl, 3, &f)) in.block = str_seq(f);
    }
    return in;
}

std::vector<std::string> model_reqs()
{
    tlac_v lbl = tlac_common::cur_var(g_v.lbl);
    tlac_v rset = 0;
    std::vector<std::string> out;
    if (tlac_common::fcn_try_get_int(lbl, 3, &rset)) out = tlac_common::to_str_vec(rset);
    std::sort(out.begin(), out.end());
    return out;
}

bool initial_ok(const Harness& h, const ModelObs& m)
{
    CoreObs c = h.Observe();
    return c.mp == m.mp && c.orph == m.orph && c.cnt == m.cnt && c.kids == m.kids && c.filters == m.filters && !c.work[0] && !c.work[1] && m.ws[0].empty() && m.ws[1].empty();
}

bool apply_and_check(Harness& h, std::vector<Input>& log, const ModelObs& prev, const ModelObs& cur, size_t step, bool abort_on_mismatch)
{
    Input in = decode_input(h.env, prev, cur, step);
    std::vector<std::string> reqs;
    bool val_ok = h.Apply(in, reqs);
    log.push_back(in);
    bool req_ok = in.kind != "getreq" || reqs == model_reqs();

    CoreObs c = h.Observe();
    bool work_ok = c.work[0] == !cur.ws[0].empty() && c.work[1] == !cur.ws[1].empty();
    if (work_ok && (c.work[0] || c.work[1])) work_ok = DrainAndReplay(h, log) == cur.ws;
    bool ok = val_ok && req_ok && work_ok && c.mp == cur.mp && c.orph == cur.orph && c.cnt == cur.cnt && c.kids == cur.kids && c.filters == cur.filters;
    if (!ok) {
        tlac_common::mismatch(abort_on_mismatch,
                              "txdownload mismatch step %zu (%s): val_ok=%d req_ok=%d mp_ok=%d orph_ok=%d cnt_ok=%d work_ok=%d kids_ok=%d filters_ok=%d",
                              step, in.kind.c_str(), (int)val_ok, (int)req_ok, (int)(c.mp == cur.mp),
                              (int)(c.orph == cur.orph), (int)(c.cnt == cur.cnt), (int)work_ok,
                              (int)(c.kids == cur.kids), (int)(c.filters == cur.filters));
    }
    return ok;
}

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
}

void ensure_core()
{
    if (!g_core) g_core = new Harness();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.lbl = tlac_common::var_index("lbl");
    g_v.obs = tlac_common::var_index("obs");
}

struct BfsCtx : tlac_common::BfsStats {
    ModelObs prev;
    std::vector<Input> log;
};

int bfs_reset_cb(void* raw, size_t)
{
    auto* c = static_cast<BfsCtx*>(raw);
    ensure_core();
    g_core->Reset();
    c->log.clear();
    c->prev = extract_model_obs();
    return c->record_check(initial_ok(*g_core, c->prev));
}

int bfs_step_cb(void* raw, const char*, size_t step_idx, size_t)
{
    auto* c = static_cast<BfsCtx*>(raw);
    ModelObs cur = extract_model_obs();
    bool ok = apply_and_check(*g_core, c->log, c->prev, cur, step_idx, false);
    c->prev = std::move(cur);
    return c->record_check(ok);
}

size_t bfs_save_cb(void* raw, void** buf)
{
    if (tlac_common::is_bfs_shard()) cleanup_all();
    return tlac_common::bfs_stats_save_cb<BfsCtx>(raw, buf);
}

int run_bfs_mode()
{
    BfsCtx ctx;
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, bfs_save_cb);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    ensure_core();
    ModelObs prev;
    std::vector<Input> log;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            g_core->Reset();
            log.clear();
            prev = extract_model_obs();
            if (!initial_ok(*g_core, prev)) std::abort();
        },
        [&](const char*, size_t step_idx) {
            ModelObs cur = extract_model_obs();
            apply_and_check(*g_core, log, prev, cur, step_idx, true);
            prev = std::move(cur);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
