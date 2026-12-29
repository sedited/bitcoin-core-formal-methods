#include "../../../tools/fuzz_tlac_common.h"

#include <logging.h>
#include <policy/feerate.h>
#include <policy/policy.h>
#include <util/translation.h>

#include "orphanage_core.h"

#include <csignal>
#include <memory>
#include <sys/wait.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

using namespace orphanage_core;

constexpr uint32_t MAX_SEEDS = 4096;
constexpr uint32_t COMMON_OUTPUTS = 4;
constexpr uint32_t SOURCE_OUTPUTS = 1024;
constexpr NodeId DIFF_FIRST_PEER = NodeId{1} << 60;
constexpr NodeId DIFF_PEER_STEP = NodeId{1} << 32;
constexpr size_t MAX_PAIRS = 4096;

struct Group {
    int64_t size{0};
    int64_t lat{0};
    int64_t mem{0};
    std::vector<int64_t> evict;
    std::map<std::string, std::set<int64_t>> children;
};

struct ModelState {
    std::vector<Slot> slots;
    std::vector<Group> groups;
};

int g_v_st = -1;
int g_v_act = -1;
int g_v_obs = -1;
std::string g_mut;
bool g_replayed = false;
std::string g_last_call;

struct Counts {
    std::map<std::string, size_t> largest;
    std::map<std::string, size_t> calls;

    void size(const std::string& what, size_t n) { largest[what] = std::max(largest[what], n); }
    void trimmed(const std::string& by, bool latency, bool usage, size_t evicted)
    {
        if (evicted == 0) return;
        const std::string why = by + (latency ? "_latency" : "") + (usage ? "_usage" : "");
        ++calls["trim_" + why];
        size("evicted_" + why, evicted);
    }
    void print()
    {
        if (calls.empty()) return;
        std::string line = "txorphanage: largest";
        for (const auto& [what, n] : largest) line += " " + what + "=" + std::to_string(n);
        line += " | calls";
        for (const auto& [what, n] : calls) line += " " + what + "=" + std::to_string(n);
        std::printf("%s\n", line.c_str());
        std::fflush(stdout);
        *this = {};
    }
};
Counts g_counts;

std::set<Outpoint> read_outpoints(tlac_v s)
{
    std::set<Outpoint> out;
    for (size_t i = 0, n = tlac_v_len(s); i < n; ++i) {
        tlac_v o = tlac_v_set_elem(s, i);
        out.emplace(tlac_common::fcn_str_at(o, 1), tlac_common::fcn_int_at(o, 2));
    }
    return out;
}

Kind read_kind(tlac_v v)
{
    using namespace tlac_common;
    return {static_cast<size_t>(rec_int(v, "nin")), static_cast<size_t>(rec_int(v, "nout")),
            static_cast<size_t>(rec_int(v, "spk")), rec_int(v, "wit"), read_outpoints(rec_get(v, "on"))};
}

ModelState read_model()
{
    using namespace tlac_common;
    ModelState m;
    tlac_v sl = rec_get(cur_var(g_v_st), "sl");
    for (size_t i = 1, n = tlac_v_len(sl); i <= n; ++i) {
        tlac_v x = fcn_get_int(sl, i);
        m.slots.push_back({read_kind(rec_get(x, "k")), static_cast<size_t>(rec_int(x, "n")), rec_int(x, "rdy"), to_int_vec(rec_get(x, "at"))});
    }
    tlac_v peers = rec_get(cur_var(g_v_obs), "peers");
    for (const int64_t size : to_int_vec(rec_get(cur_var(g_v_st), "gs"))) {
        tlac_v x = fcn_get_int(peers, m.groups.size() + 1);
        Group g{size, rec_int(x, "lat"), rec_int(x, "mem"), to_int_vec(rec_get(x, "evict")), {}};
        tlac_v kids = rec_get(x, "children");
        for (size_t i = 0, n = tlac_v_len(kids); i < n; ++i) {
            g.children[as_str(tlac_v_fcn_key(kids, i))] = to_int_set(tlac_v_fcn_val(kids, i));
        }
        m.groups.push_back(std::move(g));
    }
    return m;
}

const CTransactionRef& source(const std::string& name)
{
    static std::map<std::string, CTransactionRef> made;
    auto& tx = made[name];
    if (!tx) tx = make_source(name, SOURCE_OUTPUTS);
    return tx;
}

COutPoint to_core(const Outpoint& o, uint32_t tag)
{
    const int64_t n = o.second >= 0 ? o.second : COMMON_OUTPUTS + int64_t{2} * tag - o.second - 1;
    if (o.second >= COMMON_OUTPUTS || o.second < -2 || n >= SOURCE_OUTPUTS) {
        std::fprintf(stderr, "txorphanage: the parent has no output %lld\n", static_cast<long long>(n));
        std::abort();
    }
    return COutPoint{source(o.first)->GetHash(), static_cast<uint32_t>(n)};
}

CTransactionRef make_orphan(const Kind& k, uint32_t tag)
{
    std::vector<COutPoint> ins;
    if (k.on.size() > k.nin) std::abort();
    const size_t first = tag % 2 ? 0 : k.nin - k.on.size();
    auto shared = k.on.begin();
    for (size_t i = 0; i < k.nin; ++i) {
        if (i >= first && shared != k.on.end()) {
            ins.push_back(to_core(*shared++, tag));
        } else {
            ins.emplace_back(own_parent(tag, i)->GetHash(), 0);
        }
    }
    const int64_t wit = (g_mut == "maxweight" && k.wit == 399755) ? k.wit - 1 : k.wit;
    return make_tx(ins, k.nout, k.spk, wit, tag);
}

size_t own_input(const CTransaction& tx)
{
    for (size_t i = 0; i < tx.vin.size(); ++i) {
        if (tx.vin[i].prevout.hash == own_parent(tx.nLockTime, i)->GetHash()) return i;
    }
    std::fprintf(stderr, "txorphanage: the orphan has no input of its own\n");
    std::abort();
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    LogInstance().DisableCategory(BCLog::ALL);
    tlac_common::init_model();
    g_v_st = tlac_common::var_index("st");
    g_v_act = tlac_common::var_index("act");
    g_v_obs = tlac_common::var_index("obs");
    g_mut = tlac_common::env_str("TXDL_ORPH_MUT");
    const std::set<std::string> known{"", "glimit", "evictready", "blockinput", "childorder", "peerorder", "markpeer", "maxweight"};
    if (!known.contains(g_mut)) {
        std::fprintf(stderr, "txorphanage: unknown TXDL_ORPH_MUT %s\n", g_mut.c_str());
        std::abort();
    }
}

std::vector<Peer> diff_peers(const node::TxOrphanage& orphanage)
{
    auto out = orphanage_core::core_peers(orphanage);
    if (g_mut == "evictready") {
        for (auto& p : out) p.evict = p.order;
    }
    return out;
}

bool same_kind(const CTransaction& tx, const Slot& slot)
{
    const Kind& k = slot.kind;
    if (tx.vin.size() != k.nin || tx.vout.size() != k.nout) return false;
    for (const auto& o : tx.vout) {
        if (o.scriptPubKey.size() != k.spk) return false;
    }
    std::set<COutPoint> want, got;
    std::set<Txid> shared;
    for (const auto& o : k.on) want.insert(to_core(o, tx.nLockTime));
    for (const char* name : {"P1", "P2"}) shared.insert(source(name)->GetHash());
    for (const auto& in : tx.vin) {
        if (shared.contains(in.prevout.hash)) got.insert(in.prevout);
    }
    return got == want;
}

std::string diff_compare(const ModelState& m, const std::vector<Peer>& peers, Match& match)
{
    std::vector<int64_t> groups;
    groups.reserve(m.groups.size());
    for (const auto& g : m.groups) groups.push_back(g.size);
    return orphanage_core::compare(m.slots, groups, peers, match, same_kind);
}

std::vector<Place> places(const std::vector<int64_t>& slots, const ModelState& m)
{
    std::vector<Place> out;
    for (const int64_t i : slots) {
        for (size_t j = 1; j <= m.slots.at(i - 1).n; ++j) out.emplace_back(i, j);
    }
    return out;
}

using CoreCall = std::function<void(node::TxOrphanage&)>;

struct Session {
    std::unique_ptr<node::TxOrphanage> core;
    std::vector<CoreCall> calls;
    std::vector<Peer> before;
    std::map<Wtxid, NodeId> answer;
    CTransactionRef parent;
    int64_t marks{0};
    uint32_t tag{1};
    size_t commits{0};
    bool ok{true};

    void call(CoreCall fn)
    {
        fn(*core);
        if (g_replayed) calls.push_back(std::move(fn));
    }
};

bool fail(const char* act, const std::string& msg)
{
    const auto st = tlac_common::format_val(tlac_common::cur_var(g_v_st)).substr(0, 3000);
    return tlac_common::mismatch(!tlac_common::is_bfs_mode(), "txorphanage mismatch (%s): %s\n  call %s\n  model %s", act, msg.c_str(), g_last_call.c_str(), st.c_str());
}

bool same(const char* act, const std::string& what, int64_t model, int64_t core)
{
    return model == core || fail(act, what + " model=" + std::to_string(model) + " core=" + std::to_string(core));
}

bool check_children(const Session& s, const char* act, const ModelState& m, const Group& g, const Match& match, NodeId id)
{
    for (const auto& [parent, slots] : g.children) {
        std::vector<Place> want = places(g.evict, m), got;
        std::reverse(want.begin(), want.end());
        std::erase_if(want, [&](const Place& p) { return !slots.contains(p.first); });
        for (const auto& tx : s.core->GetChildrenFromSamePeer(source(parent), id)) got.push_back(match.at(tx->GetWitnessHash()));
        if (g_mut == "childorder") std::reverse(got.begin(), got.end());
        if (got != want) return fail(act, "children of " + parent + " from peer " + std::to_string(id));
    }
    return true;
}

bool check_holders(const Session& s, const char* act, const ModelState& m, const std::vector<Peer>& peers, const Match& match)
{
    const size_t stride = 1 + match.size() * peers.size() / MAX_PAIRS;
    size_t pair = 0, orphans = 0;
    std::vector<size_t> group;
    for (size_t g = 0; g < m.groups.size(); ++g) group.insert(group.end(), m.groups[g].size, g);
    for (const auto& info : s.core->GetOrphanTransactions()) {
        ++orphans;
        const auto& wtxid = info.tx->GetWitnessHash();
        const Slot& slot = m.slots.at(match.at(wtxid).first - 1);
        size_t holders = 0;
        for (size_t p = 0; p < peers.size(); ++p) {
            const bool want = slot.at[group[p]] > 0;
            holders += want;
            if (info.announcers.contains(peers[p].id) != want) return fail(act, "GetOrphanTransactions announcers");
            if (pair++ % stride == 0 && s.core->HaveTxFromPeer(wtxid, peers[p].id) != want) return fail(act, "HaveTxFromPeer");
        }
        if (!same(act, "GetOrphanTransactions announcers", holders, info.announcers.size())) return false;
        if (!s.core->HaveTx(wtxid) || s.core->GetTx(wtxid) != info.tx) return fail(act, "GetTx");
    }
    return same(act, "GetOrphanTransactions", match.size(), orphans);
}

bool check_state(const Session& s, const char* act)
{
    using namespace tlac_common;
    auto& core = *s.core;
    if (g_mut != "glimit") core.SanityCheck();
    const ModelState m = read_model();
    const auto peers = diff_peers(core);
    Match match;
    if (const auto why = diff_compare(m, peers, match); !why.empty()) return fail(act, why);

    tlac_v obs = cur_var(g_v_obs);
    if (!same(act, "CountAnnouncements", rec_int(obs, "anns"), core.CountAnnouncements())) return false;
    if (!same(act, "CountUniqueOrphans", rec_int(obs, "orphans"), core.CountUniqueOrphans())) return false;
    if (!same(act, "TotalOrphanUsage", rec_int(obs, "mem"), core.TotalOrphanUsage())) return false;
    if (!same(act, "TotalLatencyScore", rec_int(obs, "lat"), core.TotalLatencyScore())) return false;
    if (g_mut != "glimit") {
        if (!same(act, "MaxGlobalLatencyScore", rec_int(obs, "g"), core.MaxGlobalLatencyScore())) return false;
        if (!same(act, "MaxPeerLatencyScore", rec_int(obs, "peer_lat"), core.MaxPeerLatencyScore())) return false;
    }
    if (!same(act, "ReservedPeerUsage", rec_int(obs, "r"), core.ReservedPeerUsage())) return false;
    if (!same(act, "MaxGlobalUsage", rec_int(obs, "max_mem"), core.MaxGlobalUsage())) return false;
    if (!check_holders(s, act, m, peers, match)) return false;
    g_counts.size("announcements", core.CountAnnouncements());
    g_counts.size("orphans", match.size());
    g_counts.size("peers", peers.size());
    g_counts.size("slots", m.slots.size());
    g_counts.size("groups", m.groups.size());

    size_t p = 0;
    for (const Group& g : m.groups) {
        const auto evict = places(g.evict, m);
        for (int64_t c = 0; c < g.size; ++c, ++p) {
            const NodeId id = peers[p].id;
            const std::string who = " of peer " + std::to_string(p + 1);
            if (!same(act, "AnnouncementsFromPeer" + who, evict.size(), core.AnnouncementsFromPeer(id))) return false;
            if (!same(act, "LatencyScoreFromPeer" + who, g.lat, core.LatencyScoreFromPeer(id))) return false;
            if (!same(act, "UsageByPeer" + who, g.mem, core.UsageByPeer(id))) return false;
            for (size_t x = 0; x < evict.size(); ++x) {
                if (match.at(peers[p].evict.at(x).tx->GetWitnessHash()) != evict[x]) return fail(act, "eviction order" + who);
            }
            if (!same(act, "HaveTxToReconsider" + who, m.slots.at(g.evict.back() - 1).ready == 1 + (&g - m.groups.data()), core.HaveTxToReconsider(id))) return false;
            if (!check_children(s, act, m, g, match, id)) return false;
        }
    }
    return true;
}

std::unique_ptr<node::TxOrphanage> make_core()
{
    tlac_v obs = tlac_common::cur_var(g_v_obs);
    const auto g = static_cast<node::TxOrphanage::Count>(tlac_common::rec_int(obs, "g") + (g_mut == "glimit" ? 1 : 0));
    return node::MakeTxOrphanage(g, tlac_common::rec_int(obs, "r"));
}

bool reset_session(Session& s)
{
    s = {};
    s.core = make_core();
    return check_state(s, "Init");
}

NodeId peer_id(const std::vector<Peer>& peers, int64_t q, bool absent)
{
    if (!absent) return peers.at(q - 1).id;
    if (peers.empty()) return DIFF_FIRST_PEER;
    const size_t next = g_mut == "peerorder" ? peers.size() : static_cast<size_t>(q);
    if (next == peers.size()) return peers.back().id + DIFF_PEER_STEP;
    if (next == 0) return peers.front().id - DIFF_PEER_STEP;
    const NodeId low = peers.at(next - 1).id, high = peers.at(next).id;
    const NodeId id = low + (high - low) / 2;
    if (id == low) {
        std::fprintf(stderr, "txorphanage: no NodeId is left between two peers\n");
        std::abort();
    }
    return id;
}

CBlock make_block(const std::set<Outpoint>& on, const std::vector<CTransactionRef>& orphans, uint32_t& tag)
{
    CBlock block;
    const auto fresh = [&] { return COutPoint{own_parent(tag++, 0)->GetHash(), 0}; };
    const auto spend = [&](const COutPoint& o) { block.vtx.push_back(make_tx({fresh(), o, fresh()}, 1, 1, 0, tag)); };
    block.vtx.push_back(make_tx({COutPoint{}}, 1, 1, 0, tag));
    spend(fresh());
    for (const auto& o : on) {
        if (g_mut == "blockinput" && o == *on.rbegin()) break;
        spend(to_core(o, 0));
    }
    for (const auto& tx : orphans) {
        const auto common = [](const CTxIn& in) {
            return in.prevout.n < COMMON_OUTPUTS && (in.prevout.hash == source("P1")->GetHash() || in.prevout.hash == source("P2")->GetHash());
        };
        if (std::none_of(tx->vin.begin(), tx->vin.end(), common)) {
            block.vtx.push_back(tx);
        } else {
            spend(std::find_if_not(tx->vin.begin(), tx->vin.end(), common)->prevout);
        }
    }
    return block;
}

std::vector<std::pair<Wtxid, NodeId>> mark(node::TxOrphanage& core, const CTransaction& parent, uint32_t seed)
{
    FastRandomContext rng{seed_of(seed)};
    return core.AddChildrenToWorkSet(parent, rng);
}

bool ask_core(Session& s, const char* act, int64_t want)
{
    s.before = diff_peers(*s.core);
    const auto marked = mark(*s.core, *s.parent, s.tag++);
    s.answer = {marked.begin(), marked.end()};
    s.parent = nullptr;
    if (s.answer.size() != marked.size()) return fail(act, "AddChildrenToWorkSet marked an orphan twice");
    if (g_mut == "markpeer") {
        for (auto& [wtxid, id] : s.answer) {
            for (const Peer& p : s.before) {
                if (p.id != id && s.core->HaveTxFromPeer(wtxid, p.id)) id = p.id;
            }
        }
    }
    return same(act, "AddChildrenToWorkSet", want, marked.size());
}

bool search_seed(Session& s, const char* act)
{
    const ModelState m = read_model();
    std::string why;
    for (uint32_t seed = 0; seed < MAX_SEEDS; ++seed) {
        const auto trial = make_core();
        for (const auto& call : s.calls) call(*trial);
        if (!same(act, "AddChildrenToWorkSet", s.marks, mark(*trial, *s.parent, seed).size())) return false;
        Match match;
        why = diff_compare(m, diff_peers(*trial), match);
        if (!why.empty()) continue;
        s.call([parent = std::exchange(s.parent, nullptr), seed](node::TxOrphanage& core) { mark(core, *parent, seed); });
        return true;
    }
    std::fprintf(stderr, "txorphanage: seed search exhausted after %u seeds, last difference: %s\n", MAX_SEEDS, why.c_str());
    std::fflush(stderr);
    _exit(3);
}

bool take_ready(Session& s, const char* act, NodeId id, bool want)
{
    std::set<Wtxid> before, after;
    const auto ready = [&](std::set<Wtxid>& out) {
        for (const auto& a : ReadIndexByPeer(static_cast<const node::TxOrphanageImpl&>(*s.core))) {
            if (a.ready && a.peer == id) out.insert(a.tx->GetWitnessHash());
        }
    };
    ready(before);
    const auto taken = std::make_shared<CTransactionRef>();
    s.call([taken, id](node::TxOrphanage& core) { *taken = core.GetTxToReconsider(id); });
    const CTransactionRef tx = *taken;
    ready(after);
    if (!same(act, "GetTxToReconsider", want, tx != nullptr)) return false;
    if (tx && !after.insert(tx->GetWitnessHash()).second) return fail(act, "GetTxToReconsider returned a transaction that is still ready");
    return before == after || fail(act, "GetTxToReconsider returned another transaction than it cleared");
}

std::vector<CTransactionRef> read_refs(tlac_v call, const std::vector<Peer>& peers)
{
    using namespace tlac_common;
    std::vector<CTransactionRef> out;
    tlac_v refs = rec_get(call, "refs");
    for (size_t i = 1, n = tlac_v_len(refs); i <= n; ++i) {
        tlac_v x = fcn_get_int(refs, i);
        out.push_back(peers.at(fcn_int_at(x, 1) - 1).order.at(fcn_int_at(x, 2) - 1).tx);
    }
    return out;
}

bool apply_call(Session& s, const char* act, tlac_v call)
{
    using namespace tlac_common;
    g_last_call = format_val(call).substr(0, 1000);
    const std::string op = rec_str(call, "op");
    const int64_t ret = rec_int(call, "ret");
    ++g_counts.calls[op + ":" + (op == "MarkChildren" && ret > 0 ? "some" : std::to_string(ret))];
    const auto peers = diff_peers(*s.core);
    const auto refs = read_refs(call, peers);
    const NodeId id = op == "MarkOwn" || op == "MarkChildren" ? 0 : peer_id(peers, rec_int(call, "q"), rec_bool(call, "new") || rec_int(call, "q") == 0);
    const auto returns = [&](const char* what, auto fn) {
        const auto got = std::make_shared<bool>();
        s.call([got, fn](node::TxOrphanage& core) { *got = fn(core); });
        return same(act, what, ret, *got);
    };
    const auto adds = [&](const CTransaction& tx, auto&& add) {
        const auto& core = *s.core;
        const bool stored = core.HaveTx(tx.GetWitnessHash()), held = core.HaveTxFromPeer(tx.GetWitnessHash(), id);
        const size_t anns = core.CountAnnouncements() + !held;
        const auto lat = core.TotalLatencyScore() + !held + (stored ? 0 : tx.vin.size() / 10);
        const auto mem = core.TotalOrphanUsage() + (stored ? 0 : GetTransactionWeight(tx));
        const auto max_mem = core.ReservedPeerUsage() * static_cast<int64_t>(peers.size() + (core.AnnouncementsFromPeer(id) == 0));
        const bool ok = add();
        if (GetTransactionWeight(tx) <= MAX_STANDARD_TX_WEIGHT) {
            g_counts.trimmed("add", lat > core.MaxGlobalLatencyScore(), mem > max_mem, anns - core.CountAnnouncements());
        }
        g_counts.size("latency", core.TotalLatencyScore());
        g_counts.size("usage_permille", core.TotalOrphanUsage() * 1000 / core.MaxGlobalUsage());
        return ok;
    };
    if (op == "Arrive" || op == "AddTx") {
        const auto tx = refs.empty() ? make_orphan(read_kind(rec_get(call, "k")), s.tag++) : refs.front();
        return adds(*tx, [&] { return returns("AddTx", [tx, id](node::TxOrphanage& core) { return core.AddTx(tx, id); }); });
    }
    const auto known = refs.empty() ? make_orphan({1, 1, 1, 0, {}}, s.tag++) : refs.front();
    const Wtxid wtxid = known->GetWitnessHash();
    const auto announce = [&] { return returns("AddAnnouncer", [wtxid, id](node::TxOrphanage& core) { return core.AddAnnouncer(wtxid, id); }); };
    if (op == "AddUnknown") return announce();
    if (op == "AddAnnouncer") return adds(*known, announce);
    if (op == "EraseUnknown" || op == "EraseTx") return returns("EraseTx", [wtxid](node::TxOrphanage& core) { return core.EraseTx(wtxid); });
    if (op == "EraseForPeer") {
        const size_t left = s.core->CountAnnouncements() - s.core->AnnouncementsFromPeer(id);
        s.call([id](node::TxOrphanage& core) { core.EraseForPeer(id); });
        g_counts.trimmed("erase_peer", false, true, left - s.core->CountAnnouncements());
        return true;
    }
    if (op == "EraseForBlock") {
        s.call([block = make_block(read_outpoints(rec_get(call, "on")), refs, s.tag)](node::TxOrphanage& core) { core.EraseForBlock(block); });
        return true;
    }
    if (op == "GetTxToReconsider") return take_ready(s, act, id, ret == 1);
    if (op == "MarkOwn" || op == "MarkChildren") {
        s.parent = op == "MarkOwn" ? own_parent(known->nLockTime, own_input(*known)) : source(rec_str(call, "parent"));
        s.marks = ret;
        return (ret > 0 && g_replayed) || ask_core(s, act, ret);
    }
    std::fprintf(stderr, "txorphanage: unknown call %s\n", op.c_str());
    std::abort();
}

bool take_step(Session& s, const std::string& act)
{
    if (act == "Commit") {
        ++s.commits;
        if (s.parent && !search_seed(s, act.c_str())) return false;
        if (!s.answer.empty()) return fail(act.c_str(), "Core marked an orphan the model does not mark");
        return check_state(s, act.c_str());
    }
    if (act == "Assign" || act == "PickHolder") return true;
    tlac_v call = tlac_common::cur_var(g_v_act);
    const std::string need = tlac_common::rec_str(call, "need");
    return (need != "go" && need != "assign" && need != "holder") || apply_call(s, act.c_str(), call);
}

bool apply_step(Session& s, const char* act) { return s.ok = take_step(s, act); }
std::string need_now() { return tlac_common::rec_str(tlac_common::cur_var(g_v_act), "need"); }
tlac_v menu_item(size_t i) { return tlac_fuzz_succ_var(i, g_v_act); }

template <typename Fn>
size_t find_item(size_t n, Fn&& fits)
{
    size_t i = 0;
    while (i < n && !fits(menu_item(i))) ++i;
    return i;
}

size_t follow_core(Session& s, size_t n)
{
    const auto orphan = read_refs(tlac_common::cur_var(g_v_act), s.before).at(0)->GetWitnessHash();
    const auto got = s.answer.find(orphan);
    if (got == s.answer.end()) {
        s.ok = fail("Assign", "Core did not mark an orphan the model marks");
        return n;
    }
    const auto peer = std::find_if(s.before.begin(), s.before.end(), [&](const Peer& p) { return p.id == got->second; });
    const int64_t q = 1 + (peer - s.before.begin());
    s.answer.erase(got);
    const size_t pick = find_item(n, [&](tlac_v x) { return tlac_common::rec_int(x, "q") == q; });
    if (pick == n) s.ok = fail("Assign", "Core chose a peer the model does not allow");
    return pick;
}

struct RandomPicker {
    FastRandomContext rng;
    size_t run_bits;
    size_t fill;
    size_t trace_idx{0};
    size_t left{0};
    std::string op;
    int64_t q{0};
    int64_t kind_nin{-1};
    int64_t kind_wit{-1};

    size_t any(size_t n) { return rng.randrange(n); }
    size_t find_or_any(size_t n, size_t i) { return i < n ? i : any(n); }

    size_t pick(const Session& s, size_t n, size_t commits)
    {
        using namespace tlac_common;
        const std::string need = need_now();
        tlac_v call = cur_var(g_v_act);
        const size_t npeers = ReadPeerMapSize(static_cast<const node::TxOrphanageImpl&>(*s.core));
        const size_t target_peers = fill > 0 ? (trace_idx % 4 == 0 ? 130 : trace_idx % 4 == 1 ? 125 : trace_idx % 4 == 2 ? 197 : 64) : 0;
        const bool light_fill = fill > 0 && (trace_idx % 2 == 0);
        if (need == "op") {
            if (fill > 0 && commits < fill) {
                if (npeers < target_peers) {
                    op = (s.core->CountUniqueOrphans() > 0 && any(3) != 0) ? "AddAnnouncer" : "Arrive";
                    q = 0;
                } else if (light_fill) {
                    op = "Arrive";
                    left = any(size_t{1} << any(run_bits + 1));
                    q = 0;
                } else if (left > 0) {
                    --left;
                } else {
                    op = any(2) ? "Arrive" : "AddAnnouncer";
                    left = any(size_t{1} << any(run_bits + 1));
                    q = 0;
                }
            } else if (left > 0) {
                --left;
            } else {
                op = any(2) ? (any(2) ? "Arrive" : "AddAnnouncer") : rec_str(menu_item(any(n)), "op");
                left = op == "Arrive" || op == "AddAnnouncer" ? any(size_t{1} << any((fill == 0 ? run_bits : 3) + 1)) : 0;
                q = 0;
            }
            return find_or_any(n, find_item(n, [&](tlac_v x) { return rec_str(x, "op") == op; }));
        }
        if (need == "new") {
            if (fill > 0 && commits < fill && npeers < target_peers) return find_or_any(n, find_item(n, [](tlac_v x) { return rec_bool(x, "new"); }));
            if (q > 0 || (fill > 0 && commits < fill)) return find_or_any(n, find_item(n, [](tlac_v x) { return !rec_bool(x, "new"); }));
            return any(n);
        }
        if (need == "peer") {
            if (op == "GetTxToReconsider" && any(2)) return find_or_any(n, find_item(n, [](tlac_v x) { return rec_int(x, "ret") == 1; }));
            size_t i = n;
            if (fill > 0 && commits < fill && npeers < target_peers && rec_bool(call, "new")) i = n - 1;
            else if (q > 0) i = find_item(n, [&](tlac_v x) { return rec_int(x, "q") == q; });
            else if (fill > 0 && commits < fill && !rec_bool(call, "new")) i = 0;
            i = find_or_any(n, i);
            if (q == 0) { kind_nin = -1; kind_wit = -1; }
            q = rec_int(menu_item(i), "q") + rec_bool(call, "new");
            return i;
        }
        if (need == "kind") {
            size_t i = n;
            if (kind_nin >= 0) {
                i = find_item(n, [&](tlac_v x) {
                    tlac_v k = rec_get(x, "k");
                    return rec_int(k, "nin") == kind_nin && rec_int(k, "wit") == kind_wit;
                });
            } else if (light_fill && commits < fill) {
                i = find_item(n, [&](tlac_v x) {
                    tlac_v k = rec_get(x, "k");
                    return rec_int(k, "nin") <= 2 && rec_int(k, "wit") == 0;
                });
            }
            i = find_or_any(n, i);
            tlac_v chosen = rec_get(menu_item(i), "k");
            kind_nin = rec_int(chosen, "nin");
            kind_wit = rec_int(chosen, "wit");
            return i;
        }
        if (need == "slot" && op == "AddAnnouncer") return find_or_any(n, find_item(n, [](tlac_v x) { return rec_int(x, "ret") == 1; }));
        if (need == "orphan" && op == "AddAnnouncer") return 0;
        return any(n);
    }
};

template <typename Pick>
bool walk(const uint8_t* data, size_t size, Pick&& pick)
{
    Session s;
    tlac_common::run_fuzz_trace(
        data, size, 0, false,
        [&](size_t) { s.ok = reset_session(s); },
        [&](const char* act, size_t) { return apply_step(s, act); },
        [] { return true; },
        [&](size_t n) {
            const std::string need = need_now();
            if (!s.ok) return n;
            return need == "assign" || need == "holder" ? follow_core(s, n) : pick(s, n);
        });
    return s.ok;
}

void report_abort(int)
{
    const tlac_fuzz_err* err = tlac_fuzz_last_error();
    std::fprintf(stderr, "txorphanage: evaluation error, tlac status=%d code=%d %s after %s\n", err->status, err->fail_code,
                 err->prop_name ? err->prop_name : "", g_last_call.c_str());
    std::fflush(stderr);
    _exit(4);
}

int run_traces(size_t traces)
{
    const size_t calls = tlac_common::env_size("TXDL_ORPH_CALLS", 1000);
    const size_t jobs = std::max<size_t>(1, tlac_common::env_size("TLAC_BFS_JOBS", 1));
    size_t failed = 0, errors = 0, running = 0;
    const auto reap = [&] {
        int status = 0;
        if (wait(&status) < 0) std::abort();
        --running;
        const int code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
        failed += code == 1;
        errors += code != 0 && code != 1;
    };
    for (size_t t = 0; t < traces; ++t) {
        if (running == jobs) reap();
        const pid_t pid = fork();
        if (pid < 0) std::abort();
        if (pid == 0) {
            std::signal(SIGABRT, report_abort);
            RandomPicker picker{FastRandomContext{seed_of(t + 1)}, tlac_common::env_size("TXDL_ORPH_RUN_BITS", 4), tlac_common::env_size("TXDL_ORPH_FILL"), t};
            size_t done = 0;
            const bool ok = walk(nullptr, 0, [&](const Session& s, size_t n) {
                done = s.commits;
                return done == calls ? n : picker.pick(s, n, done);
            });
            if (ok && done != calls) {
                std::fprintf(stderr, "txorphanage: the model stops after %zu calls\n", done);
                std::fflush(stderr);
                _exit(5);
            }
            g_counts.print();
            _exit(ok ? 0 : 1);
        }
        ++running;
    }
    while (running > 0) reap();
    std::printf("tlac-bfs-link: traces=%zu calls_each=%zu behaviours=%zu skipped=0 mismatches=%zu errors=%zu truncated=0\n", traces, calls, traces, failed, errors);
    return failed == 0 && errors == 0 && traces > 0 ? 0 : 1;
}

int run_bfs_mode()
{
    if (const size_t traces = tlac_common::env_size("TXDL_ORPH_TRACES")) return run_traces(traces);
    g_replayed = true;
    Session s;
    return tlac_common::run_bfs(
        [&](size_t) { return reset_session(s); },
        [&](const char* act, size_t) { return apply_step(s, act); },
        [] { g_counts.print(); });
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    size_t used = 0;
    walk(data, size, [&](const Session&, size_t n) {
        const size_t want = n > 256 ? 2 : 1;
        if (used + want > size) return n;
        size_t x = data[used++];
        if (want == 2) x = x << 8 | data[used++];
        return x % n;
    });
    return 0;
}

} // namespace

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
