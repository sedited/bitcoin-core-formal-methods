#ifndef COMPONENTS_TXORPHANAGE_LINK_ORPHANAGE_CORE_H
#define COMPONENTS_TXORPHANAGE_LINK_ORPHANAGE_CORE_H

#include <consensus/validation.h>
#include <hash.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <random.h>
#include <script/script.h>
#include <util/check.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <functional>
#include <limits>
#include <map>
#include <set>
#include <source_location>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

// Core's own source is compiled here with fatal assumptions, so that its private index can be read.
#ifndef ORPHANAGE_ON_ASSUME
#define ORPHANAGE_ON_ASSUME(text) (void)0
#endif
#undef Assume
#define Assume(val) (ORPHANAGE_ON_ASSUME(#val), inline_assertion_check<true>(val, std::source_location::current(), #val))
#include <node/txorphanage.cpp>

namespace orphanage_core {

constexpr NodeId FIRST_PEER = NodeId{1} << 62;
constexpr NodeId PEER_STEP = NodeId{1} << 48;

using Outpoint = std::pair<std::string, int64_t>;

struct RawAnn {
    NodeId peer;
    CTransactionRef tx;
    uint64_t seq;
    bool ready;
};

std::vector<RawAnn> ReadIndexByPeer(const node::TxOrphanageImpl& orphanage);
size_t ReadOutpointIdxEntries(const node::TxOrphanageImpl& orphanage);
size_t CountBlockOutpointHits(const node::TxOrphanageImpl& orphanage, const CBlock& block);
size_t ReadPeerMapSize(const node::TxOrphanageImpl& orphanage);

template <auto Member>
struct MemberReader {
    friend std::vector<RawAnn> ReadIndexByPeer(const node::TxOrphanageImpl& orphanage)
    {
        std::vector<RawAnn> out;
        for (const auto& a : (orphanage.*Member).template get<1>()) {
            out.push_back({a.m_announcer, a.m_tx, a.m_entry_sequence, a.m_reconsider});
        }
        return out;
    }
};
template struct MemberReader<&node::TxOrphanageImpl::m_orphans>;

template <auto Member>
struct OutpointReader {
    friend size_t ReadOutpointIdxEntries(const node::TxOrphanageImpl& orphanage)
    {
        size_t total = 0;
        for (const auto& kv : orphanage.*Member) total += kv.second.size();
        return total;
    }
    friend size_t CountBlockOutpointHits(const node::TxOrphanageImpl& orphanage, const CBlock& block)
    {
        const auto& idx = orphanage.*Member;
        size_t hits = 0;
        for (const auto& ptx : block.vtx) {
            for (const auto& in : ptx->vin) {
                auto it = idx.find(in.prevout);
                if (it != idx.end()) hits += it->second.size();
            }
        }
        return hits;
    }
};
template struct OutpointReader<&node::TxOrphanageImpl::m_outpoint_to_orphan_wtxids>;

template <auto Member>
struct PeerMapReader {
    friend size_t ReadPeerMapSize(const node::TxOrphanageImpl& orphanage)
    {
        return (orphanage.*Member).size();
    }
};
template struct PeerMapReader<&node::TxOrphanageImpl::m_peer_orphanage_info>;

struct Kind {
    size_t nin{0};
    size_t nout{0};
    size_t spk{0};
    int64_t wit{0};
    std::set<Outpoint> on;
    bool operator==(const Kind&) const = default;
};

struct Slot {
    Kind kind;
    size_t n{0};
    int64_t ready{0};
    std::vector<int64_t> at;
};

struct Peer {
    NodeId id;
    std::vector<RawAnn> evict;
    std::vector<RawAnn> order;
};

using Place = std::pair<size_t, size_t>;
using Match = std::map<Wtxid, Place>;

inline std::vector<std::vector<unsigned char>> witness_stack(int64_t bytes)
{
    std::vector<std::vector<unsigned char>> stack;
    int64_t rest = bytes - 1;
    while (rest > 0) {
        const int64_t len = rest <= 253 ? rest - 1 : rest < 256 ? 100 : std::min<int64_t>(rest - 3, 60000);
        stack.emplace_back(static_cast<size_t>(len), 0x42);
        rest -= len + (len < 253 ? 1 : 3);
    }
    if (rest != 0 || stack.size() >= 253) throw std::runtime_error("no witness of " + std::to_string(bytes) + " bytes");
    return stack;
}

inline CTransactionRef make_tx(const std::vector<COutPoint>& ins, size_t nout, size_t spk, int64_t wit, uint32_t tag)
{
    CMutableTransaction m;
    m.version = 2;
    m.nLockTime = tag;
    for (const auto& o : ins) m.vin.emplace_back(o, CScript{}, CTxIn::MAX_SEQUENCE_NONFINAL);
    CScript spk_script;
    CAmount out_val = 10000;
    if (spk == 1) {
        spk_script << OP_RETURN;
        out_val = 0;
    } else if (spk == 22) {
        spk_script << OP_0 << std::vector<unsigned char>(20, 0x11);
    } else {
        const std::vector<unsigned char> script(spk, static_cast<unsigned char>(OP_TRUE));
        spk_script = CScript(script.begin(), script.end());
    }
    m.vout.assign(nout, CTxOut{out_val, spk_script});
    if (wit > 0) m.vin[0].scriptWitness = CScriptWitness{witness_stack(wit - static_cast<int64_t>(ins.size()) + 1)};
    return MakeTransactionRef(std::move(m));
}

inline COutPoint outpoint_of(const std::string& text) { return COutPoint{Txid::FromUint256((HashWriter{} << text).GetHash()), 0}; }

inline CTransactionRef make_source(const std::string& name, size_t outputs)
{
    return make_tx({outpoint_of("source " + name)}, outputs, 1, 0, 0);
}

inline CTransactionRef own_parent(uint32_t tag, size_t input, size_t outputs = 1)
{
    return make_tx({outpoint_of("own " + std::to_string(tag) + " " + std::to_string(input))}, outputs, 1, 0, 0);
}

inline std::vector<Peer> core_peers(const node::TxOrphanage& orphanage)
{
    std::vector<Peer> out;
    for (auto& a : ReadIndexByPeer(static_cast<const node::TxOrphanageImpl&>(orphanage))) {
        if (out.empty() || out.back().id != a.peer) out.push_back({a.peer, {}, {}});
        out.back().evict.push_back(std::move(a));
    }
    for (auto& p : out) {
        p.order = p.evict;
        std::sort(p.order.begin(), p.order.end(), [](const auto& a, const auto& b) { return a.seq < b.seq; });
    }
    return out;
}

inline std::string at(const Place& p) { return std::to_string(p.first) + "." + std::to_string(p.second); }

inline std::string compare(const std::vector<Slot>& slots, const std::vector<int64_t>& groups, const std::vector<Peer>& peers, Match& match,
                           const std::function<bool(const CTransaction&, const Slot&)>& same_kind)
{
    std::set<Place> used;
    size_t p = 0;
    for (size_t g = 1; g <= groups.size(); ++g) {
        std::vector<size_t> held;
        for (size_t i = 1; i <= slots.size(); ++i) {
            if (slots[i - 1].at.at(g - 1) > 0) held.push_back(i);
        }
        std::sort(held.begin(), held.end(), [&](size_t a, size_t b) { return slots[a - 1].at[g - 1] < slots[b - 1].at[g - 1]; });
        for (int64_t c = 0; c < groups[g - 1]; ++c, ++p) {
            const std::string who = "peer " + std::to_string(p + 1);
            if (p >= peers.size()) return who + " is missing in core";
            const auto& order = peers[p].order;
            size_t x = 0;
            for (const size_t i : held) {
                for (size_t j = 1; j <= slots[i - 1].n; ++j, ++x) {
                    const Place place{i, j};
                    const auto what = [&] { return who + " announcement " + std::to_string(x + 1) + " model slot " + at(place); };
                    if (x >= order.size()) return what() + " is missing in core";
                    const auto [it, fresh] = match.emplace(order[x].tx->GetWitnessHash(), place);
                    if (it->second != place) return what() + " is slot " + at(it->second) + " in core";
                    if (fresh && !used.insert(place).second) return what() + " is a different orphan in core";
                    if (fresh && !same_kind(*order[x].tx, slots[i - 1])) return what() + " has another kind in core";
                    if (order[x].ready != (slots[i - 1].ready == static_cast<int64_t>(g))) return what() + " has another ready flag in core";
                }
            }
            if (x != order.size()) return who + " announced " + std::to_string(order.size()) + " in core, " + std::to_string(x) + " in the model";
        }
    }
    if (p != peers.size()) return "core has " + std::to_string(peers.size()) + " peers, the model " + std::to_string(p);
    return "";
}

inline std::vector<NodeId> new_peer_ids(const std::vector<Peer>& peers, size_t below, size_t count)
{
    if (below > peers.size()) throw std::runtime_error("no such place for a new peer");
    const auto n = static_cast<NodeId>(count);
    const bool last = below == peers.size();
    const NodeId step = last || below == 0 ? PEER_STEP : (peers[below].id - peers[below - 1].id) / (n + 1);
    const NodeId low = peers.empty() ? FIRST_PEER : below == 0 ? peers.front().id - PEER_STEP * (n + 1) : peers[below - 1].id;
    if (step == 0 || low < 0 || low > std::numeric_limits<NodeId>::max() - step * n) throw std::runtime_error("no NodeId is left for a new peer");
    std::vector<NodeId> out;
    for (NodeId c = 1; c <= n; ++c) out.push_back(low + step * c);
    return out;
}

inline uint256 seed_of(uint32_t i)
{
    uint256 seed;
    std::memcpy(seed.data(), &i, sizeof(i));
    return seed;
}

struct CanonSlot {
    std::vector<CTransactionRef> txs;
    std::vector<int64_t> at;
    int64_t rdy{0};
    size_t nin{0}, nout{0}, spk{0};
    int64_t wit{0};
    bool shared{false};
    auto meta() const { return std::tie(nin, nout, spk, wit, shared, rdy); }
};

struct CanonView {
    std::vector<std::vector<NodeId>> groups;
    std::vector<CanonSlot> slots;
};

inline CanonView canonicalize_core(const node::TxOrphanage& core, const Txid& parent_txid)
{
    const auto peers = core_peers(core);
    CanonView v;
    if (peers.empty()) return v;

    std::vector<size_t> group_rep;
    std::vector<std::pair<Wtxid, bool>> rep_sig;
    bool rep_rdy = false;
    for (size_t p = 0; p < peers.size(); ++p) {
        std::vector<std::pair<Wtxid, bool>> sig;
        sig.reserve(peers[p].order.size());
        bool rdy = false;
        for (const auto& a : peers[p].order) {
            sig.emplace_back(a.tx->GetWitnessHash(), a.ready);
            rdy |= a.ready;
        }
        if (!v.groups.empty() && !rdy && !rep_rdy && sig == rep_sig) {
            v.groups.back().push_back(peers[p].id);
        } else {
            v.groups.push_back({peers[p].id});
            group_rep.push_back(p);
            rep_sig = std::move(sig);
            rep_rdy = rdy;
        }
    }

    struct TxInfo {
        CTransactionRef tx;
        std::vector<int64_t> at;
        int64_t rdy{0};
        size_t nin{0}, nout{0}, spk{0};
        int64_t wit{0};
        bool shared{false};
        auto meta() const { return std::tie(nin, nout, spk, wit, shared, rdy); }
    };
    const size_t ng = v.groups.size();
    std::map<Wtxid, TxInfo> by_tx;
    for (size_t g = 0; g < ng; ++g) {
        const auto& ord = peers[group_rep[g]].order;
        for (size_t r = 0; r < ord.size(); ++r) {
            const auto& a = ord[r];
            auto [it, fresh] = by_tx.emplace(a.tx->GetWitnessHash(), TxInfo{});
            if (fresh) {
                const bool sh = std::any_of(a.tx->vin.begin(), a.tx->vin.end(),
                                            [&](const auto& in) { return in.prevout.hash == parent_txid; });
                it->second = {a.tx, std::vector<int64_t>(ng, 0), 0, a.tx->vin.size(), a.tx->vout.size(),
                              a.tx->vout.empty() ? 0 : a.tx->vout[0].scriptPubKey.size(),
                              static_cast<int64_t>(GetTransactionWeight(*a.tx)), sh};
            }
            it->second.at[g] = static_cast<int64_t>(r + 1);
            if (a.ready) it->second.rdy = static_cast<int64_t>(g + 1);
        }
    }

    std::vector<TxInfo> items;
    items.reserve(by_tx.size());
    for (auto& [_, ti] : by_tx) items.push_back(std::move(ti));
    std::sort(items.begin(), items.end(), [](const TxInfo& a, const TxInfo& b) { return a.at < b.at; });

    for (auto& ti : items) {
        bool joined = false;
        if (!v.slots.empty() && v.slots.back().meta() == ti.meta()) {
            auto& prev = v.slots.back();
            const auto prev_len = static_cast<int64_t>(prev.txs.size());
            bool follows = true;
            for (size_t g = 0; g < ng && follows; ++g) {
                follows = (prev.at[g] == 0) ? (ti.at[g] == 0) : (ti.at[g] == prev.at[g] + prev_len);
            }
            if (follows) {
                prev.txs.push_back(std::move(ti.tx));
                joined = true;
            }
        }
        if (!joined) v.slots.push_back({{std::move(ti.tx)}, std::move(ti.at), ti.rdy, ti.nin, ti.nout, ti.spk, ti.wit, ti.shared});
    }
    for (size_t g = 0; g < ng; ++g) {
        std::vector<size_t> held;
        for (size_t i = 0; i < v.slots.size(); ++i) {
            if (v.slots[i].at[g] > 0) held.push_back(i);
        }
        std::sort(held.begin(), held.end(), [&](size_t a, size_t b) { return v.slots[a].at[g] < v.slots[b].at[g]; });
        for (size_t r = 0; r < held.size(); ++r) v.slots[held[r]].at[g] = static_cast<int64_t>(r + 1);
    }
    std::sort(v.slots.begin(), v.slots.end(), [](const CanonSlot& a, const CanonSlot& b) { return a.at < b.at; });
    return v;
}

inline uint32_t find_mark_seed(const CanonView& view, size_t group_idx)
{
    if (group_idx < 1 || group_idx > view.groups.size()) return 1;
    const NodeId want_peer = view.groups.at(group_idx - 1).front();
    std::vector<std::vector<NodeId>> child_anns;
    for (const auto& sl : view.slots) {
        if (sl.rdy != 0 || !sl.shared) continue;
        std::vector<NodeId> anns;
        for (size_t g = 0; g < view.groups.size(); ++g) {
            if (sl.at[g] > 0) anns.insert(anns.end(), view.groups[g].begin(), view.groups[g].end());
        }
        std::sort(anns.begin(), anns.end());
        child_anns.insert(child_anns.end(), sl.txs.size(), anns);
    }
    if (child_anns.size() != 1 || child_anns[0].empty()) return 1;
    const auto& anns = child_anns[0];
    const auto it = std::find(anns.begin(), anns.end(), want_peer);
    if (it == anns.end()) return 1;
    const uint64_t want_pos = static_cast<uint64_t>(it - anns.begin());
    for (uint32_t seed = 1; seed < 100000; ++seed) {
        if (FastRandomContext{seed_of(seed)}.randrange(anns.size()) == want_pos) return seed;
    }
    return 1;
}

struct LogCounters {
    int64_t added_ann{0}, added_uniq{0}, erased_ann{0}, trim_rounds{0}, trim_ann{0}, trim_uniq{0}, marked{0};
    void reset() { *this = {}; }
    void on_line(const std::string& line)
    {
        if (line.find("stored orphan tx ") != std::string::npos) { ++added_ann; ++added_uniq; return; }
        if (line.find("added peer=") != std::string::npos && line.find(" as announcer of orphan tx ") != std::string::npos) { ++added_ann; return; }
        if (line.find("removed orphan tx ") != std::string::npos) {
            const auto lp = line.rfind('(');
            unsigned int n = 0;
            if (lp != std::string::npos && std::sscanf(line.c_str() + lp, "(%u announcements)", &n) == 1) erased_ann += n;
            return;
        }
        if (const auto pos = line.find("Erased "); pos != std::string::npos && line.find(" from peer=") != std::string::npos) {
            int n = 0;
            if (std::sscanf(line.c_str() + pos, "Erased %d orphan transaction(s) from peer=", &n) == 1) erased_ann += n;
            return;
        }
        if (line.find(" orphanage overflow, removed ") != std::string::npos && line.find("peer=") != std::string::npos) { ++trim_rounds; return; }
        if (const auto pos = line.find("orphanage overflow, removed "); pos != std::string::npos) {
            unsigned int u = 0, a = 0;
            if (std::sscanf(line.c_str() + pos, "orphanage overflow, removed %u tx (%u announcements)", &u, &a) == 2) { trim_uniq += u; trim_ann += a; }
            return;
        }
        if (line.find(" workset") != std::string::npos && line.find("added ") != std::string::npos) ++marked;
    }
};

} // namespace orphanage_core

#endif
