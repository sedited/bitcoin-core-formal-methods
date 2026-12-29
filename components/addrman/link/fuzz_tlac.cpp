#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <addrman_impl.h>
#include <netaddress.h>
#include <netgroup.h>
#include <protocol.h>
#include <uint256.h>
#include <util/time.h>

#include <algorithm>
#include <arpa/inet.h>
#include <array>
#include <memory>

using namespace std::chrono_literals;
using namespace tlac_common;

#ifndef ADDRMAN_NSLOT_INIT
#define ADDRMAN_NSLOT_INIT 1, 1, 2, 2
#endif
#ifndef ADDRMAN_TSLOT_INIT
#define ADDRMAN_TSLOT_INIT 1, 1, 1, 2
#endif

static constexpr int64_t BASE_TIME = 1700000000;
static constexpr size_t MAX_STEPS = 200;

struct BucketCoords {
    int nb, np, tb, tp;
};

static std::vector<int> g_nslot;
static std::vector<int> g_tslot;
static int g_n_addrs = 0;
static int g_n_nslots = 0;
static int g_n_tslots = 0;

class AddrManDeterministic : public AddrMan
{
public:
    explicit AddrManDeterministic(const NetGroupManager& ngm, int32_t check_ratio)
        : AddrMan(ngm, true, check_ratio) {}

    void Reset(const std::vector<BucketCoords>& coords)
    {
        LOCK(m_impl->cs);
        for (size_t i = 0; i < coords.size(); ++i) {
            m_impl->vvNew[coords[i].nb][coords[i].np] = -1;
            m_impl->vvTried[coords[i].tb][coords[i].tp] = -1;
        }
        m_impl->nIdCount = 0;
        m_impl->mapInfo.clear();
        m_impl->mapAddr.clear();
        m_impl->vRandom.clear();
        m_impl->nTried = 0;
        m_impl->nNew = 0;
        m_impl->m_last_good = NodeSeconds{1s};
        m_impl->m_tried_collisions.clear();
        m_impl->m_network_counts.clear();
        std::destroy_at(&m_impl->insecure_rand);
        std::construct_at(&m_impl->insecure_rand, true);
    }

    std::vector<int> ObserveCollisionOrder(const std::vector<CService>& addrs) const
    {
        LOCK(m_impl->cs);
        std::vector<int> ord;
        ord.reserve(m_impl->m_tried_collisions.size());
        for (nid_type id : m_impl->m_tried_collisions) {
            auto it = m_impl->mapInfo.find(id);
            if (it == m_impl->mapInfo.end()) {
                ord.push_back(0);
            } else {
                const CService& svc = static_cast<const CService&>(it->second);
                int found = 0;
                for (size_t i = 0; i < addrs.size(); ++i) {
                    if (svc == addrs[i]) {
                        found = static_cast<int>(i + 1);
                        break;
                    }
                }
                ord.push_back(found);
            }
        }
        return ord;
    }

    int ObserveLastGood() const
    {
        LOCK(m_impl->cs);
        int64_t s = TicksSinceEpoch<std::chrono::seconds>(m_impl->m_last_good);
        if (s < BASE_TIME) return 0;
        return static_cast<int>((s - BASE_TIME) / 3600);
    }

    void ObserveTables(
        const std::vector<CService>& addrs,
        const std::vector<BucketCoords>& coords,
        std::vector<int>& new_tbl,
        std::vector<int>& tried_tbl) const
    {
        LOCK(m_impl->cs);
        new_tbl.assign(g_n_nslots, 0);
        tried_tbl.assign(g_n_tslots, 0);
        auto find_idx = [&](nid_type id) -> int {
            if (id < 0) return 0;
            auto it = m_impl->mapInfo.find(id);
            if (it == m_impl->mapInfo.end()) return 0;
            const CService& svc = static_cast<const CService&>(it->second);
            for (size_t j = 0; j < addrs.size(); ++j) {
                if (svc == addrs[j]) return static_cast<int>(j + 1);
            }
            return 0;
        };
        for (size_t i = 0; i < addrs.size(); ++i) {
            new_tbl[g_nslot[i] - 1] = find_idx(m_impl->vvNew[coords[i].nb][coords[i].np]);
            tried_tbl[g_tslot[i] - 1] = find_idx(m_impl->vvTried[coords[i].tb][coords[i].tp]);
        }
    }

    std::vector<int> ObserveIdOrder(const std::vector<CService>& addrs) const
    {
        LOCK(m_impl->cs);
        std::vector<std::pair<nid_type, int>> toks;
        for (const auto& [id, info] : m_impl->mapInfo) {
            const CService& svc = static_cast<const CService&>(info);
            int found = 0;
            for (size_t i = 0; i < addrs.size(); ++i) {
                if (svc == addrs[i]) {
                    found = static_cast<int>(i + 1);
                    break;
                }
            }
            toks.emplace_back(id, found);
        }
        for (nid_type id : m_impl->m_tried_collisions) {
            if (!m_impl->mapInfo.contains(id)) toks.emplace_back(id, 0);
        }
        std::sort(toks.begin(), toks.end());
        std::vector<int> ord;
        for (const auto& t : toks) ord.push_back(t.second);
        return ord;
    }

    void ObserveEntries(
        const std::vector<CService>& addrs,
        std::vector<bool>& wit,
        std::vector<bool>& in_tried,
        std::vector<int>& ref_count,
        std::vector<int>& n_time,
        std::vector<int>& last_try,
        std::vector<int>& last_success,
        std::vector<int>& last_count_att,
        std::vector<int>& attempts) const
    {
        LOCK(m_impl->cs);
        wit.assign(g_n_addrs, false);
        in_tried.assign(g_n_addrs, false);
        ref_count.assign(g_n_addrs, 0);
        n_time.assign(g_n_addrs, 0);
        last_try.assign(g_n_addrs, 0);
        last_success.assign(g_n_addrs, 0);
        last_count_att.assign(g_n_addrs, -1);
        attempts.assign(g_n_addrs, 0);
        auto to_tick = [](NodeSeconds t) -> int {
            int64_t s = TicksSinceEpoch<std::chrono::seconds>(t);
            if (s <= 0) return 0;
            return static_cast<int>((s - BASE_TIME) / 3600);
        };
        auto to_count_tick = [](NodeSeconds t) -> int {
            int64_t s = TicksSinceEpoch<std::chrono::seconds>(t);
            if (s <= 0) return -1;
            return static_cast<int>((s - BASE_TIME) / 3600);
        };
        for (const auto& [id, info] : m_impl->mapInfo) {
            const CService& svc = static_cast<const CService&>(info);
            for (int i = 0; i < g_n_addrs; ++i) {
                if (svc == addrs[i]) {
                    wit[i] = (info.nServices & NODE_WITNESS) != 0;
                    in_tried[i] = info.fInTried;
                    ref_count[i] = info.nRefCount;
                    n_time[i] = to_tick(info.nTime);
                    last_try[i] = to_tick(info.m_last_try);
                    last_success[i] = to_tick(info.m_last_success);
                    last_count_att[i] = to_count_tick(info.m_last_count_attempt);
                    attempts[i] = info.nAttempts;
                    break;
                }
            }
        }
    }
};

static CService make_ipv4(uint16_t idx)
{
    in_addr ia{};
    ia.s_addr = htonl((1u << 24) | (2u << 16) | static_cast<uint32_t>(idx));
    return CService(CNetAddr(ia), 8333);
}

static std::vector<CService> find_addrs(const NetGroupManager& ngm, const CNetAddr& src)
{
    const uint256 key{1};
    using Pos = std::pair<int, int>;
    struct Cand {
        CService svc;
        Pos npos;
        Pos tpos;
    };
    std::vector<Cand> pool;
    std::map<std::pair<Pos, Pos>, std::vector<size_t>> by_both;
    std::map<Pos, std::vector<size_t>> by_npos;
    std::map<Pos, std::vector<size_t>> by_tpos;

    std::vector<std::vector<int>> orders;
    for (int r = 0; r < g_n_addrs; ++r) {
        bool dup = false;
        for (int p = 0; p < r; ++p) {
            if (g_nslot[p] == g_nslot[r] && g_tslot[p] == g_tslot[r]) dup = true;
        }
        if (dup) continue;
        std::vector<int> ord{r};
        std::vector<bool> used(g_n_addrs, false);
        used[r] = true;
        while (static_cast<int>(ord.size()) < g_n_addrs) {
            int best = -1, best_score = -1;
            for (int i = 0; i < g_n_addrs; ++i) {
                if (used[i]) continue;
                int sn = 0, st = 0;
                for (int j : ord) {
                    if (g_nslot[j] == g_nslot[i]) sn = 1;
                    if (g_tslot[j] == g_tslot[i]) st = 1;
                }
                int sc = sn * 2 + st * 3;
                if (sc > best_score) {
                    best_score = sc;
                    best = i;
                }
            }
            used[best] = true;
            ord.push_back(best);
        }
        orders.push_back(std::move(ord));
    }

    std::vector<size_t> chosen(g_n_addrs);
    auto fits = [&](const std::vector<int>& ord, int pos, size_t ci) -> bool {
        int k = ord[pos];
        for (int p = 0; p < pos; ++p) {
            int j = ord[p];
            if (chosen[j] == ci) return false;
            if ((pool[chosen[j]].npos == pool[ci].npos) != (g_nslot[j] == g_nslot[k])) return false;
            if ((pool[chosen[j]].tpos == pool[ci].tpos) != (g_tslot[j] == g_tslot[k])) return false;
        }
        return true;
    };

    auto search = [&](auto& self, const std::vector<int>& ord, int pos) -> bool {
        if (pos == g_n_addrs) return true;
        int k = ord[pos];
        int same_n = -1, same_t = -1;
        for (int p = 0; p < pos; ++p) {
            int j = ord[p];
            if (g_nslot[j] == g_nslot[k]) same_n = j;
            if (g_tslot[j] == g_tslot[k]) same_t = j;
        }
        if (same_n >= 0 && same_t >= 0) {
            auto it = by_both.find({pool[chosen[same_n]].npos, pool[chosen[same_t]].tpos});
            if (it == by_both.end()) return false;
            for (size_t ci : it->second) {
                if (fits(ord, pos, ci)) {
                    chosen[k] = ci;
                    if (self(self, ord, pos + 1)) return true;
                }
            }
            return false;
        }
        if (same_t >= 0) {
            auto it = by_tpos.find(pool[chosen[same_t]].tpos);
            if (it == by_tpos.end()) return false;
            for (size_t ci : it->second) {
                if (fits(ord, pos, ci)) {
                    chosen[k] = ci;
                    if (self(self, ord, pos + 1)) return true;
                }
            }
            return false;
        }
        if (same_n >= 0) {
            auto it = by_npos.find(pool[chosen[same_n]].npos);
            if (it == by_npos.end()) return false;
            for (size_t ci : it->second) {
                if (fits(ord, pos, ci)) {
                    chosen[k] = ci;
                    if (self(self, ord, pos + 1)) return true;
                }
            }
            return false;
        }
        for (size_t ci = 0; ci < pool.size(); ++ci) {
            if (fits(ord, pos, ci)) {
                chosen[k] = ci;
                if (self(self, ord, pos + 1)) return true;
            }
        }
        return false;
    };

    for (uint32_t idx = 1; idx < 65000; ++idx) {
        CService svc = make_ipv4(static_cast<uint16_t>(idx));
        CAddress ca(svc, NODE_NETWORK);
        AddrInfo ai(ca, src);
        int nb = ai.GetNewBucket(key, src, ngm);
        int np = ai.GetBucketPosition(key, true, nb);
        int tb = ai.GetTriedBucket(key, ngm);
        int tp = ai.GetBucketPosition(key, false, tb);
        size_t ci = pool.size();
        Pos npos{nb, np};
        Pos tpos{tb, tp};
        pool.push_back({svc, npos, tpos});
        by_both[{npos, tpos}].push_back(ci);
        by_npos[npos].push_back(ci);
        by_tpos[tpos].push_back(ci);

        for (size_t oi = 0; oi < orders.size(); ++oi) {
            const auto& ord = orders[oi];
            int r = ord[0];
            chosen[r] = ci;
            if (search(search, ord, 1)) {
                std::vector<CService> res;
                res.reserve(g_n_addrs);
                for (int i = 0; i < g_n_addrs; ++i) res.push_back(pool[chosen[i]].svc);
                return res;
            }
        }
    }
    std::fprintf(stderr, "failed to find matching addresses\n");
    std::abort();
}

struct VarIdx {
    int now, lastGood, newTbl, triedTbl, inTried, refCount;
    int nTime, lastTry, lastSuccess, lastCountAtt, attempts;
    int collisions, deadCollisions, ids, wit;
};

static NetGroupManager* g_ngm = nullptr;
static CNetAddr g_src;
static std::vector<CService> g_addrs;
static std::vector<BucketCoords> g_coords;
static std::unique_ptr<AddrManDeterministic> g_am;
static VarIdx g_v;
static int32_t g_check_ratio = 64;

static void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    g_nslot = {ADDRMAN_NSLOT_INIT};
    g_tslot = {ADDRMAN_TSLOT_INIT};
    g_n_addrs = static_cast<int>(g_nslot.size());
    g_n_nslots = *std::max_element(g_nslot.begin(), g_nslot.end());
    g_n_tslots = *std::max_element(g_tslot.begin(), g_tslot.end());

    g_check_ratio = static_cast<int32_t>(env_int("ADDRMAN_CHECK_RATIO", 64));
    g_ngm = new NetGroupManager{NetGroupManager::NoAsmap()};
    in_addr sia{};
    sia.s_addr = htonl((2u << 24) | (2u << 16) | (2u << 8) | 2u);
    g_src = CNetAddr{sia};
    g_addrs = find_addrs(*g_ngm, g_src);

    const uint256 key{1};
    g_coords.resize(g_n_addrs);
    for (int i = 0; i < g_n_addrs; ++i) {
        CAddress ca(g_addrs[i], NODE_NETWORK);
        AddrInfo ai(ca, g_src);
        int nb = ai.GetNewBucket(key, g_src, *g_ngm);
        int np = ai.GetBucketPosition(key, true, nb);
        int tb = ai.GetTriedBucket(key, *g_ngm);
        int tp = ai.GetBucketPosition(key, false, tb);
        g_coords[i] = {nb, np, tb, tp};
    }
    g_am = std::make_unique<AddrManDeterministic>(*g_ngm, g_check_ratio);

    init_model();
    g_v.now = var_index("now");
    g_v.lastGood = var_index("lastGood");
    g_v.newTbl = var_index("newTbl");
    g_v.triedTbl = var_index("triedTbl");
    g_v.inTried = var_index("inTried");
    g_v.refCount = var_index("refCount");
    g_v.nTime = var_index("nTime");
    g_v.lastTry = var_index("lastTry");
    g_v.lastSuccess = var_index("lastSuccess");
    g_v.lastCountAtt = var_index("lastCountAtt");
    g_v.attempts = var_index("attempts");
    g_v.collisions = var_index("collisions");
    g_v.deadCollisions = var_index("deadCollisions");
    g_v.ids = var_index("ids");
    g_v.wit = var_index("wit");
}

static bool check_refinement(const AddrManDeterministic& am, int now_tick, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 16> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    int m_now = as_i32(vs[g_v.now]);
    int m_last_good = as_i32(vs[g_v.lastGood]);
    int m_dead_coll = as_i32(vs[g_v.deadCollisions]);

    if (m_now != now_tick) {
        return mismatch(abort_on_mismatch, "step %zu (%s): now mismatch model=%d core=%d", step, act, m_now, now_tick);
    }

    int c_last_good = am.ObserveLastGood();
    if (m_last_good != c_last_good) {
        return mismatch(abort_on_mismatch, "step %zu (%s): lastGood mismatch model=%d core=%d", step, act, m_last_good, c_last_good);
    }

    std::vector<int> c_ord = am.ObserveCollisionOrder(g_addrs);
    std::vector<int64_t> c_live;
    int c_dead = 0;
    for (int x : c_ord) {
        if (x == 0) ++c_dead;
        else c_live.push_back(x);
    }
    std::sort(c_live.begin(), c_live.end());

    std::vector<int64_t> m_live = to_int_vec(vs[g_v.collisions]);
    std::sort(m_live.begin(), m_live.end());

    if (m_dead_coll != c_dead || m_live != c_live) {
        return mismatch(abort_on_mismatch, "step %zu (%s): collisions mismatch model_dead=%d core_dead=%d model_live_n=%zu core_live_n=%zu",
                        step, act, m_dead_coll, c_dead, m_live.size(), c_live.size());
    }

    std::vector<int> c_new_tbl;
    std::vector<int> c_tried_tbl;
    am.ObserveTables(g_addrs, g_coords, c_new_tbl, c_tried_tbl);
    for (int s = 0; s < g_n_nslots; ++s) {
        int mv = static_cast<int>(fcn_int_at(vs[g_v.newTbl], s + 1));
        if (mv != c_new_tbl[s]) {
            return mismatch(abort_on_mismatch, "step %zu (%s): newTbl[%d] mismatch model=%d core=%d", step, act, s + 1, mv, c_new_tbl[s]);
        }
    }
    for (int s = 0; s < g_n_tslots; ++s) {
        int mv = static_cast<int>(fcn_int_at(vs[g_v.triedTbl], s + 1));
        if (mv != c_tried_tbl[s]) {
            return mismatch(abort_on_mismatch, "step %zu (%s): triedTbl[%d] mismatch model=%d core=%d", step, act, s + 1, mv, c_tried_tbl[s]);
        }
    }

    std::vector<int> c_ids = am.ObserveIdOrder(g_addrs);
    std::vector<int> m_ids;
    for (size_t i = 1, n = tlac_v_len(vs[g_v.ids]); i <= n; ++i) {
        m_ids.push_back(static_cast<int>(as_i32(fcn_get_int(vs[g_v.ids], static_cast<int64_t>(i)))));
    }
    if (m_ids != c_ids) {
        return mismatch(abort_on_mismatch, "step %zu (%s): id order mismatch model_n=%zu core_n=%zu", step, act, m_ids.size(), c_ids.size());
    }

    std::vector<bool> c_wit, c_in_tried;
    std::vector<int> c_ref, c_nt, c_lt, c_ls, c_lca, c_att;
    am.ObserveEntries(g_addrs, c_wit, c_in_tried, c_ref, c_nt, c_lt, c_ls, c_lca, c_att);

    size_t m_n_new = 0, m_n_tried = 0;
    for (int i = 0; i < g_n_addrs; ++i) {
        int a = i + 1;
        bool m_it = fcn_bool_at(vs[g_v.inTried], a);
        int m_rc = static_cast<int>(fcn_int_at(vs[g_v.refCount], a));
        int m_nt = static_cast<int>(fcn_int_at(vs[g_v.nTime], a));
        int m_lt = static_cast<int>(fcn_int_at(vs[g_v.lastTry], a));
        int m_ls = static_cast<int>(fcn_int_at(vs[g_v.lastSuccess], a));
        int m_lca = static_cast<int>(fcn_int_at(vs[g_v.lastCountAtt], a));
        int m_att = static_cast<int>(fcn_int_at(vs[g_v.attempts], a));
        bool m_wit = fcn_bool_at(vs[g_v.wit], a);
        if (m_it) ++m_n_tried;
        if (m_rc > 0) ++m_n_new;
        if (m_wit != c_wit[i] || m_it != c_in_tried[i] || m_rc != c_ref[i] || m_nt != c_nt[i] ||
            m_lt != c_lt[i] || m_ls != c_ls[i] || m_lca != c_lca[i] || m_att != c_att[i]) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): addr %d mismatch model=(W=%d T=%d rc=%d nt=%d lt=%d ls=%d lca=%d att=%d) "
                            "core=(W=%d T=%d rc=%d nt=%d lt=%d ls=%d lca=%d att=%d)",
                            step, act, a,
                            (int)m_wit, (int)m_it, m_rc, m_nt, m_lt, m_ls, m_lca, m_att,
                            (int)c_wit[i], (int)c_in_tried[i], c_ref[i], c_nt[i], c_lt[i], c_ls[i], c_lca[i], c_att[i]);
        }
    }

    size_t c_n_new = am.Size(std::nullopt, true);
    size_t c_n_tried = am.Size(std::nullopt, false);
    if (m_n_new != c_n_new || m_n_tried != c_n_tried) {
        return mismatch(abort_on_mismatch, "step %zu (%s): size mismatch model=(%zu,%zu) core=(%zu,%zu)",
                        step, act, m_n_new, m_n_tried, c_n_new, c_n_tried);
    }
    return true;
}

static NodeSeconds tick_time(int t)
{
    return NodeSeconds{std::chrono::seconds{BASE_TIME + static_cast<int64_t>(t) * 3600}};
}

static bool apply_action(AddrManDeterministic& am, int& now, const char* act)
{
    if (std::strncmp(act, "Tick_", 5) == 0) {
        now += std::atoi(act + 5);
        SetMockTime(std::chrono::seconds{BASE_TIME + static_cast<int64_t>(now) * 3600});
        return true;
    }
    if (std::strcmp(act, "Resolve") == 0) {
        am.ResolveCollisions();
        return true;
    }
    if (std::strncmp(act, "Add_", 4) == 0) {
        char* rest = nullptr;
        int a = static_cast<int>(std::strtol(act + 4, &rest, 10));
        if (!rest || rest[0] != '_' || (rest[1] != 'p' && rest[1] != 'm')) return false;
        int sign = rest[1] == 'm' ? -1 : 1;
        char* rest2 = nullptr;
        int d = sign * static_cast<int>(std::strtol(rest + 2, &rest2, 10));
        if (!rest2 || rest2[0] != '_') return false;
        bool wit = rest2[1] == '1';
        CAddress ca(g_addrs[a - 1], wit ? ServiceFlags(NODE_NETWORK | NODE_WITNESS) : NODE_NETWORK);
        ca.nTime = tick_time(now + d);
        am.Add({ca}, g_src, 0s);
        return true;
    }
    if (std::strncmp(act, "Good_", 5) == 0) {
        am.Good(g_addrs[std::atoi(act + 5) - 1], tick_time(now));
        return true;
    }
    if (std::strncmp(act, "AttemptCount_", 13) == 0) {
        am.Attempt(g_addrs[std::atoi(act + 13) - 1], true, tick_time(now));
        return true;
    }
    if (std::strncmp(act, "AttemptNoCount_", 15) == 0) {
        am.Attempt(g_addrs[std::atoi(act + 15) - 1], false, tick_time(now));
        return true;
    }
    if (std::strncmp(act, "Connected_", 10) == 0) {
        am.Connected(g_addrs[std::atoi(act + 10) - 1], tick_time(now));
        return true;
    }
    return false;
}

struct BfsCtx : BfsStats {
    int now{0};
};

static int bfs_reset_cb(void* raw, size_t)
{
    auto* c = static_cast<BfsCtx*>(raw);
    c->now = 1;
    SetMockTime(std::chrono::seconds{BASE_TIME + c->now * 3600});
    g_am->Reset(g_coords);
    return c->record_check(check_refinement(*g_am, c->now, 0, "Init", false));
}

static int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    auto* c = static_cast<BfsCtx*>(raw);
    if (!apply_action(*g_am, c->now, act)) {
        std::fprintf(stderr, "unknown action: %s\n", act);
        return TLAC_BFS_CB_STOP;
    }
    return c->record_check(check_refinement(*g_am, c->now, step_idx, act, false));
}

static int run_bfs_mode()
{
    BfsCtx ctx{};
    return run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx);
}

[[maybe_unused]] static int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();

    int now = 1;
    SetMockTime(std::chrono::seconds{BASE_TIME + now * 3600});
    g_am->Reset(g_coords);
    AddrManDeterministic& am = *g_am;
    check_refinement(am, now, 0, "Init", true);

    size_t steps = size < MAX_STEPS ? size : MAX_STEPS;
    for (size_t step = 0; step < steps; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        size_t n_succ = tlac_fuzz_next_count();
        if (n_succ == 0) break;

        size_t pick = data[step] % n_succ;
        std::string act = tlac_fuzz_succ_act_name(pick);
        if (tlac_fuzz_select_next(pick) != TLAC_OK) std::abort();
        if (!apply_action(am, now, act.c_str())) {
            std::fprintf(stderr, "unknown action: %s\n", act.c_str());
            std::abort();
        }
        check_refinement(am, now, step + 1, act.c_str(), true);
    }
    return 0;
}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
