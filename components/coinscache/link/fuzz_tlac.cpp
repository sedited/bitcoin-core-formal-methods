#include "../../../tools/fuzz_tlac_common.h"

#include <coins.h>
#include <crypto/sha256.h>
#include <dbwrapper.h>
#include <kernel/caches.h>
#include <kernel/cs_main.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <sync.h>
#include <util/fs.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

#define protected public
#include <txdb.h>
#undef protected

namespace {

using namespace tlac_common;

constexpr int CFG_NC{COINSCACHE_NC};
constexpr int CFG_NO{COINSCACHE_NO};
constexpr size_t MAX_STEPS{128};
constexpr size_t DB_RECREATE_LIMIT{2048};

std::string g_mut;
std::array<COutPoint, CFG_NO + 1> g_outs{};
std::array<CScript, 10> g_scripts{};
std::array<Coin, 10> g_coins{};
Coin g_unsp_coin{};
size_t g_unit{1};

const uint256 kBlock{uint256::ONE};

enum class Err : uint8_t {
    None,
    Overwrite,
    Fresh,
    Sync,
    Assert,
    Read,
    Write,
    Other,
    Unknown,
};

const char* ErrStr(Err e)
{
    switch (e) {
    case Err::None: return "none";
    case Err::Overwrite: return "overwrite";
    case Err::Fresh: return "fresh";
    case Err::Sync: return "sync";
    case Err::Assert: return "assert";
    case Err::Read: return "read";
    case Err::Write: return "write";
    case Err::Other: return "other";
    case Err::Unknown: return "unknown";
    }
    return "unknown";
}

Err ParseErr(const char* s)
{
    if (std::strcmp(s, "none") == 0) return Err::None;
    if (std::strcmp(s, "overwrite") == 0) return Err::Overwrite;
    if (std::strcmp(s, "fresh") == 0) return Err::Fresh;
    if (std::strcmp(s, "sync") == 0) return Err::Sync;
    if (std::strcmp(s, "assert") == 0) return Err::Assert;
    if (std::strcmp(s, "read") == 0) return Err::Read;
    if (std::strcmp(s, "write") == 0) return Err::Write;
    if (std::strcmp(s, "other") == 0) return Err::Other;
    return Err::Unknown;
}

Err ErrName(const std::logic_error& e)
{
    const char* m = e.what();
    if (std::strstr(m, "overwrite")) return Err::Overwrite;
    if (std::strstr(m, "FRESH")) return Err::Fresh;
    if (std::strstr(m, "flagged")) return Err::Sync;
    return Err::Other;
}

COutPoint MakeOut(int i)
{
    uint8_t ser[1] = {uint8_t(i)};
    uint256 h;
    CSHA256().Write(ser, 1).Finalize(h.begin());
    return COutPoint(Txid::FromUint256(h), 0);
}

CScript MakeScript(int v)
{
    CScript s;
    s.resize(v % 2 == 0 ? 40 : 10);
    for (size_t i = 0; i < s.size(); ++i) s[i] = uint8_t(v * 7 + i);
    return s;
}

int OutIdx(const COutPoint& out)
{
    for (int i = 1; i <= CFG_NO; ++i) {
        if (g_outs[static_cast<size_t>(i)] == out) return i;
    }
    return 0;
}

int Enc(const Coin& c)
{
    if (c.IsSpent()) return 0;
    const int v = int(c.out.nValue);
    if (v >= 1 && v <= 9) {
        if (c.out.scriptPubKey == g_scripts[static_cast<size_t>(v)]) return v;
        if (c.out.scriptPubKey.empty()) return 10 + v;
    }
    return 99;
}

struct DbCoinKey {
    COutPoint out;
    SERIALIZE_METHODS(DbCoinKey, obj) { READWRITE(uint8_t{'C'}, obj.out.hash, VARINT(obj.out.n)); }
};

struct DbState {
    std::unique_ptr<CCoinsViewDB> db;
    std::array<int, CFG_NO> base{};
    uint32_t bad{0};
    bool initialized{false};
    bool dirty{true};
    size_t write_batches{0};
};

DbState g_db;

void RefreshDbObs()
{
    g_db.bad = 0;
    for (int i = 1; i <= CFG_NO; ++i) {
        int b{0};
        try {
            if (auto c{g_db.db->GetCoin(g_outs[static_cast<size_t>(i)])}) b = Enc(*c);
        } catch (const dbwrapper_error&) {
            g_db.bad |= (1u << i);
        }
        g_db.base[static_cast<size_t>(i - 1)] = b;
    }
}

void ResetDb(const std::array<int, CFG_NO>& init_base, uint32_t init_bad)
{
    bool fresh_db = false;
    if (!g_db.db || g_db.write_batches >= DB_RECREATE_LIMIT) {
        g_db.db = std::make_unique<CCoinsViewDB>(
            DBParams{.path = "coinscache_link", .cache_bytes = 1 << 16, .memory_only = true},
            CoinsViewOptions{});
        g_db.base.fill(0);
        g_db.bad = 0;
        g_db.initialized = false;
        g_db.dirty = false;
        g_db.write_batches = 0;
        fresh_db = true;
    }
    if (!fresh_db && g_db.initialized && !g_db.dirty && g_db.base == init_base && g_db.bad == init_bad) {
        return;
    }
    CDBBatch batch{*g_db.db->m_db};
    bool any = false;
    for (int i = 1; i <= CFG_NO; ++i) {
        const size_t idx = static_cast<size_t>(i - 1);
        const bool want_bad = (init_bad & (1u << i)) != 0;
        const bool have_bad = (g_db.bad & (1u << i)) != 0;
        if (g_db.dirty || want_bad != have_bad || (!want_bad && g_db.base[idx] != init_base[idx])) {
            const DbCoinKey key{g_outs[static_cast<size_t>(i)]};
            if (want_bad) {
                batch.Write(key, uint8_t{0});
            } else if (init_base[idx]) {
                batch.Write(key, g_coins[static_cast<size_t>(init_base[idx])]);
            } else {
                batch.Erase(key);
            }
            any = true;
        }
    }
    if (any) {
        g_db.db->m_db->WriteBatch(batch);
        ++g_db.write_batches;
    }
    RefreshDbObs();
    g_db.initialized = true;
    g_db.dirty = false;
}

class Bottom final : public CCoinsViewBacked
{
public:
    bool fail_next_write{false};

    explicit Bottom(CCoinsView* view) : CCoinsViewBacked(view) {}

    void BatchWrite(CoinsViewCacheCursor& cursor, const uint256& block_hash) override
    {
        if (fail_next_write) {
            fail_next_write = false;
            for (auto it{cursor.Begin()}; it != cursor.End(); it = cursor.NextAndMaybeErase(*it)) {
            }
            throw std::runtime_error("write");
        }
        CCoinsViewBacked::BatchWrite(cursor, block_hash);
    }
};

class Cache final : public CCoinsViewCache
{
public:
    using CCoinsViewCache::CCoinsViewCache;
    CCoinsMap& Map() { return cacheCoins; }
    CoinsCachePair& Sentinel() { return m_sentinel; }
    size_t Usage() const { return cachedCoinsUsage; }

    void ClearForReuse(const uint256& blk)
    {
        cacheCoins.clear();
        m_sentinel.second.SelfRef(m_sentinel);
        cachedCoinsUsage = 0;
        m_dirty_count = 0;
        m_block_hash = blk;
    }
};

struct EntryObs {
    bool in{false};
    int coin{0};
    bool d{false};
    bool f{false};
    int h{0};

    bool operator==(const EntryObs&) const = default;
};

struct LevelObs {
    std::array<EntryObs, CFG_NO> ent{};
    std::array<int, 64> lst{};
    int lst_n{0};
    int dc{0};
    int us{0};

    bool operator==(const LevelObs& o) const
    {
        return dc == o.dc && us == o.us && lst_n == o.lst_n && ent == o.ent &&
               std::equal(lst.begin(), lst.begin() + lst_n, o.lst.begin());
    }
};

struct ObsState {
    int ret{0};
    Err err{Err::None};
    std::array<int, CFG_NO> base{};
    uint32_t bad{0};
    std::array<LevelObs, CFG_NC> levels{};

    bool operator==(const ObsState&) const = default;
};

struct Stack {
    Bottom bottom;
    std::array<std::unique_ptr<Cache>, CFG_NC> caches{};

    explicit Stack(CCoinsView* db) : bottom(db)
    {
        CCoinsView* parent{&bottom};
        for (int i = 0; i < CFG_NC; ++i) {
            caches[static_cast<size_t>(i)] = std::make_unique<Cache>(parent, true);
            caches[static_cast<size_t>(i)]->SetBestBlock(kBlock);
            parent = caches[static_cast<size_t>(i)].get();
        }
    }

    void Reuse(CCoinsView* db)
    {
        bottom.SetBackend(*db);
        bottom.fail_next_write = false;
        for (int i = 0; i < CFG_NC; ++i) {
            caches[static_cast<size_t>(i)]->ClearForReuse(kBlock);
        }
    }
};

void PrepareStack(std::unique_ptr<Stack>& s, const std::array<int, CFG_NO>& init_base, uint32_t init_bad)
{
    ResetDb(init_base, init_bad);
    if (!s) {
        s = std::make_unique<Stack>(g_db.db.get());
    } else {
        s->Reuse(g_db.db.get());
    }
}

int PrevView(const ObsState& prev, int o)
{
    const size_t idx = static_cast<size_t>(o - 1);
    for (int l = CFG_NC - 1; l >= 0; --l) {
        const EntryObs& e = prev.levels[static_cast<size_t>(l)].ent[idx];
        if (e.in) return e.coin;
    }
    return prev.base[idx];
}

int ApplyOp(Stack& s, const char* op, int l, int o, int v, int ow, const ObsState& prev, Err& err)
{
    Cache& top{*s.caches[static_cast<size_t>(CFG_NC - 1)]};
    if (std::strcmp(op, "Get") == 0) {
        try {
            auto c{top.GetCoin(g_outs[static_cast<size_t>(o)])};
            return c ? Enc(*c) : 0;
        } catch (const std::runtime_error&) {
            err = Err::Read;
            return 0;
        }
    }
    if (std::strcmp(op, "Have") == 0) {
        try {
            return top.HaveCoin(g_outs[static_cast<size_t>(o)]) ? 1 : 0;
        } catch (const std::runtime_error&) {
            err = Err::Read;
            return 0;
        }
    }
    if (std::strcmp(op, "Access") == 0) {
        try {
            return Enc(top.AccessCoin(g_outs[static_cast<size_t>(o)]));
        } catch (const std::runtime_error&) {
            err = Err::Read;
            return 0;
        }
    }
    if (std::strcmp(op, "Peek") == 0) {
        try {
            auto c{top.PeekCoin(g_outs[static_cast<size_t>(o)])};
            return c ? Enc(*c) : 0;
        } catch (const std::runtime_error&) {
            err = Err::Read;
            return 0;
        }
    }
    if (std::strcmp(op, "InCache") == 0) return top.HaveCoinInCache(g_outs[static_cast<size_t>(o)]) ? 1 : 0;
    if (std::strcmp(op, "AddUnsp") == 0) {
        Coin unsp = g_unsp_coin;
        top.AddCoin(g_outs[static_cast<size_t>(o)], std::move(unsp), ow != 0);
        return 0;
    }
    if (std::strcmp(op, "Add") == 0) {
        const COutPoint& out = g_outs[static_cast<size_t>(o)];
        try {
            Coin c = g_coins[static_cast<size_t>(v)];
            top.AddCoin(out, std::move(c), ow != 0);
        } catch (const std::logic_error& e) {
            err = ErrName(e);
        }
        if (g_mut == "dropfresh") {
            auto it{top.Map().find(out)};
            if (it != top.Map().end() && it->second.IsFresh()) {
                it->second.SetClean();
                CCoinsCacheEntry::SetDirty(*it, top.Sentinel());
            }
        }
        return 0;
    }
    if (std::strcmp(op, "Spend") == 0) {
        try {
            Coin moved;
            const bool ok = top.SpendCoin(g_outs[static_cast<size_t>(o)], &moved);
            if (ok && Enc(moved) != PrevView(prev, o)) {
                err = Err::Other;
            }
            return ok ? 1 : 0;
        } catch (const std::runtime_error&) {
            err = Err::Read;
            return 0;
        }
    }
    if (std::strcmp(op, "Uncache") == 0) {
        s.caches[static_cast<size_t>(l - 1)]->Uncache(g_outs[static_cast<size_t>(o)]);
        return 0;
    }
    if (std::strcmp(op, "Emplace") == 0) {
        Coin c = g_coins[static_cast<size_t>(v)];
        top.EmplaceCoinInternalDANGER(g_outs[static_cast<size_t>(o)], std::move(c));
        return 0;
    }
    if (std::strcmp(op, "Reset") == 0) {
        (void)top.CreateResetGuard();
        return 0;
    }
    const bool is_flush = std::strcmp(op, "Flush") == 0;
    const bool is_sync = std::strcmp(op, "Sync") == 0;
    const bool is_flush_fail = std::strcmp(op, "FlushFail") == 0;
    const bool is_sync_fail = std::strcmp(op, "SyncFail") == 0;
    if (is_flush || is_sync || is_flush_fail || is_sync_fail) {
        Cache& c{*s.caches[static_cast<size_t>(l - 1)]};
        for (auto& cc : s.caches) cc->SetBestBlock(kBlock);
        const bool fail = is_flush_fail || is_sync_fail;
        s.bottom.fail_next_write = fail;
        try {
            if (is_flush || is_flush_fail) {
                c.Flush(false);
            } else {
                c.Sync();
            }
        } catch (const std::logic_error& e) {
            err = ErrName(e);
        } catch (const std::runtime_error&) {
            err = Err::Write;
        }
        s.bottom.fail_next_write = false;
        if (l == 1) {
            ++g_db.write_batches;
            RefreshDbObs();
            g_db.dirty = false;
        }
        return 0;
    }
    err = Err::Unknown;
    return 0;
}

ObsState ObserveCore(Stack& s, int ret, Err err)
{
    ObsState obs;
    obs.ret = ret;
    obs.err = err;
    obs.base = g_db.base;
    obs.bad = g_db.bad;
    for (int l = 0; l < CFG_NC; ++l) {
        Cache& c = *s.caches[static_cast<size_t>(l)];
        LevelObs& lo = obs.levels[static_cast<size_t>(l)];
        for (int i = 1; i <= CFG_NO; ++i) {
            EntryObs& eo = lo.ent[static_cast<size_t>(i - 1)];
            auto it{c.Map().find(g_outs[static_cast<size_t>(i)])};
            if (it != c.Map().end()) {
                eo.in = true;
                eo.coin = Enc(it->second.coin);
                eo.d = it->second.IsDirty();
                eo.f = it->second.IsFresh();
                eo.h = it->second.coin.DynamicMemoryUsage() ? 1 : 0;
            }
        }
        auto& sen{c.Sentinel()};
        int n{0};
        for (auto* p{sen.second.Next()}; p != &sen && n < 64; p = p->second.Next(), ++n) {
            lo.lst[static_cast<size_t>(n)] = OutIdx(p->first);
        }
        lo.lst_n = n;
        lo.dc = static_cast<int>(c.GetDirtyCount());
        const size_t u{c.Usage()};
        lo.us = (u % g_unit == 0) ? static_cast<int>(u / g_unit) : -static_cast<int>(u);
    }
    return obs;
}

struct VarIdx {
    int base, ent, lst, dc, us, err, last, ret, bad;
};

VarIdx g_v;

ObsState ExtractModel(const tlac_v* vs)
{
    ObsState obs;
    obs.ret = as_i32(vs[g_v.ret]);
    obs.err = ParseErr(as_cstr(vs[g_v.err]));
    for (int i = 1; i <= CFG_NO; ++i) {
        obs.base[static_cast<size_t>(i - 1)] = static_cast<int>(fcn_int_at(vs[g_v.base], i));
    }
    obs.bad = to_int_mask32(vs[g_v.bad]);
    for (int l = 1; l <= CFG_NC; ++l) {
        LevelObs& lo = obs.levels[static_cast<size_t>(l - 1)];
        tlac_v lent = fcn_get_int(vs[g_v.ent], l);
        for (int i = 1; i <= CFG_NO; ++i) {
            tlac_v e = fcn_get_int(lent, i);
            EntryObs& eo = lo.ent[static_cast<size_t>(i - 1)];
            eo.in = rec_bool(e, "in");
            if (eo.in) {
                eo.coin = static_cast<int>(rec_int(e, "coin"));
                eo.d = rec_bool(e, "d");
                eo.f = rec_bool(e, "f");
                eo.h = static_cast<int>(rec_int(e, "h"));
            }
        }
        tlac_v vlst = fcn_get_int(vs[g_v.lst], l);
        const size_t n = tlac_v_len(vlst);
        const size_t cap = std::min(n, lo.lst.size());
        for (size_t k = 1; k <= cap; ++k) {
            lo.lst[k - 1] = static_cast<int>(fcn_int_at(vlst, static_cast<int64_t>(k)));
        }
        lo.lst_n = static_cast<int>(cap);
        lo.dc = static_cast<int>(fcn_int_at(vs[g_v.dc], l));
        lo.us = static_cast<int>(fcn_int_at(vs[g_v.us], l));
    }
    return obs;
}

const char* DecodeLast(tlac_v v_last, int& l, int& o, int& v, int& ow)
{
    const char* op = as_cstr(fcn_get_int(v_last, 1));
    l = static_cast<int>(fcn_int_at(v_last, 2));
    o = static_cast<int>(fcn_int_at(v_last, 3));
    v = static_cast<int>(fcn_int_at(v_last, 4));
    ow = static_cast<int>(fcn_int_at(v_last, 5));
    return op;
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    g_mut = env_str("COINSCACHE_LINK_MUT");
    for (int i = 1; i <= CFG_NO; ++i) g_outs[static_cast<size_t>(i)] = MakeOut(i);
    for (int v = 1; v <= 9; ++v) {
        g_scripts[static_cast<size_t>(v)] = MakeScript(v);
        g_coins[static_cast<size_t>(v)] = Coin(CTxOut(CAmount(v), g_scripts[static_cast<size_t>(v)]), 1, false);
    }
    CScript unsp;
    unsp << OP_RETURN;
    g_unsp_coin = Coin(CTxOut(CAmount(1), unsp), 1, false);
    g_unit = g_coins[2].DynamicMemoryUsage();
    if (g_unit == 0 || g_coins[1].DynamicMemoryUsage() != 0) std::abort();
    init_model();
    g_v.base = var_index("base");
    g_v.ent = var_index("ent");
    g_v.lst = var_index("lst");
    g_v.dc = var_index("dc");
    g_v.us = var_index("us");
    g_v.err = var_index("err");
    g_v.last = var_index("last");
    g_v.ret = var_index("ret");
    g_v.bad = var_index("bad");
}

int run_bfs_mode()
{
    std::unique_ptr<Stack> stack;
    ObsState prev_obs;
    auto on_reset = [&](size_t) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState m_obs = ExtractModel(vs.data());
        PrepareStack(stack, m_obs.base, m_obs.bad);
        if (!(ObserveCore(*stack, 0, Err::None) == m_obs)) return mismatch(false, "coinscache init mismatch");
        prev_obs = m_obs;
        return true;
    };
    auto on_step = [&](const char*, size_t step_idx) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        int l = 0, o = 0, v = 0, ow = 0;
        const char* op = DecodeLast(vs[g_v.last], l, o, v, ow);
        Err err{Err::None};
        int ret = ApplyOp(*stack, op, l, o, v, ow, prev_obs, err);
        ObsState c_obs = ObserveCore(*stack, ret, err);
        ObsState m_obs = ExtractModel(vs.data());
        if (!(c_obs == m_obs)) {
            return mismatch(false, "coinscache mismatch step %zu (%s l=%d o=%d v=%d ow=%d): core_err=%s model_err=%s core_ret=%d model_ret=%d",
                            step_idx, op, l, o, v, ow, ErrStr(c_obs.err), ErrStr(m_obs.err), c_obs.ret, m_obs.ret);
        }
        prev_obs = m_obs;
        return true;
    };
    return run_bfs(on_reset, on_step);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    std::unique_ptr<Stack> stack;
    ObsState prev_obs;
    auto on_reset = [&](size_t) {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState m_obs = ExtractModel(vs.data());
        PrepareStack(stack, m_obs.base, m_obs.bad);
        if (!(ObserveCore(*stack, 0, Err::None) == m_obs)) std::abort();
        prev_obs = m_obs;
    };
    auto on_step = [&](const char*, size_t step_idx) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        int l = 0, o = 0, v = 0, ow = 0;
        const char* op = DecodeLast(vs[g_v.last], l, o, v, ow);
        Err err{Err::None};
        int ret = ApplyOp(*stack, op, l, o, v, ow, prev_obs, err);
        ObsState c_obs = ObserveCore(*stack, ret, err);
        ObsState m_obs = ExtractModel(vs.data());
        if (!(c_obs == m_obs)) {
            mismatch(true, "coinscache fuzz mismatch step %zu (%s)", step_idx, op);
        }
        prev_obs = m_obs;
        return true;
    };
    return run_fuzz_trace(data, size, MAX_STEPS, true, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
