#include "../../../tools/fuzz_tlac_common.h"

#include <arpa/inet.h>
#include <array>
#include <memory>

#include <addrdb.h>
#include <netaddress.h>
#include <sync.h>
#include <util/fs.h>
#include <util/time.h>
#include <util/translation.h>

#define private public
#include <common/bloom.h>
#include <banman.h>
#undef private

const TranslateFn G_TRANSLATION_FUN{nullptr};

#ifndef BANMAN_N
#define BANMAN_N 2
#endif
#ifndef BANMAN_HAS_SUBNET
#define BANMAN_HAS_SUBNET 1
#endif
#ifndef BANMAN_DEFAULT_BAN
#define BANMAN_DEFAULT_BAN 2
#endif
#ifndef BANMAN_GEN_CAP
#define BANMAN_GEN_CAP 0
#endif

namespace {

using namespace tlac_common;

constexpr int64_t BASE_TIME = 1700000000;
constexpr int64_t TICK_SEC = 3600;
constexpr int CFG_N = BANMAN_N;
constexpr int CFG_HAS_SUBNET = BANMAN_HAS_SUBNET;
constexpr int CFG_M = CFG_N + CFG_HAS_SUBNET;
constexpr int CFG_DEFAULT_BAN = BANMAN_DEFAULT_BAN;
constexpr int CFG_GEN_CAP = BANMAN_GEN_CAP;
constexpr int CFG_DISC_CHUNK = (CFG_GEN_CAP == 0) ? 1 : (25000 / CFG_GEN_CAP);
constexpr size_t MAX_STEPS = 48;

struct VarIdx {
    int now = -1;
    int banned = -1;
    int disk = -1;
    int dirty = -1;
    int gen = -1;
    int genCnt = -1;
    int discGen = -1;
    int bannedSub = -1;
    int bannedAddr = -1;
};

struct ActionExtra {
    bool check_unban = false;
    bool unban_ok = false;
    bool prev_had_ban = false;
    bool check_getbanned = false;
    banmap_t getbanned_map;
};

struct HarnessState {
    std::unique_ptr<BanMan> bm;
    int tick = 1;
    std::array<int, CFG_M> prev_banned{};
};

fs::path g_ban_file;
fs::path g_ban_json;
pid_t g_ban_pid = 0;
std::vector<CNetAddr> g_addrs;
std::vector<CSubNet> g_subnets;
VarIdx g_v;
bool g_initialized = false;

void ensure_worker_tmp()
{
    pid_t cur = ::getpid();
    if (g_ban_pid == cur && !g_ban_file.empty()) return;
    const std::string& tmp = init_pid_tmp("banman_tlac");
    g_ban_file = fs::PathFromString(tmp) / fs::PathFromString("banlist");
    g_ban_json = fs::PathFromString(g_ban_file.utf8string() + ".json");
    g_ban_pid = cur;
}

CNetAddr make_ipv4(uint8_t last)
{
    in_addr ia{};
    ia.s_addr = htonl((10u << 24) | static_cast<uint32_t>(last));
    return CNetAddr(ia);
}

int to_tick(int64_t t)
{
    if (t <= 0) return 0;
    return static_cast<int>((t - BASE_TIME) / TICK_SEC);
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    g_addrs.clear();
    g_subnets.clear();
    for (int i = 1; i <= CFG_N; ++i) {
        CNetAddr a = make_ipv4(static_cast<uint8_t>(i));
        g_addrs.push_back(a);
        g_subnets.emplace_back(a);
    }
    if (CFG_HAS_SUBNET) {
        g_subnets.emplace_back(make_ipv4(0), 24);
    }
    init_model();
    g_v.now = var_index("now");
    g_v.banned = var_index("banned");
    g_v.disk = var_index("disk");
    g_v.dirty = var_index("dirty");
    g_v.gen = var_index("gen");
    g_v.genCnt = var_index("genCnt");
    g_v.discGen = var_index("discGen");
    g_v.bannedSub = var_index("bannedSub");
    g_v.bannedAddr = var_index("bannedAddr");
}

void reset_core(HarnessState& st)
{
    ensure_worker_tmp();
    st.bm.reset();
    std::error_code ec;
    fs::remove(g_ban_file, ec);
    fs::remove(g_ban_json, ec);
    st.tick = 1;
    st.prev_banned.fill(0);
    SetMockTime(std::chrono::seconds{BASE_TIME + st.tick * TICK_SEC});
    st.bm = std::make_unique<BanMan>(g_ban_file, nullptr, CFG_DEFAULT_BAN * TICK_SEC);
}

bool apply_action(HarnessState& st, const char* act, ActionExtra& extra)
{
    extra = ActionExtra{};
    if (std::strcmp(act, "Tick") == 0) {
        ++st.tick;
        SetMockTime(std::chrono::seconds{BASE_TIME + st.tick * TICK_SEC});
        return true;
    }
    if (std::strcmp(act, "ClearBanned") == 0) {
        st.bm->ClearBanned();
        return true;
    }
    if (std::strcmp(act, "GetBanned") == 0) {
        extra.check_getbanned = true;
        st.bm->GetBanned(extra.getbanned_map);
        return true;
    }
    if (std::strcmp(act, "DumpBanlist") == 0) {
        st.bm->DumpBanlist();
        return true;
    }
    if (std::strcmp(act, "Reload") == 0) {
        st.bm.reset();
        st.bm = std::make_unique<BanMan>(g_ban_file, nullptr, CFG_DEFAULT_BAN * TICK_SEC);
        return true;
    }
    if (std::strcmp(act, "ReloadAfterTick") == 0) {
        st.bm.reset();
        ++st.tick;
        SetMockTime(std::chrono::seconds{BASE_TIME + st.tick * TICK_SEC});
        st.bm = std::make_unique<BanMan>(g_ban_file, nullptr, CFG_DEFAULT_BAN * TICK_SEC);
        return true;
    }
    if (std::strncmp(act, "BanDefault_", 11) == 0) {
        int s = std::atoi(act + 11);
        if (s <= CFG_N) st.bm->Ban(g_addrs[s - 1], 0, false);
        else st.bm->Ban(g_subnets[s - 1], 0, false);
        return true;
    }
    if (std::strncmp(act, "BanRel_", 7) == 0) {
        int s = 0, off = 0;
        if (std::sscanf(act + 7, "%d_%d", &s, &off) != 2) return false;
        int64_t b_off = off * TICK_SEC;
        if (s <= CFG_N) st.bm->Ban(g_addrs[s - 1], b_off, false);
        else st.bm->Ban(g_subnets[s - 1], b_off, false);
        return true;
    }
    if (std::strncmp(act, "BanAbs_", 7) == 0) {
        int s = 0, off = 0;
        if (std::sscanf(act + 7, "%d_%d", &s, &off) != 2) return false;
        int64_t b_off = BASE_TIME + off * TICK_SEC;
        if (s <= CFG_N) st.bm->Ban(g_addrs[s - 1], b_off, true);
        else st.bm->Ban(g_subnets[s - 1], b_off, true);
        return true;
    }
    if (std::strncmp(act, "UnbanSub_", 9) == 0) {
        int s = std::atoi(act + 9);
        extra.check_unban = true;
        extra.prev_had_ban = (st.prev_banned[s - 1] > 0);
        extra.unban_ok = (s <= CFG_N) ? st.bm->Unban(g_addrs[s - 1]) : st.bm->Unban(g_subnets[s - 1]);
        return true;
    }
    if (std::strncmp(act, "Discourage_", 11) == 0) {
        int a = std::atoi(act + 11);
        for (int i = 0; i < CFG_DISC_CHUNK; ++i) {
            st.bm->Discourage(g_addrs[a - 1]);
        }
        return true;
    }
    return false;
}

bool check_refinement(HarnessState& st, const ActionExtra& extra, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    banmap_t disk_map;
    CBanDB db(g_ban_file);
    bool db_ok = db.Read(disk_map);
    if (!db_ok) {
        return mismatch(abort_on_mismatch, "step %zu (%s): CBanDB::Read failed", step, act);
    }

    bool c_dirty = false;
    int c_gen = 0;
    int c_gen_cnt = 0;
    std::array<int, CFG_M> c_banned{};
    {
        LOCK(st.bm->m_banned_mutex);
        c_dirty = st.bm->m_is_dirty;
        c_gen = st.bm->m_discouraged.nGeneration;
        c_gen_cnt = CFG_GEN_CAP > 0 ? st.bm->m_discouraged.nEntriesThisGeneration / CFG_DISC_CHUNK : 0;
        for (int s = 0; s < CFG_M; ++s) {
            auto it = st.bm->m_banned.find(g_subnets[s]);
            c_banned[s] = (it != st.bm->m_banned.end()) ? to_tick(it->second.nBanUntil) : 0;
        }
    }

    int c_now = to_tick(GetTime());
    int m_now = as_i32(vs[g_v.now]);
    bool m_dirty = as_bool(vs[g_v.dirty]);
    int m_gen = as_i32(vs[g_v.gen]);
    int m_gen_cnt = as_i32(vs[g_v.genCnt]);

    if (m_now != c_now || m_dirty != c_dirty || m_gen != c_gen || m_gen_cnt != c_gen_cnt) {
        return mismatch(abort_on_mismatch, "step %zu (%s): scalar mismatch model=(now=%d dirty=%d gen=%d cnt=%d) core=(now=%d dirty=%d gen=%d cnt=%d)",
                        step, act, m_now, (int)m_dirty, m_gen, m_gen_cnt, c_now, (int)c_dirty, c_gen, c_gen_cnt);
    }

    size_t m_active_cnt = 0;
    for (int s = 0; s < CFG_M; ++s) {
        int m_ban = static_cast<int>(fcn_int_at(vs[g_v.banned], s + 1));
        int m_disk = static_cast<int>(fcn_int_at(vs[g_v.disk], s + 1));
        bool m_bsub = fcn_bool_at(vs[g_v.bannedSub], s + 1);
        auto dit = disk_map.find(g_subnets[s]);
        int c_disk = (dit != disk_map.end()) ? to_tick(dit->second.nBanUntil) : 0;
        bool c_bsub = st.bm->IsBanned(g_subnets[s]);
        if (m_ban > 0) ++m_active_cnt;
        if (m_ban != c_banned[s] || m_disk != c_disk || m_bsub != c_bsub) {
            return mismatch(abort_on_mismatch, "step %zu (%s): sub %d mismatch model=(ban=%d disk=%d isb=%d) core=(ban=%d disk=%d isb=%d)",
                            step, act, s + 1, m_ban, m_disk, (int)m_bsub, c_banned[s], c_disk, (int)c_bsub);
        }
        st.prev_banned[s] = m_ban;
    }

    for (int a = 0; a < CFG_N; ++a) {
        bool m_baddr = fcn_bool_at(vs[g_v.bannedAddr], a + 1);
        bool m_disc = fcn_int_at(vs[g_v.discGen], a + 1) != 0;
        bool c_baddr = st.bm->IsBanned(g_addrs[a]);
        bool c_disc = st.bm->IsDiscouraged(g_addrs[a]);
        if (m_baddr != c_baddr || m_disc != c_disc) {
            return mismatch(abort_on_mismatch, "step %zu (%s): addr %d mismatch model=(isb=%d disc=%d) core=(isb=%d disc=%d)",
                            step, act, a + 1, (int)m_baddr, (int)m_disc, (int)c_baddr, (int)c_disc);
        }
    }

    if (extra.check_unban && extra.unban_ok != extra.prev_had_ban) {
        return mismatch(abort_on_mismatch, "step %zu (%s): Unban return mismatch expected=%d got=%d",
                        step, act, (int)extra.prev_had_ban, (int)extra.unban_ok);
    }

    if (extra.check_getbanned) {
        if (extra.getbanned_map.size() != m_active_cnt) {
            return mismatch(abort_on_mismatch, "step %zu (%s): GetBanned size mismatch model=%zu core=%zu",
                            step, act, m_active_cnt, extra.getbanned_map.size());
        }
        for (int s = 0; s < CFG_M; ++s) {
            auto git = extra.getbanned_map.find(g_subnets[s]);
            int c_gban = (git != extra.getbanned_map.end()) ? to_tick(git->second.nBanUntil) : 0;
            if (c_gban != st.prev_banned[s]) {
                return mismatch(abort_on_mismatch, "step %zu (%s): GetBanned sub %d mismatch model=%d core=%d",
                                step, act, s + 1, st.prev_banned[s], c_gban);
            }
        }
    }
    return true;
}

int run_bfs_mode()
{
    HarnessState st;
    auto on_reset = [&](size_t) -> bool {
        reset_core(st);
        ActionExtra extra{};
        return check_refinement(st, extra, 0, "Init", false);
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        ActionExtra extra{};
        if (!apply_action(st, act, extra)) {
            return mismatch(false, "unknown action: %s", act);
        }
        return check_refinement(st, extra, step_idx, act, false);
    };
    auto on_cleanup = [&]() {
        st.bm.reset();
        cleanup_pid_tmp();
    };
    return run_bfs(on_reset, on_step, on_cleanup);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    HarnessState st;
    auto on_reset = [&](size_t) {
        reset_core(st);
        ActionExtra extra{};
        check_refinement(st, extra, 0, "Init", true);
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        ActionExtra extra{};
        if (!apply_action(st, act, extra)) {
            mismatch(true, "unknown action: %s", act);
        }
        check_refinement(st, extra, step_idx, act, true);
        return true;
    };
    return run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
