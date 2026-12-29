#ifndef TOOLS_FUZZ_TLAC_COMMON_H
#define TOOLS_FUZZ_TLAC_COMMON_H

#include "fuzz_rt.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <system_error>
#include <type_traits>
#include <unistd.h>
#include <utility>
#include <vector>

namespace tlac_common {

inline size_t env_size(const char* name, size_t def = 0)
{
    const char* v = std::getenv(name);
    return (v && *v) ? static_cast<size_t>(std::strtoull(v, nullptr, 10)) : def;
}

inline int64_t env_int(const char* name, int64_t def = 0)
{
    const char* v = std::getenv(name);
    return (v && *v) ? static_cast<int64_t>(std::strtoll(v, nullptr, 10)) : def;
}

inline bool env_flag(const char* name, bool def = false)
{
    const char* v = std::getenv(name);
    if (!v || !*v) return def;
    return !(std::strcmp(v, "0") == 0 || std::strcmp(v, "false") == 0 ||
             std::strcmp(v, "FALSE") == 0 || std::strcmp(v, "no") == 0 ||
             std::strcmp(v, "NO") == 0);
}

inline std::string env_str(const char* name, const char* def = "")
{
    const char* v = std::getenv(name);
    return (v && *v) ? std::string(v) : std::string(def ? def : "");
}

inline bool is_bfs_mode()
{
#if defined(TLAC_STANDALONE_MAIN) || defined(TLAC_BFS_MAIN)
    return true;
#else
    const char* m = std::getenv("TLAC_MODE");
    return m && std::strcmp(m, "bfs") == 0;
#endif
}

inline bool is_bfs_shard()
{
    const char* s = std::getenv("TLAC_BFS_SHARD");
    return s && *s;
}

inline void init_model()
{
    tlac_fuzz_set_abort_on_error(is_bfs_mode() ? 0 : 1);
    if (tlac_fuzz_init_model() != TLAC_OK) std::abort();
}

inline int var_index(const char* name)
{
    int idx = tlac_fuzz_var_index(name);
    if (idx < 0) std::abort();
    return idx;
}

inline tlac_v cur_var(int idx) { return tlac_fuzz_cur_var(idx); }

inline int read_cur_vars(tlac_v* out, int cap)
{
    int n = tlac_fuzz_nvars();
    if (n > cap || tlac_fuzz_cur_vars(out, cap) != n) std::abort();
    return n;
}

inline int64_t as_int(tlac_v v) { return tlac_v_int(v); }
inline int as_i32(tlac_v v) { return static_cast<int>(tlac_v_int(v)); }
inline bool as_bool(tlac_v v) { return tlac_v_bool(v) != 0; }
inline std::string as_str(tlac_v v) { return std::string(tlac_v_str(v)); }
inline const char* as_cstr(tlac_v v) { return tlac_v_str(v); }

inline std::string format_val(tlac_v v)
{
    char small[256];
    size_t n = tlac_v_format(v, small, sizeof(small));
    if (n < sizeof(small)) return std::string(small, n);
    std::string out(n + 1, '\0');
    tlac_v_format(v, out.data(), out.size());
    out.resize(n);
    return out;
}

inline bool rec_try_get(tlac_v r, const char* field, tlac_v* out) { return tlac_v_rec_get(r, field, out) != 0; }

inline tlac_v rec_get(tlac_v r, const char* field)
{
    tlac_v out = 0;
    if (!tlac_v_rec_get(r, field, &out)) std::abort();
    return out;
}

inline int64_t rec_int(tlac_v r, const char* field) { return as_int(rec_get(r, field)); }
inline bool rec_bool(tlac_v r, const char* field) { return as_bool(rec_get(r, field)); }
inline std::string rec_str(tlac_v r, const char* field) { return as_str(rec_get(r, field)); }

inline bool fcn_try_get_int(tlac_v f, int64_t key, tlac_v* out) { return tlac_v_fcn_get_int(f, key, out) != 0; }

inline tlac_v fcn_get_int(tlac_v f, int64_t key)
{
    tlac_v out = 0;
    if (!tlac_v_fcn_get_int(f, key, &out)) std::abort();
    return out;
}

inline int64_t fcn_int_at(tlac_v f, int64_t key) { return as_int(fcn_get_int(f, key)); }
inline bool fcn_bool_at(tlac_v f, int64_t key) { return as_bool(fcn_get_int(f, key)); }
inline std::string fcn_str_at(tlac_v f, int64_t key) { return as_str(fcn_get_int(f, key)); }

inline bool fcn_try_get_str(tlac_v f, const char* key, tlac_v* out)
{
    if (!key) return false;
    if (tlac_v_rec_get(f, key, out)) return true;
    size_t n = tlac_v_len(f);
    for (size_t i = 0; i < n; ++i) {
        if (std::strcmp(tlac_v_str(tlac_v_fcn_key(f, i)), key) == 0) {
            if (out) *out = tlac_v_fcn_val(f, i);
            return true;
        }
    }
    return false;
}

inline bool fcn_try_get_str(tlac_v f, const std::string& key, tlac_v* out) { return fcn_try_get_str(f, key.c_str(), out); }

inline tlac_v fcn_get_str(tlac_v f, const char* key)
{
    tlac_v out = 0;
    if (!fcn_try_get_str(f, key, &out)) std::abort();
    return out;
}

inline tlac_v fcn_get_str(tlac_v f, const std::string& key) { return fcn_get_str(f, key.c_str()); }
inline int64_t fcn_str_int(tlac_v f, const char* key) { return as_int(fcn_get_str(f, key)); }
inline bool fcn_str_bool(tlac_v f, const char* key) { return as_bool(fcn_get_str(f, key)); }

inline std::vector<std::string> to_str_vec(tlac_v v)
{
    std::vector<std::string> out;
    size_t n = tlac_v_len(v);
    out.reserve(n);
    if (tlac_v_kind(v) == TLAC_K_FCN) {
        for (size_t i = 1; i <= n; ++i) out.push_back(fcn_str_at(v, static_cast<int64_t>(i)));
    } else {
        for (size_t i = 0; i < n; ++i) out.push_back(as_str(tlac_v_set_elem(v, i)));
    }
    return out;
}

inline std::set<std::string> to_str_set(tlac_v v)
{
    std::set<std::string> out;
    size_t n = tlac_v_len(v);
    if (tlac_v_kind(v) == TLAC_K_FCN) {
        for (size_t i = 1; i <= n; ++i) out.insert(fcn_str_at(v, static_cast<int64_t>(i)));
    } else {
        for (size_t i = 0; i < n; ++i) out.insert(as_str(tlac_v_set_elem(v, i)));
    }
    return out;
}

inline std::vector<int64_t> to_int_vec(tlac_v v)
{
    std::vector<int64_t> out;
    size_t n = tlac_v_len(v);
    out.reserve(n);
    if (tlac_v_kind(v) == TLAC_K_FCN) {
        for (size_t i = 1; i <= n; ++i) out.push_back(fcn_int_at(v, static_cast<int64_t>(i)));
    } else {
        for (size_t i = 0; i < n; ++i) out.push_back(as_int(tlac_v_set_elem(v, i)));
    }
    return out;
}

inline std::set<int64_t> to_int_set(tlac_v v)
{
    std::set<int64_t> out;
    size_t n = tlac_v_len(v);
    if (tlac_v_kind(v) == TLAC_K_FCN) {
        for (size_t i = 1; i <= n; ++i) out.insert(fcn_int_at(v, static_cast<int64_t>(i)));
    } else {
        for (size_t i = 0; i < n; ++i) out.insert(as_int(tlac_v_set_elem(v, i)));
    }
    return out;
}

inline uint32_t to_int_mask32(tlac_v s)
{
    uint32_t mask = 0;
    size_t n = tlac_v_len(s);
    for (size_t i = 0; i < n; ++i) {
        int64_t x = as_int(tlac_v_set_elem(s, i));
        if (x >= 0 && x < 32) mask |= (1u << static_cast<unsigned>(x));
    }
    return mask;
}

inline uint64_t to_int_mask64(tlac_v s)
{
    uint64_t mask = 0;
    size_t n = tlac_v_len(s);
    for (size_t i = 0; i < n; ++i) {
        int64_t x = as_int(tlac_v_set_elem(s, i));
        if (x >= 0 && x < 64) mask |= (1ull << static_cast<unsigned>(x));
    }
    return mask;
}

inline bool set_contains_str(tlac_v s, const char* x)
{
    if (!x) return false;
    size_t n = tlac_v_len(s);
    if (tlac_v_kind(s) == TLAC_K_FCN) {
        for (size_t i = 1; i <= n; ++i) {
            tlac_v el = 0;
            if (tlac_v_fcn_get_int(s, static_cast<int64_t>(i), &el) && std::strcmp(tlac_v_str(el), x) == 0) return true;
        }
        return false;
    }
    for (size_t i = 0; i < n; ++i) {
        if (std::strcmp(tlac_v_str(tlac_v_set_elem(s, i)), x) == 0) return true;
    }
    return false;
}

inline bool set_contains_str(tlac_v s, const std::string& x) { return set_contains_str(s, x.c_str()); }

inline bool set_contains_int(tlac_v s, int64_t x)
{
    size_t n = tlac_v_len(s);
    if (tlac_v_kind(s) == TLAC_K_FCN) {
        for (size_t i = 1; i <= n; ++i) {
            tlac_v el = 0;
            if (tlac_v_fcn_get_int(s, static_cast<int64_t>(i), &el) && tlac_v_int(el) == x) return true;
        }
        return false;
    }
    for (size_t i = 0; i < n; ++i) {
        if (tlac_v_int(tlac_v_set_elem(s, i)) == x) return true;
    }
    return false;
}

inline std::map<std::string, int64_t> to_str_int_map(tlac_v f)
{
    std::map<std::string, int64_t> out;
    for (size_t i = 0, n = tlac_v_len(f); i < n; ++i) {
        std::string k = as_str(tlac_v_fcn_key(f, i));
        out.emplace(std::move(k), as_int(tlac_v_fcn_val(f, i)));
    }
    return out;
}

inline std::map<std::string, bool> to_str_bool_map(tlac_v f)
{
    std::map<std::string, bool> out;
    for (size_t i = 0, n = tlac_v_len(f); i < n; ++i) {
        std::string k = as_str(tlac_v_fcn_key(f, i));
        out.emplace(std::move(k), as_bool(tlac_v_fcn_val(f, i)));
    }
    return out;
}

inline std::map<std::string, std::string> to_str_str_map(tlac_v f)
{
    std::map<std::string, std::string> out;
    for (size_t i = 0, n = tlac_v_len(f); i < n; ++i) {
        std::string k = as_str(tlac_v_fcn_key(f, i));
        std::string v = as_str(tlac_v_fcn_val(f, i));
        out.emplace(std::move(k), std::move(v));
    }
    return out;
}

inline std::map<std::string, std::set<std::string>> to_str_strset_map(tlac_v f)
{
    std::map<std::string, std::set<std::string>> out;
    for (size_t i = 0, n = tlac_v_len(f); i < n; ++i) {
        std::string k = as_str(tlac_v_fcn_key(f, i));
        out.emplace(std::move(k), to_str_set(tlac_v_fcn_val(f, i)));
    }
    return out;
}

inline bool mismatch(bool abort_on_mismatch, const char* fmt, ...) __attribute__((format(printf, 2, 3)));
inline bool mismatch(bool abort_on_mismatch, const char* fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    std::vfprintf(stderr, fmt, ap);
    va_end(ap);
    size_t n = fmt ? std::strlen(fmt) : 0;
    if (n == 0 || fmt[n - 1] != '\n') std::fputc('\n', stderr);
    std::fflush(stderr);
    if (abort_on_mismatch) std::abort();
    return false;
}

struct PidTmpGuard {
    std::string base_dir;
    std::string dir;
    pid_t owner_pid{0};

    PidTmpGuard() = default;
    PidTmpGuard(const PidTmpGuard&) = delete;
    PidTmpGuard& operator=(const PidTmpGuard&) = delete;

    const std::string& ensure(const char* prefix)
    {
        pid_t cur = ::getpid();
        if (!dir.empty() && owner_pid == cur) return dir;
        if (!dir.empty() && owner_pid != cur) {
            base_dir = dir;
        } else if (base_dir.empty()) {
            const char* base = std::getenv("TMPDIR");
            base_dir = (base && *base) ? std::string(base) : std::string("/tmp");
        }
        std::filesystem::path p = std::filesystem::path(base_dir) /
            (std::string(prefix ? prefix : "tlac") + "_" + std::to_string(static_cast<long>(cur)));
        std::error_code ec;
        std::filesystem::create_directories(p, ec);
        dir = p.string();
        owner_pid = cur;
        ::setenv("TMPDIR", dir.c_str(), 1);
        return dir;
    }

    void cleanup()
    {
        if (!dir.empty() && owner_pid == ::getpid()) {
            std::error_code ec;
            std::filesystem::remove_all(dir, ec);
            dir.clear();
            owner_pid = 0;
        }
    }

    ~PidTmpGuard() { cleanup(); }
};

inline PidTmpGuard& global_tmp()
{
    static PidTmpGuard g;
    return g;
}

inline void cleanup_pid_tmp() { global_tmp().cleanup(); }

inline const std::string& init_pid_tmp(const char* prefix)
{
    static bool registered = false;
    const std::string& d = global_tmp().ensure(prefix);
    if (!registered) {
        registered = true;
        std::atexit(cleanup_pid_tmp);
    }
    return d;
}

struct BfsTmpScope {
    bool created{false};
    bool had_prev{false};
    std::string prev_tmp;

    BfsTmpScope()
    {
        const char* sh = std::getenv("TLAC_BFS_SHARD");
        if (sh && *sh) return;
        if (global_tmp().dir.empty() || global_tmp().owner_pid != ::getpid()) {
            const char* cur_tmp = std::getenv("TMPDIR");
            if (cur_tmp) {
                had_prev = true;
                prev_tmp = cur_tmp;
            }
            init_pid_tmp("tlac_bfs");
            created = true;
        }
    }

    ~BfsTmpScope()
    {
        if (created) {
            cleanup_pid_tmp();
            if (had_prev) {
                ::setenv("TMPDIR", prev_tmp.c_str(), 1);
            } else {
                ::unsetenv("TMPDIR");
            }
        }
    }
};

struct BfsStats {
    size_t compared{0};
    size_t mismatches{0};
    size_t max_mismatches{1};

    void init_from_env(size_t default_max_mismatches = 1)
    {
        max_mismatches = env_size("TLAC_BFS_MAX_MISMATCHES", default_max_mismatches);
    }

    int on_mismatch()
    {
        ++mismatches;
        return (mismatches >= max_mismatches) ? TLAC_BFS_CB_STOP : TLAC_BFS_CB_SKIP;
    }

    int record_check(bool ok)
    {
        ++compared;
        return ok ? TLAC_BFS_CB_OK : on_mismatch();
    }

    size_t save(void** buf) const
    {
        auto* out = static_cast<size_t*>(std::malloc(2 * sizeof(size_t)));
        if (!out) std::abort();
        out[0] = compared;
        out[1] = mismatches;
        *buf = out;
        return 2 * sizeof(size_t);
    }

    int merge(const void* buf, size_t len)
    {
        if (len != 2 * sizeof(size_t)) return -1;
        size_t vals[2];
        std::memcpy(vals, buf, sizeof(vals));
        compared += vals[0];
        mismatches += vals[1];
        return 0;
    }

    static size_t save_cb(void* ud, void** buf) { return static_cast<BfsStats*>(ud)->save(buf); }
    static int merge_cb(void* ud, const void* buf, size_t len) { return static_cast<BfsStats*>(ud)->merge(buf, len); }
};

inline void parse_bfs_opts_from_env(tlac_bfs_opts& opts)
{
    opts.max_states = env_size("TLAC_BFS_MAX_STATES", 0);
    opts.max_depth = env_size("TLAC_BFS_MAX_DEPTH", 0);
    opts.max_edges = env_size("TLAC_BFS_MAX_EDGES", 0);
    opts.cover_all_edges = env_flag("TLAC_BFS_ALL_EDGES", false) ? TLAC_BFS_ALL_EDGES : TLAC_BFS_MIN_EDGE_COVER;
}

inline int print_bfs_summary(const tlac_bfs_stats& st, size_t compared, size_t mismatches, int rc, double secs)
{
    std::printf("tlac-bfs-link: states=%zu edges=%zu behaviours=%zu skipped=%zu compared=%zu mismatches=%zu depth=%zu truncated=%d rc=%d time=%.3fs\n",
                st.states, st.edges, st.behaviours, st.skipped_behaviours,
                compared, mismatches, st.max_depth_reached,
                st.truncated, rc, secs);
    if (env_flag("TLAC_STATS", false)) tlac_fuzz_stats_report(stdout);
    std::fflush(stdout);
    bool bounded = env_size("TLAC_BFS_MAX_STATES", 0) > 0
        || env_size("TLAC_BFS_MAX_DEPTH", 0) > 0
        || env_size("TLAC_BFS_MAX_EDGES", 0) > 0;
    bool trunc_ok = (st.truncated == 0) || (bounded && env_flag("TLAC_BFS_ALLOW_TRUNCATED", false));
    bool skip_ok = st.skipped_behaviours <= mismatches;
    if (!trunc_ok) std::printf("tlac-bfs-link: FAIL truncated without TLAC_BFS_ALLOW_TRUNCATED=1\n");
    if (!skip_ok) std::printf("tlac-bfs-link: FAIL %zu skipped behaviours\n", st.skipped_behaviours - mismatches);
    return (rc == TLAC_OK && mismatches == 0 && trunc_ok && skip_ok && st.behaviours > 0 && compared > 0) ? 0 : 1;
}

template <typename Ctx>
inline size_t bfs_stats_save_cb(void* ud, void** buf) { return static_cast<Ctx*>(ud)->save(buf); }

template <typename Ctx>
inline int bfs_stats_merge_cb(void* ud, const void* buf, size_t len) { return static_cast<Ctx*>(ud)->merge(buf, len); }

template <typename Ctx>
inline int run_bfs_ctx(tlac_bfs_reset_fn on_reset,
                       tlac_bfs_step_fn on_step,
                       Ctx& ctx,
                       tlac_bfs_save_fn on_save = bfs_stats_save_cb<Ctx>,
                       tlac_bfs_merge_fn on_merge = bfs_stats_merge_cb<Ctx>,
                       void (*on_done)() = nullptr)
{
    BfsTmpScope tmp_scope;
    ctx.init_from_env();
    tlac_bfs_opts opts{};
    parse_bfs_opts_from_env(opts);
    opts.save = on_save;
    opts.merge = on_merge;
    auto t0 = std::chrono::steady_clock::now();
    tlac_bfs_stats st{};
    int rc = tlac_bfs_replay(&opts, on_reset, on_step, &ctx, &st);
    if (on_done) on_done();
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    return print_bfs_summary(st, ctx.compared, ctx.mismatches, rc, secs);
}

template <typename ResetFn, typename StepFn, typename CleanupFn>
inline int run_bfs(ResetFn&& on_reset, StepFn&& on_step, CleanupFn&& on_cleanup)
{
    BfsTmpScope tmp_scope;
    struct Adapter {
        BfsStats stats;
        std::remove_reference_t<ResetFn>* reset_fn;
        std::remove_reference_t<StepFn>* step_fn;
        std::remove_reference_t<CleanupFn>* cleanup_fn;
    };
    Adapter ad{};
    ad.stats.init_from_env();
    ad.reset_fn = &on_reset;
    ad.step_fn = &on_step;
    ad.cleanup_fn = &on_cleanup;

    auto reset_cb = [](void* ud, size_t init_idx) -> int {
        auto* a = static_cast<Adapter*>(ud);
        return a->stats.record_check((*a->reset_fn)(init_idx));
    };
    auto step_cb = [](void* ud, const char* act, size_t step_idx, size_t) -> int {
        auto* a = static_cast<Adapter*>(ud);
        return a->stats.record_check((*a->step_fn)(act, step_idx));
    };
    auto save_cb = [](void* ud, void** buf) -> size_t {
        auto* a = static_cast<Adapter*>(ud);
        (*a->cleanup_fn)();
        cleanup_pid_tmp();
        return a->stats.save(buf);
    };
    auto merge_cb = [](void* ud, const void* buf, size_t len) -> int {
        auto* a = static_cast<Adapter*>(ud);
        return a->stats.merge(buf, len);
    };

    tlac_bfs_opts opts{};
    parse_bfs_opts_from_env(opts);
    opts.save = save_cb;
    opts.merge = merge_cb;

    auto t0 = std::chrono::steady_clock::now();
    tlac_bfs_stats st{};
    int rc = tlac_bfs_replay(&opts, reset_cb, step_cb, &ad, &st);
    (*ad.cleanup_fn)();
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    return print_bfs_summary(st, ad.stats.compared, ad.stats.mismatches, rc, secs);
}

template <typename ResetFn, typename StepFn>
inline int run_bfs(ResetFn&& on_reset, StepFn&& on_step)
{
    return run_bfs(std::forward<ResetFn>(on_reset), std::forward<StepFn>(on_step), []() {});
}

template <typename ResetFn, typename StepFn, typename ForcedFn, typename ChooseFn>
inline int run_fuzz_trace(const uint8_t* data, size_t size, size_t max_steps,
                          bool pick_init, ResetFn&& on_reset, StepFn&& on_step,
                          ForcedFn&& is_forced, ChooseFn&& on_choose)
{
    size_t off = 0;
    uint64_t init_pick = 0;
    if (pick_init) {
        size_t n_init = tlac_fuzz_init_count();
        if (size > 0 && n_init > 0) {
            init_pick = data[0] % n_init;
            off = 1;
        }
    }
    if (tlac_fuzz_reset(init_pick) != TLAC_OK) std::abort();
    on_reset(static_cast<size_t>(init_pick));
    size_t avail = size > off ? (size - off) : 0;
    size_t steps = avail < max_steps ? avail : max_steps;
    size_t used = 0;
    for (size_t step = 0;; ++step) {
        const bool forced = is_forced();
        if (!forced && used == steps) break;
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        size_t n_succ = tlac_fuzz_next_count();
        if (n_succ == 0) break;
        size_t pick = forced ? on_choose(n_succ) : data[off + used++] % n_succ;
        if (pick >= n_succ) break;
        std::string act = tlac_fuzz_succ_act_name(pick);
        if (tlac_fuzz_select_next(pick) != TLAC_OK) std::abort();
        if (!on_step(act.c_str(), step + 1)) break;
    }
    return 0;
}

template <typename ResetFn, typename StepFn>
inline int run_fuzz_trace(const uint8_t* data, size_t size, size_t max_steps,
                          bool pick_init, ResetFn&& on_reset, StepFn&& on_step)
{
    return run_fuzz_trace(data, size, max_steps, pick_init, std::forward<ResetFn>(on_reset), std::forward<StepFn>(on_step),
                          []() { return false; }, [](size_t) { return size_t{0}; });
}

}

#if defined(TLAC_STANDALONE_MAIN) || defined(TLAC_BFS_MAIN)
#define TLAC_DEFINE_ENTRYPOINTS(INIT_FN, BFS_FN, FUZZ_FN) \
    int main()                                            \
    {                                                     \
        tlac_common::BfsTmpScope _tlac_tmp_scope;         \
        INIT_FN();                                        \
        return BFS_FN();                                  \
    }
#else
#define TLAC_DEFINE_ENTRYPOINTS(INIT_FN, BFS_FN, FUZZ_FN)                   \
    extern "C" int LLVMFuzzerInitialize(int*, char***)                      \
    {                                                                       \
        const char* _tlac_sh = std::getenv("TLAC_BFS_SHARD");               \
        if (!_tlac_sh || !*_tlac_sh) {                                      \
            (void)tlac_common::init_pid_tmp("tlac_fuzz");                   \
        }                                                                   \
        INIT_FN();                                                          \
        if (tlac_common::is_bfs_mode()) std::exit(BFS_FN());                \
        return 0;                                                           \
    }                                                                       \
    extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) \
    {                                                                       \
        INIT_FN();                                                          \
        return FUZZ_FN(data, size);                                         \
    }
#endif

#endif
