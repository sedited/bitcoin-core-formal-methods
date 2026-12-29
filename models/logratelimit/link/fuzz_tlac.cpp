#include "../../../tools/fuzz_tlac_common.h"
#include "lr_cfg.h"

#include <util/translation.h>

#define private public
#include <logging.h>
#include <scheduler.h>
#undef private

#include <algorithm>
#include <array>
#include <cstdio>
#include <fstream>
#include <functional>
#include <future>
#include <memory>
#include <sstream>
#include <thread>
#include <unistd.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

void site1(const std::string& m) { LogInfo("%s", m); }
void site2(const std::string& m) { LogInfo("%s", m); }
void site3(const std::string& m) { LogInfo("%s", m); }

namespace {

constexpr size_t MAX_STEPS = 48;
constexpr auto TICK = std::chrono::seconds{60};

struct VarIdx {
    int now{-1};
    int windowStart{-1};
    int avail{-1};
    int dropped{-1};
    int suppActive{-1};
    int out{-1};
};

struct Line {
    std::string k;
    int64_t s{0};
    int64_t n{0};
    int64_t w{0};
    bool star{false};
    bool operator==(const Line&) const = default;
};

struct ModelObs {
    int64_t now{0};
    int64_t window_start{0};
    bool supp_active{false};
    std::array<uint64_t, LR_NUM_SITES> avail{};
    std::array<uint64_t, LR_NUM_SITES> dropped{};
    std::vector<Line> out;
};

VarIdx g_v;
bool g_initialized = false;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    tlac_common::init_model();
    g_v.now = tlac_common::var_index("now");
    g_v.windowStart = tlac_common::var_index("windowStart");
    g_v.avail = tlac_common::var_index("avail");
    g_v.dropped = tlac_common::var_index("dropped");
    g_v.suppActive = tlac_common::var_index("suppActive");
    g_v.out = tlac_common::var_index("out");
}

ModelObs read_model_obs()
{
    ModelObs m;
    m.now = tlac_common::as_int(tlac_common::cur_var(g_v.now));
    m.window_start = tlac_common::as_int(tlac_common::cur_var(g_v.windowStart));
    m.supp_active = tlac_common::as_bool(tlac_common::cur_var(g_v.suppActive));
    tlac_v va = tlac_common::cur_var(g_v.avail);
    tlac_v vd = tlac_common::cur_var(g_v.dropped);
    for (int i = 0; i < LR_NUM_SITES; ++i) {
        m.avail[i] = static_cast<uint64_t>(tlac_common::fcn_int_at(va, i + 1));
        m.dropped[i] = static_cast<uint64_t>(tlac_common::fcn_int_at(vd, i + 1));
    }
    tlac_v vo = tlac_common::cur_var(g_v.out);
    size_t n = tlac_v_len(vo);
    for (size_t i = 1; i <= n; ++i) {
        tlac_v r = tlac_common::fcn_get_int(vo, static_cast<int64_t>(i));
        m.out.push_back(Line{tlac_common::rec_str(r, "k"), tlac_common::rec_int(r, "s"),
                             tlac_common::rec_int(r, "n"), tlac_common::rec_int(r, "w"),
                             tlac_common::rec_bool(r, "star")});
    }
    return m;
}

int64_t site_of(const std::string& line)
{
    for (int i = 1; i <= 3; ++i) {
        if (line.find("(site" + std::to_string(i) + ")") != std::string::npos) return i;
    }
    return 0;
}

int64_t secs_to_ticks(long long secs)
{
    if (secs <= 0 || secs % TICK.count() != 0) return -1;
    return secs / TICK.count();
}

Line parse_line(std::string line)
{
    Line l;
    if (line.rfind("[*] ", 0) == 0) {
        l.star = true;
        line.erase(0, 4);
    }
    const std::string warn{"[warning] "};
    if (line.rfind(warn + "Excessive logging detected from ", 0) == 0) {
        l.k = "warn";
        l.s = site_of(line);
        long long mx = -1, secs = -1;
        auto p = line.find("): >");
        if (p != std::string::npos) std::sscanf(line.c_str() + p, "): >%lld bytes logged during the last time window of %llds.", &mx, &secs);
        l.n = mx;
        l.w = secs_to_ticks(secs);
        return l;
    }
    if (line.rfind(warn + "Restarting logging from ", 0) == 0) {
        l.k = "restart";
        l.s = site_of(line);
        long long d = -1, secs = -1;
        auto p = line.find("): ");
        if (p != std::string::npos) std::sscanf(line.c_str() + p, "): %lld bytes were dropped during the last %llds.", &d, &secs);
        l.n = d;
        l.w = secs_to_ticks(secs);
        return l;
    }
    l.k = "msg";
    l.n = static_cast<int64_t>(line.size()) + 1;
    l.s = 0;
    if (!line.empty() && line.find_first_not_of(line[0]) == std::string::npos && line[0] >= 'a' && line[0] < 'a' + LR_NUM_SITES) {
        l.s = line[0] - 'a' + 1;
    }
    return l;
}

std::string fmt_lines(const std::vector<Line>& v)
{
    std::string s;
    for (const auto& l : v) {
        s += strprintf("<%s s=%lld n=%lld w=%lld star=%d>", l.k, (long long)l.s, (long long)l.n, (long long)l.w, (int)l.star);
    }
    return s;
}

struct Session {
    std::unique_ptr<CScheduler> sched;
    std::shared_ptr<BCLog::LogRateLimiter> limiter;
    fs::path log_path;
    size_t offset{0};
    std::vector<Line> last_out;

    ~Session() { stop_sched(); }

    void stop_sched()
    {
        LogInstance().SetRateLimiting(nullptr);
        limiter.reset();
        if (sched) {
            sched->stop();
            if (sched->m_service_thread.joinable()) sched->m_service_thread.join();
            sched.reset();
        }
    }

    void reset()
    {
        stop_sched();
        BCLog::Logger& lg = LogInstance();
        lg.DisconnectTestLogger();
        log_path = fs::PathFromString(tlac_common::init_pid_tmp("logratelimit")) / "debug.log";
        std::remove(fs::PathToString(log_path).c_str());
        lg.m_file_path = log_path;
        lg.m_print_to_file = true;
        lg.m_print_to_console = false;
        lg.m_log_timestamps = false;
        lg.m_log_time_micros = false;
        lg.m_log_threadnames = false;
        lg.m_log_sourcelocations = false;
        lg.m_always_print_category_level = false;
        if (!lg.StartLogging()) std::abort();
        offset = read_all().size();
        last_out.clear();
        sched = std::make_unique<CScheduler>();
        sched->m_service_thread = std::thread([s = sched.get()] { s->serviceQueue(); });
        CScheduler* sp = sched.get();
        limiter = BCLog::LogRateLimiter::Create(
            [sp](auto func, auto window) { sp->scheduleEvery(std::move(func), window); },
            LR_MAX_BYTES, std::chrono::seconds{LR_WIN_TICKS * TICK.count()});
        lg.SetRateLimiting(limiter);
    }

    std::string read_all() const
    {
        std::ifstream f(fs::PathToString(log_path), std::ios::binary);
        std::stringstream ss;
        ss << f.rdbuf();
        return ss.str();
    }

    void collect()
    {
        std::string all = read_all();
        std::string chunk = all.size() > offset ? all.substr(offset) : std::string{};
        offset = all.size();
        last_out.clear();
        size_t p = 0;
        while (p < chunk.size()) {
            size_t e = chunk.find('\n', p);
            if (e == std::string::npos) {
                last_out.push_back(Line{"partial", 0, static_cast<int64_t>(chunk.size() - p), 0, false});
                break;
            }
            last_out.push_back(parse_line(chunk.substr(p, e - p)));
            p = e + 1;
        }
        std::stable_sort(last_out.begin(), last_out.end(), [](const Line& a, const Line& b) {
            return a.k == "restart" && b.k == "restart" && a.s < b.s;
        });
    }

    void drain_due()
    {
        std::promise<void> done;
        auto fut = done.get_future();
        sched->schedule([&done] { done.set_value(); }, std::chrono::steady_clock::now());
        fut.wait();
    }

    int64_t ticks_to_reset() const
    {
        std::chrono::steady_clock::time_point first, last;
        if (sched->getQueueInfo(first, last) == 0) return -1;
        auto rem = first - std::chrono::steady_clock::now();
        if (rem <= std::chrono::steady_clock::duration::zero()) return 0;
        return (rem + TICK - std::chrono::nanoseconds{1}) / TICK;
    }

    bool check_state(const ModelObs& m, bool abort_on_fail) const
    {
        int64_t m_rem = m.window_start + LR_WIN_TICKS - m.now;
        int64_t c_rem = ticks_to_reset();
        bool c_supp = limiter->SuppressionsActive();
        if (c_rem != m_rem || c_supp != m.supp_active) {
            return tlac_common::mismatch(abort_on_fail,
                "top mismatch: ticks_to_reset=%lld/%lld supp=%d/%d",
                (long long)m_rem, (long long)c_rem, (int)m.supp_active, (int)c_supp);
        }
        if (last_out != m.out) {
            return tlac_common::mismatch(abort_on_fail, "log output mismatch: model=%s core=%s",
                fmt_lines(m.out).c_str(), fmt_lines(last_out).c_str());
        }
        STDLOCK(limiter->m_mutex);
        for (int i = 0; i < LR_NUM_SITES; ++i) {
            uint64_t c_avail = LR_MAX_BYTES;
            uint64_t c_dropped = 0;
            for (const auto& [loc, st] : limiter->m_source_locations) {
                if (loc.function_name_short() == "site" + std::to_string(i + 1)) {
                    c_avail = st.m_available_bytes;
                    c_dropped = st.m_dropped_bytes;
                }
            }
            if (c_avail != m.avail[i] || c_dropped != m.dropped[i]) {
                return tlac_common::mismatch(abort_on_fail,
                    "site %d mismatch: avail=%llu/%llu dropped=%llu/%llu",
                    i + 1, (unsigned long long)m.avail[i], (unsigned long long)c_avail,
                    (unsigned long long)m.dropped[i], (unsigned long long)c_dropped);
            }
        }
        return true;
    }

    bool apply(const char* act)
    {
        if (std::strcmp(act, "Tick") == 0) {
            sched->MockForward(TICK);
            drain_due();
            collect();
            return true;
        }
        int site = 0, sz = 0;
        if (std::sscanf(act, "Consume_%d_%d", &site, &sz) == 2 && site >= 1 && site <= LR_NUM_SITES && sz >= 1) {
            std::string msg(static_cast<size_t>(sz - 1), static_cast<char>('a' + site - 1));
            if (site == 1) site1(msg);
            else if (site == 2) site2(msg);
            else site3(msg);
            collect();
            return true;
        }
        return false;
    }
};

int run_bfs_mode()
{
    Session sess;
    return tlac_common::run_bfs(
        [&](size_t) {
            sess.reset();
            return sess.check_state(read_model_obs(), false);
        },
        [&](const char* act, size_t) {
            if (!sess.apply(act)) return tlac_common::mismatch(false, "unknown action: %s", act);
            return sess.check_state(read_model_obs(), false);
        },
        [&]() { sess.stop_sched(); });
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    static Session s;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            s.reset();
            s.check_state(read_model_obs(), true);
        },
        [&](const char* act, size_t) {
            if (!s.apply(act)) tlac_common::mismatch(true, "unknown action: %s", act);
            s.check_state(read_model_obs(), true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
