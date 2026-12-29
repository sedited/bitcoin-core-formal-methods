#include "../../../tools/fuzz_tlac_common.h"

#include <scheduler.h>

#include <atomic>
#include <cmath>
#include <condition_variable>
#include <future>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <thread>

namespace {

constexpr size_t MAX_STEPS = 20;
constexpr bool IS_LINK_SCHED = (SCHEDULER_IS_LINK_SCHED != 0);

int RoundRem(std::chrono::steady_clock::time_point tp, std::chrono::steady_clock::time_point base)
{
    double secs = std::chrono::duration<double>(tp - base).count();
    return static_cast<int>(std::lround(secs / 10.0));
}

bool EnsureServiceThread(CScheduler& sched, bool stopped)
{
    if (stopped) return false;
    if (!sched.m_service_thread.joinable()) {
        auto started_mtx = std::make_shared<std::mutex>();
        auto started_cv = std::make_shared<std::condition_variable>();
        auto started_flag = std::make_shared<bool>(false);
        auto exited_flag = std::make_shared<std::atomic<bool>>(false);
        sched.m_service_thread = std::thread([&sched, started_mtx, started_cv, started_flag, exited_flag] {
            {
                std::lock_guard<std::mutex> g(*started_mtx);
                *started_flag = true;
            }
            started_cv->notify_one();
            sched.serviceQueue();
            exited_flag->store(true, std::memory_order_release);
        });
        {
            std::unique_lock<std::mutex> lk(*started_mtx);
            if (!started_cv->wait_for(lk, std::chrono::seconds{5}, [&] { return *started_flag; })) {
                return false;
            }
        }
        auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds{5};
        while (!sched.AreThreadsServicingQueue()) {
            if (exited_flag->load(std::memory_order_acquire)) return false;
            if (std::chrono::steady_clock::now() >= deadline) return false;
            std::this_thread::sleep_for(std::chrono::microseconds{200});
        }
    }
    return true;
}

bool WaitBarrier(CScheduler& sched, bool stopped)
{
    if (stopped || !sched.m_service_thread.joinable()) return false;
    auto done = std::make_shared<std::promise<void>>();
    auto fut = done->get_future();
    sched.schedule([done] { done->set_value(); },
                   std::chrono::steady_clock::now() + std::chrono::milliseconds{2});
    return fut.wait_for(std::chrono::seconds{5}) == std::future_status::ready;
}

struct TaskItem {
    int tid{0};
    int rem{0};
    std::string kind;
    int period{0};
};

struct PrevSnap {
    int nextTid{1};
    std::vector<TaskItem> taskQ;
};

struct VarIdx {
    int taskQ{-1};
    int started{-1};
    int stopReq{-1};
    int stopWhenEmpty{-1};
    int nextTid{-1};
    int runnerQ{-1};
    int execLog{-1};
    int runnerExecLog{-1};
};

VarIdx g_v;

std::vector<TaskItem> read_task_q()
{
    std::vector<TaskItem> out;
    tlac_v vq = tlac_common::cur_var(g_v.taskQ);
    size_t n = tlac_v_len(vq);
    for (size_t i = 1; i <= n; ++i) {
        tlac_v elem = 0;
        if (!tlac_common::fcn_try_get_int(vq, static_cast<int64_t>(i), &elem)) continue;
        tlac_v ft = 0, fr = 0, fk = 0, fp = 0;
        TaskItem it;
        if (tlac_common::rec_try_get(elem, "tid", &ft)) it.tid = tlac_common::as_i32(ft);
        if (tlac_common::rec_try_get(elem, "rem", &fr)) it.rem = tlac_common::as_i32(fr);
        if (tlac_common::rec_try_get(elem, "kind", &fk)) it.kind = tlac_common::as_str(fk);
        if (tlac_common::rec_try_get(elem, "period", &fp)) it.period = tlac_common::as_i32(fp);
        out.push_back(std::move(it));
    }
    return out;
}

std::vector<int> read_int_seq(int var_idx)
{
    std::vector<int> out;
    for (int64_t x : tlac_common::to_int_vec(tlac_common::cur_var(var_idx))) {
        out.push_back(static_cast<int>(x));
    }
    return out;
}

PrevSnap take_prev()
{
    PrevSnap p;
    p.nextTid = tlac_common::as_i32(tlac_common::cur_var(g_v.nextTid));
    p.taskQ = read_task_q();
    return p;
}

struct Obs {
    size_t qsz{0};
    int f_rem{0};
    int l_rem{0};
    int serv{0};
    size_t rsz{0};
    std::vector<int> exec_log;
    std::vector<int> runner_log;

    bool operator==(const Obs& o) const = default;
};

Obs extract_model_obs()
{
    Obs m;
    auto tq = read_task_q();
    m.qsz = tq.size();
    m.f_rem = m.qsz > 0 ? tq.front().rem : 0;
    m.l_rem = m.qsz > 0 ? tq.back().rem : 0;
    bool started = tlac_common::as_bool(tlac_common::cur_var(g_v.started));
    bool stop_req = tlac_common::as_bool(tlac_common::cur_var(g_v.stopReq));
    bool stop_empty = tlac_common::as_bool(tlac_common::cur_var(g_v.stopWhenEmpty));
    m.serv = (IS_LINK_SCHED && started && !stop_req && !stop_empty) ? 1 : 0;
    m.rsz = tlac_v_len(tlac_common::cur_var(g_v.runnerQ));
    m.exec_log = read_int_seq(g_v.execLog);
    m.runner_log = read_int_seq(g_v.runnerExecLog);
    return m;
}

struct Harness {
    std::unique_ptr<CScheduler> sched;
    std::unique_ptr<SerialTaskRunner> runner;
    std::chrono::steady_clock::time_point base;
    std::mutex log_mtx;
    std::vector<int> exec_log;
    std::vector<int> runner_log;
    int next_tid{1};
    std::atomic<int> next_cid{1};
    bool stopped{false};

    ~Harness()
    {
        Teardown();
    }

    void Teardown()
    {
        if (sched && !stopped && sched->m_service_thread.joinable()) {
            sched->stop();
        }
        runner.reset();
        sched.reset();
    }

    void Reset()
    {
        Teardown();
        sched = std::make_unique<CScheduler>();
        if (!IS_LINK_SCHED) {
            runner = std::make_unique<SerialTaskRunner>(*sched);
        }
        base = std::chrono::steady_clock::now();
        {
            std::lock_guard<std::mutex> g(log_mtx);
            exec_log.clear();
            runner_log.clear();
        }
        next_tid = 1;
        next_cid.store(1);
        stopped = false;
    }

    Obs Observe()
    {
        std::chrono::steady_clock::time_point first{}, last{};
        size_t qsz = sched->getQueueInfo(first, last);
        Obs o;
        o.qsz = qsz;
        o.f_rem = qsz > 0 ? RoundRem(first, base) : 0;
        o.l_rem = qsz > 0 ? RoundRem(last, base) : 0;
        o.serv = sched->AreThreadsServicingQueue() ? 1 : 0;
        o.rsz = runner ? runner->size() : 0;
        std::lock_guard<std::mutex> g(log_mtx);
        o.exec_log = exec_log;
        o.runner_log = runner_log;
        return o;
    }

    bool ApplyAction(const char* act, const PrevSnap& prev)
    {
        if (std::strcmp(act, "ScheduleOnce") == 0) {
            int d = 0;
            auto cur_q = read_task_q();
            for (const auto& it : cur_q) {
                if (it.tid == prev.nextTid) {
                    d = it.rem;
                    break;
                }
            }
            int tid = next_tid++;
            auto fn = [this, tid] {
                std::lock_guard<std::mutex> g(log_mtx);
                exec_log.push_back(tid);
            };
            if (d == 0) {
                sched->scheduleFromNow(fn, std::chrono::milliseconds{0});
            } else {
                sched->schedule(fn, base + std::chrono::seconds{d * 10});
            }
            if (sched->m_service_thread.joinable() && d == 0) {
                if (!WaitBarrier(*sched, stopped)) return false;
            }
        } else if (std::strcmp(act, "ScheduleEvery") == 0) {
            int d = 1;
            auto cur_q = read_task_q();
            for (const auto& it : cur_q) {
                if (it.tid == prev.nextTid) {
                    d = it.period;
                    break;
                }
            }
            int tid = next_tid++;
            sched->scheduleEvery(
                [this, tid] {
                    std::lock_guard<std::mutex> g(log_mtx);
                    exec_log.push_back(tid);
                },
                std::chrono::seconds{d * 10});
        } else if (std::strcmp(act, "MockForward") == 0) {
            std::map<int, TaskItem> u_by_id;
            for (const auto& it : prev.taskQ) u_by_id[it.tid] = it;
            auto cur_q = read_task_q();
            int delta = -1;
            for (const auto& it : cur_q) {
                auto f = u_by_id.find(it.tid);
                if (f != u_by_id.end() && it.kind == "once") {
                    delta = std::abs(f->second.rem - it.rem);
                    break;
                }
            }
            if (delta < 0) {
                for (const auto& it : cur_q) {
                    auto f = u_by_id.find(it.tid);
                    if (f != u_by_id.end() && it.rem != f->second.rem) {
                        delta = std::abs(f->second.rem - it.rem);
                        break;
                    }
                }
            }
            if (delta < 0) {
                int mx = 1;
                for (const auto& it : prev.taskQ) {
                    if (it.rem > mx) mx = it.rem;
                }
                delta = (mx >= 2) ? 2 : 1;
            }
            sched->MockForward(std::chrono::seconds{delta * 10});
            if (sched->m_service_thread.joinable()) {
                if (!WaitBarrier(*sched, stopped)) return false;
            }
        } else if (std::strcmp(act, "LinkStartService") == 0) {
            if (!EnsureServiceThread(*sched, stopped) || !WaitBarrier(*sched, stopped)) return false;
        } else if (std::strcmp(act, "LinkStop") == 0) {
            sched->stop();
            stopped = true;
        } else if (std::strcmp(act, "LinkStopWhenDrained") == 0) {
            if (stopped) return false;
            if (!sched->m_service_thread.joinable()) {
                sched->m_service_thread = std::thread([this] { sched->serviceQueue(); });
            }
            sched->StopWhenDrained();
            stopped = true;
        } else if (std::strcmp(act, "RunnerInsert") == 0) {
            tlac_v rq = tlac_common::cur_var(g_v.runnerQ);
            size_t len = tlac_v_len(rq);
            tlac_v elem = 0, fact = 0;
            if (len == 0 || !tlac_common::fcn_try_get_int(rq, static_cast<int64_t>(len), &elem) ||
                !tlac_common::rec_try_get(elem, "act", &fact)) return false;
            std::string ract = tlac_common::as_str(fact);
            int cid = next_cid.fetch_add(1);
            if (ract == "ok") {
                runner->insert([this, cid] {
                    std::lock_guard<std::mutex> g(log_mtx);
                    runner_log.push_back(cid);
                });
            } else if (ract == "reent") {
                runner->insert([this, cid] {
                    {
                        std::lock_guard<std::mutex> g(log_mtx);
                        runner_log.push_back(cid);
                    }
                    int rcid = next_cid.fetch_add(1);
                    runner->insert([this, rcid] {
                        std::lock_guard<std::mutex> g(log_mtx);
                        runner_log.push_back(rcid);
                    });
                });
            } else if (ract == "throw") {
                runner->insert([this, cid] {
                    {
                        std::lock_guard<std::mutex> g(log_mtx);
                        runner_log.push_back(cid);
                    }
                    throw std::runtime_error("cb");
                });
            } else {
                return false;
            }
        } else if (std::strcmp(act, "RunnerFlush") == 0) {
            try {
                runner->flush();
            } catch (const std::runtime_error&) {
            }
        } else if (std::strcmp(act, "LinkDrainRunner") == 0) {
            if (stopped) return false;
            if (!sched->m_service_thread.joinable()) {
                sched->m_service_thread = std::thread([this] { sched->serviceQueue(); });
            }
            sched->StopWhenDrained();
            stopped = true;
        } else {
            return false;
        }
        return true;
    }
};

Harness* g_core = nullptr;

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
    g_v.taskQ = tlac_common::var_index("taskQ");
    g_v.started = tlac_common::var_index("started");
    g_v.stopReq = tlac_common::var_index("stopReq");
    g_v.stopWhenEmpty = tlac_common::var_index("stopWhenEmpty");
    g_v.nextTid = tlac_common::var_index("nextTid");
    g_v.runnerQ = tlac_common::var_index("runnerQ");
    g_v.execLog = tlac_common::var_index("execLog");
    g_v.runnerExecLog = tlac_common::var_index("runnerExecLog");
}

std::string fmt_vec(const std::vector<int>& v)
{
    std::string s = "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i > 0) s += ",";
        s += std::to_string(v[i]);
    }
    s += "]";
    return s;
}

bool check_obs(Harness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    Obs c = h.Observe();
    Obs m = extract_model_obs();
    if (!(c == m)) {
        std::string cel = fmt_vec(c.exec_log);
        std::string crl = fmt_vec(c.runner_log);
        std::string mel = fmt_vec(m.exec_log);
        std::string mrl = fmt_vec(m.runner_log);
        return tlac_common::mismatch(abort_on_mismatch,
                                     "scheduler mismatch step %zu (%s): got=(q=%zu,f=%d,l=%d,s=%d,r=%zu,el=%s,rl=%s) exp=(q=%zu,f=%d,l=%d,s=%d,r=%zu,el=%s,rl=%s)",
                                     step, act, c.qsz, c.f_rem, c.l_rem, c.serv, c.rsz, cel.c_str(), crl.c_str(),
                                     m.qsz, m.f_rem, m.l_rem, m.serv, m.rsz, mel.c_str(), mrl.c_str());
    }
    return true;
}

int run_bfs_mode()
{
    PrevSnap prev;
    return tlac_common::run_bfs(
        [&](size_t) {
            ensure_core();
            g_core->Reset();
            prev = take_prev();
            return check_obs(*g_core, 0, "Init", false);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act, prev)) {
                return tlac_common::mismatch(false, "scheduler action failed: %s", act);
            }
            prev = take_prev();
            return check_obs(*g_core, step_idx, act, false);
        },
        []() {
            if (tlac_common::is_bfs_shard()) cleanup_all();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    ensure_core();
    PrevSnap prev;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            g_core->Reset();
            prev = take_prev();
            check_obs(*g_core, 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act, prev)) std::abort();
            prev = take_prev();
            check_obs(*g_core, step_idx, act, true);
            return true;
        });
    g_core->Teardown();
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
