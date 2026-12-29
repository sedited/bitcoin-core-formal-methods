#include "../../../tools/fuzz_tlac_common.h"

#include <interfaces/echo.h>
#include <interfaces/init.h>
#include <ipc/capnp/echo-types.h>
#include <ipc/capnp/echo.capnp.h>
#include <ipc/capnp/echo.capnp.proxy.h>
#include <ipc/capnp/init-types.h>
#include <ipc/capnp/init.capnp.h>
#include <ipc/capnp/init.capnp.proxy.h>
#include <mp/proxy-io.h>

#include <sys/socket.h>

#include <atomic>
#include <chrono>
#include <condition_variable>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>

#ifndef MP_IMPL_OWNS_CLIENT
#define MP_IMPL_OWNS_CLIENT 1
#endif

namespace {

constexpr size_t MAX_STEPS = 48;

struct VarIdx {
    int el{-1};
    int conn{-1};
    int pAlive{-1};
    int qAlive{-1};
    int rAlive{-1};
    int fnsReset{-1};
    int stops{-1};
    int err{-1};
};

VarIdx g_v;
bool g_initialized = false;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    tlac_common::init_model();
    g_v.el = tlac_common::var_index("el");
    g_v.conn = tlac_common::var_index("conn");
    g_v.pAlive = tlac_common::var_index("pAlive");
    g_v.qAlive = tlac_common::var_index("qAlive");
    g_v.rAlive = tlac_common::var_index("rAlive");
    g_v.fnsReset = tlac_common::var_index("fnsReset");
    g_v.stops = tlac_common::var_index("stops");
    g_v.err = tlac_common::var_index("err");
}

struct LoopState {
    std::mutex mu;
    std::condition_variable cv;
    mp::EventLoop* loop_ptr{nullptr};
    std::atomic<bool> async_entered{false};
    std::atomic<bool> r_destroyed{false};
    std::atomic<bool> p_cleaned{false};
    std::atomic<bool> server_disconnected{false};
    std::atomic<bool> el_returned{false};
    std::atomic<bool> el_destroyed{false};
    std::atomic<bool> had_err{false};
    bool allow_drop_r{false};
    bool allow_async_done{false};
    bool allow_el_destroy{false};
    bool force_finish{false};
};

struct TrackedEcho : interfaces::Echo {
    std::shared_ptr<LoopState> st;
    std::unique_ptr<interfaces::Echo> owned;

    TrackedEcho(std::shared_ptr<LoopState> s, std::unique_ptr<interfaces::Echo> o)
        : st(std::move(s)), owned(std::move(o)) {}

    ~TrackedEcho() override
    {
        st->async_entered.store(true);
        st->cv.notify_all();
        if (owned) {
            {
                std::unique_lock lk{st->mu};
                st->cv.wait(lk, [&] { return st->allow_drop_r || st->force_finish; });
            }
            owned.reset();
            st->r_destroyed.store(true);
            st->cv.notify_all();
        }
        {
            std::unique_lock lk{st->mu};
            st->cv.wait(lk, [&] { return st->allow_async_done || st->force_finish; });
        }
        st->p_cleaned.store(true);
        st->cv.notify_all();
    }

    std::string echo(const std::string& s) override { return s; }
};

struct LoopInitImpl : interfaces::Init {
    std::shared_ptr<LoopState> st;
    std::unique_ptr<interfaces::Echo> next_owned;

    explicit LoopInitImpl(std::shared_ptr<LoopState> s) : st(std::move(s)) {}

    std::unique_ptr<interfaces::Echo> makeEcho() override
    {
        return std::make_unique<TrackedEcho>(st, std::move(next_owned));
    }
};

struct LoopHarness {
    bool impl_owns_client{MP_IMPL_OWNS_CLIENT != 0};
    int fds[2]{-1, -1};
    std::shared_ptr<LoopState> st;
    std::unique_ptr<LoopInitImpl> init_impl;
    std::unique_ptr<mp::EventLoopRef> e_ref;
    std::thread el_thread;
    mp::EventLoop* el{nullptr};
    std::unique_ptr<mp::ProxyClient<ipc::capnp::messages::Init>> q_client;
    std::unique_ptr<interfaces::Echo> p_handle;
    bool disconnected{false};
    bool q_dropped{false};

    ~LoopHarness() { Teardown(); }

    template <typename Pred>
    bool WaitFor(Pred&& pred, int timeout_ms = 5000)
    {
        std::unique_lock lk{st->mu};
        return st->cv.wait_for(lk, std::chrono::milliseconds(timeout_ms), std::forward<Pred>(pred));
    }

    void WaitClientDisconnected()
    {
        if (!q_client || !el || st->el_returned.load()) return;
        const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
        while (!st->el_returned.load() && std::chrono::steady_clock::now() < deadline) {
            bool gone = false;
            el->sync([&] { gone = (q_client->m_context.connection == nullptr); });
            if (gone) return;
            std::this_thread::yield();
        }
    }

    void Start()
    {
        Teardown();
        st = std::make_shared<LoopState>();
        init_impl = std::make_unique<LoopInitImpl>(st);
        disconnected = false;
        q_dropped = false;

        if (socketpair(AF_UNIX, SOCK_STREAM, 0, fds) != 0) std::abort();

        el_thread = std::thread([this] {
            try {
                {
                    mp::EventLoop loop("mp_link", [this](mp::LogMessage msg) {
                        if (msg.level == mp::Log::Error) {
                            st->had_err.store(true);
                        }
                        if (msg.level == mp::Log::Raise) {
                            throw std::runtime_error(msg.message);
                        }
                    });
                    loop.testing_hook_disconnected = [this] {
                        st->server_disconnected.store(true);
                        st->cv.notify_all();
                    };
                    mp::ServeStream<ipc::capnp::messages::Init>(loop, mp::MakeStream(loop, fds[0]), *init_impl);
                    {
                        std::lock_guard lk{st->mu};
                        e_ref = std::make_unique<mp::EventLoopRef>(loop);
                        st->loop_ptr = &loop;
                    }
                    st->cv.notify_all();
                    loop.loop();
                    st->el_returned.store(true);
                    st->cv.notify_all();
                    {
                        std::unique_lock lk{st->mu};
                        st->cv.wait(lk, [this] { return st->allow_el_destroy || st->force_finish; });
                    }
                }
                st->el_destroyed.store(true);
                st->cv.notify_all();
            } catch (...) {
                st->had_err.store(true);
                st->el_returned.store(true);
                st->el_destroyed.store(true);
                st->cv.notify_all();
            }
        });

        WaitFor([this] { return st->loop_ptr != nullptr; });
        el = st->loop_ptr;

        q_client = mp::ConnectStream<ipc::capnp::messages::Init>(*el, mp::MakeStream(*el, fds[1]));
        if (impl_owns_client) {
            init_impl->next_owned = q_client->makeEcho();
            p_handle = q_client->makeEcho();
        } else {
            p_handle = q_client->makeEcho();
        }
        if (p_handle->echo("ping") != "ping") st->had_err.store(true);
    }

    void Teardown()
    {
        if (!st) return;
        {
            std::lock_guard lk{st->mu};
            st->force_finish = true;
            st->allow_drop_r = true;
            st->allow_async_done = true;
            st->allow_el_destroy = true;
        }
        st->cv.notify_all();
        q_client.reset();
        p_handle.reset();
        e_ref.reset();
        if (!disconnected && !st->server_disconnected.load() && fds[0] >= 0 && fds[1] >= 0) {
            shutdown(fds[0], SHUT_RDWR);
            shutdown(fds[1], SHUT_RDWR);
        }
        if (el_thread.joinable()) el_thread.join();
        el = nullptr;
        init_impl.reset();
        st.reset();
        fds[0] = -1;
        fds[1] = -1;
    }

    bool Apply(const char* act)
    {
        if (std::strcmp(act, "ERelease") == 0) {
            e_ref.reset();
            return true;
        }
        if (std::strcmp(act, "DiscRpcReset") == 0) {
            if (!disconnected) {
                disconnected = true;
                shutdown(fds[0], SHUT_RDWR);
                shutdown(fds[1], SHUT_RDWR);
                WaitFor([this] { return st->async_entered.load() && st->server_disconnected.load(); });
                WaitClientDisconnected();
            }
            return true;
        }
        if (std::strcmp(act, "DiscFinish") == 0) {
            WaitFor([this] { return st->server_disconnected.load(); });
            WaitClientDisconnected();
            return true;
        }
        if (std::strcmp(act, "AsyncTake") == 0) {
            WaitFor([this] { return st->async_entered.load(); });
            return true;
        }
        if (std::strcmp(act, "AsyncDropR") == 0) {
            return true;
        }
        if (std::strcmp(act, "AsyncRSynced") == 0) {
            {
                std::lock_guard lk{st->mu};
                st->allow_drop_r = true;
            }
            st->cv.notify_all();
            WaitFor([this] { return st->r_destroyed.load(); });
            return true;
        }
        if (std::strcmp(act, "AsyncDone") == 0) {
            {
                std::lock_guard lk{st->mu};
                st->allow_async_done = true;
            }
            st->cv.notify_all();
            WaitFor([this] { return st->p_cleaned.load(); });
            return true;
        }
        if (std::strcmp(act, "AsyncExit") == 0) {
            return true;
        }
        if (std::strcmp(act, "UDropQ") == 0) {
            return true;
        }
        if (std::strcmp(act, "USynced") == 0) {
            if (!q_dropped) {
                q_dropped = true;
                q_client.reset();
                p_handle.reset();
                if (!disconnected) {
                    disconnected = true;
                    WaitFor([this] { return st->async_entered.load() && st->server_disconnected.load(); });
                }
            }
            return true;
        }
        if (std::strcmp(act, "LoopWakes") == 0 || std::strcmp(act, "LoopReturns") == 0) {
            WaitFor([this] { return st->el_returned.load(); }, 50);
            return true;
        }
        if (std::strcmp(act, "Destroy") == 0) {
            if (st->el_returned.load()) {
                {
                    std::lock_guard lk{st->mu};
                    st->allow_el_destroy = true;
                }
                st->cv.notify_all();
                if (el_thread.joinable()) el_thread.join();
            }
            return true;
        }
        if (std::strcmp(act, "Next") == 0) {
            return true;
        }
        return false;
    }

    bool Check(size_t step, const char* act, bool abort_on_mismatch)
    {
        using namespace tlac_common;
        std::string m_el = as_str(cur_var(g_v.el));
        std::string m_conn = as_str(cur_var(g_v.conn));
        bool m_p = as_bool(cur_var(g_v.pAlive));
        bool m_q = as_bool(cur_var(g_v.qAlive));
        bool m_r = as_bool(cur_var(g_v.rAlive));
        bool m_fns_reset = as_bool(cur_var(g_v.fnsReset));
        int64_t m_stops = as_int(cur_var(g_v.stops));
        bool m_err = tlac_v_len(cur_var(g_v.err)) > 0;

        bool c_p = !st->async_entered.load();
        bool c_q = !q_dropped;
        bool c_r = impl_owns_client && !st->r_destroyed.load();
        bool c_conn_gone = st->server_disconnected.load();
        bool c_el_ret = st->el_returned.load();
        bool c_el_dest = st->el_destroyed.load();
        bool c_err = st->had_err.load();

        bool ok = true;
        bool c_fns_reset = false;
        if (m_el == "run" && m_stops == 0) {
            if (c_el_ret || c_el_dest) ok = false;
            if (ok) {
                bool synced = false;
                el->sync([&] { synced = true; });
                if (!synced) ok = false;
                mp::Lock lk(el->m_mutex);
                c_fns_reset = !el->m_async_fns.has_value();
                if (c_fns_reset != m_fns_reset) ok = false;
            }
        } else if (m_el == "exiting" || m_el == "returned") {
            if (!c_el_ret || c_el_dest) ok = false;
            if (ok && m_el == "returned") {
                mp::Lock lk(el->m_mutex);
                c_fns_reset = !el->m_async_fns.has_value();
                if (c_fns_reset != m_fns_reset) ok = false;
            }
        } else if (m_el == "destroyed") {
            if (!c_el_dest) ok = false;
        }

        if (m_el != "disc" && (m_conn == "gone") != c_conn_gone) ok = false;
        if (c_p != m_p || c_q != m_q || c_r != m_r || c_err != m_err) ok = false;

        if (!ok) {
            return tlac_common::mismatch(
                abort_on_mismatch,
                "mploop step %zu (%s): model=(el=%s conn=%s p=%d q=%d r=%d fnsReset=%d stops=%lld err=%d) "
                "core=(ret=%d dest=%d connGone=%d p=%d q=%d r=%d fnsReset=%d err=%d)",
                step, act,
                m_el.c_str(), m_conn.c_str(), (int)m_p, (int)m_q, (int)m_r, (int)m_fns_reset, (long long)m_stops, (int)m_err,
                (int)c_el_ret, (int)c_el_dest, (int)c_conn_gone, (int)c_p, (int)c_q, (int)c_r, (int)c_fns_reset, (int)c_err);
        }
        return true;
    }
};

LoopHarness* g_core = nullptr;

void cleanup_core()
{
    delete g_core;
    g_core = nullptr;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            if (!g_core) g_core = new LoopHarness();
            g_core->Start();
            return g_core->Check(0, "Init", false);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->Apply(act)) return tlac_common::mismatch(false, "mploop unknown action: %s", act);
            return g_core->Check(step_idx, act, false);
        },
        cleanup_core);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            if (!g_core) g_core = new LoopHarness();
            g_core->Start();
            g_core->Check(0, "Init", true);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->Apply(act)) tlac_common::mismatch(true, "mploop unknown action: %s", act);
            g_core->Check(step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
