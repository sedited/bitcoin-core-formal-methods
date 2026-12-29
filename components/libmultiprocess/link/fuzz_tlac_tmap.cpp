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

namespace {

constexpr size_t MAX_STEPS = 48;

struct VarIdx {
    int conn{-1};
    int elret{-1};
    int xOwner{-1};
    int xFreed{-1};
    int tpc{-1};
    int upc{-1};
    int err{-1};
};

VarIdx g_v;
bool g_initialized = false;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    tlac_common::init_model();
    g_v.conn = tlac_common::var_index("conn");
    g_v.elret = tlac_common::var_index("elret");
    g_v.xOwner = tlac_common::var_index("xOwner");
    g_v.xFreed = tlac_common::var_index("xFreed");
    g_v.tpc = tlac_common::var_index("tpc");
    g_v.upc = tlac_common::var_index("upc");
    g_v.err = tlac_common::var_index("err");
}

struct SimpleEcho : interfaces::Echo {
    std::string echo(const std::string& s) override { return s; }
};

struct SimpleInitImpl : interfaces::Init {
    std::unique_ptr<interfaces::Echo> makeEcho() override { return std::make_unique<SimpleEcho>(); }
};

struct TmapState {
    std::mutex mu;
    std::condition_variable cv;
    mp::EventLoop* loop_ptr{nullptr};
    std::thread::id el_tid{};
    std::atomic<mp::ProxyClient<mp::Thread>*> x_client{nullptr};
    mp::Waiter* t_waiter{nullptr};
    mp::ConnThreads* t_req_threads{nullptr};
    std::atomic<int> x_destroy_count{0};
    std::atomic<bool> x_el_took{false};
    std::atomic<bool> x_t_took{false};
    std::atomic<bool> x_freed{false};
    std::atomic<bool> server_disconnected{false};
    std::atomic<bool> had_err{false};
    bool t_ready{false};
    bool t_go_exit{false};
    bool t_at_dtor{false};
    bool allow_t_finish{false};
    bool force_finish{false};
};

struct TmapHarness {
    int fds[2]{-1, -1};
    std::shared_ptr<TmapState> st;
    SimpleInitImpl init_impl;
    std::unique_ptr<mp::EventLoopRef> e_ref;
    std::thread el_thread;
    mp::EventLoop* el{nullptr};
    std::unique_ptr<mp::ProxyClient<ipc::capnp::messages::Init>> p_client;
    std::unique_ptr<interfaces::Echo> echo_client;
    std::thread t_thread;
    bool conn_closed{false};
    bool net_shutdown{false};
    bool u_destroyed{false};

    ~TmapHarness() { Teardown(); }

    template <typename Pred>
    bool WaitFor(Pred&& pred, int timeout_ms = 5000)
    {
        std::unique_lock lk{st->mu};
        return st->cv.wait_for(lk, std::chrono::milliseconds(timeout_ms), std::forward<Pred>(pred));
    }

    void WaitClientDisconnected()
    {
        if (!p_client || !el) return;
        const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
        while (std::chrono::steady_clock::now() < deadline) {
            bool gone = false;
            el->sync([&] { gone = (p_client->m_context.connection == nullptr); });
            if (gone) return;
            std::this_thread::yield();
        }
    }

    void DoDisconnect(const std::string& elret)
    {
        if (conn_closed) return;
        conn_closed = true;
        if (elret == "U") {
            u_destroyed = true;
            echo_client.reset();
            p_client.reset();
            WaitFor([this] { return st->server_disconnected.load(); });
        } else {
            net_shutdown = true;
            shutdown(fds[0], SHUT_RDWR);
            shutdown(fds[1], SHUT_RDWR);
            WaitFor([this] { return st->server_disconnected.load(); });
            WaitClientDisconnected();
        }
    }

    void Start()
    {
        Teardown();
        st = std::make_shared<TmapState>();
        conn_closed = false;
        net_shutdown = false;
        u_destroyed = false;

        if (socketpair(AF_UNIX, SOCK_STREAM, 0, fds) != 0) std::abort();

        el_thread = std::thread([this] {
            try {
                mp::EventLoop loop("mp_link", [this](mp::LogMessage msg) {
                    if (msg.level == mp::Log::Error) {
                        st->had_err.store(true);
                    }
                    if (msg.level == mp::Log::Raise) {
                        throw std::runtime_error(msg.message);
                    }
                });
                st->el_tid = std::this_thread::get_id();
                loop.testing_hook_disconnected = [this] {
                    st->server_disconnected.store(true);
                    st->cv.notify_all();
                };
                loop.testing_hook_thread_client_destroy = [this](mp::ProxyClient<mp::Thread>* c) {
                    if (c != st->x_client.load()) return;
                    int cnt = st->x_destroy_count.fetch_add(1) + 1;
                    if (cnt > 1) st->had_err.store(true);
                    if (std::this_thread::get_id() == st->el_tid) {
                        st->x_el_took.store(true);
                        st->x_freed.store(true);
                        st->cv.notify_all();
                    } else {
                        {
                            std::lock_guard lk{st->mu};
                            st->x_t_took.store(true);
                            st->t_at_dtor = true;
                        }
                        st->cv.notify_all();
                        {
                            std::unique_lock lk{st->mu};
                            st->cv.wait(lk, [this] { return st->allow_t_finish || st->force_finish; });
                        }
                    }
                };
                mp::ServeStream<ipc::capnp::messages::Init>(loop, mp::MakeStream(loop, fds[0]), init_impl);
                {
                    std::lock_guard lk{st->mu};
                    e_ref = std::make_unique<mp::EventLoopRef>(loop);
                    st->loop_ptr = &loop;
                }
                st->cv.notify_all();
                loop.loop();
            } catch (...) {
                st->had_err.store(true);
            }
        });

        WaitFor([this] { return st->loop_ptr != nullptr; });
        el = st->loop_ptr;

        p_client = mp::ConnectStream<ipc::capnp::messages::Init>(*el, mp::MakeStream(*el, fds[1]));
        echo_client = p_client->makeEcho();

        t_thread = std::thread([this] {
            try {
                auto r = echo_client->echo("hi");
                if (r != "hi") st->had_err.store(true);
            } catch (...) {
                st->had_err.store(true);
            }
            {
                const mp::Lock lock(mp::g_thread_context.waiter->m_mutex);
                if (mp::g_thread_context.request_threads.size() != 1) st->had_err.store(true);
                for (auto& [c, client] : mp::g_thread_context.request_threads) {
                    if (client) st->x_client.store(&*client);
                }
            }
            {
                std::lock_guard lk{st->mu};
                st->t_waiter = mp::g_thread_context.waiter.get();
                st->t_req_threads = &mp::g_thread_context.request_threads;
                st->t_ready = true;
            }
            st->cv.notify_all();
            {
                std::unique_lock lk{st->mu};
                st->cv.wait(lk, [this] { return st->t_go_exit || st->force_finish; });
            }
        });

        WaitFor([this] { return st->t_ready; });
    }

    void Teardown()
    {
        if (!st) return;
        {
            std::lock_guard lk{st->mu};
            st->force_finish = true;
            st->t_go_exit = true;
            st->allow_t_finish = true;
        }
        st->cv.notify_all();
        if (t_thread.joinable()) t_thread.join();
        echo_client.reset();
        p_client.reset();
        if (!conn_closed && !net_shutdown && fds[0] >= 0 && fds[1] >= 0) {
            shutdown(fds[0], SHUT_RDWR);
            shutdown(fds[1], SHUT_RDWR);
        }
        e_ref.reset();
        if (el_thread.joinable()) el_thread.join();
        el = nullptr;
        st.reset();
        fds[0] = -1;
        fds[1] = -1;
    }

    bool Apply(const char* act)
    {
        using namespace tlac_common;
        std::string m_conn = as_str(cur_var(g_v.conn));
        std::string m_elret = as_str(cur_var(g_v.elret));
        std::string m_xOwner = as_str(cur_var(g_v.xOwner));
        bool m_xFreed = as_bool(cur_var(g_v.xFreed));

        if (std::strcmp(act, "TExit") == 0) {
            if (t_thread.joinable()) {
                {
                    std::lock_guard lk{st->mu};
                    st->t_go_exit = true;
                }
                st->cv.notify_all();
                if (m_xOwner == "T") {
                    WaitFor([this] { return st->t_at_dtor; });
                } else {
                    t_thread.join();
                }
            }
            return true;
        }
        if (std::strcmp(act, "DtorStep") == 0) {
            if (m_xOwner == "EL" && !conn_closed) {
                DoDisconnect(m_elret);
            }
            return true;
        }
        if (std::strcmp(act, "DtorDone") == 0) {
            if (!conn_closed) {
                DoDisconnect(m_elret);
            }
            return true;
        }
        if (std::strcmp(act, "ServeT") == 0) {
            if (m_xFreed && st->x_t_took.load() && t_thread.joinable()) {
                {
                    std::lock_guard lk{st->mu};
                    st->allow_t_finish = true;
                }
                st->cv.notify_all();
                t_thread.join();
                st->x_freed.store(true);
            }
            return true;
        }
        if (std::strcmp(act, "UAfter") == 0) {
            if (!u_destroyed) {
                u_destroyed = true;
                echo_client.reset();
                p_client.reset();
            }
            return true;
        }
        if (std::strcmp(act, "NetDown") == 0 ||
            std::strcmp(act, "HandlerMove") == 0 ||
            std::strcmp(act, "HandlerRun") == 0 ||
            std::strcmp(act, "HandlerCanceled") == 0 ||
            std::strcmp(act, "ServeU") == 0 ||
            std::strcmp(act, "TAfterXSync") == 0 ||
            std::strcmp(act, "TAfterBase") == 0 ||
            std::strcmp(act, "UDestroy") == 0 ||
            std::strcmp(act, "Next") == 0) {
            return true;
        }
        return false;
    }

    bool Check(size_t step, const char* act, bool abort_on_mismatch)
    {
        using namespace tlac_common;
        std::string m_conn = as_str(cur_var(g_v.conn));
        std::string m_xOwner = as_str(cur_var(g_v.xOwner));
        bool m_xFreed = as_bool(cur_var(g_v.xFreed));
        bool m_err = tlac_v_len(cur_var(g_v.err)) > 0;

        std::string c_owner = st->x_el_took.load() ? "EL" : (st->x_t_took.load() ? "T" : "map");
        bool c_freed = st->x_freed.load();
        bool c_err = st->had_err.load();
        bool c_conn_up = false;
        if (!u_destroyed && p_client && el) {
            el->sync([&] { c_conn_up = (p_client->m_context.connection != nullptr); });
        }
        bool c_in_map = false;
        if (c_owner == "map" && !st->t_go_exit && st->t_waiter && st->t_req_threads) {
            const mp::Lock lk(st->t_waiter->m_mutex);
            c_in_map = (st->t_req_threads->size() == 1);
        }

        bool ok = true;
        if (c_owner != m_xOwner) ok = false;
        if (c_freed != m_xFreed) ok = false;
        if (c_err != m_err) ok = false;
        if (m_conn == "up" && !c_conn_up) ok = false;
        if (m_conn == "gone" && (c_conn_up || !st->server_disconnected.load())) ok = false;
        if (m_xOwner == "map" && !c_in_map) ok = false;

        if (!ok) {
            return tlac_common::mismatch(
                abort_on_mismatch,
                "mptmap step %zu (%s): model=(conn=%s xOwner=%s xFreed=%d err=%d) "
                "core=(connUp=%d srvDisc=%d xOwner=%s inMap=%d xFreed=%d err=%d)",
                step, act,
                m_conn.c_str(), m_xOwner.c_str(), (int)m_xFreed, (int)m_err,
                (int)c_conn_up, (int)st->server_disconnected.load(), c_owner.c_str(), (int)c_in_map, (int)c_freed, (int)c_err);
        }
        return true;
    }
};

TmapHarness* g_core = nullptr;

void cleanup_core()
{
    delete g_core;
    g_core = nullptr;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            if (!g_core) g_core = new TmapHarness();
            g_core->Start();
            return g_core->Check(0, "Init", false);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->Apply(act)) return tlac_common::mismatch(false, "mptmap unknown action: %s", act);
            return g_core->Check(step_idx, act, false);
        },
        cleanup_core);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            if (!g_core) g_core = new TmapHarness();
            g_core->Start();
            g_core->Check(0, "Init", true);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->Apply(act)) tlac_common::mismatch(true, "mptmap unknown action: %s", act);
            g_core->Check(step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
