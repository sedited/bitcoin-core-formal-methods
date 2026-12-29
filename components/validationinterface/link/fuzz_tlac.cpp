#include "../../../tools/fuzz_tlac_common.h"

#include <chain.h>
#include <consensus/validation.h>
#include <kernel/mempool_entry.h>
#include <kernel/mempool_removal_reason.h>
#include <kernel/types.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <scheduler.h>
#include <uint256.h>
#include <util/task_runner.h>
#include <validationinterface.h>

#include <atomic>
#include <condition_variable>
#include <memory>
#include <mutex>
#include <thread>

namespace {

constexpr size_t MAX_STEPS = 20;
constexpr bool IS_IMMEDIATE = (VS_IS_IMMEDIATE != 0);
constexpr int NSUBS = VS_NSUBS;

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

struct SubRecord {
    std::vector<std::string> delivered;
    bool destroyed{false};
    bool is_shared{true};
    std::string hook{"none"};
};

class TestSubscriber final : public CValidationInterface {
public:
    SubRecord* m_rec;
    std::mutex* m_mtx;
    ValidationSignals* m_signals;
    std::shared_ptr<TestSubscriber>* m_holder;
    const CBlockIndex* m_index;

    TestSubscriber(SubRecord* rec, std::mutex* mtx, ValidationSignals* signals,
                   std::shared_ptr<TestSubscriber>* holder, const CBlockIndex* index)
        : m_rec{rec}, m_mtx{mtx}, m_signals{signals}, m_holder{holder}, m_index{index} {}

    ~TestSubscriber()
    {
        std::lock_guard<std::mutex> g(*m_mtx);
        m_rec->destroyed = true;
    }

    void Record(const std::string& kind)
    {
        std::string h;
        {
            std::lock_guard<std::mutex> g(*m_mtx);
            m_rec->delivered.push_back(kind);
            h = m_rec->hook;
            if (h != "none") m_rec->hook = "none";
        }
        if (h == "unreg_all_twice") {
            m_signals->UnregisterAllValidationInterfaces();
            m_signals->UnregisterAllValidationInterfaces();
            m_holder->reset();
        } else if (h == "unreg_then_sync") {
            m_signals->UnregisterSharedValidationInterface(*m_holder);
            m_signals->ActiveTipChange(*m_index, false);
        } else if (h == "unreg_then_rereg") {
            auto keep = *m_holder;
            m_signals->UnregisterSharedValidationInterface(keep);
            m_signals->RegisterSharedValidationInterface(keep);
        }
    }

    void UpdatedBlockTip(const CBlockIndex*, const CBlockIndex*, bool) override { Record("UpdatedBlockTip"); }
    void ActiveTipChange(const CBlockIndex&, bool) override { Record("ActiveTipChange"); }
    void TransactionAddedToMempool(const NewMempoolTransactionInfo&, uint64_t) override { Record("TxAdded"); }
    void TransactionRemovedFromMempool(const CTransactionRef&, MemPoolRemovalReason, uint64_t) override { Record("TxRemoved"); }
    void MempoolTransactionsRemovedForBlock(const std::shared_ptr<const CBlock>&, const std::vector<RemovedMempoolTransactionInfo>&, unsigned int) override { Record("MempoolRemovedForBlock"); }
    void BlockConnected(const kernel::ChainstateRole&, const std::shared_ptr<const CBlock>&, const CBlockIndex*) override { Record("BlockConnected"); }
    void BlockDisconnected(const std::shared_ptr<const CBlock>&, const CBlockIndex*) override { Record("BlockDisconnected"); }
    void ChainStateFlushed(const kernel::ChainstateRole&, const CBlockLocator&) override { Record("ChainStateFlushed"); }
    void BlockChecked(const std::shared_ptr<const CBlock>&, const BlockValidationState&) override { Record("BlockChecked"); }
    void NewPoWValidBlock(const CBlockIndex*, const std::shared_ptr<const CBlock>&) override { Record("NewPoWValidBlock"); }
};

struct ListItem {
    int sub{0};
    bool reg{false};
    bool shared{false};
};

struct PrevSnap {
    std::vector<ListItem> list;
    std::vector<int> map;
    std::vector<bool> unregDone;
    size_t queueLen{0};
    std::vector<size_t> delLen;
};

struct VarIdx {
    int list{-1};
    int map{-1};
    int destroyed{-1};
    int queue{-1};
    int delivered{-1};
    int funcDone{-1};
    int syncBarriers{-1};
    int unregDone{-1};
    int hookSub{-1};
    int hookKind{-1};
};

VarIdx g_v;

std::vector<ListItem> read_list()
{
    std::vector<ListItem> out;
    tlac_v vl = tlac_common::cur_var(g_v.list);
    size_t n = tlac_v_len(vl);
    for (size_t i = 1; i <= n; ++i) {
        tlac_v elem = 0;
        if (!tlac_common::fcn_try_get_int(vl, static_cast<int64_t>(i), &elem)) continue;
        tlac_v fs = 0, fr = 0, fsh = 0;
        ListItem it;
        if (tlac_common::rec_try_get(elem, "sub", &fs)) it.sub = tlac_common::as_i32(fs);
        if (tlac_common::rec_try_get(elem, "reg", &fr)) it.reg = tlac_common::as_bool(fr);
        if (tlac_common::rec_try_get(elem, "shared", &fsh)) it.shared = tlac_common::as_bool(fsh);
        out.push_back(it);
    }
    return out;
}

std::vector<std::string> read_sub_delivered(int sub1)
{
    std::vector<std::string> out;
    tlac_v vd = tlac_common::cur_var(g_v.delivered);
    tlac_v sd = 0;
    if (!tlac_common::fcn_try_get_int(vd, sub1, &sd)) return out;
    size_t n = tlac_v_len(sd);
    for (size_t i = 1; i <= n; ++i) {
        tlac_v ev = 0, fk = 0;
        if (tlac_common::fcn_try_get_int(sd, static_cast<int64_t>(i), &ev) && tlac_common::rec_try_get(ev, "kind", &fk)) {
            out.emplace_back(tlac_common::as_cstr(fk));
        }
    }
    return out;
}

PrevSnap take_prev()
{
    PrevSnap p;
    p.list = read_list();
    tlac_v vm = tlac_common::cur_var(g_v.map);
    tlac_v vu = tlac_common::cur_var(g_v.unregDone);
    for (int i = 1; i <= NSUBS; ++i) {
        tlac_v mv = 0, uv = 0;
        p.map.push_back(tlac_common::fcn_try_get_int(vm, i, &mv) ? tlac_common::as_i32(mv) : 0);
        p.unregDone.push_back(tlac_common::fcn_try_get_int(vu, i, &uv) ? tlac_common::as_bool(uv) : false);
        p.delLen.push_back(read_sub_delivered(i).size());
    }
    p.queueLen = tlac_v_len(tlac_common::cur_var(g_v.queue));
    return p;
}

struct Obs {
    size_t pending{0};
    size_t fdone{0};
    size_t sdone{0};
    std::vector<bool> destroyed;
    std::vector<std::vector<std::string>> delivered;

    bool operator==(const Obs& o) const = default;
};

Obs extract_model_obs()
{
    Obs m;
    m.pending = tlac_v_len(tlac_common::cur_var(g_v.queue));
    m.fdone = tlac_v_len(tlac_common::cur_var(g_v.funcDone));
    m.sdone = tlac_v_len(tlac_common::cur_var(g_v.syncBarriers));
    tlac_v vdest = tlac_common::cur_var(g_v.destroyed);
    for (int i = 1; i <= NSUBS; ++i) {
        tlac_v dv = 0;
        m.destroyed.push_back(tlac_common::fcn_try_get_int(vdest, i, &dv) ? tlac_common::as_bool(dv) : false);
        m.delivered.push_back(read_sub_delivered(i));
    }
    return m;
}

struct Harness {
    std::unique_ptr<CScheduler> sched;
    std::unique_ptr<ValidationSignals> signals;
    uint256 dummy_hash{};
    CBlockIndex dummy_index{};
    std::shared_ptr<const CBlock> dummy_block;
    CTransactionRef dummy_tx;
    std::unique_ptr<NewMempoolTransactionInfo> dummy_new_tx;
    BlockValidationState dummy_state;
    CBlockLocator dummy_locator;
    kernel::ChainstateRole dummy_role{};

    std::mutex mtx;
    std::vector<SubRecord> recs;
    std::vector<std::shared_ptr<TestSubscriber>> subs;
    std::atomic<int> func_done{0};
    int sync_done{0};
    uint64_t mempool_seq{1};
    bool stopped{false};

    Harness()
    {
        dummy_index.phashBlock = &dummy_hash;
        dummy_index.nHeight = 1;
        dummy_block = std::make_shared<const CBlock>();
        CMutableTransaction mtx_tx;
        dummy_tx = MakeTransactionRef(mtx_tx);
        dummy_new_tx = std::make_unique<NewMempoolTransactionInfo>(dummy_tx, 0, 100, 1, false, false, true, true);
        dummy_locator = CBlockLocator{{dummy_hash}};
    }

    ~Harness()
    {
        Teardown();
    }

    void Teardown()
    {
        if (sched && sched->m_service_thread.joinable()) {
            sched->stop();
        }
        if (signals) {
            signals->UnregisterAllValidationInterfaces();
        }
        subs.clear();
        signals.reset();
        sched.reset();
    }

    void Reset()
    {
        Teardown();
        sched = std::make_unique<CScheduler>();
        std::unique_ptr<util::TaskRunnerInterface> tr;
        if (IS_IMMEDIATE) {
            tr = std::make_unique<util::ImmediateTaskRunner>();
        } else {
            tr = std::make_unique<SerialTaskRunner>(*sched);
        }
        signals = std::make_unique<ValidationSignals>(std::move(tr));
        recs.assign(NSUBS, SubRecord{});
        subs.resize(NSUBS);
        for (int i = 0; i < NSUBS; ++i) {
            subs[i] = std::make_shared<TestSubscriber>(&recs[i], &mtx, signals.get(), &subs[i], &dummy_index);
        }
        func_done.store(0);
        sync_done = 0;
        mempool_seq = 1;
        stopped = false;
    }

    Obs Observe()
    {
        Obs o;
        o.pending = signals->CallbacksPending();
        o.fdone = static_cast<size_t>(func_done.load());
        o.sdone = static_cast<size_t>(sync_done);
        std::lock_guard<std::mutex> g(mtx);
        for (const auto& r : recs) {
            o.destroyed.push_back(r.destroyed);
            o.delivered.push_back(r.delivered);
        }
        return o;
    }

    std::string DetectEventKind(const PrevSnap& prev, const char* fallback)
    {
        tlac_v vq = tlac_common::cur_var(g_v.queue);
        size_t qlen = tlac_v_len(vq);
        if (qlen > prev.queueLen) {
            tlac_v elem = 0, fk = 0;
            if (tlac_common::fcn_try_get_int(vq, static_cast<int64_t>(qlen), &elem) && tlac_common::rec_try_get(elem, "kind", &fk)) {
                return tlac_common::as_str(fk);
            }
        }
        for (int i = 1; i <= NSUBS; ++i) {
            auto dl = read_sub_delivered(i);
            if (dl.size() > prev.delLen[i - 1]) return dl.back();
        }
        return fallback;
    }

    bool ApplyAction(const char* act, const PrevSnap& prev)
    {
        if (std::strcmp(act, "RegisterSub") == 0) {
            auto cur_list = read_list();
            int sub = 1;
            bool sh = true;
            bool found = false;
            if (cur_list.size() > prev.list.size()) {
                sub = cur_list.back().sub;
                sh = cur_list.back().shared;
                found = true;
            }
            if (!found) {
                for (size_t i = 0; i < prev.list.size() && i < cur_list.size(); ++i) {
                    if (prev.list[i].shared != cur_list[i].shared) {
                        sub = cur_list[i].sub;
                        sh = cur_list[i].shared;
                        found = true;
                        break;
                    }
                }
            }
            if (!found) {
                tlac_v vu = tlac_common::cur_var(g_v.unregDone);
                for (int i = 1; i <= NSUBS; ++i) {
                    tlac_v uv = 0;
                    bool cur_u = tlac_common::fcn_try_get_int(vu, i, &uv) ? tlac_common::as_bool(uv) : false;
                    if (prev.unregDone[i - 1] && !cur_u) {
                        sub = i;
                        sh = true;
                        for (const auto& e : cur_list) {
                            if (e.sub == i && e.reg) sh = e.shared;
                        }
                        found = true;
                        break;
                    }
                }
            }
            if (!found) {
                for (const auto& e : cur_list) {
                    if (e.reg) {
                        sub = e.sub;
                        sh = e.shared;
                        break;
                    }
                }
            }
            int idx = sub - 1;
            recs[idx].is_shared = sh;
            if (sh) {
                signals->RegisterSharedValidationInterface(subs[idx]);
            } else {
                signals->RegisterValidationInterface(subs[idx].get());
            }
        } else if (std::strcmp(act, "UnregisterSub") == 0) {
            int sub = 1;
            bool found = false;
            tlac_v vm = tlac_common::cur_var(g_v.map);
            for (int i = 1; i <= NSUBS; ++i) {
                tlac_v mv = 0;
                int cur_m = tlac_common::fcn_try_get_int(vm, i, &mv) ? tlac_common::as_i32(mv) : 0;
                if (prev.map[i - 1] != 0 && cur_m == 0) {
                    sub = i;
                    found = true;
                    break;
                }
            }
            if (!found) {
                tlac_v vu = tlac_common::cur_var(g_v.unregDone);
                for (int i = 1; i <= NSUBS; ++i) {
                    tlac_v uv = 0;
                    bool cur_u = tlac_common::fcn_try_get_int(vu, i, &uv) ? tlac_common::as_bool(uv) : false;
                    if (!prev.unregDone[i - 1] && cur_u) {
                        sub = i;
                        break;
                    }
                }
            }
            int idx = sub - 1;
            if (recs[idx].is_shared) {
                signals->UnregisterSharedValidationInterface(subs[idx]);
            } else {
                signals->UnregisterValidationInterface(subs[idx].get());
            }
        } else if (std::strcmp(act, "UnregisterAll") == 0) {
            signals->UnregisterAllValidationInterfaces();
        } else if (std::strcmp(act, "EnqueueAsync") == 0) {
            std::string k = DetectEventKind(prev, "BlockConnected");
            if (k == "UpdatedBlockTip") {
                signals->UpdatedBlockTip(&dummy_index, nullptr, false);
            } else if (k == "TxAdded") {
                signals->TransactionAddedToMempool(*dummy_new_tx, mempool_seq++);
            } else if (k == "TxRemoved") {
                signals->TransactionRemovedFromMempool(dummy_tx, MemPoolRemovalReason::EXPIRY, mempool_seq++);
            } else if (k == "MempoolRemovedForBlock") {
                signals->MempoolTransactionsRemovedForBlock(dummy_block, {}, 1);
            } else if (k == "BlockConnected") {
                signals->BlockConnected(dummy_role, dummy_block, &dummy_index);
            } else if (k == "BlockDisconnected") {
                signals->BlockDisconnected(dummy_block, &dummy_index);
            } else if (k == "ChainStateFlushed") {
                signals->ChainStateFlushed(dummy_role, dummy_locator);
            }
        } else if (std::strcmp(act, "CallCustomFunc") == 0) {
            signals->CallFunctionInValidationInterfaceQueue([this] {
                func_done.fetch_add(1);
            });
        } else if (std::strcmp(act, "SyncQueue") == 0) {
            if (!IS_IMMEDIATE) {
                if (!EnsureServiceThread(*sched, stopped)) return false;
            }
            signals->SyncWithValidationInterfaceQueue();
            ++sync_done;
        } else if (std::strcmp(act, "StopServicing") == 0) {
            if (sched->m_service_thread.joinable()) sched->stop();
            stopped = true;
        } else if (std::strcmp(act, "FlushBackground") == 0) {
            signals->FlushBackgroundCallbacks();
        } else if (std::strcmp(act, "LinkFireSync") == 0) {
            std::string k = DetectEventKind(prev, "BlockChecked");
            if (k == "ActiveTipChange") {
                signals->ActiveTipChange(dummy_index, false);
            } else if (k == "BlockChecked") {
                signals->BlockChecked(dummy_block, dummy_state);
            } else if (k == "NewPoWValidBlock") {
                signals->NewPoWValidBlock(&dummy_index, dummy_block);
            }
        } else if (std::strcmp(act, "LinkSetHook") == 0) {
            int hs = tlac_common::as_i32(tlac_common::cur_var(g_v.hookSub));
            std::string hk = tlac_common::as_str(tlac_common::cur_var(g_v.hookKind));
            std::lock_guard<std::mutex> g(mtx);
            recs[hs - 1].hook = std::move(hk);
        } else if (std::strcmp(act, "LinkFireHooked") == 0) {
            signals->BlockChecked(dummy_block, dummy_state);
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
    g_v.list = tlac_common::var_index("list");
    g_v.map = tlac_common::var_index("map");
    g_v.destroyed = tlac_common::var_index("destroyed");
    g_v.queue = tlac_common::var_index("queue");
    g_v.delivered = tlac_common::var_index("delivered");
    g_v.funcDone = tlac_common::var_index("funcDone");
    g_v.syncBarriers = tlac_common::var_index("syncBarriers");
    g_v.unregDone = tlac_common::var_index("unregDone");
    g_v.hookSub = tlac_common::var_index("hookSub");
    g_v.hookKind = tlac_common::var_index("hookKind");
}

bool check_obs(Harness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    Obs c = h.Observe();
    Obs m = extract_model_obs();
    if (!(c == m)) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "validationsignals mismatch step %zu (%s): got=(p=%zu,f=%zu,s=%zu) exp=(p=%zu,f=%zu,s=%zu)",
                                     step, act, c.pending, c.fdone, c.sdone, m.pending, m.fdone, m.sdone);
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
                return tlac_common::mismatch(false, "validationsignals action failed: %s", act);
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
