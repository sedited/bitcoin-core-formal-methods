#include "../../../tools/fuzz_tlac_common.h"

#include <chain.h>
#include <chainparams.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <dbwrapper.h>
#include <deploymentstatus.h>
#include <flatfile.h>
#include <node/block_template_manager.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <test/util/setup_common.h>
#include <txdb.h>
#include <util/fs.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>
#include <versionbits.h>
#include <versionbits_impl.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdlib>
#include <functional>
#include <limits>
#include <memory>
#include <new>
#include <optional>
#include <stdexcept>
#include <sys/mman.h>
#include <sys/stat.h>

#ifndef CHAIN_N
#error "CHAIN_N must be defined"
#endif

#ifndef CHAIN_PRUNE_SPEC
#define CHAIN_PRUNE_SPEC 0
#endif

#ifndef CHAIN_PRUNE_MODE
#define CHAIN_PRUNE_MODE 0
#endif

#ifndef CHAIN_TIP_FAIL
#define CHAIN_TIP_FAIL 0
#endif

#ifndef CHAIN_SOFTFORK
#define CHAIN_SOFTFORK 0
#endif

#ifndef CHAIN_SF_VIOL_MASK
#define CHAIN_SF_VIOL_MASK 0
#endif

#ifndef CHAIN_BIP9
#define CHAIN_BIP9 0
#endif

#ifndef CHAIN_VB_SIG_MASK
#define CHAIN_VB_SIG_MASK 0
#endif

#ifndef CHAIN_VB_PERIOD
#define CHAIN_VB_PERIOD 1
#endif

#ifndef CHAIN_VB_THRESHOLD
#define CHAIN_VB_THRESHOLD 1
#endif

namespace {
std::atomic<size_t> g_node_size{0};
std::atomic<uintptr_t> g_arena_cur{0};
uintptr_t g_arena_lo{0};
uintptr_t g_arena_hi{0};
thread_local bool t_probe{false};
thread_local size_t t_probe_max{0};
constexpr size_t kArenaBytes{size_t{16} << 30};

void arena_init()
{
    void* p = ::mmap(nullptr, kArenaBytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) std::abort();
    g_arena_lo = reinterpret_cast<uintptr_t>(p);
    g_arena_hi = g_arena_lo + kArenaBytes;
    g_arena_cur.store(g_arena_lo);
    t_probe = true;
    t_probe_max = 0;
    {
        node::BlockMap m;
        m.try_emplace(uint256::ONE);
    }
    t_probe = false;
    if (t_probe_max < sizeof(std::pair<const uint256, CBlockIndex>)) std::abort();
    g_node_size.store(t_probe_max);
}
}

void* operator new(size_t n)
{
    if (t_probe && n > t_probe_max) t_probe_max = n;
    if (n != 0 && n == g_node_size.load(std::memory_order_relaxed)) {
        const uintptr_t sz = (n + 15) & ~uintptr_t{15};
        const uintptr_t p = g_arena_cur.fetch_add(sz);
        if (p + sz > g_arena_hi) std::abort();
        return reinterpret_cast<void*>(p);
    }
    void* p = std::malloc(n ? n : 1);
    if (!p) throw std::bad_alloc();
    return p;
}

void operator delete(void* p) noexcept
{
    const uintptr_t u = reinterpret_cast<uintptr_t>(p);
    if (u >= g_arena_lo && u < g_arena_hi) return;
    std::free(p);
}

void operator delete(void* p, size_t) noexcept { ::operator delete(p); }

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"chain_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr bool kPruneSpec = CHAIN_PRUNE_SPEC != 0;
constexpr int kPruneMode = CHAIN_PRUNE_MODE;
constexpr int kN = CHAIN_N;
constexpr int kPar[kN] = CHAIN_PAR_INIT;
constexpr int kCW[kN] = CHAIN_CW_INIT;
constexpr uint32_t kBadMask = CHAIN_BAD_MASK;
constexpr uint32_t kEarlyMask = CHAIN_EARLY_MASK;
constexpr bool kDisk = CHAIN_DISK != 0;
constexpr bool kPrune = CHAIN_PRUNE != 0;
constexpr bool kAllocOrd = CHAIN_ALLOC_ORD != 0;
constexpr bool kTipFail = CHAIN_TIP_FAIL != 0;
constexpr bool kSoftFork = CHAIN_SOFTFORK != 0;
constexpr uint32_t kSFViolMask = CHAIN_SF_VIOL_MASK;
constexpr bool kBip9 = CHAIN_BIP9 != 0;
constexpr uint32_t kVBSigMask = CHAIN_VB_SIG_MASK;
constexpr uint32_t kVBPeriod = CHAIN_VB_PERIOD;
constexpr uint32_t kVBThreshold = CHAIN_VB_THRESHOLD;

struct CustomChainParams : public CChainParams {
    CustomChainParams(const CChainParams& base, uint32_t vb_period, uint32_t vb_threshold)
        : CChainParams{base}
    {
        auto& dep = consensus.vDeployments[Consensus::DEPLOYMENT_TESTDUMMY];
        dep.period = vb_period;
        dep.threshold = vb_threshold;
    }
};

struct FlushObs final : CValidationInterface {
    std::atomic<int> flushes{0};
    void ChainStateFlushed(const kernel::ChainstateRole&, const CBlockLocator&) override { ++flushes; }
};

struct Fx : public ChainTestingSetup {
    bool m_prune{false};
    bool m_no_mempool{false};
    std::unique_ptr<CustomChainParams> m_custom_params;

    Fx(const TestOpts& o, bool prune, bool auto_prune, bool no_mempool, bool skip_activate,
       bool custom_bip9 = false, uint32_t vb_period = 1, uint32_t vb_threshold = 1)
        : ChainTestingSetup{ChainType::REGTEST, o}, m_prune{prune}, m_no_mempool{no_mempool}
    {
        m_coins_db_in_memory = o.coins_db_in_memory;
        m_block_tree_db_in_memory = o.block_tree_db_in_memory;
        if (custom_bip9) {
            m_custom_params = std::make_unique<CustomChainParams>(Params(), vb_period, vb_threshold);
        }
        if (!m_prune && !m_no_mempool && !m_custom_params) {
            LoadVerifyActivateChainstate();
            return;
        }
        const bool bt_mem{o.block_tree_db_in_memory};
        const uint64_t ptarget = auto_prune ? MIN_DISK_SPACE_FOR_BLOCK_FILES : node::BlockManager::PRUNE_TARGET_MANUAL;
        m_make_chainman = [this, bt_mem, ptarget] {
            Assert(!m_node.chainman);
            const CChainParams& cparams = m_custom_params ? static_cast<const CChainParams&>(*m_custom_params) : Params();
            ChainstateManager::Options chainman_opts{
                .chainparams = cparams,
                .datadir = m_args.GetDataDirNet(),
                .check_block_index = 0,
                .notifications = *m_node.notifications,
                .signals = m_node.validation_signals.get(),
                .worker_threads_num = 2,
                .prevoutfetch_threads_num = 2,
            };
            const node::BlockManager::Options blockman_opts{
                .chainparams = chainman_opts.chainparams,
                .prune_target = m_prune ? ptarget : uint64_t{0},
                .fast_prune = m_prune,
                .blocks_dir = m_args.GetBlocksDirPath(),
                .notifications = chainman_opts.notifications,
                .block_tree_db_params = DBParams{
                    .path = m_args.GetDataDirNet() / "blocks" / "index",
                    .cache_bytes = m_kernel_cache_sizes.block_tree_db,
                    .memory_only = bt_mem,
                    .wipe_data = false,
                },
            };
            m_node.chainman = std::make_unique<ChainstateManager>(*Assert(m_node.shutdown_signal), chainman_opts, blockman_opts);
        };
        Restart();
        if (!skip_activate) {
            BlockValidationState st;
            if (!m_node.chainman->ActiveChainstate().ActivateBestChain(st)) {
                throw std::runtime_error{"genesis activation failed"};
            }
        }
    }

    void Restart(const std::function<void()>& pre_reload = nullptr)
    {
        if (!m_interrupt.reset()) throw std::runtime_error{"interrupt reset failed"};
        m_node.exit_status = EXIT_SUCCESS;
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        m_node.block_template_manager.reset();
        {
            LOCK(::cs_main);
            m_node.chainman->ResetChainstates();
        }
        m_node.chainman.reset();
        if (pre_reload) pre_reload();
        m_make_chainman();
        CreateBlockTemplateManager();
        node::ChainstateLoadOptions options;
        options.mempool = m_no_mempool ? nullptr : m_node.mempool.get();
        options.coins_db_in_memory = m_coins_db_in_memory;
        options.prune = m_prune;
        options.check_blocks = DEFAULT_CHECKBLOCKS;
        options.check_level = DEFAULT_CHECKLEVEL;
        auto [status, error] = node::LoadChainstate(*m_node.chainman, m_kernel_cache_sizes, options);
        if (status != node::ChainstateLoadStatus::SUCCESS) throw std::runtime_error{"load failed: " + error.original};
        std::tie(status, error) = node::VerifyLoadedChainstate(*m_node.chainman, options);
        if (status != node::ChainstateLoadStatus::SUCCESS) throw std::runtime_error{"verify failed: " + error.original};
    }

    ~Fx()
    {
        if (m_custom_params) {
            if (m_node.validation_signals) m_node.validation_signals->SyncWithValidationInterfaceQueue();
            m_node.block_template_manager.reset();
            if (m_node.chainman) {
                {
                    LOCK(::cs_main);
                    m_node.chainman->ResetChainstates();
                }
                m_node.chainman.reset();
            }
        }
    }
};

#if CHAIN_PRUNE_SPEC

constexpr int kPruneChainLen = 302;

struct PrebuiltPruneChain {
    bool ready{false};
    std::array<std::shared_ptr<const CBlock>, kPruneChainLen> block{};
    std::array<uint256, kPruneChainLen> hash{};

    void ensure(const CBlockIndex* genesis)
    {
        if (ready) return;
        hash[0] = genesis->GetBlockHash();
        uint32_t bits = genesis->nBits;
        int64_t now_s = TicksSinceEpoch<std::chrono::seconds>(NodeClock::now());
        uint32_t base_t = static_cast<uint32_t>(std::max<int64_t>(now_s - 1000, static_cast<int64_t>(genesis->nTime) + 1));
        for (int h = 1; h < kPruneChainLen; ++h) {
            CBlock b;
            b.nVersion = 0x20000000;
            b.hashPrevBlock = hash[h - 1];
            b.nTime = base_t + static_cast<uint32_t>(h);
            b.nBits = bits;
            b.nNonce = 0;
            CMutableTransaction cb;
            cb.version = 2;
            cb.vin.resize(1);
            cb.vin[0].prevout.SetNull();
            cb.vin[0].scriptSig = CScript() << h << CScriptNum(1);
            cb.vout.emplace_back(GetBlockSubsidy(h, Params().GetConsensus()), CScript() << OP_TRUE);
            bool pad = (kPruneMode == 1 && h == 1) || (kPruneMode != 1 && (h == 8 || h == 9 || h == 10 || h == 300));
            if (pad) cb.vout.emplace_back(0, CScript() << OP_RETURN << std::vector<unsigned char>(66000, 0));
            b.vtx.push_back(MakeTransactionRef(cb));
            b.hashMerkleRoot = BlockMerkleRoot(b);
            while (!CheckProofOfWork(b.GetHash(), b.nBits, Params().GetConsensus())) {
                ++b.nNonce;
            }
            block[h] = std::make_shared<const CBlock>(b);
            hash[h] = b.GetHash();
        }
        ready = true;
    }
};

PrebuiltPruneChain g_pchain;

struct PruneVarIdx {
    int tipH, files, havePruned, flushes;
};

PruneVarIdx g_pv;

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    arena_init();
    init_model();
    g_pv.tipH = var_index("tipH");
    g_pv.files = var_index("files");
    g_pv.havePruned = var_index("havePruned");
    g_pv.flushes = var_index("flushes");
}

struct PruneObs {
    int tipH;
    uint32_t files;
    bool havePruned;
    int flushes;
};

PruneObs read_prune_model()
{
    PruneObs m{};
    m.tipH = as_i32(cur_var(g_pv.tipH));
    m.files = to_int_mask32(cur_var(g_pv.files));
    m.havePruned = as_bool(cur_var(g_pv.havePruned));
    m.flushes = as_i32(cur_var(g_pv.flushes));
    return m;
}

struct Session : BfsStats {
    std::unique_ptr<Fx> fx;
    FlushObs flush_obs;
    bool obs_reg{false};
    bool abort_on_mismatch{false};
    std::string path;

    ChainstateManager& CM() { return *fx->m_node.chainman; }
    Chainstate& CS() { return CM().ActiveChainstate(); }

    void detach_fx()
    {
        if (fx) {
            if (obs_reg) {
                fx->m_node.validation_signals->UnregisterValidationInterface(&flush_obs);
                obs_reg = false;
            }
            fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            fx.reset();
        }
    }

    void accept_and_activate_range(int lo, int hi)
    {
        for (int h = lo; h <= hi; ++h) {
            LOCK(cs_main);
            BlockValidationState st;
            CBlockIndex* pindex = nullptr;
            bool nb = false;
            CM().AcceptBlock(g_pchain.block[h], st, &pindex, true, nullptr, &nb, true);
        }
        BlockValidationState st;
        CS().ActivateBestChain(st);
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    }

    bool reset()
    {
        init_pid_tmp("chain_tlac");
        path.clear();
        detach_fx();
        TestOpts o;
        o.setup_net = false;
        o.coins_db_in_memory = true;
        o.block_tree_db_in_memory = true;
        static const std::vector<std::string> kArgs{"-nodebuglogfile", "-fastprune"};
        for (const auto& a : kArgs) o.extra_args.push_back(a.c_str());
        fx = std::make_unique<Fx>(o, true, true, false, kPruneMode == 1);
        const CBlockIndex* genesis = WITH_LOCK(cs_main, return CM().m_blockman.LookupBlockIndex(Params().GenesisBlock().GetHash()));
        g_pchain.ensure(genesis);
        if (kPruneMode == 1) {
            LOCK(cs_main);
            BlockValidationState st;
            CBlockIndex* pindex = nullptr;
            bool nb = false;
            CM().AcceptBlock(g_pchain.block[1], st, &pindex, true, nullptr, &nb, true);
            auto* fi0 = CM().m_blockman.GetBlockFileInfo(0);
            fi0->nSize = static_cast<unsigned int>(MIN_DISK_SPACE_FOR_BLOCK_FILES);
        } else if (kPruneMode == 2) {
            accept_and_activate_range(1, 20);
        } else {
            accept_and_activate_range(1, 300);
            LOCK(cs_main);
            auto& bm = CM().m_blockman;
            auto set_total = [&](size_t f, uint32_t total) {
                auto* fi = bm.GetBlockFileInfo(f);
                fi->nSize = total > fi->nUndoSize ? total - fi->nUndoSize : 1;
            };
            set_total(0, 900000);
            set_total(1, 500000);
            set_total(2, 100000);
            set_total(3, 100000);
            auto* fi4 = bm.GetBlockFileInfo(4);
            const uint64_t cur = bm.CalculateCurrentUsage() - fi4->nSize;
            const uint64_t goal = MIN_DISK_SPACE_FOR_BLOCK_FILES - (node::BLOCKFILE_CHUNK_SIZE + node::UNDOFILE_CHUNK_SIZE) + 400000;
            fi4->nSize = static_cast<unsigned int>(goal - cur);
        }
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        flush_obs.flushes.store(0);
        fx->m_node.validation_signals->RegisterValidationInterface(&flush_obs);
        obs_reg = true;
        return true;
    }

    ~Session() { detach_fx(); }
};

bool report_mismatch(Session& s, const char* act, const std::string& detail)
{
    return mismatch(s.abort_on_mismatch, "chain prune mismatch on %s: %s; trace:%s", act ? act : "?", detail.c_str(), s.path.c_str());
}

bool check_prune_state(Session& s, const PruneObs& m, const char* act)
{
    s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    int tipH = -9;
    bool havePruned = false;
    uint32_t data_mask = 0;
    uint32_t disk_mask = 0;
    const int tracked = (kPruneMode == 1) ? 1 : (kPruneMode == 2) ? 4 : 5;
    static constexpr int kRepH[5] = {0, 8, 9, 10, 11};
    {
        LOCK(cs_main);
        tipH = s.CM().ActiveChain().Height();
        havePruned = s.CM().m_blockman.m_have_pruned;
        for (int f = 0; f < tracked; ++f) {
            const CBlockIndex* x = s.CM().m_blockman.LookupBlockIndex(g_pchain.hash[kRepH[f]]);
            if (x && (x->nStatus & BLOCK_HAVE_DATA)) data_mask |= (1u << f);
            const fs::path p = s.CM().m_blockman.GetBlockPosFilename(FlatFilePos{f, 0});
            std::error_code ec;
            if (fs::exists(p) && fs::file_size(p, ec) > 0 && !ec) disk_mask |= (1u << f);
        }
    }
    const int flushes = s.flush_obs.flushes.load();
    if (tipH != m.tipH) return report_mismatch(s, act, "tipH model=" + std::to_string(m.tipH) + " core=" + std::to_string(tipH));
    if (havePruned != m.havePruned) return report_mismatch(s, act, "havePruned mismatch");
    if (flushes != m.flushes) return report_mismatch(s, act, "flushes model=" + std::to_string(m.flushes) + " core=" + std::to_string(flushes));
    if (data_mask != m.files) return report_mismatch(s, act, "data_files model=" + std::to_string(m.files) + " core=" + std::to_string(data_mask));
    if (disk_mask != m.files) return report_mismatch(s, act, "disk_files model=" + std::to_string(m.files) + " core=" + std::to_string(disk_mask));
    return true;
}

enum class StepRes { Ok, Mismatch };

StepRes apply_step(Session& s, const char* act)
{
    if (!act) return StepRes::Mismatch;
    s.path += std::string{" "} + act;
    if (std::strcmp(act, "ActPruneAuto_0") == 0) {
        LOCK(cs_main);
        s.CS().PruneAndFlush();
    } else if (std::strcmp(act, "ActSetLockInf_0") == 0) {
        LOCK(cs_main);
        s.CM().m_blockman.UpdatePruneLock("idx", node::PruneLockInfo{std::numeric_limits<int>::max()});
    } else if (std::strcmp(act, "ActDiscTip_0") == 0) {
        const int disc_h = (kPruneMode == 4) ? 300 : 20;
        CBlockIndex* idx = WITH_LOCK(cs_main, return s.CM().m_blockman.LookupBlockIndex(g_pchain.hash[disc_h]));
        BlockValidationState st;
        s.CS().InvalidateBlock(st, idx);
        s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    } else if (std::strcmp(act, "ActSync300_0") == 0) {
        {
            LOCK(cs_main);
            CBlockIndex* idx = s.CM().m_blockman.LookupBlockIndex(g_pchain.hash[20]);
            s.CS().ResetBlockFailureFlags(idx);
            s.CM().RecalculateBestHeader();
        }
        s.accept_and_activate_range(21, 300);
    } else if (std::strcmp(act, "ActPruneManual_0") == 0) {
        LOCK(cs_main);
        BlockValidationState st;
        s.CS().FlushStateToDisk(st, FlushStateMode::NONE, 12);
    } else if (std::strcmp(act, "ActHeaderAhead_0") == 0) {
        BlockValidationState st;
        std::vector<CBlockHeader> h{static_cast<const CBlockHeader&>(*g_pchain.block[301])};
        if (!s.CM().ProcessNewBlockHeaders(h, true, st)) {
            report_mismatch(s, act, "header rejected: " + st.ToString());
            return StepRes::Mismatch;
        }
    } else if (std::strcmp(act, "ActSetLockLow_0") == 0) {
        LOCK(cs_main);
        s.CM().m_blockman.UpdatePruneLock("idx", node::PruneLockInfo{12});
    } else if (std::strcmp(act, "ActClearLock_0") == 0) {
        LOCK(cs_main);
        s.CM().m_blockman.DeletePruneLock("idx");
    } else if (std::strcmp(act, "ActForceFlush_0") == 0) {
        LOCK(cs_main);
        s.CS().ForceFlushStateToDisk();
    } else {
        std::fprintf(stderr, "chain prune unknown action: %s\n", act);
        std::abort();
    }
    PruneObs m = read_prune_model();
    if (!check_prune_state(s, m, act)) return StepRes::Mismatch;
    return StepRes::Ok;
}

int on_bfs_reset(void* raw, size_t)
{
    auto* s = static_cast<Session*>(raw);
    s->reset();
    PruneObs m = read_prune_model();
    return s->record_check(check_prune_state(*s, m, "Init"));
}

int on_bfs_step(void* raw, const char* act_name, size_t, size_t)
{
    auto* s = static_cast<Session*>(raw);
    StepRes r = apply_step(*s, act_name);
    return s->record_check(r == StepRes::Ok);
}

size_t on_bfs_save(void* raw, void** buf)
{
    auto* s = static_cast<Session*>(raw);
    s->detach_fx();
    cleanup_pid_tmp();
    return s->save(buf);
}

int run_bfs_mode()
{
    Session s;
    int rc = run_bfs_ctx(on_bfs_reset, on_bfs_step, s, on_bfs_save);
    s.detach_fx();
    cleanup_pid_tmp();
    return rc;
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size == 0) return 0;
    size_t pos = 0;
    auto take = [&]() -> uint64_t {
        uint64_t v = 0;
        for (int i = 0; i < 2 && pos < size; ++i) v = (v << 8) | data[pos++];
        return v;
    };
    if (tlac_fuzz_reset(take()) != TLAC_OK) return 0;
    Session s;
    s.abort_on_mismatch = true;
    s.reset();
    PruneObs m0 = read_prune_model();
    check_prune_state(s, m0, "Init");
    constexpr size_t kMaxSteps = 16;
    for (size_t step = 0; step < kMaxSteps && pos < size; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) break;
        size_t cnt = tlac_fuzz_next_count();
        if (cnt == 0) break;
        size_t idx = take() % cnt;
        if (tlac_fuzz_select_next(idx) != TLAC_OK) break;
        const char* act = tlac_fuzz_last_act_name();
        apply_step(s, act);
    }
    return 0;
}

#else

struct PrebuiltBlocks {
    bool ready{false};
    std::string built_mut;
    std::array<std::shared_ptr<const CBlock>, kN> block{};
    std::array<uint256, kN> hash{};
    std::map<uint256, int> id_of;

    void ensure(const CBlockIndex* genesis, const std::string& mut)
    {
        if (ready && built_mut == mut) return;
        id_of.clear();
        std::array<int, kN> height{};
        std::array<uint32_t, kN> ntime{};
        std::array<bool, kN> built{};
        hash[0] = genesis->GetBlockHash();
        height[0] = 0;
        ntime[0] = genesis->nTime;
        built[0] = true;
        id_of[hash[0]] = 0;
        uint32_t bits = genesis->nBits;
        const int32_t vb_bit = Params().GetConsensus().vDeployments[Consensus::DEPLOYMENT_TESTDUMMY].bit;
        bool progress = true;
        while (progress) {
            progress = false;
            for (int id = 1; id < kN; ++id) {
                if (built[id] || !built[kPar[id]]) continue;
                int p = kPar[id];
                int h = height[p] + 1;
                bool is_bad = ((kBadMask >> id) & 1u) != 0;
                bool is_early = ((kEarlyMask >> id) & 1u) != 0;
                bool is_sf_viol = ((kSFViolMask >> id) & 1u) != 0;
                bool is_vb_sig = ((kVBSigMask >> id) & 1u) != 0;
                if (kBip9) {
                    if (mut == "nobip9sig") is_vb_sig = false;
                    else if (mut == "allbip9sig") is_vb_sig = true;
                }
                CBlock b;
                b.nVersion = (kBip9 && is_vb_sig) ? (VERSIONBITS_TOP_BITS | (int32_t{1} << vb_bit)) : VERSIONBITS_TOP_BITS;
                b.hashPrevBlock = hash[p];
                b.nTime = ntime[p] + 1;
                b.nBits = bits;
                b.nNonce = 0;
                CMutableTransaction cb;
                cb.version = 2;
                cb.vin.resize(1);
                cb.vin[0].prevout.SetNull();
                cb.vin[0].scriptSig = CScript() << ((is_early || is_sf_viol) ? h + 7 : h) << CScriptNum(id);
                cb.vout.emplace_back(50 * COIN + (is_bad ? 1 : 0), CScript() << OP_TRUE);
                if (kPrune) cb.vout.emplace_back(0, CScript() << OP_RETURN << std::vector<unsigned char>(66000, 0));
                b.vtx.push_back(MakeTransactionRef(cb));
                b.hashMerkleRoot = BlockMerkleRoot(b);
                const unsigned lo = 16u + 28u * static_cast<unsigned>(id);
                while (!CheckProofOfWork(b.GetHash(), b.nBits, Params().GetConsensus()) ||
                       b.GetHash().data()[0] < lo || b.GetHash().data()[0] >= lo + 28u) {
                    ++b.nNonce;
                }
                block[id] = std::make_shared<const CBlock>(b);
                hash[id] = b.GetHash();
                height[id] = h;
                ntime[id] = b.nTime;
                id_of[hash[id]] = id;
                built[id] = true;
                progress = true;
            }
        }
        built_mut = mut;
        ready = true;
    }
};

PrebuiltBlocks g_blks;

struct VarIdx {
    int hdr, data, undo, ntx, scr, ctc, failed, cand, unl;
    int seq, nextSeq, nextRev, lastPrecWork, ord;
    int tip, havePruned, bh, bestInv, halted, disk, flags, vbState, vbSince;
};

VarIdx g_v;

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    arena_init();
    init_model();
    g_v.hdr = var_index("hdr");
    g_v.data = var_index("data");
    g_v.undo = var_index("undo");
    g_v.ntx = var_index("ntx");
    g_v.scr = var_index("scr");
    g_v.ctc = var_index("ctc");
    g_v.failed = var_index("failed");
    g_v.cand = var_index("cand");
    g_v.unl = var_index("unl");
    g_v.seq = var_index("seq");
    g_v.nextSeq = var_index("nextSeq");
    g_v.nextRev = var_index("nextRev");
    g_v.lastPrecWork = var_index("lastPrecWork");
    g_v.ord = var_index("ord");
    g_v.tip = var_index("tip");
    g_v.havePruned = var_index("havePruned");
    g_v.bh = var_index("bh");
    g_v.bestInv = var_index("bestInv");
    g_v.halted = var_index("halted");
    g_v.disk = var_index("disk");
    g_v.flags = var_index("flags");
    g_v.vbState = var_index("vbState");
    g_v.vbSince = var_index("vbSince");
}

std::array<int32_t, kN> read_int_fn(tlac_v v)
{
    std::array<int32_t, kN> out{};
    for (int i = 0; i < kN; ++i) {
        tlac_v val{};
        if (fcn_try_get_int(v, i, &val)) out[i] = static_cast<int32_t>(as_int(val));
    }
    return out;
}

struct ModelObs {
    uint32_t hdr, data, undo, ntx, scr, ctc, failed, cand, unl;
    std::array<int32_t, kN> seq;
    std::array<int32_t, kN> ord;
    int32_t nextSeq, nextRev;
    uint64_t lastPrecWork;
    int tip, bh, bestInv;
    bool havePruned, halted, seqChangedInSet, replayFailed;
    int dtip;
    uint32_t dhdr, ddata, dundo, dntx, dscr, dfailed;
    std::array<bool, kN> vbActive;
    std::array<std::string, kN> vbState;
    std::array<int32_t, kN> vbSince;
};

const char* vb_state_lower(const std::string& s)
{
    if (s == "DEFINED") return "defined";
    if (s == "STARTED") return "started";
    if (s == "LOCKED_IN") return "locked_in";
    if (s == "ACTIVE") return "active";
    if (s == "FAILED") return "failed";
    return "invalid";
}

ModelObs read_model()
{
    ModelObs m{};
    m.hdr = to_int_mask32(cur_var(g_v.hdr));
    m.data = to_int_mask32(cur_var(g_v.data));
    m.undo = to_int_mask32(cur_var(g_v.undo));
    m.ntx = to_int_mask32(cur_var(g_v.ntx));
    m.scr = to_int_mask32(cur_var(g_v.scr));
    m.ctc = to_int_mask32(cur_var(g_v.ctc));
    m.failed = to_int_mask32(cur_var(g_v.failed));
    m.cand = to_int_mask32(cur_var(g_v.cand));
    m.unl = to_int_mask32(cur_var(g_v.unl));
    m.seq = read_int_fn(cur_var(g_v.seq));
    m.ord = read_int_fn(cur_var(g_v.ord));
    m.nextSeq = static_cast<int32_t>(as_int(cur_var(g_v.nextSeq)));
    m.nextRev = static_cast<int32_t>(as_int(cur_var(g_v.nextRev)));
    m.lastPrecWork = static_cast<uint64_t>(as_int(cur_var(g_v.lastPrecWork)));
    m.tip = as_i32(cur_var(g_v.tip));
    m.bh = as_i32(cur_var(g_v.bh));
    m.bestInv = as_i32(cur_var(g_v.bestInv));
    m.havePruned = as_bool(cur_var(g_v.havePruned));
    m.halted = as_bool(cur_var(g_v.halted));
    m.seqChangedInSet = set_contains_str(cur_var(g_v.flags), "SeqChangedInSet");
    m.replayFailed = set_contains_str(cur_var(g_v.flags), "ReplayFailed") || set_contains_str(cur_var(g_v.flags), "VerifyFailed");
    if (kDisk) {
        tlac_v dv = cur_var(g_v.disk);
        tlac_v f{};
        if (rec_try_get(dv, "tip", &f)) m.dtip = as_i32(f);
        if (rec_try_get(dv, "hdr", &f)) m.dhdr = to_int_mask32(f);
        if (rec_try_get(dv, "data", &f)) m.ddata = to_int_mask32(f);
        if (rec_try_get(dv, "undo", &f)) m.dundo = to_int_mask32(f);
        if (rec_try_get(dv, "ntx", &f)) m.dntx = to_int_mask32(f);
        if (rec_try_get(dv, "scr", &f)) m.dscr = to_int_mask32(f);
        if (rec_try_get(dv, "failed", &f)) m.dfailed = to_int_mask32(f);
    }
    if (kSoftFork) {
        tlac_v vbs = cur_var(g_v.vbState);
        for (int i = 0; i < kN; ++i) {
            m.vbState[i] = fcn_str_at(vbs, i);
            m.vbActive[i] = (m.vbState[i] == "ACTIVE");
        }
        if (kBip9) {
            m.vbSince = read_int_fn(cur_var(g_v.vbSince));
        }
    }
    return m;
}

struct ChainmanAcc : ChainstateManager {
    const CBlockIndex* BestInv() const EXCLUSIVE_LOCKS_REQUIRED(cs_main) { return m_best_invalid; }
};

struct ChainstateAcc : Chainstate {
    void CallInvalidBlockFound(CBlockIndex* pindex, const BlockValidationState& state) EXCLUSIVE_LOCKS_REQUIRED(cs_main)
    {
        InvalidBlockFound(pindex, state);
    }
};

struct Session : BfsStats {
    std::unique_ptr<Fx> fx;
    FlushObs flush_obs;
    bool obs_reg{false};
    int expected_flushes{0};
    int last_bh{-1};
    std::optional<std::pair<uint256, uint256>> crash_marker;
    std::vector<fs::path> ro_files;
    std::map<int, int> owner;
    std::set<int> pruned;
    std::string mut;
    bool abort_on_mismatch{false};
    std::string path;

    ChainstateManager& CM() { return *fx->m_node.chainman; }
    Chainstate& CS() { return CM().ActiveChainstate(); }

    CBlockIndex* Index(int id) EXCLUSIVE_LOCKS_REQUIRED(cs_main)
    {
        return CM().m_blockman.LookupBlockIndex(g_blks.hash[id]);
    }

    void restore_ro()
    {
        for (const auto& p : ro_files) ::chmod(p.c_str(), 0644);
        ro_files.clear();
    }

    void detach_fx()
    {
        restore_ro();
        if (fx) {
            if (obs_reg) {
                fx->m_node.validation_signals->UnregisterValidationInterface(&flush_obs);
                obs_reg = false;
            }
            fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            fx.reset();
        }
    }

    bool reset()
    {
        init_pid_tmp("chain_tlac");
        path.clear();
        detach_fx();
        owner.clear();
        pruned.clear();
        crash_marker.reset();
        last_bh = -1;
        TestOpts o;
        o.setup_net = false;
        o.coins_db_in_memory = !kDisk;
        o.block_tree_db_in_memory = !kDisk;
        std::vector<std::string> args{"-nodebuglogfile"};
        if (kSoftFork && !kBip9) {
            if (mut == "earlysf") args.push_back("-testactivationheight=bip34@2");
            else if (mut == "nosf") args.push_back("-testactivationheight=bip34@100");
            else args.push_back("-testactivationheight=bip34@3");
        } else if (kBip9) {
            if (mut == "earlybip9") args.push_back("-vbparams=testdummy:-1:0");
            else args.push_back("-vbparams=testdummy:0:9999999999");
        }
        for (const auto& a : args) o.extra_args.push_back(a.c_str());
        fx = std::make_unique<Fx>(o, kPrune, false, kTipFail, false, kBip9, kVBPeriod, kVBThreshold);
        const CBlockIndex* genesis = WITH_LOCK(cs_main, return CM().ActiveChain().Genesis());
        g_blks.ensure(genesis, mut);
        if (kDisk) {
            LOCK(cs_main);
            CS().ForceFlushStateToDisk();
        }
        fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        flush_obs.flushes.store(0);
        expected_flushes = 0;
        fx->m_node.validation_signals->RegisterValidationInterface(&flush_obs);
        obs_reg = true;
        return true;
    }

    ~Session() { detach_fx(); }
};

bool report_mismatch(Session& s, const char* act, const std::string& detail)
{
    return mismatch(s.abort_on_mismatch, "chain mismatch on %s: %s; trace:%s", act ? act : "?", detail.c_str(), s.path.c_str());
}

bool check_state(Session& s, const ModelObs& m, const char* act)
{
    s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    uint32_t hdr = 0, data = 0, undo = 0, ntx = 0, scr = 0, ctc = 0, failed = 0, cand = 0, unl = 0;
    uint32_t files = 0, sf_active = 0, bip9_at = 0, bip9_after = 0;
    std::array<std::string, kN> core_vb_cur{};
    std::array<std::string, kN> core_vb_next{};
    std::array<int32_t, kN> core_vb_since_cur{};
    std::array<int32_t, kN> core_vb_since_next{};
    std::array<int32_t, kN> seq{};
    std::array<const CBlockIndex*, kN> ptr{};
    int tip = -9, bh = -9, bi = -9;
    int32_t nseq = 0, nrev = 0;
    uint64_t lpw = 0;
    bool hpr = false, halt = false, cand_sorted = true;
    size_t cand_count = 0, cand_mapped = 0;
    int dtip = -9;
    uint32_t dhdr = 0, ddata = 0, dundo = 0, dntx = 0, dscr = 0, dfailed = 0;
    {
        LOCK(cs_main);
        const auto& cset = s.CS().setBlockIndexCandidates;
        cand_count = cset.size();
        cand_sorted = std::is_sorted(cset.begin(), cset.end(), node::CBlockIndexWorkComparator());
        std::set<const CBlockIndex*> cs(cset.begin(), cset.end());
        std::set<const CBlockIndex*> ul;
        for (const auto& [p, c] : s.CM().m_blockman.m_blocks_unlinked) ul.insert(c);
        std::set<int> withdata;
        for (int id = 0; id < kN; ++id) {
            const CBlockIndex* x = s.Index(id);
            if (!x) continue;
            uint32_t bit = 1u << id;
            hdr |= bit;
            if (x->nStatus & BLOCK_HAVE_DATA) {
                data |= bit;
                s.owner[x->nFile] = id;
                withdata.insert(id);
                s.pruned.erase(id);
            }
            if (x->nStatus & BLOCK_HAVE_UNDO) undo |= bit;
            if (x->nTx != 0) ntx |= bit;
            if ((x->nStatus & BLOCK_VALID_MASK) >= BLOCK_VALID_SCRIPTS) scr |= bit;
            if (x->HaveNumChainTxs()) ctc |= bit;
            if (x->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)) failed |= bit;
            if (cs.count(x)) {
                cand |= bit;
                ++cand_mapped;
            }
            if (ul.count(x)) unl |= bit;
            if (kSoftFork && !kBip9 && id > 0 && DeploymentActiveAt(*x, s.CM(), Consensus::DEPLOYMENT_HEIGHTINCB)) {
                sf_active |= bit;
            }
            if (kBip9) {
                const auto& consensus = s.CM().GetConsensus();
                if (id > 0 && DeploymentActiveAt(*x, s.CM(), Consensus::DEPLOYMENT_TESTDUMMY)) bip9_at |= bit;
                if (DeploymentActiveAfter(x, s.CM(), Consensus::DEPLOYMENT_TESTDUMMY)) bip9_after |= bit;
                BIP9Info info = s.CM().m_versionbitscache.Info(*x, consensus, Consensus::DEPLOYMENT_TESTDUMMY);
                core_vb_cur[id] = info.current_state;
                core_vb_next[id] = info.next_state;
                core_vb_since_cur[id] = info.since;
                VersionBitsConditionChecker checker{consensus, Consensus::DEPLOYMENT_TESTDUMMY};
                ThresholdConditionCache tmp_cache;
                core_vb_since_next[id] = checker.GetStateSinceHeightFor(x, tmp_cache);
            }
            seq[id] = x->nSequenceId;
            ptr[id] = x;
        }
        auto tit = g_blks.id_of.find(s.CM().ActiveChain().Tip()->GetBlockHash());
        if (tit != g_blks.id_of.end()) tip = tit->second;
        auto bit = g_blks.id_of.find(s.CM().m_best_header->GetBlockHash());
        if (bit != g_blks.id_of.end()) bh = bit->second;
        const CBlockIndex* best_inv = static_cast<const ChainmanAcc&>(s.CM()).BestInv();
        if (best_inv) {
            auto biit = g_blks.id_of.find(best_inv->GetBlockHash());
            if (biit != g_blks.id_of.end()) bi = biit->second;
        } else {
            bi = -1;
        }
        nseq = s.CM().nBlockSequenceId;
        nrev = s.CM().nBlockReverseSequenceId;
        const arith_uint256 gw = s.CM().ActiveChain().Genesis()->nChainWork;
        lpw = (s.CM().nLastPreciousChainwork / gw).GetLow64();
        hpr = s.CM().m_blockman.m_have_pruned;
        halt = s.fx->m_node.exit_status.load() != EXIT_SUCCESS;
        if (kDisk) {
            auto dtit = g_blks.id_of.find(s.CS().CoinsDB().GetBestBlock());
            if (dtit != g_blks.id_of.end()) dtip = dtit->second;
            for (int id = 0; id < kN; ++id) {
                CDiskBlockIndex di;
                if (!s.CM().m_blockman.m_block_tree_db->Read(std::make_pair(uint8_t{'b'}, g_blks.hash[id]), di)) continue;
                uint32_t bit = 1u << id;
                dhdr |= bit;
                if (di.nStatus & BLOCK_HAVE_DATA) ddata |= bit;
                if (di.nStatus & BLOCK_HAVE_UNDO) dundo |= bit;
                if (di.nTx != 0) dntx |= bit;
                if ((di.nStatus & BLOCK_VALID_MASK) >= BLOCK_VALID_SCRIPTS) dscr |= bit;
                if (di.nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)) dfailed |= bit;
            }
        }
        if (kPrune) {
            for (const auto& [f, id] : s.owner) {
                const fs::path p = s.CM().m_blockman.GetBlockPosFilename(FlatFilePos{f, 0});
                std::error_code ec;
                if ((withdata.count(id) || s.pruned.count(id)) && fs::exists(p) && fs::file_size(p, ec) > 0 && !ec) {
                    files |= (1u << id);
                }
            }
        }
    }
    const int flushes = s.flush_obs.flushes.load();
    if (flushes != s.expected_flushes) {
        return report_mismatch(s, act, "flushes expected=" + std::to_string(s.expected_flushes) + " core=" + std::to_string(flushes));
    }
    if (!halt && !m.seqChangedInSet && !cand_sorted) return report_mismatch(s, act, "candidates not sorted");
    if (tip != m.tip) return report_mismatch(s, act, "tip model=" + std::to_string(m.tip) + " core=" + std::to_string(tip));
    const bool is_init = act && std::strcmp(act, "Init") == 0;
    const bool is_hdr = act && std::strncmp(act, "ActHdr_", 7) == 0;
    const bool is_recon = act && std::strncmp(act, "ActRecon_", 9) == 0;
    const bool is_restart = act && std::strcmp(act, "ActRestart_0") == 0;
    if (is_hdr) {
        if (bh != m.bh) return report_mismatch(s, act, "bh model=" + std::to_string(m.bh) + " core=" + std::to_string(bh));
    } else {
        uint32_t valid_hdr = m.hdr & ~m.failed;
        bool bh_ok = (bh >= 0 && bh < kN) && (((valid_hdr >> bh) & 1u) != 0) && (kCW[bh] == kCW[m.bh]);
        if (!bh_ok) return report_mismatch(s, act, "bh model=" + std::to_string(m.bh) + " core=" + std::to_string(bh));
        if (!is_init && !is_recon && !is_restart && s.last_bh >= 0 && (((m.failed >> s.last_bh) & 1u) == 0) && bh != s.last_bh) {
            return report_mismatch(s, act, "bh changed prev=" + std::to_string(s.last_bh) + " core=" + std::to_string(bh));
        }
    }
    s.last_bh = bh;
    if (is_restart) {
        bool bi_ok = (m.bestInv == -1) ? (bi == -1)
                                       : (bi >= 0 && bi < kN && (((m.failed >> bi) & 1u) != 0) && kCW[bi] == kCW[m.bestInv]);
        if (!bi_ok) return report_mismatch(s, act, "bestInv model=" + std::to_string(m.bestInv) + " core=" + std::to_string(bi));
    } else {
        if (bi != m.bestInv) return report_mismatch(s, act, "bestInv model=" + std::to_string(m.bestInv) + " core=" + std::to_string(bi));
    }
    if (hdr != m.hdr) return report_mismatch(s, act, "hdr mismatch");
    if (data != m.data) return report_mismatch(s, act, "data mismatch");
    if (undo != m.undo) return report_mismatch(s, act, "undo mismatch");
    if (ntx != m.ntx) return report_mismatch(s, act, "ntx mismatch");
    if (scr != m.scr) return report_mismatch(s, act, "scr mismatch");
    if (ctc != m.ctc) return report_mismatch(s, act, "ctc mismatch");
    if (failed != m.failed) return report_mismatch(s, act, "failed mismatch");
    if (cand_count != cand_mapped) {
        return report_mismatch(s, act, "cand unmapped size=" + std::to_string(cand_count) + " mapped=" + std::to_string(cand_mapped));
    }
    if (cand != m.cand) {
        return report_mismatch(s, act, "cand model=" + std::to_string(m.cand) + " core=" + std::to_string(cand));
    }
    if (unl != m.unl) return report_mismatch(s, act, "unl mismatch");
    for (int id = 0; id < kN; ++id) {
        if (((m.hdr >> id) & 1u) && seq[id] != m.seq[id]) {
            return report_mismatch(s, act, "seq[" + std::to_string(id) + "] model=" + std::to_string(m.seq[id]) + " core=" + std::to_string(seq[id]));
        }
    }
    for (int a = 0; kAllocOrd && a < kN; ++a) {
        if (!ptr[a]) continue;
        for (int b = a + 1; b < kN; ++b) {
            if (!ptr[b] || kCW[a] != kCW[b]) continue;
            if ((m.ord[a] < m.ord[b]) != (ptr[a] < ptr[b])) {
                return report_mismatch(s, act, "ord[" + std::to_string(a) + "," + std::to_string(b) + "] model=" +
                                       std::to_string(m.ord[a]) + "," + std::to_string(m.ord[b]));
            }
        }
    }
    if (nseq != m.nextSeq) return report_mismatch(s, act, "nextSeq mismatch");
    if (nrev != m.nextRev) return report_mismatch(s, act, "nextRev mismatch");
    if (lpw != m.lastPrecWork) return report_mismatch(s, act, "lastPrecWork mismatch");
    if (hpr != m.havePruned) return report_mismatch(s, act, "havePruned mismatch");
    if (halt != m.halted) return report_mismatch(s, act, "halted mismatch");
    if (kPrune && files != m.data) return report_mismatch(s, act, "files mismatch");
    if (kSoftFork && !kBip9) {
        for (int id = 1; id < kN; ++id) {
            if (((m.hdr >> id) & 1u) == 0) continue;
            bool core_act = ((sf_active >> id) & 1u) != 0;
            bool mod_act = m.vbActive[kPar[id]];
            if (core_act != mod_act) {
                return report_mismatch(s, act, "sfActive[" + std::to_string(id) + "] model=" +
                                       (mod_act ? "1" : "0") + " core=" + (core_act ? "1" : "0"));
            }
        }
    }
    if (kBip9) {
        for (int id = 0; id < kN; ++id) {
            if (((m.hdr >> id) & 1u) == 0) continue;
            const std::string exp_next = vb_state_lower(m.vbState[id]);
            if (core_vb_next[id] != exp_next) {
                return report_mismatch(s, act, "vbState[" + std::to_string(id) + "] model=" +
                                       exp_next + " core=" + core_vb_next[id]);
            }
            if (core_vb_since_next[id] != m.vbSince[id]) {
                return report_mismatch(s, act, "vbSince[" + std::to_string(id) + "] model=" +
                                       std::to_string(m.vbSince[id]) + " core=" + std::to_string(core_vb_since_next[id]));
            }
            const bool core_aft = ((bip9_after >> id) & 1u) != 0;
            if (core_aft != m.vbActive[id]) {
                return report_mismatch(s, act, "bip9After[" + std::to_string(id) + "] model=" +
                                       (m.vbActive[id] ? "1" : "0") + " core=" + (core_aft ? "1" : "0"));
            }
            if (id == 0) {
                if (core_vb_cur[0] != "defined" || core_vb_since_cur[0] != 0) {
                    return report_mismatch(s, act, "vbCur[0] core=" + core_vb_cur[0] +
                                           " since=" + std::to_string(core_vb_since_cur[0]));
                }
            } else {
                const std::string exp_cur = vb_state_lower(m.vbState[kPar[id]]);
                if (core_vb_cur[id] != exp_cur) {
                    return report_mismatch(s, act, "vbCur[" + std::to_string(id) + "] model=" +
                                           exp_cur + " core=" + core_vb_cur[id]);
                }
                if (core_vb_since_cur[id] != m.vbSince[kPar[id]]) {
                    return report_mismatch(s, act, "vbSinceCur[" + std::to_string(id) + "] model=" +
                                           std::to_string(m.vbSince[kPar[id]]) + " core=" + std::to_string(core_vb_since_cur[id]));
                }
                const bool core_at = ((bip9_at >> id) & 1u) != 0;
                const bool mod_at = m.vbActive[kPar[id]];
                if (core_at != mod_at) {
                    return report_mismatch(s, act, "bip9At[" + std::to_string(id) + "] model=" +
                                           (mod_at ? "1" : "0") + " core=" + (core_at ? "1" : "0"));
                }
            }
        }
    }
    if (kDisk) {
        if (dtip != m.dtip || dhdr != m.dhdr || ddata != m.ddata || dundo != m.dundo ||
            dntx != m.dntx || dscr != m.dscr || dfailed != m.dfailed) {
            return report_mismatch(s, act, "disk mismatch");
        }
    }
    return true;
}

int parse_suffix_int(const char* act, const char* prefix)
{
    size_t len = std::strlen(prefix);
    if (std::strncmp(act, prefix, len) != 0) return -1;
    return std::atoi(act + len);
}

enum class StepRes { Ok, Mismatch };

StepRes apply_step(Session& s, const char* act)
{
    if (!act) return StepRes::Mismatch;
    s.path += std::string{" "} + act;
    int id = -1;
    if ((id = parse_suffix_int(act, "ActHdr_")) >= 0) {
        BlockValidationState st;
        std::vector<CBlockHeader> h{static_cast<const CBlockHeader&>(*g_blks.block[id])};
        if (!s.CM().ProcessNewBlockHeaders(h, true, st)) {
            report_mismatch(s, act, "header rejected: " + st.ToString());
            return StepRes::Mismatch;
        }
    } else if ((id = parse_suffix_int(act, "ActBlk_")) >= 0 || (id = parse_suffix_int(act, "ActEarly_")) >= 0) {
        if (s.mut == "pnb") {
            bool nb = false;
            s.CM().ProcessNewBlock(g_blks.block[id], true, true, &nb);
            s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        } else {
            LOCK(cs_main);
            BlockValidationState st;
            CBlockIndex* pindex = nullptr;
            bool nb = false;
            s.CM().AcceptBlock(g_blks.block[id], st, &pindex, true, nullptr, &nb, true);
        }
    } else if ((id = parse_suffix_int(act, "ActMut_")) >= 0) {
        CBlock mb = *g_blks.block[id];
        mb.vtx.push_back(mb.vtx[0]);
        mb.fChecked = false;
        mb.m_checked_merkle_root = false;
        mb.m_checked_witness_commitment = false;
        auto pmb = std::make_shared<const CBlock>(std::move(mb));
        LOCK(cs_main);
        BlockValidationState st;
        CBlockIndex* pindex = nullptr;
        bool nb = false;
        bool ok = s.CM().AcceptBlock(pmb, st, &pindex, true, nullptr, &nb, true);
        if (ok || st.GetResult() != BlockValidationResult::BLOCK_MUTATED) {
            report_mismatch(s, act, "mutated block not rejected as BLOCK_MUTATED: " + st.ToString());
            return StepRes::Mismatch;
        }
        if (s.mut == "poisonmut" && pindex) {
            BlockValidationState fake_st;
            fake_st.Invalid(BlockValidationResult::BLOCK_CONSENSUS, "mut-poison");
            static_cast<ChainstateAcc&>(s.CS()).CallInvalidBlockFound(pindex, fake_st);
        }
    } else if (std::strcmp(act, "ActABC_0") == 0) {
        BlockValidationState st;
        s.CS().ActivateBestChain(st);
        s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    } else if ((id = parse_suffix_int(act, "ActPrec_")) >= 0) {
        CBlockIndex* idx = WITH_LOCK(cs_main, return s.Index(id));
        BlockValidationState st;
        s.CS().PreciousBlock(st, idx);
        s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    } else if ((id = parse_suffix_int(act, "ActInv_")) >= 0) {
        CBlockIndex* idx = WITH_LOCK(cs_main, return s.Index(id));
        BlockValidationState st;
        s.CS().InvalidateBlock(st, idx);
        s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    } else if ((id = parse_suffix_int(act, "ActRecon_")) >= 0) {
        LOCK(cs_main);
        s.CS().ResetBlockFailureFlags(s.Index(id));
        if (s.mut != "nobh") s.CM().RecalculateBestHeader();
    } else if (std::strcmp(act, "ActFlush_0") == 0) {
        {
            LOCK(cs_main);
            s.CS().ForceFlushStateToDisk();
        }
        ++s.expected_flushes;
    } else if (std::strcmp(act, "ActFlushCrash_0") == 0) {
        LOCK(cs_main);
        s.CM().m_blockman.WriteBlockIndexDB();
        s.crash_marker = std::make_pair(s.CS().m_chain.Tip()->GetBlockHash(), s.CS().CoinsDB().GetBestBlock());
    } else if ((id = parse_suffix_int(act, "ActPrune_")) >= 0) {
        int f = -1;
        {
            LOCK(cs_main);
            CBlockIndex* x = s.Index(id);
            if (!x || !(x->nStatus & BLOCK_HAVE_DATA)) {
                report_mismatch(s, act, "prune of block without data");
                return StepRes::Mismatch;
            }
            f = x->nFile;
            auto& bm = s.CM().m_blockman;
            bm.PruneOneBlockFile(f);
            s.pruned.insert(id);
            if (!bm.m_have_pruned) {
                bm.m_block_tree_db->WriteFlag("prunedblockfiles", true);
                bm.m_have_pruned = true;
            }
            s.CS().ForceFlushStateToDisk();
        }
        ++s.expected_flushes;
        if (s.mut != "nounlink") s.CM().m_blockman.UnlinkPrunedFiles({f});
    } else if (std::strcmp(act, "ActConnectFail_0") == 0) {
        {
            LOCK(cs_main);
            s.CS().m_coinstip_cache_size_bytes = 0;
            const int f = s.CM().ActiveChain().Tip()->nFile;
            const fs::path p = s.CM().m_blockman.GetBlockPosFilename(FlatFilePos{f, 0});
            ::chmod(p.c_str(), 0444);
            s.ro_files.push_back(p);
        }
        BlockValidationState st;
        if (s.CS().ActivateBestChain(st)) {
            report_mismatch(s, act, "ActivateBestChain succeeded on flush fail");
            return StepRes::Mismatch;
        }
        s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    } else if (std::strcmp(act, "ActDiscFail_0") == 0) {
        CBlockIndex* idx = nullptr;
        {
            LOCK(cs_main);
            s.CS().m_coinstip_cache_size_bytes = 0;
            idx = s.CM().ActiveChain().Tip();
            const int f = idx->nFile;
            const fs::path p = s.CM().m_blockman.GetBlockPosFilename(FlatFilePos{f, 0});
            ::chmod(p.c_str(), 0444);
            s.ro_files.push_back(p);
        }
        BlockValidationState st;
        s.CS().InvalidateBlock(st, idx);
        s.fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    } else if (std::strcmp(act, "ActCorruptPow_0") == 0 || std::strcmp(act, "ActCorruptVal_0") == 0) {
        const bool is_pow = std::strcmp(act, "ActCorruptPow_0") == 0;
        ModelObs m = read_model();
        uint32_t aos = 0;
        for (int x = m.dtip; x >= 0; x = kPar[x]) aos |= (1u << x);
        uint32_t cand_corrupt = m.dhdr & ~aos;
        int target_id = -1;
        for (int i = kN - 1; i >= 1; --i) {
            if ((cand_corrupt >> i) & 1u) {
                target_id = i;
                break;
            }
        }
        if (target_id < 0) {
            report_mismatch(s, act, "no corrupt target");
            return StepRes::Mismatch;
        }
        std::string err;
        try {
            s.fx->Restart([&] {
                DBParams dbp{
                    .path = s.fx->m_args.GetDataDirNet() / "blocks" / "index",
                    .cache_bytes = 1 << 20,
                    .memory_only = false,
                    .wipe_data = false,
                };
                CDBWrapper db{dbp};
                const auto key = std::make_pair(uint8_t{'b'}, g_blks.hash[target_id]);
                if (is_pow) {
                    CDiskBlockIndex di;
                    if (!db.Read(key, di)) throw std::runtime_error{"missing key for pow corrupt"};
                    di.nBits = 0x1d00ffff;
                    db.Write(key, di, true);
                } else {
                    db.Write(key, uint8_t{0}, true);
                }
            });
        } catch (const std::runtime_error& e) {
            err = e.what();
        }
        const bool failed = !err.empty();
        if (failed != m.replayFailed) {
            report_mismatch(s, act, std::string{"corrupt restart failed model="} + (m.replayFailed ? "1" : "0") + " core=" + (failed ? "1 " + err : "0"));
            return StepRes::Mismatch;
        }
        return StepRes::Ok;
    } else if (std::strcmp(act, "ActRestart_0") == 0) {
        std::string err;
        auto marker = s.crash_marker;
        s.crash_marker.reset();
        try {
            if (marker.has_value()) {
                s.fx->Restart([&] {
                    DBParams dbp{
                        .path = s.fx->m_args.GetDataDirNet() / "chainstate",
                        .cache_bytes = 1 << 20,
                        .memory_only = false,
                        .wipe_data = false,
                    };
                    CDBWrapper db{dbp};
                    CDBBatch batch{db};
                    batch.Erase(uint8_t{'B'});
                    batch.Write(uint8_t{'H'}, std::vector<uint256>{marker->first, marker->second});
                    db.WriteBatch(batch, true);
                });
            } else {
                s.fx->Restart();
            }
        } catch (const std::runtime_error& e) {
            err = e.what();
        }
        const bool failed = !err.empty();
        ModelObs m = read_model();
        if (failed != m.replayFailed) {
            report_mismatch(s, act, std::string{"restart failed model="} + (m.replayFailed ? "1" : "0") + " core=" + (failed ? "1 " + err : "0"));
            return StepRes::Mismatch;
        }
        if (failed) return StepRes::Ok;
    } else {
        std::fprintf(stderr, "chain unknown action: %s\n", act);
        std::abort();
    }
    ModelObs m = read_model();
    if (!check_state(s, m, act)) return StepRes::Mismatch;
    return StepRes::Ok;
}

int on_bfs_reset(void* raw, size_t)
{
    auto* s = static_cast<Session*>(raw);
    s->reset();
    ModelObs m = read_model();
    return s->record_check(check_state(*s, m, "Init"));
}

int on_bfs_step(void* raw, const char* act_name, size_t, size_t)
{
    auto* s = static_cast<Session*>(raw);
    StepRes r = apply_step(*s, act_name);
    return s->record_check(r == StepRes::Ok);
}

size_t on_bfs_save(void* raw, void** buf)
{
    auto* s = static_cast<Session*>(raw);
    s->detach_fx();
    cleanup_pid_tmp();
    return s->save(buf);
}

int run_bfs_mode()
{
    Session s;
    s.mut = env_str("CHAINSELECT_LINK_MUT", "none");
    int rc = run_bfs_ctx(on_bfs_reset, on_bfs_step, s, on_bfs_save);
    s.detach_fx();
    cleanup_pid_tmp();
    return rc;
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size == 0) return 0;
    size_t pos = 0;
    auto take = [&]() -> uint64_t {
        uint64_t v = 0;
        for (int i = 0; i < 2 && pos < size; ++i) v = (v << 8) | data[pos++];
        return v;
    };
    if (tlac_fuzz_reset(take()) != TLAC_OK) return 0;
    Session s;
    s.mut = "none";
    s.abort_on_mismatch = true;
    s.reset();
    ModelObs m0 = read_model();
    check_state(s, m0, "Init");
    constexpr size_t kMaxSteps = 64;
    for (size_t step = 0; step < kMaxSteps && pos < size; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) break;
        size_t cnt = tlac_fuzz_next_count();
        if (cnt == 0) break;
        size_t idx = take() % cnt;
        if (tlac_fuzz_select_next(idx) != TLAC_OK) break;
        const char* act = tlac_fuzz_last_act_name();
        apply_step(s, act);
    }
    return 0;
}

#endif

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
