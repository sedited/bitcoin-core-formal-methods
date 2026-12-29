#ifndef TOOLS_FUZZ_CORE_NODE_ENV_H
#define TOOLS_FUZZ_CORE_NODE_ENV_H

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <filesystem>
#include <functional>
#include <memory>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <interfaces/chain.h>
#include <kernel/caches.h>
#include <kernel/mempool_options.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <sync.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/byte_units.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <util/task_runner.h>
#include <validation.h>
#include <validationinterface.h>

namespace tlac_core_env {

inline void create_dirs(const fs::path& dir)
{
    for (int attempt = 0; attempt < 64; ++attempt) {
        std::error_code ec;
        fs::create_directories(dir, ec);
        if (!ec) return;
        if (ec == std::errc::interrupted) continue;
        std::fprintf(stderr, "create_dirs failed (%s): %s\n", fs::PathToString(dir).c_str(), ec.message().c_str());
        std::abort();
    }
    std::fprintf(stderr, "create_dirs failed (%s): too many EINTR retries\n", fs::PathToString(dir).c_str());
    std::abort();
}

inline std::error_code copy_sparse_file(const fs::path& src, const fs::path& dst)
{
    int in = ::open(fs::PathToString(src).c_str(), O_RDONLY | O_CLOEXEC);
    if (in < 0) return std::error_code(errno, std::generic_category());
    int out = ::open(fs::PathToString(dst).c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    if (out < 0) {
        std::error_code ec(errno, std::generic_category());
        ::close(in);
        return ec;
    }
    std::error_code ec;
    off_t size = ::lseek(in, 0, SEEK_END);
    if (size < 0 || ::ftruncate(out, size) != 0) ec = std::error_code(errno, std::generic_category());
    std::vector<char> buf(1 << 16);
    off_t pos = 0;
    while (!ec && pos < size) {
        off_t data = ::lseek(in, pos, SEEK_DATA);
        if (data < 0) {
            if (errno != ENXIO) ec = std::error_code(errno, std::generic_category());
            break;
        }
        off_t hole = ::lseek(in, data, SEEK_HOLE);
        if (hole < 0) {
            ec = std::error_code(errno, std::generic_category());
            break;
        }
        for (off_t off = data; !ec && off < hole;) {
            size_t want = static_cast<size_t>(std::min<off_t>(hole - off, static_cast<off_t>(buf.size())));
            ssize_t got = ::pread(in, buf.data(), want, off);
            if (got <= 0) {
                ec = got < 0 ? std::error_code(errno, std::generic_category()) : std::make_error_code(std::errc::io_error);
                break;
            }
            for (ssize_t done = 0; done < got;) {
                ssize_t put = ::pwrite(out, buf.data() + done, static_cast<size_t>(got - done), off + done);
                if (put < 0) {
                    ec = std::error_code(errno, std::generic_category());
                    break;
                }
                done += put;
            }
            off += got;
        }
        pos = hole;
    }
    ::close(in);
    if (::close(out) != 0 && !ec) ec = std::error_code(errno, std::generic_category());
    return ec;
}

inline std::error_code copy_tree_sparse(const fs::path& src, const fs::path& dst)
{
    std::error_code ec;
    for (fs::recursive_directory_iterator it(src, ec), end; !ec && it != end; it.increment(ec)) {
        fs::path to = dst / fs::path{std::filesystem::relative(it->path(), src, ec)};
        if (ec) break;
        if (it->is_directory(ec)) {
            fs::create_directories(to, ec);
        } else if (!ec && it->is_regular_file(ec)) {
            ec = copy_sparse_file(it->path(), to);
        }
    }
    return ec;
}

inline void copy_dir(const fs::path& src, const fs::path& dst)
{
    for (int attempt = 0; attempt < 64; ++attempt) {
        std::error_code ec;
        fs::remove_all(dst, ec);
        if (ec == std::errc::interrupted) continue;
        if (ec) {
            std::fprintf(stderr, "copy_dir remove_all failed (%s): %s\n", fs::PathToString(dst).c_str(), ec.message().c_str());
            std::abort();
        }
        fs::create_directories(dst, ec);
        if (ec == std::errc::interrupted) continue;
        if (ec) {
            std::fprintf(stderr, "copy_dir create_directories failed (%s): %s\n", fs::PathToString(dst).c_str(), ec.message().c_str());
            std::abort();
        }
        fs::copy(src, dst, fs::copy_options::recursive | fs::copy_options::overwrite_existing, ec);
        if (ec == std::errc::interrupted) continue;
        if (ec) {
            std::fprintf(stderr, "copy_dir copy failed (%s -> %s): %s\n", fs::PathToString(src).c_str(), fs::PathToString(dst).c_str(), ec.message().c_str());
            std::abort();
        }
        return;
    }
    std::fprintf(stderr, "copy_dir failed (%s -> %s): too many EINTR retries\n", fs::PathToString(src).c_str(), fs::PathToString(dst).c_str());
    std::abort();
}

inline void copy_dir_sparse(const fs::path& src, const fs::path& dst)
{
    for (int attempt = 0; attempt < 64; ++attempt) {
        std::error_code ec;
        fs::remove_all(dst, ec);
        if (ec == std::errc::interrupted) continue;
        if (ec) {
            std::fprintf(stderr, "copy_dir_sparse remove_all failed (%s): %s\n", fs::PathToString(dst).c_str(), ec.message().c_str());
            std::abort();
        }
        fs::create_directories(dst, ec);
        if (ec == std::errc::interrupted) continue;
        if (ec) {
            std::fprintf(stderr, "copy_dir_sparse create_directories failed (%s): %s\n", fs::PathToString(dst).c_str(), ec.message().c_str());
            std::abort();
        }
        ec = copy_tree_sparse(src, dst);
        if (ec == std::errc::interrupted) continue;
        if (ec) {
            std::fprintf(stderr, "copy_dir_sparse copy failed (%s -> %s): %s\n", fs::PathToString(src).c_str(), fs::PathToString(dst).c_str(), ec.message().c_str());
            std::abort();
        }
        return;
    }
    std::fprintf(stderr, "copy_dir_sparse failed (%s -> %s): too many EINTR retries\n", fs::PathToString(src).c_str(), fs::PathToString(dst).c_str());
    std::abort();
}

struct DirGuard {
    fs::path dir;
    pid_t owner{0};
    ~DirGuard()
    {
        if (!dir.empty() && (owner == 0 || ::getpid() == owner)) {
            std::error_code ec;
            fs::remove_all(dir, ec);
        }
    }
};

class ManualTaskRunner final : public util::TaskRunnerInterface {
public:
    std::deque<std::function<void()>> q;
    std::function<void()> in_flight;
    bool auto_flush{false};
    size_t flush_limit{0};

    void insert(std::function<void()> func) override
    {
        q.push_back(std::move(func));
        if (auto_flush || (flush_limit > 0 && q.size() > flush_limit)) {
            flush();
        }
    }

    void flush() override
    {
        while (!q.empty()) {
            auto fn = std::move(q.front());
            q.pop_front();
            fn();
        }
    }

    size_t size() override { return q.size(); }

    bool step_one()
    {
        if (q.empty()) return false;
        auto fn = std::move(q.front());
        q.pop_front();
        fn();
        return true;
    }

    bool pop_start()
    {
        if (q.empty() || in_flight) return false;
        in_flight = std::move(q.front());
        q.pop_front();
        return true;
    }

    bool run_finish()
    {
        if (!in_flight) return false;
        auto fn = std::move(in_flight);
        in_flight = nullptr;
        fn();
        return true;
    }

    void clear()
    {
        q.clear();
        in_flight = nullptr;
        auto_flush = false;
    }
};

struct AutoFlushGuard {
    ManualTaskRunner* r;
    bool prev;
    explicit AutoFlushGuard(ManualTaskRunner* runner) : r(runner), prev(runner ? runner->auto_flush : false)
    {
        if (r) r->auto_flush = true;
    }
    ~AutoFlushGuard()
    {
        if (r) r->auto_flush = prev;
    }
};

inline std::shared_ptr<const CBlock> mine_block(
    const CBlock& prev,
    uint32_t time_delta,
    std::vector<CTransactionRef> vtx,
    const Consensus::Params& consensus)
{
    CBlock blk;
    blk.nVersion = 0x20000000;
    blk.hashPrevBlock = prev.GetHash();
    blk.nTime = prev.nTime + time_delta;
    blk.nBits = prev.nBits;
    blk.nNonce = 0;
    blk.vtx = std::move(vtx);
    blk.hashMerkleRoot = BlockMerkleRoot(blk);
    while (!CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) {
        ++blk.nNonce;
    }
    return std::make_shared<const CBlock>(blk);
}

inline CTransactionRef make_coinbase(int height, int tag, std::vector<CTxOut> vout, bool include_tag = true)
{
    CMutableTransaction cb;
    cb.vin.resize(1);
    cb.vin[0].prevout.SetNull();
    if (include_tag) {
        cb.vin[0].scriptSig = CScript() << height << tag << OP_0;
    } else {
        cb.vin[0].scriptSig = CScript() << height << OP_0;
    }
    cb.vout = std::move(vout);
    return MakeTransactionRef(std::move(cb));
}

inline std::shared_ptr<const CBlock> make_regtest_block(
    const CBlock& prev,
    int height,
    const std::vector<CTransactionRef>& extra_txs,
    CAmount fees,
    uint32_t time_off,
    const CScript& cb_spk,
    const Consensus::Params& consensus,
    int pad_chunks = 0,
    size_t chunk_bytes = 0,
    bool include_tag = true,
    const ChainstateManager* chainman = nullptr,
    const CBlockIndex* prev_idx = nullptr)
{
    std::vector<CTxOut> cb_vout;
    cb_vout.emplace_back(GetBlockSubsidy(height, consensus) + fees, cb_spk);
    for (int k = 0; k < pad_chunks; ++k) {
        std::vector<unsigned char> pad(chunk_bytes, static_cast<unsigned char>((height + k) & 0xff));
        cb_vout.emplace_back(0, CScript() << OP_RETURN << pad);
    }
    std::vector<CTransactionRef> vtx;
    vtx.reserve(1 + extra_txs.size());
    vtx.push_back(make_coinbase(height, static_cast<int>(time_off), std::move(cb_vout), include_tag));
    for (const auto& tx : extra_txs) vtx.push_back(tx);

    CBlock blk;
    blk.nVersion = 0x20000000;
    blk.hashPrevBlock = prev.GetHash();
    blk.nTime = prev.nTime + 60 + time_off;
    blk.nBits = prev.nBits;
    blk.nNonce = 0;
    blk.vtx = std::move(vtx);
    if (!extra_txs.empty() && chainman != nullptr && prev_idx != nullptr) {
        chainman->GenerateCoinbaseCommitment(blk, prev_idx);
    }
    blk.hashMerkleRoot = BlockMerkleRoot(blk);
    while (!CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) {
        ++blk.nNonce;
    }
    return std::make_shared<const CBlock>(blk);
}

inline std::shared_ptr<const CBlock> make_fork_block(
    const CBlock& prev,
    int height,
    int tag,
    const Consensus::Params& consensus)
{
    return mine_block(
        prev,
        static_cast<uint32_t>(60 + tag),
        {make_coinbase(height, tag, {CTxOut(50 * COIN, CScript() << OP_TRUE)})},
        consensus);
}

inline std::shared_ptr<const CBlock> read_tip_block(ChainstateManager& chainman)
{
    LOCK(::cs_main);
    const CBlockIndex* tip = chainman.ActiveTip();
    if (!tip) std::abort();
    CBlock blk;
    if (!chainman.m_blockman.ReadBlock(blk, *tip)) std::abort();
    return std::make_shared<const CBlock>(blk);
}

enum class SignalMode {
    NONE,
    IMMEDIATE,
    MANUAL,
};

struct NodeEnvOptions {
    bool use_global_args{false};
    bool create_blocks_dir{true};
    bool reset_interrupt{false};
    SignalMode signals{SignalMode::NONE};
    bool manual_auto_flush{false};
    bool mempool_signals{false};
    CValidationInterface* register_interface{nullptr};
    int worker_threads_num{-1};
    size_t script_cache_bytes{0};
    size_t sig_cache_bytes{0};
    bool use_xor{false};
    uint64_t prune_target{0};
    bool fast_prune{false};
    size_t block_tree_cache_bytes{2_MiB};
    size_t coins_cache_bytes{12_MiB};
    bool prune{false};
    int check_blocks{0};
    bool activate_best_chain{true};
    bool clear_runner_after_load{false};
    bool sync_signals_after_load{false};
    bool make_chain_interface{false};
    bool flush_all_chainstates{false};
    bool unregister_all_on_stop{false};
};

struct CoreNodeEnv {
    fs::path datadir;
    ArgsManager local_args;
    std::unique_ptr<const CChainParams> params;
    util::SignalInterrupt interrupt;
    ManualTaskRunner* runner{nullptr};
    CValidationInterface* registered_interface{nullptr};
    bool flush_all_chainstates{false};
    bool unregister_all_on_stop{false};
    node::NodeContext ctx;
    std::unique_ptr<interfaces::Chain> chain;

    bool Start(const fs::path& dir, const NodeEnvOptions& opts = {})
    {
        Stop(false);
        if (opts.reset_interrupt) (void)interrupt.reset();
        datadir = dir;
        flush_all_chainstates = opts.flush_all_chainstates;
        unregister_all_on_stop = opts.unregister_all_on_stop;
        if (opts.create_blocks_dir) create_dirs(datadir / "blocks");

        if (opts.use_global_args) {
            params = CreateChainParams(gArgs, ChainType::REGTEST);
        } else {
            params = CreateChainParams(local_args, ChainType::REGTEST);
            ctx.args = &local_args;
        }
        ctx.shutdown_signal = &interrupt;
        ctx.shutdown_request = [this]() { return interrupt(); };
        ctx.exit_status = 0;
        ctx.warnings = std::make_unique<node::Warnings>();
        ctx.notifications = std::make_unique<node::KernelNotifications>(
            [this]() { return interrupt(); }, ctx.exit_status, *ctx.warnings);
        ctx.notifications->m_shutdown_on_fatal_error = false;

        if (opts.signals == SignalMode::IMMEDIATE) {
            runner = nullptr;
            ctx.validation_signals = std::make_unique<ValidationSignals>(
                std::make_unique<util::ImmediateTaskRunner>());
        } else if (opts.signals == SignalMode::MANUAL) {
            auto tr = std::make_unique<ManualTaskRunner>();
            tr->auto_flush = opts.manual_auto_flush;
            runner = tr.get();
            ctx.validation_signals = std::make_unique<ValidationSignals>(std::move(tr));
        } else {
            runner = nullptr;
            ctx.validation_signals.reset();
        }

        if (opts.register_interface && ctx.validation_signals) {
            registered_interface = opts.register_interface;
            ctx.validation_signals->RegisterValidationInterface(registered_interface);
        }

        kernel::MemPoolOptions mp_opts{};
        if (opts.mempool_signals) mp_opts.signals = ctx.validation_signals.get();
        bilingual_str mp_err;
        ctx.mempool = std::make_unique<CTxMemPool>(mp_opts, mp_err);

        ChainstateManager::Options cm_opts{
            .chainparams = *params,
            .datadir = datadir,
            .check_block_index = 0,
            .notifications = *ctx.notifications,
            .signals = ctx.validation_signals.get(),
        };
        if (opts.worker_threads_num >= 0) {
            cm_opts.worker_threads_num = opts.worker_threads_num;
            cm_opts.prevoutfetch_threads_num = opts.worker_threads_num;
        }
        if (opts.script_cache_bytes > 0) cm_opts.script_execution_cache_bytes = opts.script_cache_bytes;
        if (opts.sig_cache_bytes > 0) cm_opts.signature_cache_bytes = opts.sig_cache_bytes;

        node::BlockManager::Options bm_opts{
            .chainparams = cm_opts.chainparams,
            .use_xor = opts.use_xor,
            .prune_target = opts.prune_target,
            .fast_prune = opts.fast_prune,
            .blocks_dir = datadir / "blocks",
            .notifications = cm_opts.notifications,
            .block_tree_db_params = DBParams{
                .path = datadir / "blocks" / "index",
                .cache_bytes = opts.block_tree_cache_bytes,
                .memory_only = false,
            },
        };
        ctx.chainman = std::make_unique<ChainstateManager>(interrupt, cm_opts, bm_opts);

        kernel::CacheSizes cache_sizes{opts.coins_cache_bytes};
        node::ChainstateLoadOptions load_opts;
        load_opts.mempool = ctx.mempool.get();
        load_opts.coins_db_in_memory = false;
        load_opts.wipe_chainstate_db = false;
        load_opts.prune = opts.prune;
        if (opts.check_blocks >= 0) load_opts.check_blocks = opts.check_blocks;

        auto [status, err] = node::LoadChainstate(*ctx.chainman, cache_sizes, load_opts);
        if (status != node::ChainstateLoadStatus::SUCCESS) return false;
        if (opts.activate_best_chain && ctx.chainman->ActiveTip() == nullptr) {
            BlockValidationState state;
            if (!ctx.chainman->ActiveChainstate().ActivateBestChain(state)) return false;
        }
        if (opts.clear_runner_after_load && runner) {
            runner->q.clear();
        }
        if (opts.sync_signals_after_load && ctx.validation_signals) {
            ctx.validation_signals->SyncWithValidationInterfaceQueue();
        }
        if (opts.make_chain_interface) {
            chain = interfaces::MakeChain(ctx);
        }
        return true;
    }

    void Stop(bool flush_first = false)
    {
        chain.reset();
        if (runner) {
            runner->clear();
        }
        if (ctx.validation_signals && unregister_all_on_stop) {
            ctx.validation_signals->UnregisterAllValidationInterfaces();
            registered_interface = nullptr;
        }
        if (ctx.chainman) {
            if (flush_first) {
                LOCK(::cs_main);
                if (flush_all_chainstates) {
                    for (auto& cs : ctx.chainman->m_chainstates) {
                        if (cs && cs->m_assumeutxo != Assumeutxo::INVALID && cs->CanFlushToDisk()) {
                            cs->ForceFlushStateToDisk();
                        }
                    }
                } else {
                    ctx.chainman->ActiveChainstate().ForceFlushStateToDisk();
                }
            }
            ctx.chainman.reset();
        }
        if (registered_interface && ctx.validation_signals) {
            ctx.validation_signals->UnregisterValidationInterface(registered_interface);
        }
        registered_interface = nullptr;
        ctx.mempool.reset();
        ctx.validation_signals.reset();
        runner = nullptr;
        ctx.notifications.reset();
        ctx.warnings.reset();
        ctx.shutdown_request = nullptr;
        ctx.shutdown_signal = nullptr;
        ctx.args = nullptr;
        params.reset();
    }

    ~CoreNodeEnv() { Stop(false); }
};

#ifdef BITCOIN_TEST_UTIL_SETUP_COMMON_H

struct DiskTestChain100Setup : TestChain100Setup {
    explicit DiskTestChain100Setup(std::vector<const char*> extra_args = {})
        : TestChain100Setup{
              ChainType::REGTEST,
              TestOpts{
                  .extra_args = std::move(extra_args),
                  .coins_db_in_memory = false,
                  .block_tree_db_in_memory = false,
              }} {}
};

struct DiskTestingSetup : TestingSetup {
    DiskTestingSetup()
        : TestingSetup{
              ChainType::REGTEST,
              TestOpts{
                  .coins_db_in_memory = false,
                  .block_tree_db_in_memory = false,
                  .setup_net = false,
              }} {}
};

#endif

}

#endif
