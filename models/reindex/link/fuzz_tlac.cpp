#include "../../../tools/fuzz_tlac_common.h"

#include <chain.h>
#include <chainparams.h>
#include <consensus/consensus.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <flatfile.h>
#include <kernel/notifications_interface.h>
#include <logging.h>
#include <node/block_template_manager.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <test/util/setup_common.h>
#include <util/fs.h>
#include <validation.h>

#include <array>
#include <condition_variable>
#include <cstring>
#include <dlfcn.h>
#include <elf.h>
#include <functional>
#include <link.h>
#include <list>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <sstream>
#include <thread>
#include <util/result.h>
#include <util/signalinterrupt.h>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"reindex_fuzz_tlac"};
};

namespace {

constexpr int kN = 6;
constexpr int kPar[kN] = {-1, 0, 1, 2, 1, 0};
constexpr uint32_t kBadMask = REINDEX_BAD_MASK;
constexpr int kBuf = REINDEX_BUF;

std::vector<std::string> Split(const std::string& s, char sep)
{
    std::vector<std::string> out;
    if (s.empty() || s == "-") return out;
    std::stringstream ss(s);
    std::string item;
    while (std::getline(ss, item, sep)) out.push_back(item);
    return out;
}

struct BlockSet {
    bool ready{false};
    std::vector<std::shared_ptr<const CBlock>> valid;
    std::vector<CBlock> mutated;
    std::map<uint256, int> id_of;

    void ensure(const CChainParams& params)
    {
        if (ready) return;
        valid.resize(kN);
        mutated.resize(kN);

        CBlock gen = params.GenesisBlock();
        valid[0] = std::make_shared<const CBlock>(gen);
        id_of[gen.GetHash()] = 0;
        mutated[0] = gen;
        {
            CMutableTransaction mtx(*mutated[0].vtx[0]);
            mtx.nLockTime ^= 1;
            mutated[0].vtx[0] = MakeTransactionRef(std::move(mtx));
        }

        const auto& consensus = params.GetConsensus();
        for (int b = 1; b < kN; ++b) {
            int p = kPar[b];
            int h = 0;
            for (int x = b; x != 0; x = kPar[x]) ++h;

            CBlock blk;
            blk.nVersion = 0x20000000;
            blk.hashPrevBlock = valid[p]->GetHash();
            blk.nTime = valid[p]->nTime + 60 + b;
            blk.nBits = gen.nBits;
            blk.nNonce = 0;

            CMutableTransaction cb;
            cb.vin.resize(1);
            cb.vin[0].prevout.SetNull();
            cb.vin[0].scriptSig = CScript() << h << b << OP_0;
            cb.vout.resize(1);
            cb.vout[0].nValue = (((kBadMask >> b) & 1u) != 0) ? -1 : 50 * COIN;
            cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
            blk.vtx.push_back(MakeTransactionRef(std::move(cb)));
            blk.hashMerkleRoot = BlockMerkleRoot(blk);

            while (!CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) {
                ++blk.nNonce;
            }

            valid[b] = std::make_shared<const CBlock>(blk);
            id_of[blk.GetHash()] = b;

            mutated[b] = blk;
            CMutableTransaction mtx(*mutated[b].vtx[0]);
            mtx.nLockTime ^= 1;
            mutated[b].vtx[0] = MakeTransactionRef(std::move(mtx));
        }
        ready = true;
    }
};

BlockSet g_bs;

struct FileLayout {
    std::vector<unsigned int> data_pos;
    std::vector<unsigned int> end_pos;
};

void WriteBlockFile(const fs::path& path, const std::vector<std::string>& recs, const BlockSet& bs,
                    const CChainParams& params, FileLayout* fl = nullptr)
{
    fs::create_directories(path.parent_path());
    AutoFile f{fsbridge::fopen(path, "wb")};
    Assert(!f.IsNull());
    const auto& magic = params.MessageStart();
    if (fl) {
        fl->data_pos.clear();
        fl->end_pos.clear();
    }
    unsigned int off = 0;
    for (const auto& r : recs) {
        if (r == "J") {
            uint8_t junk[16] = {0xde, 0xad, 0xbe, 0xef, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8};
            f.write(MakeByteSpan(junk));
            off += 16;
            if (fl) {
                fl->data_pos.push_back(0);
                fl->end_pos.push_back(off);
            }
        } else if (r == "O") {
            uint32_t sz = static_cast<uint32_t>(MAX_BLOCK_SERIALIZED_SIZE) + 1;
            f.write(MakeByteSpan(magic));
            f << sz;
            off += 8;
            if (fl) {
                fl->data_pos.push_back(0);
                fl->end_pos.push_back(off);
            }
        } else {
            int id = std::stoi(r.substr(1));
            const CBlock& blk = (r[0] == 'M') ? bs.mutated[id] : *bs.valid[id];
            DataStream ds{};
            ds << TX_WITH_WITNESS(blk);
            uint32_t sz = static_cast<uint32_t>(ds.size());
            f.write(MakeByteSpan(magic));
            f << sz;
            f.write(ds);
            if (fl) {
                fl->data_pos.push_back(off + 8);
                fl->end_pos.push_back(off + 8 + sz);
            }
            off += 8 + sz;
        }
    }
}

struct Obs {
    bool up{false};
    uint32_t hdr{0};
    uint32_t have{0};
    uint32_t failed{0};
    uint32_t rep{0};
    std::array<int, kN> file;
    std::array<int, kN> slot;
    int tip{-1};
    int cur{0};
    std::vector<int> nsz;
    bool indexed{false};
    bool dbR{false};

    Obs()
    {
        file.fill(-1);
        slot.fill(0);
    }

    bool operator==(const Obs& o) const
    {
        if (up != o.up) return false;
        if (!up) return true;
        return hdr == o.hdr && have == o.have && failed == o.failed && rep == o.rep &&
               file == o.file && slot == o.slot &&
               tip == o.tip && cur == o.cur && nsz == o.nsz &&
               indexed == o.indexed && dbR == o.dbR;
    }
    bool operator!=(const Obs& o) const { return !(*this == o); }
};

struct ModelState {
    Obs obs;
    std::string ph;
    int cx{-1};
    int rf{0};
    int rs{0};
    int es{0};
    uint32_t dbHdr{0};
    int dbTip{-1};
    bool done{false};
    bool tipSet{false};
    std::string iw;
    int bf{1};
    int bdLen{0};
    std::vector<std::vector<int>> disk;
};

struct VarIdx {
    int up, hdr, have, failed, rep, tip, cur, nsz, indexed, dbR;
    int ph, cx, rf, rs, es, dbHdr, dbTip, done, tipSet, iw, disk, bf, bd;
};

VarIdx g_v;

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    tlac_common::init_model();
    g_v.up = tlac_common::var_index("up");
    g_v.hdr = tlac_common::var_index("hdr");
    g_v.have = tlac_common::var_index("have");
    g_v.failed = tlac_common::var_index("failed");
    g_v.rep = tlac_common::var_index("rep");
    g_v.tip = tlac_common::var_index("tip");
    g_v.cur = tlac_common::var_index("cur");
    g_v.nsz = tlac_common::var_index("nsz");
    g_v.indexed = tlac_common::var_index("indexed");
    g_v.dbR = tlac_common::var_index("dbR");
    g_v.ph = tlac_common::var_index("ph");
    g_v.cx = tlac_common::var_index("cx");
    g_v.rf = tlac_common::var_index("rf");
    g_v.rs = tlac_common::var_index("rs");
    g_v.es = tlac_common::var_index("es");
    g_v.dbHdr = tlac_common::var_index("dbHdr");
    g_v.dbTip = tlac_common::var_index("dbTip");
    g_v.done = tlac_common::var_index("done");
    g_v.tipSet = tlac_common::var_index("tipSet");
    g_v.iw = tlac_common::var_index("iw");
    g_v.disk = tlac_common::var_index("disk");
    g_v.bf = tlac_common::var_index("bf");
    g_v.bd = tlac_common::var_index("bd");
}

uint32_t read_set_mask(tlac_v v)
{
    return tlac_common::to_int_mask32(v) & ((1u << kN) - 1u);
}

void read_have_positions(tlac_v v, Obs& obs)
{
    obs.have = 0;
    obs.file.fill(-1);
    obs.slot.fill(0);
    for (int b = 0; b < kN; ++b) {
        tlac_v pos{};
        tlac_v file{};
        tlac_v slot{};
        if (tlac_common::fcn_try_get_int(v, b, &pos) &&
            tlac_common::fcn_try_get_int(pos, 1, &file) &&
            tlac_common::fcn_try_get_int(pos, 2, &slot)) {
            int f = static_cast<int>(tlac_common::as_int(file));
            int sl = static_cast<int>(tlac_common::as_int(slot));
            if (f != -1) {
                obs.have |= (1u << b);
                obs.file[b] = f;
                obs.slot[b] = sl;
            }
        }
    }
}

std::vector<int> read_nsz(tlac_v v)
{
    size_t nf = tlac_v_len(v);
    std::vector<int> out(nf, 0);
    for (size_t f = 0; f < nf; ++f) {
        tlac_v val{};
        if (tlac_common::fcn_try_get_int(v, static_cast<int64_t>(f), &val)) {
            out[f] = static_cast<int>(tlac_common::as_int(val));
        }
    }
    return out;
}

ModelState read_model()
{
    ModelState s{};
    s.obs.up = tlac_common::as_bool(tlac_common::cur_var(g_v.up));
    s.obs.hdr = read_set_mask(tlac_common::cur_var(g_v.hdr));
    read_have_positions(tlac_common::cur_var(g_v.have), s.obs);
    s.obs.failed = read_set_mask(tlac_common::cur_var(g_v.failed));
    s.obs.rep = read_set_mask(tlac_common::cur_var(g_v.rep));
    s.obs.tip = tlac_common::as_i32(tlac_common::cur_var(g_v.tip));
    s.obs.cur = tlac_common::as_i32(tlac_common::cur_var(g_v.cur));
    s.obs.nsz = read_nsz(tlac_common::cur_var(g_v.nsz));
    s.obs.indexed = tlac_common::as_bool(tlac_common::cur_var(g_v.indexed));
    s.obs.dbR = tlac_common::as_bool(tlac_common::cur_var(g_v.dbR));
    const char* phs = tlac_common::as_cstr(tlac_common::cur_var(g_v.ph));
    s.ph = phs ? phs : "";
    s.cx = tlac_common::as_i32(tlac_common::cur_var(g_v.cx));
    s.rf = tlac_common::as_i32(tlac_common::cur_var(g_v.rf));
    s.rs = tlac_common::as_i32(tlac_common::cur_var(g_v.rs));
    s.es = tlac_common::as_i32(tlac_common::cur_var(g_v.es));
    s.dbHdr = read_set_mask(tlac_common::cur_var(g_v.dbHdr));
    s.dbTip = tlac_common::as_i32(tlac_common::cur_var(g_v.dbTip));
    s.done = tlac_common::as_bool(tlac_common::cur_var(g_v.done));
    s.tipSet = tlac_common::as_bool(tlac_common::cur_var(g_v.tipSet));
    const char* iws = tlac_common::as_cstr(tlac_common::cur_var(g_v.iw));
    s.iw = iws ? iws : "";
    s.bf = tlac_common::as_i32(tlac_common::cur_var(g_v.bf));
    s.bdLen = static_cast<int>(tlac_v_len(tlac_common::cur_var(g_v.bd)));
    tlac_v d = tlac_common::cur_var(g_v.disk);
    size_t nf = tlac_v_len(d);
    s.disk.assign(nf, {});
    for (size_t f = 0; f < nf; ++f) {
        tlac_v seq = tlac_common::fcn_get_int(d, static_cast<int64_t>(f));
        size_t n = tlac_v_len(seq);
        for (size_t k = 1; k <= n; ++k) {
            s.disk[f].push_back(static_cast<int>(tlac_common::rec_int(tlac_common::fcn_get_int(seq, static_cast<int64_t>(k)), "b")));
        }
    }
    return s;
}

class LinkNotifications final : public kernel::Notifications {
public:
    kernel::Notifications* inner{nullptr};

    kernel::InterruptResult blockTip(SynchronizationState state, const CBlockIndex& index, double verification_progress) override
    {
        if (inner) return inner->blockTip(state, index, verification_progress);
        return {};
    }

    void headerTip(SynchronizationState state, int64_t height, int64_t timestamp, bool presync) override
    {
        if (inner) inner->headerTip(state, height, timestamp, presync);
        if (on_header_tip) on_header_tip();
    }

    std::function<void()> on_header_tip;

    void progress(const bilingual_str& title, int progress_percent, bool resume_possible) override
    {
        if (inner) inner->progress(title, progress_percent, resume_possible);
    }

    void warningSet(kernel::Warning id, const bilingual_str& message) override
    {
        if (inner) inner->warningSet(id, message);
    }

    void warningUnset(kernel::Warning id) override
    {
        if (inner) inner->warningUnset(id);
    }

    void flushError(const bilingual_str& message) override
    {
        if (inner) inner->flushError(message);
    }

    void fatalError(const bilingual_str& message) override
    {
        if (inner) inner->fatalError(message);
    }
};


enum Zone { kRF = 0, kGenIn = 1, kGenOut = 2, kExt = 3, kAbcs = 4, kEnd = 5 };
constexpr int kEof = 1 << 20;

struct Pt {
    int z{0};
    int f{0};
    int it{0};
    int phase{0};
    int sub{0};
    auto operator<=>(const Pt&) const = default;
};

std::string fmt_pt(const Pt& p)
{
    static const char* kNames[] = {"file", "genesis_in", "genesis_out", "ext", "activate", "end"};
    std::ostringstream oss;
    oss << kNames[p.z];
    if (p.z == kRF || p.z == kExt) {
        oss << "(" << p.f << ",";
        if (p.it == kEof) {
            oss << "eof";
        } else {
            oss << p.it;
        }
        if (p.phase || p.sub) oss << ":" << p.phase << "+" << p.sub;
        oss << ")";
    }
    return oss.str();
}

enum class Caller { kOther, kLoadExt, kImport };

Caller ClassifyCaller(void* ra)
{
    static std::map<void*, Caller> cache;
    auto it = cache.find(ra);
    if (it != cache.end()) return it->second;
    Caller c = Caller::kOther;
    Dl_info di{};
    void* symp = nullptr;
    int got = dladdr1(ra, &di, &symp, RTLD_DL_SYMENT);
    const auto* sym = static_cast<const ElfW(Sym)*>(symp);
    if (got && di.dli_sname && di.dli_saddr && sym) {
        uintptr_t off = reinterpret_cast<uintptr_t>(ra) - reinterpret_cast<uintptr_t>(di.dli_saddr);
        if (off < sym->st_size) {
            if (std::strstr(di.dli_sname, "ChainstateManager21LoadExternalBlockFile")) {
                c = Caller::kLoadExt;
            } else if (std::strstr(di.dli_sname, "node12ImportBlocks")) {
                c = Caller::kImport;
            }
        }
    }
    cache.emplace(ra, c);
    return c;
}

struct Importer {
    std::mutex m;
    std::condition_variable cv;
    std::thread th;
    bool running{false};
    bool paused{false};
    bool done{false};
    bool free_run{false};
    Pt at{};
    int zone{kRF};
    int file{0};
    int it{0};
    int sub{0};

    void Pause(const Pt& p)
    {
        std::unique_lock lk(m);
        if (free_run) return;
        at = p;
        paused = true;
        cv.notify_all();
        cv.wait(lk, [&] { return !paused || free_run; });
    }
};

Importer* g_imp{nullptr};
thread_local bool t_import{false};

using CursorArr = std::array<std::optional<node::BlockfileCursor>, node::BlockfileType::NUM_TYPES>;
CursorArr node::BlockManager::* CursorMember();
template <CursorArr node::BlockManager::* P>
struct CursorAccess {
    friend CursorArr node::BlockManager::* CursorMember() { return P; }
};
template struct CursorAccess<&node::BlockManager::m_blockfile_cursors>;

struct Session {
    std::unique_ptr<TestingSetup> setup;
    LinkNotifications notif;
    std::vector<std::vector<std::string>> lay_recs;
    std::vector<FileLayout> file_layouts;
    std::vector<std::string> ext_recs;
    std::vector<fs::path> ext_paths;
    bool up{false};
    uint32_t core_rep{0};
    bool mut_skip_import{false};
    ModelState prev;
    bool abort_on_mismatch{false};
    Importer imp;
    std::optional<std::list<std::function<void(const std::string&)>>::iterator> log_cb;

    fs::path BlockFilePath(size_t i) const
    {
        char buf[32];
        std::snprintf(buf, sizeof(buf), "blk%05zu.dat", i);
        return setup->m_args.GetBlocksDirPath() / static_cast<const char*>(buf);
    }

    void ImpStart()
    {
        imp.paused = false;
        imp.done = false;
        imp.free_run = false;
        imp.at = Pt{};
        imp.zone = kRF;
        imp.file = 0;
        imp.it = 0;
        imp.sub = 0;
        imp.running = true;
        if (mut_skip_import) {
            imp.done = true;
            return;
        }
        notif.on_header_tip = [this]() {
            if (t_import && g_imp && (g_imp->zone == kRF || g_imp->zone == kExt)) {
                g_imp->Pause(Pt{g_imp->zone, g_imp->file, g_imp->it, 1, 0});
            }
        };
        log_cb = LogInstance().PushBackCallback([this](const std::string& msg) {
            if (!t_import) return;
            const std::string key{"Reindexing block file blk"};
            auto p = msg.find(key);
            if (p != std::string::npos) {
                imp.zone = kRF;
                imp.file = std::stoi(msg.substr(p + key.size(), 5));
                imp.it = 0;
                imp.sub = 0;
            } else if (msg.find("Importing blocks file") != std::string::npos) {
                imp.zone = kExt;
                imp.file = 0;
                imp.it = 0;
                imp.sub = 0;
            }
        });
        g_imp = &imp;
        imp.th = std::thread([this] {
            t_import = true;
            node::ImportBlocks(*setup->m_node.chainman, ext_paths);
            t_import = false;
            std::lock_guard lk(imp.m);
            imp.done = true;
            imp.cv.notify_all();
        });
        std::unique_lock lk(imp.m);
        imp.cv.wait(lk, [&] { return imp.paused || imp.done; });
    }

    void ImpStep()
    {
        std::unique_lock lk(imp.m);
        imp.paused = false;
        imp.cv.notify_all();
        imp.cv.wait(lk, [&] { return imp.paused || imp.done; });
    }

    Pt ImpAt()
    {
        std::lock_guard lk(imp.m);
        return imp.done ? Pt{kEnd, 0, 0, 0, 0} : imp.at;
    }

    void ImpAdvance(const Pt& t)
    {
        if (!imp.running) ImpStart();
        while (ImpAt() < t) ImpStep();
    }

    void ImpFinish()
    {
        if (!imp.running) return;
        if (imp.th.joinable()) imp.th.join();
        notif.on_header_tip = nullptr;
        if (log_cb) {
            LogInstance().DeleteCallback(*log_cb);
            log_cb.reset();
        }
        g_imp = nullptr;
        imp.running = false;
    }

    void ImpAbort()
    {
        if (!imp.running) return;
        bool live;
        {
            std::lock_guard lk(imp.m);
            live = !imp.done;
        }
        if (live) {
            (void)setup->m_interrupt();
            std::lock_guard lk(imp.m);
            imp.free_run = true;
            imp.paused = false;
            imp.cv.notify_all();
        }
        ImpFinish();
        if (live) (void)setup->m_interrupt.reset();
    }

    void DestroyChainman()
    {
        if (!setup || !setup->m_node.chainman) return;
        ImpAbort();
        setup->m_node.block_template_manager.reset();
        {
            LOCK(::cs_main);
            setup->m_node.chainman->ResetChainstates();
        }
        setup->m_node.chainman.reset();
    }

    void Boot(const std::string& mode)
    {
        ImpAbort();
        bool wipe_bt = (mode == "reindex");
        bool wipe_cs = (mode == "reindex" || mode == "chainstate");
        Assert(setup->m_interrupt.reset());
        setup->m_node.exit_status = EXIT_SUCCESS;
        setup->m_node.notifications->setChainstateLoaded(false);
        core_rep = 0;

        ChainstateManager::Options chainman_opts{
            .chainparams = Params(),
            .datadir = setup->m_args.GetDataDirNet(),
            .check_block_index = 1,
            .notifications = notif,
            .signals = setup->m_node.validation_signals.get(),
            .worker_threads_num = 1,
            .prevoutfetch_threads_num = 0,
        };
        const node::BlockManager::Options blockman_opts{
            .chainparams = chainman_opts.chainparams,
            .blocks_dir = setup->m_args.GetBlocksDirPath(),
            .notifications = chainman_opts.notifications,
            .block_tree_db_params = DBParams{
                .path = setup->m_args.GetDataDirNet() / "blocks" / "index",
                .cache_bytes = setup->m_kernel_cache_sizes.block_tree_db,
                .memory_only = false,
                .wipe_data = wipe_bt,
            },
        };
        setup->m_node.chainman = std::make_unique<ChainstateManager>(
            *Assert(setup->m_node.shutdown_signal), chainman_opts, blockman_opts);

        node::ChainstateLoadOptions load_opts;
        load_opts.mempool = setup->m_node.mempool.get();
        load_opts.coins_db_in_memory = false;
        load_opts.wipe_chainstate_db = wipe_cs;
        load_opts.check_blocks = 0;
        load_opts.check_level = 0;

        auto [st, err] = node::LoadChainstate(*setup->m_node.chainman, setup->m_kernel_cache_sizes, load_opts);
        Assert(st == node::ChainstateLoadStatus::SUCCESS);
        std::tie(st, err) = node::VerifyLoadedChainstate(*setup->m_node.chainman, load_opts);
        Assert(st == node::ChainstateLoadStatus::SUCCESS);
        setup->m_node.notifications->setChainstateLoaded(true);
        up = true;
    }

    void Reset()
    {
        DestroyChainman();
        tlac_common::init_pid_tmp("reindex_tlac");
        setup.reset();

        TestOpts opts;
        opts.setup_net = false;
        opts.setup_validation_interface = false;
        opts.min_validation_cache = true;
        opts.coins_db_in_memory = false;
        opts.block_tree_db_in_memory = false;
        static const std::vector<std::string> kArgs{"-nodebuglogfile"};
        for (const auto& a : kArgs) opts.extra_args.push_back(a.c_str());
        setup = std::make_unique<TestingSetup>(ChainType::REGTEST, opts);
        notif.inner = setup->m_node.notifications.get();

        g_bs.ensure(Params());
        DestroyChainman();

        fs::path blocks_dir = setup->m_args.GetBlocksDirPath();
        fs::remove_all(blocks_dir);
        fs::create_directories(blocks_dir);

        lay_recs.clear();
        file_layouts.clear();
        auto files = Split(REINDEX_LAY, ';');
        file_layouts.resize(files.size() + 2);
        for (size_t i = 0; i < files.size(); ++i) {
            auto recs = Split(files[i], ',');
            lay_recs.push_back(recs);
            WriteBlockFile(BlockFilePath(i), recs, g_bs, Params(), &file_layouts[i]);
        }

        ext_paths.clear();
        ext_recs = Split(REINDEX_EXT, ',');
        if (!ext_recs.empty()) {
            fs::path ep = setup->m_args.GetDataDirNet() / "ext.dat";
            WriteBlockFile(ep, ext_recs, g_bs, Params());
            ext_paths.push_back(ep);
        }

        Boot(std::strcmp(REINDEX_START, "reindex") == 0 ? "reindex" : "none");
    }

    void SyncFileLayout(node::BlockManager& bm, size_t f, unsigned int target_sz)
    {
        if (f >= file_layouts.size()) file_layouts.resize(f + 1);
        FileLayout& fl = file_layouts[f];
        unsigned int off = fl.end_pos.empty() ? 0 : fl.end_pos.back();
        if (off >= target_sz) return;
        const auto& magic = Params().MessageStart();
        while (off + 8 <= target_sz) {
            AutoFile af{bm.OpenBlockFile(FlatFilePos{static_cast<int>(f), off}, true)};
            if (af.IsNull()) break;
            uint8_t hdr_buf[8];
            try {
                af.read(MakeWritableByteSpan(hdr_buf));
            } catch (...) {
                break;
            }
            if (std::memcmp(hdr_buf, magic.data(), 4) != 0) break;
            uint32_t sz = static_cast<uint32_t>(hdr_buf[4]) |
                          (static_cast<uint32_t>(hdr_buf[5]) << 8) |
                          (static_cast<uint32_t>(hdr_buf[6]) << 16) |
                          (static_cast<uint32_t>(hdr_buf[7]) << 24);
            if (sz == 0 || off + 8 + sz > target_sz) break;
            fl.data_pos.push_back(off + 8);
            off += 8 + sz;
            fl.end_pos.push_back(off);
        }
    }

    int LookupSlot(int f, unsigned int data_pos) const
    {
        if (f < 0 || static_cast<size_t>(f) >= file_layouts.size()) return -1;
        const auto& dp = file_layouts[f].data_pos;
        for (size_t i = 0; i < dp.size(); ++i) {
            if (dp[i] == data_pos) return static_cast<int>(i + 1);
        }
        return -1;
    }

    int LookupEndSlot(size_t f, unsigned int nsz_bytes) const
    {
        if (nsz_bytes == 0) return 0;
        if (f >= file_layouts.size()) return -1;
        const auto& ep = file_layouts[f].end_pos;
        for (size_t i = 0; i < ep.size(); ++i) {
            if (ep[i] == nsz_bytes) return static_cast<int>(i + 1);
        }
        return -1;
    }

    Obs CoreObs()
    {
        Obs o{};
        o.up = up;
        if (!up) return o;
        LOCK(::cs_main);
        auto& cm = *setup->m_node.chainman;
        std::vector<unsigned int> core_sizes;
        for (size_t f = 0; f < 32; ++f) {
            try {
                const kernel::CBlockFileInfo* info = cm.m_blockman.GetBlockFileInfo(f);
                core_sizes.push_back(info ? info->nSize : 0);
            } catch (const std::out_of_range&) {
                break;
            }
        }
        const auto& cursor = (cm.m_blockman.*CursorMember())[node::BlockfileType::NORMAL];
        o.cur = cursor ? cursor->file_num : -1;
        const size_t nf = lay_recs.size() + 2;
        o.nsz.assign(nf, 0);
        for (size_t f = 0; f < core_sizes.size(); ++f) {
            if (core_sizes[f] > 0) SyncFileLayout(cm.m_blockman, f, core_sizes[f]);
            if (f < nf) {
                o.nsz[f] = LookupEndSlot(f, core_sizes[f]);
            } else if (core_sizes[f] > 0) {
                o.nsz.push_back(-1);
            }
        }
        for (const auto& [h, idx] : cm.m_blockman.m_block_index) {
            auto it = g_bs.id_of.find(h);
            if (it == g_bs.id_of.end()) continue;
            int id = it->second;
            o.hdr |= (1u << id);
            if (idx.nStatus & BLOCK_HAVE_DATA) {
                o.have |= (1u << id);
                o.file[id] = idx.nFile;
                o.slot[id] = LookupSlot(idx.nFile, idx.nDataPos);
            }
            if (idx.nStatus & BLOCK_FAILED_VALID) o.failed |= (1u << id);
        }
        if (const CBlockIndex* t = cm.ActiveTip()) {
            auto it = g_bs.id_of.find(t->GetBlockHash());
            if (it != g_bs.id_of.end()) o.tip = it->second;
        }
        o.indexed = cm.m_blockman.m_blockfiles_indexed.load();
        bool reindexing{false};
        cm.m_blockman.m_block_tree_db->ReadReindexing(reindexing);
        o.dbR = reindexing;
        o.rep = core_rep;
        return o;
    }

    void DoSubmit(int id)
    {
        bool nb = false;
        setup->m_node.chainman->ProcessNewBlock(g_bs.valid[id], true, true, &nb);
        if (nb) core_rep |= (1u << id);
    }

    void DoABC()
    {
        BlockValidationState st;
        setup->m_node.chainman->ActiveChainstate().ActivateBestChain(st);
    }

    void DoDown()
    {
        ImpFinish();
        {
            LOCK(::cs_main);
            setup->m_node.chainman->ActiveChainstate().ForceFlushStateToDisk();
        }
        DestroyChainman();
        up = false;
    }

    Pt RfPt(const ModelState& s, int f, int rs) const
    {
        static const std::vector<int> kEmpty;
        const auto& d = (f >= 0 && static_cast<size_t>(f) < s.disk.size()) ? s.disk[f] : kEmpty;
        bool eofd = f == s.rf && s.bdLen > 0 && s.bdLen < kBuf && rs >= s.bf + s.bdLen;
        if (eofd || rs > static_cast<int>(d.size())) return Pt{kRF, f, kEof, 0, 0};
        int i = 1;
        for (int k = 1; k < rs; ++k) {
            const bool magic = f >= 0 && static_cast<size_t>(f) < lay_recs.size() && static_cast<size_t>(k) <= lay_recs[f].size() &&
                               lay_recs[f][k - 1] == "O";
            if (d[k - 1] != -1 || magic) ++i;
        }
        return Pt{kRF, f, i, 0, 0};
    }

    Pt ExtPt(int es) const
    {
        if (es > static_cast<int>(ext_recs.size())) return Pt{kExt, 0, kEof, 0, 0};
        int i = 1;
        for (int k = 1; k < es; ++k) {
            if (ext_recs[k - 1] != "J") ++i;
        }
        return Pt{kExt, 0, i, 0, 0};
    }

    ~Session()
    {
        DestroyChainman();
        setup.reset();
    }
};

std::string fmt_obs(const Obs& o)
{
    if (!o.up) return "0";
    std::ostringstream oss;
    oss << "1 hdr=0x" << std::hex << o.hdr << " have=0x" << o.have << " fail=0x" << o.failed << " rep=0x" << o.rep << std::dec
        << " tip=" << o.tip << " cur=" << o.cur << " idx=" << (o.indexed ? 1 : 0) << " dbr=" << (o.dbR ? 1 : 0)
        << " pos=[";
    for (int i = 0; i < kN; ++i) {
        if (i) oss << ",";
        oss << o.file[i] << ":" << o.slot[i];
    }
    oss << "] nsz=[";
    for (size_t i = 0; i < o.nsz.size(); ++i) {
        if (i) oss << ",";
        oss << o.nsz[i];
    }
    oss << "]";
    return oss.str();
}

bool report_mismatch(Session& s, const char* act, const std::string& detail)
{
    return tlac_common::mismatch(s.abort_on_mismatch, "reindex mismatch on %s: %s", act ? act : "?", detail.c_str());
}

bool check_obs(Session& s, const Obs& exp, const Obs& got, const char* act)
{
    if (exp != got) {
        return report_mismatch(s, act, "model=[" + fmt_obs(exp) + "] core=[" + fmt_obs(got) + "]");
    }
    return true;
}

bool check_at(Session& s, const Pt& t, const Obs& exp, const char* act)
{
    s.ImpAdvance(t);
    Pt at = s.ImpAt();
    if (at != t) return report_mismatch(s, act, "core reached " + fmt_pt(at) + ", model step at " + fmt_pt(t));
    if (t.z == kEnd) s.ImpFinish();
    return check_obs(s, exp, s.CoreObs(), act);
}

bool importing(const ModelState& m)
{
    return m.obs.up && m.ph != "off";
}

std::optional<Pt> step_point(Session& s, const std::string& act, const ModelState& cur)
{
    if (cur.ph == "off") return Pt{kEnd, 0, 0, 0, 0};
    if (act == "EndScan") return Pt{kGenOut, 0, 0, 0, 0};
    if (cur.ph == "scan") return s.RfPt(cur, cur.rf, cur.rs);
    if (cur.ph == "endscan") return Pt{kRF, cur.rf, kEof, 0, 0};
    if (cur.ph == "load" || cur.ph == "abc") return s.ExtPt(cur.es);
    return std::nullopt;
}

std::optional<Pt> stop_point(Session& s, const ModelState& m)
{
    if (m.ph == "scan" || m.ph == "post" || m.ph == "queue") return s.RfPt(m, m.rf, m.rs);
    if (m.ph == "endscan") return Pt{kGenIn, 0, 0, 0, 0};
    if (m.ph == "load") return s.ExtPt(m.es);
    if (m.ph == "lpost") return s.ExtPt(m.es + 1);
    if (m.ph == "abc") return Pt{kAbcs, 0, 0, 0, 0};
    return std::nullopt;
}

std::optional<std::pair<Pt, Pt>> act_window(Session& s, const ModelState& m)
{
    if (m.ph == "scan") {
        Pt p = s.RfPt(m, m.rf, m.rs);
        return std::pair{p, p};
    }
    if (m.ph == "post" || m.ph == "queue") {
        Pt lo = s.RfPt(m, m.rf, m.rs - 1);
        lo.phase = 1;
        lo.sub = 0;
        return std::pair{lo, s.RfPt(m, m.rf, m.rs)};
    }
    if (m.ph == "endscan") return std::pair{Pt{kRF, m.rf, kEof, 0, 0}, Pt{kRF, m.rf, kEof, 0, 0}};
    if (m.ph == "load") return std::pair{s.ExtPt(m.es), s.ExtPt(m.es)};
    if (m.ph == "lpost") return std::pair{s.ExtPt(m.es + 1), s.ExtPt(m.es + 1)};
    if (m.ph == "abc") return std::pair{Pt{kAbcs, 0, 0, 0, 0}, Pt{kAbcs, 0, 0, 0, 0}};
    return std::nullopt;
}

void run_act(Session& s, int bid)
{
    if (bid < 0) {
        s.DoABC();
    } else {
        s.DoSubmit(bid);
    }
}

bool do_act(Session& s, const ModelState& prev, const ModelState& cur, int bid, const char* act)
{
    if (!importing(prev)) {
        run_act(s, bid);
        return check_obs(s, cur.obs, s.CoreObs(), act);
    }
    auto w = act_window(s, prev);
    if (!w) return report_mismatch(s, act, "no Core point for phase " + prev.ph);
    s.ImpAdvance(w->first);
    while (true) {
        Pt at = s.ImpAt();
        if (w->second < at) return report_mismatch(s, act, "core passed " + fmt_pt(w->second) + " at " + fmt_pt(at));
        Obs now = s.CoreObs();
        if (now == prev.obs) break;
        if (at == w->second) return check_obs(s, prev.obs, now, act);
        s.ImpStep();
    }
    run_act(s, bid);
    return check_obs(s, cur.obs, s.CoreObs(), act);
}

bool do_stop(Session& s, const ModelState& prev, const char* act)
{
    if (!importing(prev)) {
        (void)s.setup->m_interrupt();
        return true;
    }
    auto t = stop_point(s, prev);
    if (!t) return report_mismatch(s, act, "no Core point for phase " + prev.ph);
    s.ImpAdvance(*t);
    Pt at = s.ImpAt();
    if (at != *t) return report_mismatch(s, act, "core reached " + fmt_pt(at) + ", stop at " + fmt_pt(*t));
    (void)s.setup->m_interrupt();
    return true;
}

bool apply_step(Session& s, const char* act_name)
{
    ModelState cur = read_model();
    std::string act = act_name ? act_name : "";
    bool ok = true;

    if (act == "Scan" || act == "Queue" || act == "Load" || act == "LPost" || act == "EndScan" || act == "Final") {
        if (auto t = step_point(s, act, cur)) ok = check_at(s, *t, cur.obs, act_name);
    } else if (act == "Post") {
        if (cur.obs.tip != s.prev.obs.tip) {
            Pt p = s.RfPt(cur, cur.rf, cur.rs - 1);
            p.phase = 1;
            p.sub = 0;
            s.ImpAdvance(p);
            ok = check_obs(s, cur.obs, s.CoreObs(), act_name);
        }
    } else if (act == "Wake") {
        bool core_tip_set = WITH_LOCK(s.setup->m_node.notifications->m_tip_block_mutex,
                                      return s.setup->m_node.notifications->TipBlock().has_value());
        bool core_stop = static_cast<bool>(s.setup->m_interrupt);
        std::string core_iw = core_stop ? "exit" : (core_tip_set ? "run" : "wait");
        if (core_iw != cur.iw || (!core_stop && core_tip_set != cur.tipSet)) {
            ok = report_mismatch(s, act_name,
                                 "wake model=(tipSet=" + std::to_string(cur.tipSet) + ",iw=" + cur.iw +
                                     ") core=(tipSet=" + std::to_string(core_tip_set) + ",iw=" + core_iw + ")");
        }
    } else if (act == "Stop") {
        ok = do_stop(s, s.prev, act_name);
    } else if (act == "PeerABC") {
        ok = do_act(s, s.prev, cur, -1, act_name);
    } else if (act.rfind("SubmitBlock_", 0) == 0) {
        int bid = std::stoi(act.substr(12));
        ok = do_act(s, s.prev, cur, bid, act_name);
    } else if (act == "Down") {
        s.DoDown();
        ok = check_obs(s, cur.obs, s.CoreObs(), act_name);
    } else if (act.rfind("Restart_", 0) == 0) {
        s.Boot(act.substr(8));
        ok = check_obs(s, cur.obs, s.CoreObs(), act_name);
    } else {
        ok = report_mismatch(s, act_name, "action has no Core counterpart in the link");
    }
    s.prev = std::move(cur);
    return ok;
}

int run_bfs_mode()
{
    Session s;
    s.mut_skip_import = (tlac_common::env_str("REINDEX_LINK_MUT") == "skipimport");
    return tlac_common::run_bfs(
        [&](size_t) {
            s.Reset();
            s.prev = read_model();
            return check_obs(s, s.prev.obs, s.CoreObs(), "Init");
        },
        [&](const char* act_name, size_t) {
            return apply_step(s, act_name);
        },
        [&]() {
            s.DestroyChainman();
            s.setup.reset();
            if (tlac_common::is_bfs_shard()) tlac_common::cleanup_pid_tmp();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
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
    s.Reset();
    s.prev = read_model();
    check_obs(s, s.prev.obs, s.CoreObs(), "Init");
    constexpr size_t kMaxSteps = 128;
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

}

#pragma clang diagnostic ignored "-Wreturn-type-c-linkage"
extern "C" {
bool __real__ZNK4util15SignalInterruptcvbEv(const util::SignalInterrupt* self);
__attribute__((noinline)) bool __wrap__ZNK4util15SignalInterruptcvbEv(const util::SignalInterrupt* self)
{
    if (t_import && g_imp) {
        Caller c = ClassifyCaller(__builtin_return_address(0));
        if (c == Caller::kLoadExt) {
            ++g_imp->it;
            g_imp->sub = 0;
            g_imp->Pause(Pt{g_imp->zone, g_imp->file, g_imp->it, 0, 0});
        } else if (c == Caller::kImport) {
            g_imp->Pause(Pt{g_imp->zone, g_imp->file, kEof, 0, 0});
        }
    }
    return __real__ZNK4util15SignalInterruptcvbEv(self);
}

bool __real__ZNK4node12BlockManager9ReadBlockER6CBlockRK11FlatFilePosRKSt8optionalI7uint256E(
    const node::BlockManager* self, CBlock& block, const FlatFilePos& pos, const std::optional<uint256>& expected_hash);
__attribute__((noinline)) bool __wrap__ZNK4node12BlockManager9ReadBlockER6CBlockRK11FlatFilePosRKSt8optionalI7uint256E(
    const node::BlockManager* self, CBlock& block, const FlatFilePos& pos, const std::optional<uint256>& expected_hash)
{
    if (t_import && g_imp && ClassifyCaller(__builtin_return_address(0)) == Caller::kLoadExt) {
        ++g_imp->sub;
        g_imp->Pause(Pt{g_imp->zone, g_imp->file, g_imp->it, 2, g_imp->sub});
    }
    return __real__ZNK4node12BlockManager9ReadBlockER6CBlockRK11FlatFilePosRKSt8optionalI7uint256E(self, block, pos, expected_hash);
}

bool __real__ZN17ChainstateManager16LoadGenesisBlockEv(ChainstateManager* self);
__attribute__((noinline)) bool __wrap__ZN17ChainstateManager16LoadGenesisBlockEv(ChainstateManager* self)
{
    if (!(t_import && g_imp && ClassifyCaller(__builtin_return_address(0)) == Caller::kImport)) {
        return __real__ZN17ChainstateManager16LoadGenesisBlockEv(self);
    }
    g_imp->Pause(Pt{kGenIn, 0, 0, 0, 0});
    bool r = __real__ZN17ChainstateManager16LoadGenesisBlockEv(self);
    g_imp->Pause(Pt{kGenOut, 0, 0, 0, 0});
    return r;
}

util::Result<void> __real__ZN17ChainstateManager18ActivateBestChainsEv(ChainstateManager* self);
__attribute__((noinline)) util::Result<void> __wrap__ZN17ChainstateManager18ActivateBestChainsEv(ChainstateManager* self)
{
    if (t_import && g_imp && ClassifyCaller(__builtin_return_address(0)) == Caller::kImport) {
        g_imp->zone = kAbcs;
        g_imp->Pause(Pt{kAbcs, 0, 0, 0, 0});
    }
    return __real__ZN17ChainstateManager18ActivateBestChainsEv(self);
}
}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
