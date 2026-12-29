#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/consensus.h>
#include <consensus/merkle.h>
#include <consensus/params.h>
#include <consensus/tx_verify.h>
#include <consensus/validation.h>
#include <crypto/sha256.h>
#include <deploymentstatus.h>
#include <hash.h>
#include <init.h>
#include <kernel/caches.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <node/blockstorage.h>
#include <node/caches.h>
#include <node/chainstate.h>
#include <node/kernel_notifications.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/chaintype.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <util/time.h>
#include <util/translation.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <functional>
#include <memory>
#include <string>
#include <utility>
#include <vector>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"blockcheck_fuzz_lean"};
};

extern "C" {
lean_object* initialize_blockcheck_BlockCheckFfi(uint8_t builtin);
lean_object* lean_blockcheck_subsidy(lean_object* rec);
lean_object* lean_blockcheck_mtp(lean_object* rec);
lean_object* lean_blockcheck_merkle(lean_object* rec);
lean_object* lean_blockcheck_witness_commit(lean_object* rec);
lean_object* lean_blockcheck_header_check(lean_object* rec);
lean_object* lean_blockcheck_contextual_block(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_halving_offbyone = false;
bool g_cal_mtp_use_tip_time = false;
bool g_cal_merkle_skip_witness = false;
bool g_cal_wit_commit_first = false;
bool g_cal_hdr_skip_pow_check = false;
bool g_cal_ctx_ignore_segwit = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_blockcheck_BlockCheckFfi, [] {
        g_forced_mode = lean_fuzz::forced_mode({
            "subsidy", "mtp", "merkle", "witness_commit", "header_check", "contextual_block"
        });
        g_cal_halving_offbyone = lean_fuzz::cal_eq("halving_offbyone");
        g_cal_mtp_use_tip_time = lean_fuzz::cal_eq("mtp_use_tip_time");
        g_cal_merkle_skip_witness = lean_fuzz::cal_eq("merkle_skip_witness");
        g_cal_wit_commit_first = lean_fuzz::cal_eq("wit_commit_first");
        g_cal_hdr_skip_pow_check = lean_fuzz::cal_eq("hdr_skip_pow_check");
        g_cal_ctx_ignore_segwit = lean_fuzz::cal_eq("ctx_ignore_segwit");
    });
}

struct Wr : lean_fuzz::Wr {
    void script(const CScript& s) { lenBytes(s.data(), s.size()); }
    void hash32(const uint256& h) { raw(h.begin(), 32); }
};

BasicTestingSetup& ensure_basic_setup()
{
    static BasicTestingSetup base(
        ChainType::REGTEST,
        TestOpts{
            .extra_args = {"-nodebuglogfile", "-debug=0"},
            .setup_net = false,
            .setup_validation_interface = false,
        });
    return base;
}

struct MiniChain {
    util::SignalInterrupt interrupt;
    std::atomic<int> exit_status{0};
    std::function<bool()> shutdown_req;
    std::unique_ptr<const CChainParams> params;
    std::unique_ptr<node::Warnings> warnings;
    std::unique_ptr<node::KernelNotifications> notifications;
    std::unique_ptr<CTxMemPool> mempool;
    std::unique_ptr<ChainstateManager> chainman;

    MiniChain(const std::string& name, const std::vector<const char*>& extra_args, int mine_count, bool spike_last_time = false)
    {
        auto& base = ensure_basic_setup();
        shutdown_req = [this]() { return interrupt(); };

        ArgsManager args;
        SetupServerArgs(args);
        SetupCommonTestArgs(args);
        std::vector<const char*> argv = {"dummy", "-regtest"};
        for (const char* a : extra_args) argv.push_back(a);
        std::string err;
        if (!args.ParseParameters(argv.size(), argv.data(), err)) {
            std::fprintf(stderr, "MiniChain(%s) ParseParameters failed: %s\n", name.c_str(), err.c_str());
            std::abort();
        }
        params = CreateChainParams(args, ChainType::REGTEST);

        fs::path datadir = base.m_path_root / fs::PathFromString(name);
        fs::path blocks_dir = datadir / "blocks";
        fs::create_directories(blocks_dir);

        warnings = std::make_unique<node::Warnings>();
        notifications = std::make_unique<node::KernelNotifications>(shutdown_req, exit_status, *warnings);

        bilingual_str mp_err{};
        CTxMemPool::Options mp_opts{};
        mempool = std::make_unique<CTxMemPool>(mp_opts, mp_err);
        if (!mp_err.empty()) {
            std::fprintf(stderr, "MiniChain(%s) mempool failed: %s\n", name.c_str(), mp_err.original.c_str());
            std::abort();
        }

        ChainstateManager::Options cm_opts{
            .chainparams = *params,
            .datadir = datadir,
            .check_block_index = 0,
            .notifications = *notifications,
            .signals = nullptr,
            .worker_threads_num = 0,
            .prevoutfetch_threads_num = 0,
        };
        cm_opts.script_execution_cache_bytes = 0;
        cm_opts.signature_cache_bytes = 0;

        const node::BlockManager::Options bm_opts{
            .chainparams = cm_opts.chainparams,
            .blocks_dir = blocks_dir,
            .notifications = cm_opts.notifications,
            .block_tree_db_params = DBParams{
                .path = blocks_dir / "index",
                .cache_bytes = 1 << 20,
                .memory_only = true,
                .wipe_data = false,
            },
        };
        chainman = std::make_unique<ChainstateManager>(interrupt, cm_opts, bm_opts);

        kernel::CacheSizes caches = node::CalculateCacheSizes(args).kernel;
        node::ChainstateLoadOptions load_opts;
        load_opts.mempool = mempool.get();
        load_opts.coins_db_in_memory = true;
        load_opts.check_blocks = 0;
        load_opts.check_level = 0;

        auto [st1, err1] = node::LoadChainstate(*chainman, caches, load_opts);
        if (st1 != node::ChainstateLoadStatus::SUCCESS) {
            std::fprintf(stderr, "MiniChain(%s) LoadChainstate failed: %s\n", name.c_str(), err1.original.c_str());
            std::abort();
        }
        auto [st2, err2] = node::VerifyLoadedChainstate(*chainman, load_opts);
        if (st2 != node::ChainstateLoadStatus::SUCCESS) {
            std::fprintf(stderr, "MiniChain(%s) VerifyLoadedChainstate failed: %s\n", name.c_str(), err2.original.c_str());
            std::abort();
        }
        notifications->setChainstateLoaded(true);

        BlockValidationState state;
        if (!chainman->ActiveChainstate().ActivateBestChain(state)) {
            std::fprintf(stderr, "MiniChain(%s) ActivateBestChain failed: %s\n", name.c_str(), state.ToString().c_str());
            std::abort();
        }

        MineBlocks(mine_count, spike_last_time);
    }

    ~MiniChain()
    {
        chainman.reset();
        mempool.reset();
        notifications.reset();
        warnings.reset();
        params.reset();
    }

    void MineBlocks(int count, bool spike_last_time)
    {
        for (int i = 0; i < count; ++i) {
            CBlock blk;
            {
                LOCK(cs_main);
                const CBlockIndex* tip = chainman->ActiveChain().Tip();
                const int next_h = tip->nHeight + 1;
                const auto& cp = chainman->GetConsensus();
                blk.nVersion = 4;
                blk.hashPrevBlock = tip->GetBlockHash();
                int64_t next_time = std::max<int64_t>(tip->GetMedianTimePast() + 1, tip->GetBlockTime() + 60);
                if (spike_last_time && i + 1 == count) {
                    next_time = tip->GetMedianTimePast() + 1800;
                }
                blk.nTime = static_cast<uint32_t>(next_time);
                blk.nBits = GetNextWorkRequired(tip, &blk, cp);
                blk.nNonce = 0;

                CMutableTransaction cb;
                cb.version = 1;
                cb.vin.resize(1);
                cb.vin[0].prevout.SetNull();
                cb.vin[0].scriptSig = CScript() << next_h << OP_0;
                cb.vout.resize(1);
                cb.vout[0].nValue = 0;
                cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
                blk.vtx.push_back(MakeTransactionRef(std::move(cb)));
                blk.hashMerkleRoot = BlockMerkleRoot(blk);
                while (!CheckProofOfWork(blk.GetHash(), blk.nBits, cp)) {
                    ++blk.nNonce;
                }
            }
            SetMockTime(std::chrono::seconds{blk.nTime});
            bool new_blk = false;
            auto pblk = std::make_shared<const CBlock>(std::move(blk));
            if (!chainman->ProcessNewBlock(pblk, true, true, &new_blk)) {
                std::fprintf(stderr, "MiniChain::MineBlocks failed at i=%d\n", i);
                std::abort();
            }
        }
    }
};

struct HeaderChains {
    std::unique_ptr<MiniChain> bip94;
    std::unique_ptr<MiniChain> nobip94;
};

HeaderChains& get_header_chains()
{
    ensure_basic_setup();
    static HeaderChains hc;
    if (!hc.bip94) {
        hc.bip94 = std::make_unique<MiniChain>(
            "hdr_bip94",
            std::vector<const char*>{
                "-test=bip94",
                "-testactivationheight=bip34@2",
                "-testactivationheight=dersig@4",
                "-testactivationheight=cltv@6",
            },
            143,
            true);
        hc.nobip94 = std::make_unique<MiniChain>(
            "hdr_nobip94",
            std::vector<const char*>{
                "-testactivationheight=bip34@2",
                "-testactivationheight=dersig@4",
                "-testactivationheight=cltv@6",
            },
            143,
            true);
    }
    return hc;
}

struct BlockChains {
    std::array<std::unique_ptr<MiniChain>, 5> chains;
};

BlockChains& get_block_chains()
{
    ensure_basic_setup();
    static BlockChains bc;
    if (!bc.chains[0]) {
        bc.chains[0] = std::make_unique<MiniChain>(
            "blk_all",
            std::vector<const char*>{
                "-testactivationheight=bip34@1",
                "-testactivationheight=csv@1",
                "-testactivationheight=segwit@0",
            },
            1);
        bc.chains[1] = std::make_unique<MiniChain>(
            "blk_none",
            std::vector<const char*>{
                "-testactivationheight=bip34@100",
                "-testactivationheight=csv@100",
                "-testactivationheight=segwit@100",
            },
            1);
        bc.chains[2] = std::make_unique<MiniChain>(
            "blk_bip34",
            std::vector<const char*>{
                "-testactivationheight=bip34@128",
                "-testactivationheight=csv@1000",
                "-testactivationheight=segwit@1000",
            },
            127);
        bc.chains[3] = std::make_unique<MiniChain>(
            "blk_segwit",
            std::vector<const char*>{
                "-testactivationheight=bip34@100",
                "-testactivationheight=csv@100",
                "-testactivationheight=segwit@0",
            },
            1);
        bc.chains[4] = std::make_unique<MiniChain>(
            "blk_csv",
            std::vector<const char*>{
                "-testactivationheight=bip34@100",
                "-testactivationheight=csv@2",
                "-testactivationheight=segwit@100",
            },
            1);
    }
    return bc;
}

void fuzz_subsidy(FuzzIn& in)
{
    uint8_t im = in.u8() % 8;
    int interval = 210000;
    if (im == 0) interval = 210000;
    else if (im == 1) interval = 150;
    else if (im == 2) interval = 1;
    else if (im == 3) interval = 2;
    else if (im == 4) interval = 1000;
    else if (im == 5) interval = 1 + static_cast<int>(in.u16());
    else interval = 1 + static_cast<int>(in.u32() & 0x3fffffffU);

    uint8_t hm = in.u8() % 12;
    int height = 0;
    if (hm == 0) height = 0;
    else if (hm == 1) height = 1;
    else if (hm == 2) height = std::max(0, interval - 1);
    else if (hm == 3) height = interval;
    else if (hm == 4) {
        int64_t v = static_cast<int64_t>(33) * interval;
        height = static_cast<int>(std::min<int64_t>(v, INT_MAX));
    } else if (hm == 5) {
        int64_t v = static_cast<int64_t>(32) * interval + std::max(0, interval - 1);
        height = static_cast<int>(std::min<int64_t>(v, INT_MAX));
    } else if (hm == 6) {
        int64_t v = static_cast<int64_t>(63) * interval;
        height = static_cast<int>(std::min<int64_t>(v, INT_MAX));
    } else if (hm == 7) {
        int64_t v = static_cast<int64_t>(64) * interval;
        height = static_cast<int>(std::min<int64_t>(v, INT_MAX));
    } else if (hm == 8) {
        int64_t v = static_cast<int64_t>(65) * interval;
        height = static_cast<int>(std::min<int64_t>(v, INT_MAX));
    } else if (hm == 9) {
        height = INT_MAX;
    } else if (hm == 10) {
        int era = in.u8() % 72;
        int64_t v = static_cast<int64_t>(era) * interval + static_cast<int64_t>(in.u32() % static_cast<uint32_t>(interval));
        height = static_cast<int>(std::min<int64_t>(v, INT_MAX));
    } else {
        height = static_cast<int>(in.u32() & 0x7fffffffU);
    }

    Consensus::Params params;
    params.nSubsidyHalvingInterval = g_cal_halving_offbyone ? (interval + 1) : interval;
    CAmount core_sub = GetBlockSubsidy(height, params);

    Wr rec;
    rec.u32(static_cast<uint32_t>(height));
    rec.u32(static_cast<uint32_t>(interval));

    Wr core;
    core.u64(static_cast<uint64_t>(core_sub));

    check_eq("subsidy", core.b, call(lean_blockcheck_subsidy, rec));
}

void fuzz_mtp(FuzzIn& in)
{
    uint8_t lm = in.u8() % 8;
    size_t chain_len = 1;
    if (lm == 0) chain_len = 1;
    else if (lm == 1) chain_len = 2;
    else if (lm == 2) chain_len = 10;
    else if (lm == 3) chain_len = 11;
    else if (lm == 4) chain_len = 12;
    else chain_len = 1 + (in.u8() % 25);

    uint8_t pat = in.u8() % 6;
    std::deque<CBlockIndex> chain(chain_len);
    uint32_t base = in.u32();
    for (size_t k = 0; k < chain_len; ++k) {
        uint32_t t = 0;
        if (pat == 0) {
            t = in.u32();
        } else if (pat == 1) {
            t = base + static_cast<uint32_t>(k * 600);
        } else if (pat == 2) {
            t = base - static_cast<uint32_t>(k * 600);
        } else if (pat == 3) {
            t = base;
        } else if (pat == 4) {
            uint8_t b = in.u8() % 4;
            t = (b == 0) ? 0U : (b == 1) ? 1U : (b == 2) ? 0xfffffffeU : 0xffffffffU;
        } else {
            t = static_cast<uint32_t>(in.u8() % 7);
        }
        chain[k].nHeight = static_cast<int>(k);
        chain[k].nTime = t;
        chain[k].pprev = (k > 0) ? &chain[k - 1] : nullptr;
        chain[k].pskip = nullptr;
    }

    int64_t core_mtp = g_cal_mtp_use_tip_time ? static_cast<int64_t>(chain.back().nTime) : chain.back().GetMedianTimePast();

    Wr rec;
    rec.u32(static_cast<uint32_t>(chain_len));
    for (size_t i = 0; i < chain_len; ++i) {
        rec.i64(static_cast<int64_t>(chain[chain_len - 1 - i].nTime));
    }

    Wr core;
    core.i64(core_mtp);

    check_eq("mtp", core.b, call(lean_blockcheck_mtp, rec));
}

CTransactionRef make_fuzz_tx(FuzzIn& in, uint32_t salt, bool with_witness)
{
    CMutableTransaction mtx;
    mtx.version = 1 + (in.u8() % 2);
    mtx.nLockTime = salt;
    CTxIn inp;
    uint256 prev;
    std::memset(prev.begin(), 0, 32);
    prev.begin()[0] = static_cast<uint8_t>(salt & 0xff);
    prev.begin()[1] = static_cast<uint8_t>((salt >> 8) & 0xff);
    prev.begin()[2] = in.u8();
    inp.prevout = COutPoint(Txid::FromUint256(prev), salt % 4);
    inp.nSequence = CTxIn::SEQUENCE_FINAL;
    if (with_witness) {
        size_t wlen = 1 + (in.u8() % 8);
        inp.scriptWitness = CScriptWitness{{in.exact(wlen)}};
    }
    mtx.vin.push_back(std::move(inp));
    CTxOut out;
    out.nValue = static_cast<CAmount>(in.u16());
    out.scriptPubKey = CScript() << OP_TRUE;
    mtx.vout.push_back(std::move(out));
    return MakeTransactionRef(std::move(mtx));
}

void fuzz_merkle(FuzzIn& in)
{
    uint8_t mode = in.u8() % 8;
    CBlock block;

    if (mode == 0) {
    } else if (mode == 1) {
        block.vtx.push_back(make_fuzz_tx(in, in.u32(), in.bit()));
    } else if (mode == 2) {
        auto tx = make_fuzz_tx(in, in.u32(), in.bit());
        block.vtx.push_back(tx);
        block.vtx.push_back(tx);
    } else if (mode == 3) {
        std::vector<CTransactionRef> base;
        for (int i = 0; i < 6; ++i) {
            base.push_back(make_fuzz_tx(in, 100 + static_cast<uint32_t>(i), in.bit()));
        }
        for (int i = 0; i < 6; ++i) block.vtx.push_back(base[i]);
        block.vtx.push_back(base[4]);
        block.vtx.push_back(base[5]);
    } else if (mode == 4) {
        size_t k = 1 + (in.u8() % 4);
        for (size_t i = 0; i < 2 * k; ++i) {
            block.vtx.push_back(make_fuzz_tx(in, 200 + static_cast<uint32_t>(i), in.bit()));
        }
        auto tail = make_fuzz_tx(in, 999, in.bit());
        block.vtx.push_back(tail);
        block.vtx.push_back(tail);
    } else if (mode == 5) {
        auto a = make_fuzz_tx(in, 1, in.bit());
        auto b = make_fuzz_tx(in, 2, in.bit());
        auto c = make_fuzz_tx(in, 3, in.bit());
        block.vtx = {a, b, c, a};
    } else {
        size_t n = in.u8() % 13;
        std::vector<CTransactionRef> pool;
        size_t pool_sz = 1 + (in.u8() % 6);
        for (size_t i = 0; i < pool_sz; ++i) {
            pool.push_back(make_fuzz_tx(in, static_cast<uint32_t>(i) + (in.u8() << 4), in.bit()));
        }
        for (size_t i = 0; i < n; ++i) {
            if (in.u8() % 4 == 0) {
                block.vtx.push_back(pool[in.u8() % pool.size()]);
            } else {
                block.vtx.push_back(make_fuzz_tx(in, 1000 + static_cast<uint32_t>(i) + (in.u8() << 8), in.bit()));
            }
        }
    }

    std::vector<uint256> txids;
    std::vector<uint256> wtxids;
    txids.reserve(block.vtx.size());
    wtxids.reserve(block.vtx.size());
    for (const auto& tx : block.vtx) {
        txids.push_back(tx->GetHash().ToUint256());
        wtxids.push_back(tx->GetWitnessHash().ToUint256());
    }

    bool cm_mut = false;
    uint256 cm_root = ComputeMerkleRoot(txids, &cm_mut);
    bool bm_mut = false;
    uint256 bm_root = BlockMerkleRoot(block, &bm_mut);
    bool any_wit = false;
    for (const auto& tx : block.vtx) {
        if (tx->HasWitness()) any_wit = true;
    }
    uint256 wm_root = (g_cal_merkle_skip_witness && any_wit) ? bm_root : BlockWitnessMerkleRoot(block);

    Wr rec;
    rec.u32(static_cast<uint32_t>(txids.size()));
    for (const auto& h : txids) rec.hash32(h);
    for (const auto& h : wtxids) rec.hash32(h);

    Wr core;
    core.hash32(cm_root);
    core.bl(cm_mut);
    core.hash32(bm_root);
    core.bl(bm_mut);
    core.hash32(wm_root);

    check_eq("merkle", core.b, call(lean_blockcheck_merkle, rec));
}

CScript make_witness_commit_script(FuzzIn& in, uint8_t kind)
{
    static constexpr uint8_t kPrefix[6] = {0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed};
    if (kind == 0) {
        Bytes s(kPrefix, kPrefix + 6);
        Bytes h = in.exact(32);
        s.insert(s.end(), h.begin(), h.end());
        return CScript(s.begin(), s.end());
    }
    if (kind == 1) {
        Bytes s(kPrefix, kPrefix + 6);
        Bytes h = in.exact(32 + 1 + (in.u8() % 20));
        s.insert(s.end(), h.begin(), h.end());
        return CScript(s.begin(), s.end());
    }
    if (kind == 2) {
        size_t len = 6 + (in.u8() % 32);
        Bytes s(kPrefix, kPrefix + 6);
        Bytes rest = in.exact(len - 6);
        s.insert(s.end(), rest.begin(), rest.end());
        return CScript(s.begin(), s.end());
    }
    if (kind == 3) {
        Bytes s(kPrefix, kPrefix + 6);
        size_t pos = in.u8() % 6;
        s[pos] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
        Bytes h = in.exact(32 + (in.u8() % 8));
        s.insert(s.end(), h.begin(), h.end());
        return CScript(s.begin(), s.end());
    }
    if (kind == 4) {
        return CScript();
    }
    size_t len = in.u8() % 50;
    Bytes s = in.exact(len);
    return CScript(s.begin(), s.end());
}

void fuzz_witness_commit(FuzzIn& in)
{
    CBlock block;
    bool empty_block = (in.u8() % 16 == 0);
    std::vector<CScript> scripts;

    if (!empty_block) {
        CMutableTransaction cb;
        cb.version = 1;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << OP_0 << OP_0;

        size_t n_vout = in.u8() % 9;
        for (size_t i = 0; i < n_vout; ++i) {
            CTxOut out;
            out.nValue = 0;
            out.scriptPubKey = make_witness_commit_script(in, in.u8() % 6);
            scripts.push_back(out.scriptPubKey);
            cb.vout.push_back(std::move(out));
        }
        block.vtx.push_back(MakeTransactionRef(std::move(cb)));
    }

    int core_idx = GetWitnessCommitmentIndex(block);
    if (g_cal_wit_commit_first && !block.vtx.empty()) {
        core_idx = NO_WITNESS_COMMITMENT;
        const auto& vout = block.vtx[0]->vout;
        for (size_t i = 0; i < vout.size(); ++i) {
            const CScript& s = vout[i].scriptPubKey;
            if (s.size() >= 38 && s[0] == OP_RETURN && s[1] == 0x24 &&
                s[2] == 0xaa && s[3] == 0x21 && s[4] == 0xa9 && s[5] == 0xed) {
                core_idx = static_cast<int>(i);
                break;
            }
        }
    }
    uint256 core_hash;
    if (core_idx != NO_WITNESS_COMMITMENT) {
        std::memcpy(core_hash.begin(), &block.vtx[0]->vout[core_idx].scriptPubKey[6], 32);
    }

    Wr rec;
    rec.u32(static_cast<uint32_t>(scripts.size()));
    for (const auto& s : scripts) rec.script(s);

    Wr core;
    core.i32(static_cast<int32_t>(core_idx));
    core.hash32(core_hash);

    check_eq("witness_commit", core.b, call(lean_blockcheck_witness_commit, rec));
}

void fuzz_header_check(FuzzIn& in)
{
    auto& hc = get_header_chains();
    bool use_bip94 = in.bit();
    MiniChain& mc = use_bip94 ? *hc.bip94 : *hc.nobip94;
    ChainstateManager& chainman = *mc.chainman;
    const Consensus::Params& cp = chainman.GetConsensus();

    static constexpr int kInterestingHeights[] = {0, 1, 2, 3, 4, 5, 6, 7, 142, 143};
    int prev_h = 0;
    uint8_t hm = in.u8() % 12;
    if (hm < 10) {
        prev_h = kInterestingHeights[hm];
    } else if (hm == 10) {
        prev_h = 143;
    } else {
        prev_h = static_cast<int>(in.u8() % 144);
    }

    int next_h = 0;
    int64_t prev_mtp = 0;
    int64_t prev_time = 0;
    uint32_t prev_bits = 0;
    uint256 prev_hash;
    {
        LOCK(cs_main);
        const CBlockIndex* pindexPrev = chainman.ActiveChain()[prev_h];
        if (!pindexPrev) std::abort();
        next_h = pindexPrev->nHeight + 1;
        prev_mtp = pindexPrev->GetMedianTimePast();
        prev_time = pindexPrev->GetBlockTime();
        prev_bits = pindexPrev->nBits;
        prev_hash = pindexPrev->GetBlockHash();
    }

    int64_t mock_now = std::max<int64_t>(prev_time, prev_mtp + 100);
    if (in.u8() % 4 == 0) {
        mock_now = prev_mtp + static_cast<int64_t>(in.u16() % 3600);
    }
    SetMockTime(std::chrono::seconds{mock_now});

    CBlockHeader hdr;
    hdr.hashPrevBlock = prev_hash;

    uint8_t vm = in.u8() % 9;
    if (vm == 0) hdr.nVersion = -1;
    else if (vm == 1) hdr.nVersion = 0;
    else if (vm == 2) hdr.nVersion = 1;
    else if (vm == 3) hdr.nVersion = 2;
    else if (vm == 4) hdr.nVersion = 3;
    else if (vm == 5) hdr.nVersion = 4;
    else if (vm == 6) hdr.nVersion = 0x20000000;
    else if (vm == 7) hdr.nVersion = INT32_MIN;
    else hdr.nVersion = in.i32();

    uint8_t tm = in.u8() % 13;
    int64_t t64 = mock_now;
    if (tm == 0) t64 = prev_mtp - 1;
    else if (tm == 1) t64 = prev_mtp;
    else if (tm == 2) t64 = prev_mtp + 1;
    else if (tm == 3) t64 = prev_time - MAX_TIMEWARP - 1;
    else if (tm == 4) t64 = prev_time - MAX_TIMEWARP;
    else if (tm == 5) t64 = prev_time - MAX_TIMEWARP + 1;
    else if (tm == 6) t64 = mock_now + MAX_FUTURE_BLOCK_TIME - 1;
    else if (tm == 7) t64 = mock_now + MAX_FUTURE_BLOCK_TIME;
    else if (tm == 8) t64 = mock_now + MAX_FUTURE_BLOCK_TIME + 1;
    else if (tm == 9) t64 = mock_now + MAX_FUTURE_BLOCK_TIME + 600;
    else if (tm == 10) t64 = std::max<int64_t>(prev_mtp + 1, prev_time - MAX_TIMEWARP + 10);
    else if (tm == 11) t64 = prev_time;
    else t64 = static_cast<int64_t>(in.u32());
    if (t64 < 0) t64 = 0;
    if (t64 > 0xffffffffLL) t64 = 0xffffffffLL;
    hdr.nTime = static_cast<uint32_t>(t64);

    uint32_t expected_bits = 0;
    bool bip34_active = false;
    bool bip66_active = false;
    bool bip65_active = false;
    {
        LOCK(cs_main);
        const CBlockIndex* pindexPrev = chainman.ActiveChain()[prev_h];
        expected_bits = GetNextWorkRequired(pindexPrev, &hdr, cp);
        bip34_active = DeploymentActiveAfter(pindexPrev, chainman, Consensus::DEPLOYMENT_HEIGHTINCB);
        bip66_active = DeploymentActiveAfter(pindexPrev, chainman, Consensus::DEPLOYMENT_DERSIG);
        bip65_active = DeploymentActiveAfter(pindexPrev, chainman, Consensus::DEPLOYMENT_CLTV);
    }

    uint8_t bm = in.u8() % 6;
    if (bm < 4) {
        hdr.nBits = expected_bits;
    } else if (bm == 4) {
        hdr.nBits = (expected_bits == 0x207fffffU) ? 0x207ffffeU : 0x207fffffU;
    } else {
        hdr.nBits = 0x1d00ffffU;
    }

    static uint64_t s_counter = 1;
    uint64_t tag = s_counter++;
    std::memset(hdr.hashMerkleRoot.begin(), 0, 32);
    std::memcpy(hdr.hashMerkleRoot.begin(), &tag, sizeof(tag));
    hdr.hashMerkleRoot.begin()[8] = in.u8();
    hdr.hashMerkleRoot.begin()[9] = in.u8();
    hdr.nNonce = in.u32();

    bool want_valid_pow = (in.u8() % 5 != 0);
    bool fCheckPow = (in.u8() % 5 != 0);

    {
        LOCK(cs_main);
        if (want_valid_pow && (hdr.nBits == 0x207fffffU || hdr.nBits == 0x207ffffeU)) {
            while (!CheckProofOfWork(hdr.GetHash(), hdr.nBits, cp) ||
                   chainman.m_blockman.m_block_index.contains(hdr.GetHash())) {
                ++hdr.nNonce;
            }
        } else if (!want_valid_pow && (hdr.nBits == 0x207fffffU || hdr.nBits == 0x207ffffeU)) {
            while (CheckProofOfWork(hdr.GetHash(), hdr.nBits, cp) ||
                   chainman.m_blockman.m_block_index.contains(hdr.GetHash())) {
                ++hdr.nNonce;
            }
        } else {
            while (chainman.m_blockman.m_block_index.contains(hdr.GetHash())) {
                ++hdr.nNonce;
            }
        }
    }

    bool pow_valid = CheckProofOfWork(hdr.GetHash(), hdr.nBits, cp);

    CBlock minimal_blk;
    static_cast<CBlockHeader&>(minimal_blk) = hdr;
    {
        CMutableTransaction cb;
        cb.version = 1;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << next_h << OP_0;
        cb.vout.resize(1);
        cb.vout[0].nValue = 0;
        cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
        minimal_blk.vtx.push_back(MakeTransactionRef(std::move(cb)));
    }
    BlockValidationState st_cbh;
    bool core_cbh_ok = CheckBlock(minimal_blk, st_cbh, cp, g_cal_hdr_skip_pow_check ? false : fCheckPow, false);
    if (!core_cbh_ok && st_cbh.GetRejectReason() != "high-hash") {
        std::fprintf(stderr, "Unexpected CheckBlock failure in header_check: %s\n", st_cbh.ToString().c_str());
        std::abort();
    }

    bool core_ctx_ok = false;
    bool have_core_ctx = false;
    std::string core_ctx_rej;
    if (pow_valid) {
        BlockValidationState st_abh;
        std::array<CBlockHeader, 1> hdrs{hdr};
        bool abh_ret = chainman.ProcessNewBlockHeaders(hdrs, false, st_abh);
        if (abh_ret) {
            std::fprintf(stderr, "ProcessNewBlockHeaders unexpectedly returned true with min_pow_checked=false\n");
            std::abort();
        }
        if (st_abh.GetResult() == BlockValidationResult::BLOCK_HEADER_LOW_WORK) {
            core_ctx_ok = true;
            have_core_ctx = true;
        } else if (st_abh.GetRejectReason() == "high-hash" ||
                   st_abh.GetRejectReason() == "prev-blk-not-found" ||
                   st_abh.GetRejectReason() == "bad-prevblk") {
            std::fprintf(stderr, "Unexpected ProcessNewBlockHeaders rejection: %s\n", st_abh.ToString().c_str());
            std::abort();
        } else {
            core_ctx_ok = false;
            core_ctx_rej = st_abh.GetRejectReason();
            have_core_ctx = true;
        }
    } else if (prev_h == 143) {
        LOCK(cs_main);
        minimal_blk.fChecked = false;
        BlockValidationState st_tbv = TestBlockValidity(
            chainman.ActiveChainstate(), minimal_blk, false, false);
        core_ctx_ok = st_tbv.IsValid();
        core_ctx_rej = st_tbv.GetRejectReason();
        have_core_ctx = true;
    } else {
        BlockValidationState st_abh;
        std::array<CBlockHeader, 1> hdrs{hdr};
        bool abh_ret = chainman.ProcessNewBlockHeaders(hdrs, false, st_abh);
        if (abh_ret || st_abh.GetRejectReason() != "high-hash") {
            std::fprintf(stderr, "Expected high-hash from ProcessNewBlockHeaders, got: %s\n", st_abh.ToString().c_str());
            std::abort();
        }
        if (hdr.nBits == 0x207fffffU || hdr.nBits == 0x207ffffeU) {
            CBlockHeader sib = hdr;
            {
                LOCK(cs_main);
                while (!CheckProofOfWork(sib.GetHash(), sib.nBits, cp) ||
                       chainman.m_blockman.m_block_index.contains(sib.GetHash())) {
                    ++sib.nNonce;
                }
            }
            BlockValidationState st_sib;
            std::array<CBlockHeader, 1> sibs{sib};
            bool sib_ret = chainman.ProcessNewBlockHeaders(sibs, false, st_sib);
            if (sib_ret) std::abort();
            core_ctx_ok = (st_sib.GetResult() == BlockValidationResult::BLOCK_HEADER_LOW_WORK);
            core_ctx_rej = core_ctx_ok ? std::string{} : st_sib.GetRejectReason();
            have_core_ctx = true;
        } else {
            core_ctx_ok = false;
            core_ctx_rej = "bad-diffbits";
            have_core_ctx = true;
        }
    }
    if (!have_core_ctx) std::abort();

    bool is_retarget = (next_h % cp.DifficultyAdjustmentInterval() == 0);

    std::string exp_hdr_rej;
    if (hdr.nBits != expected_bits) {
        exp_hdr_rej = "bad-diffbits";
    } else if (hdr.GetBlockTime() <= prev_mtp) {
        exp_hdr_rej = "time-too-old";
    } else if (cp.enforce_BIP94 && is_retarget && hdr.GetBlockTime() < prev_time - MAX_TIMEWARP) {
        exp_hdr_rej = "time-timewarp-attack";
    } else if (hdr.GetBlockTime() > mock_now + MAX_FUTURE_BLOCK_TIME) {
        exp_hdr_rej = "time-too-new";
    } else if ((hdr.nVersion < 2 && bip34_active) ||
               (hdr.nVersion < 3 && bip66_active) ||
               (hdr.nVersion < 4 && bip65_active)) {
        exp_hdr_rej = "bad-version";
    }
    bool rej_match = exp_hdr_rej.empty() ? core_ctx_ok
                     : (exp_hdr_rej == "bad-version" ? (core_ctx_rej.rfind("bad-version", 0) == 0)
                                                     : (core_ctx_rej == exp_hdr_rej));
    if (!rej_match) {
        std::fprintf(stderr, "MISMATCH in header_check reject reason: core='%s' expected='%s'\n",
                     core_ctx_rej.c_str(), exp_hdr_rej.c_str());
        std::abort();
    }

    uint8_t flags = 0;
    if (bip34_active) flags |= 1;
    if (bip66_active) flags |= 2;
    if (bip65_active) flags |= 4;
    if (cp.enforce_BIP94) flags |= 8;
    if (is_retarget) flags |= 16;

    Wr rec;
    rec.bl(fCheckPow);
    rec.i32(hdr.nVersion);
    rec.i64(hdr.GetBlockTime());
    rec.u32(hdr.nBits);
    rec.bl(pow_valid);
    rec.u32(static_cast<uint32_t>(next_h));
    rec.u32(prev_bits);
    rec.u32(expected_bits);
    rec.i64(prev_mtp);
    rec.i64(mock_now);
    rec.u8(flags);
    rec.i64(prev_time);

    Wr core;
    core.bl(core_cbh_ok);
    core.bl(core_ctx_ok);
    core.bl(core_cbh_ok && core_ctx_ok);

    check_eq("header_check", core.b, call(lean_blockcheck_header_check, rec));
}

void fuzz_contextual_block(FuzzIn& in)
{
    auto& bc = get_block_chains();
    MiniChain& mc = *bc.chains[in.u8() % bc.chains.size()];
    ChainstateManager& chainman = *mc.chainman;
    const Consensus::Params& cp = chainman.GetConsensus();

    uint32_t extra_h = 0;
    uint8_t ehm = in.u8() % 16;
    static constexpr uint32_t kSpecialHeights[] = {
        0, 1, 2, 15, 16, 17, 127, 128, 129, 255, 256, 32767, 32768, 227836, 840000
    };
    if (ehm < 15) {
        extra_h = kSpecialHeights[ehm];
    } else {
        extra_h = in.u32() % 100000000U;
    }
    CScript core_bip34_enc = CScript() << static_cast<int64_t>(extra_h);

    LOCK(cs_main);
    const CBlockIndex* tip = chainman.ActiveChain().Tip();
    if (!tip) std::abort();
    const int next_h = tip->nHeight + 1;
    const int64_t prev_mtp = tip->GetMedianTimePast();
    const int64_t blk_time = std::max<int64_t>(prev_mtp + 100, tip->GetBlockTime() + 100);
    SetMockTime(std::chrono::seconds{blk_time});

    bool bip34_active = DeploymentActiveAfter(tip, chainman, Consensus::DEPLOYMENT_HEIGHTINCB);
    bool bip113_active = DeploymentActiveAfter(tip, chainman, Consensus::DEPLOYMENT_CSV);
    bool segwit_active = DeploymentActiveAfter(tip, chainman, Consensus::DEPLOYMENT_SEGWIT);

    CBlock blk;
    blk.nVersion = 4;
    blk.hashPrevBlock = tip->GetBlockHash();
    blk.nTime = static_cast<uint32_t>(blk_time);
    blk.nBits = GetNextWorkRequired(tip, &blk, cp);
    blk.nNonce = 0;

    bool add_second_tx = (in.u8() % 3 != 0);
    bool test_oversize_weight = (add_second_tx && segwit_active && (in.u8() % 20 == 0));
    uint8_t weight_boundary_mode = test_oversize_weight ? static_cast<uint8_t>(in.u8() % 3) : 0;

    CMutableTransaction tx2;
    if (add_second_tx) {
        tx2.version = 1;
        uint8_t ltm = in.u8() % 8;
        if (ltm == 0) tx2.nLockTime = 0;
        else if (ltm == 1) tx2.nLockTime = static_cast<uint32_t>(next_h - 1);
        else if (ltm == 2) tx2.nLockTime = static_cast<uint32_t>(next_h);
        else if (ltm == 3) tx2.nLockTime = static_cast<uint32_t>(next_h + 1);
        else if (ltm == 4) tx2.nLockTime = static_cast<uint32_t>(prev_mtp - 1);
        else if (ltm == 5) tx2.nLockTime = static_cast<uint32_t>(prev_mtp);
        else if (ltm == 6) tx2.nLockTime = static_cast<uint32_t>(blk_time - 1);
        else tx2.nLockTime = static_cast<uint32_t>(blk_time);

        CTxIn inp;
        uint256 dummy_prev;
        std::memset(dummy_prev.begin(), 0, 32);
        dummy_prev.begin()[0] = 0x42;
        dummy_prev.begin()[1] = in.u8();
        inp.prevout = COutPoint(Txid::FromUint256(dummy_prev), 0);
        inp.nSequence = in.bit() ? CTxIn::SEQUENCE_FINAL : (CTxIn::SEQUENCE_FINAL - 1);
        if (test_oversize_weight) {
            inp.scriptWitness = CScriptWitness{{Bytes(65536U, 0x01)}};
            inp.nSequence = CTxIn::SEQUENCE_FINAL;
        } else if (in.u8() % 3 == 0) {
            inp.scriptWitness = CScriptWitness{{in.exact(1 + (in.u8() % 16))}};
        }
        tx2.vin.push_back(std::move(inp));

        CTxOut out;
        out.nValue = 0;
        out.scriptPubKey = CScript() << OP_TRUE;
        tx2.vout.push_back(std::move(out));
    }

    CMutableTransaction cb;
    cb.version = 1;
    uint8_t cblm = in.u8() % 6;
    if (cblm == 0 && !test_oversize_weight) {
        cb.nLockTime = static_cast<uint32_t>(next_h + 1);
    } else {
        cb.nLockTime = 0;
    }
    cb.vin.resize(1);
    cb.vin[0].prevout.SetNull();
    cb.vin[0].nSequence = (cblm == 0 && !test_oversize_weight && in.bit()) ? (CTxIn::SEQUENCE_FINAL - 1) : CTxIn::SEQUENCE_FINAL;

    uint8_t ssm = in.u8() % 8;
    CScript expect_h = CScript() << next_h;
    if (test_oversize_weight) {
        cb.vin[0].scriptSig = CScript() << next_h << OP_0;
    } else if (ssm == 0 && expect_h.size() >= 2) {
        cb.vin[0].scriptSig = expect_h;
    } else if (ssm == 1 && expect_h.size() > 2) {
        cb.vin[0].scriptSig = CScript(expect_h.begin(), expect_h.begin() + 2);
    } else if (ssm < 5) {
        cb.vin[0].scriptSig = CScript() << next_h << OP_0 << in.exact(in.u8() % 8);
    } else if (ssm == 5) {
        cb.vin[0].scriptSig = CScript() << (next_h + 1) << OP_0;
    } else if (ssm == 6) {
        cb.vin[0].scriptSig = CScript() << (next_h - 1) << OP_0;
    } else {
        Bytes raw = in.exact(2 + (in.u8() % 20));
        cb.vin[0].scriptSig = CScript(raw.begin(), raw.end());
    }

    Bytes valid_nonce = in.exact(32);
    uint8_t cwm = in.u8() % 6;
    if (test_oversize_weight) {
        cb.vin[0].scriptWitness = CScriptWitness{{valid_nonce}};
    } else if (cwm == 0 || cwm == 1) {
        cb.vin[0].scriptWitness = CScriptWitness{{valid_nonce}};
    } else if (cwm == 2) {
    } else if (cwm == 3) {
        cb.vin[0].scriptWitness = CScriptWitness{{in.exact(31)}};
    } else if (cwm == 4) {
        cb.vin[0].scriptWitness = CScriptWitness{{in.exact(33)}};
    } else {
        cb.vin[0].scriptWitness = CScriptWitness{{valid_nonce, in.exact(32)}};
    }

    auto make_commit_spk = [](const uint256& h, size_t extra = 0) {
        Bytes s = {0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed};
        s.insert(s.end(), h.begin(), h.end());
        for (size_t i = 0; i < extra; ++i) s.push_back(0x42);
        return CScript(s.begin(), s.end());
    };

    if (test_oversize_weight) {
        CMutableTransaction cb_probe = cb;
        cb_probe.vout.push_back(CTxOut(0, CScript() << OP_TRUE));
        cb_probe.vout.push_back(CTxOut(0, make_commit_spk(uint256{})));
        CBlock probe_blk = blk;
        probe_blk.vtx.push_back(MakeTransactionRef(cb_probe));
        probe_blk.vtx.push_back(MakeTransactionRef(tx2));
        int64_t probe_w = GetBlockWeight(probe_blk);
        int64_t target_w = MAX_BLOCK_WEIGHT + static_cast<int64_t>(weight_boundary_mode) - 1;
        int64_t pad_len = 65536LL + (target_w - probe_w);
        if (pad_len > 65536LL && pad_len <= 4000000LL) {
            tx2.vin[0].scriptWitness = CScriptWitness{{Bytes(static_cast<size_t>(pad_len), 0x01)}};
        }
    }

    CBlock tmp_for_wmr;
    tmp_for_wmr.vtx.push_back(MakeTransactionRef(cb));
    if (add_second_tx) tmp_for_wmr.vtx.push_back(MakeTransactionRef(tx2));
    uint256 wmr = BlockWitnessMerkleRoot(tmp_for_wmr);

    uint256 expected_commit;
    CHash256().Write(wmr).Write(valid_nonce).Finalize(expected_commit);

    uint8_t cm = in.u8() % 7;
    if (test_oversize_weight) cm = 1;
    if (cm == 0) {
        cb.vout.push_back(CTxOut(0, CScript() << OP_TRUE));
    } else if (cm == 1) {
        cb.vout.push_back(CTxOut(0, CScript() << OP_TRUE));
        cb.vout.push_back(CTxOut(0, make_commit_spk(expected_commit, test_oversize_weight ? 0 : (in.u8() % 4))));
    } else if (cm == 2) {
        uint256 bad = expected_commit;
        bad.begin()[in.u8() % 32] ^= 0x01;
        cb.vout.push_back(CTxOut(0, make_commit_spk(bad)));
    } else if (cm == 3) {
        uint256 bad = expected_commit;
        bad.begin()[0] ^= 0xff;
        cb.vout.push_back(CTxOut(0, make_commit_spk(bad)));
        cb.vout.push_back(CTxOut(0, make_commit_spk(expected_commit)));
    } else if (cm == 4) {
        uint256 bad = expected_commit;
        bad.begin()[1] ^= 0xff;
        cb.vout.push_back(CTxOut(0, make_commit_spk(expected_commit)));
        cb.vout.push_back(CTxOut(0, make_commit_spk(bad)));
    } else if (cm == 5) {
        Bytes s = {0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed};
        s.insert(s.end(), expected_commit.begin(), expected_commit.begin() + 31);
        cb.vout.push_back(CTxOut(0, CScript(s.begin(), s.end())));
    } else {
        cb.vout.push_back(CTxOut(0, make_commit_spk(expected_commit)));
        Bytes s = {0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed};
        s.insert(s.end(), expected_commit.begin(), expected_commit.begin() + 20);
        cb.vout.push_back(CTxOut(0, CScript(s.begin(), s.end())));
    }

    blk.vtx.push_back(MakeTransactionRef(cb));
    if (add_second_tx) blk.vtx.push_back(MakeTransactionRef(tx2));
    bool merkle_mut = false;
    blk.hashMerkleRoot = BlockMerkleRoot(blk, &merkle_mut);
    if (merkle_mut) std::abort();

    CBlock blk_mut_copy = blk;
    blk_mut_copy.m_checked_merkle_root = false;
    blk_mut_copy.m_checked_witness_commitment = false;
    bool core_wit_commit_ok = !IsBlockMutated(blk_mut_copy, g_cal_ctx_ignore_segwit ? false : segwit_active);

    BlockValidationState st = TestBlockValidity(
        chainman.ActiveChainstate(), blk, false, false);
    const std::string rej = st.GetRejectReason();
    const std::string dbg = st.GetDebugMessage();

    if (!st.IsValid()) {
        if (rej == "high-hash" || rej == "bad-blk-length" || rej == "bad-cb-missing" ||
            rej == "bad-cb-multiple" || rej == "bad-blk-sigops" || rej == "bad-diffbits" ||
            rej == "time-too-old" || rej == "time-too-new" || rej == "time-timewarp-attack" ||
            rej.rfind("bad-version", 0) == 0 || rej == "bad-cb-length" ||
            rej == "bad-txns-vin-empty" || rej == "bad-txns-vout-empty" ||
            rej == "bad-txns-oversize" || rej == "inconclusive-not-best-prevblk") {
            std::fprintf(stderr, "Unexpected pre-ContextualCheckBlock rejection: %s (%s)\n", rej.c_str(), dbg.c_str());
            std::abort();
        }
    }

    bool core_ctx_fail =
        (rej == "bad-txns-nonfinal" && dbg == "non-final transaction") ||
        rej == "bad-cb-height" ||
        rej == "bad-witness-nonce-size" ||
        rej == "bad-witness-merkle-match" ||
        rej == "unexpected-witness" ||
        rej == "bad-blk-weight";
    bool core_ctx_block_ok = !core_ctx_fail;

    const int64_t locktime_cutoff = bip113_active ? prev_mtp : blk.GetBlockTime();
    bool all_txs_final = true;
    bool any_tx_has_witness = false;
    for (const auto& tx : blk.vtx) {
        if (!IsFinalTx(*tx, next_h, locktime_cutoff)) all_txs_final = false;
        if (tx->HasWitness()) any_tx_has_witness = true;
    }
    int64_t blk_weight = GetBlockWeight(blk);
    uint256 actual_wmr = BlockWitnessMerkleRoot(blk);

    bool bip34_ok = !bip34_active ||
        (blk.vtx[0]->vin[0].scriptSig.size() >= expect_h.size() &&
         std::equal(expect_h.begin(), expect_h.end(), blk.vtx[0]->vin[0].scriptSig.begin()));
    if (!all_txs_final) {
        if (!(rej == "bad-txns-nonfinal" && dbg == "non-final transaction")) {
            std::fprintf(stderr, "MISMATCH in contextual_block reject: expected bad-txns-nonfinal, got '%s' (%s)\n",
                         rej.c_str(), dbg.c_str());
            std::abort();
        }
    } else if (!bip34_ok) {
        if (rej != "bad-cb-height") {
            std::fprintf(stderr, "MISMATCH in contextual_block reject: expected bad-cb-height, got '%s'\n", rej.c_str());
            std::abort();
        }
    } else if (!core_wit_commit_ok) {
        if (rej != "bad-witness-nonce-size" && rej != "bad-witness-merkle-match" && rej != "unexpected-witness") {
            std::fprintf(stderr, "MISMATCH in contextual_block reject: expected witness error, got '%s'\n", rej.c_str());
            std::abort();
        }
    } else if (blk_weight > MAX_BLOCK_WEIGHT) {
        if (rej != "bad-blk-weight") {
            std::fprintf(stderr, "MISMATCH in contextual_block reject: expected bad-blk-weight, got '%s'\n", rej.c_str());
            std::abort();
        }
    } else if (core_ctx_fail) {
        std::fprintf(stderr, "MISMATCH in contextual_block reject: unexpected '%s' (%s)\n", rej.c_str(), dbg.c_str());
        std::abort();
    }

    uint8_t flags = 0;
    if (bip34_active) flags |= 1;
    if (bip113_active) flags |= 2;
    if (segwit_active) flags |= 4;
    if (all_txs_final) flags |= 8;
    if (any_tx_has_witness) flags |= 16;
    if (blk.vtx[0]->HasWitness()) flags |= 32;

    Wr rec;
    rec.u32(extra_h);
    rec.u32(static_cast<uint32_t>(next_h));
    rec.i64(prev_mtp);
    rec.i64(blk.GetBlockTime());
    rec.u8(flags);
    rec.u64(static_cast<uint64_t>(blk_weight));
    rec.hash32(actual_wmr);
    rec.script(blk.vtx[0]->vin[0].scriptSig);
    rec.u32(static_cast<uint32_t>(blk.vtx[0]->vout.size()));
    for (const auto& out : blk.vtx[0]->vout) rec.script(out.scriptPubKey);
    const auto cb_wit = blk.vtx[0]->vin[0].scriptWitness.ToVectors();
    rec.u32(static_cast<uint32_t>(cb_wit.size()));
    for (const auto& item : cb_wit) rec.lenBytes(item.data(), item.size());

    Wr core;
    core.script(core_bip34_enc);
    core.bl(core_wit_commit_ok);
    core.bl(core_ctx_block_ok);

    check_eq("contextual_block", core.b, call(lean_blockcheck_contextual_block, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 6);
    switch (mode) {
    case 0: fuzz_subsidy(in); break;
    case 1: fuzz_mtp(in); break;
    case 2: fuzz_merkle(in); break;
    case 3: fuzz_witness_commit(in); break;
    case 4: fuzz_header_check(in); break;
    case 5: fuzz_contextual_block(in); break;
    }
    return 0;
}
