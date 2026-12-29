#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <system_error>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include <addresstype.h>
#include <addrman.h>
#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <interfaces/chain.h>
#include <kernel/caches.h>
#include <kernel/mempool_options.h>
#include <kernel/types.h>
#include <key.h>
#include <logging.h>
#include <net.h>
#include <net_processing.h>
#include <netgroup.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/mini_miner.h>
#include <node/warnings.h>
#include <policy/feerate.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <script/script.h>
#include <script/sign.h>
#include <script/signingprovider.h>
#include <script/solver.h>
#include <support/lockedpool.h>
#include <sync.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/rbf.h>
#include <util/signalinterrupt.h>
#include <util/task_runner.h>
#include <util/time.h>
#include <util/translation.h>
#include <validation.h>
#include <validationinterface.h>
#include <wallet/coincontrol.h>
#include <wallet/context.h>
#include <wallet/feebumper.h>
#include <wallet/receive.h>
#include <wallet/spend.h>
#include <wallet/sqlite.h>
#include <wallet/transaction.h>
#include <wallet/wallet.h>
#include <wallet/walletdb.h>
#include "../../../tools/fuzz_core_node_env.h"

#ifndef FB_MODE
#define FB_MODE 0
#endif

#ifndef FB_EXTRA_CONF
#define FB_EXTRA_CONF 0
#endif

#ifndef FB_UNCONF
#define FB_UNCONF 0
#endif

const TranslateFn G_TRANSLATION_FUN{nullptr};
const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"feebump_fuzz_tlac"};
};

namespace {

constexpr int BASE_HEIGHT{101};
constexpr size_t MAX_STEPS{14};
constexpr CAmount U1_VAL{200000};
constexpr CAmount U2_VAL{100000};
constexpr CAmount UNCONF_VAL{100000};
constexpr CAmount PARENT_FEE{300};

void RequireOk(bool cond, const char* msg)
{
    if (!cond) {
        std::fprintf(stderr, "feebump fatal: %s\n", msg);
        std::abort();
    }
}

struct ActDesc {
    std::string kind;
    int arg{0};
};

struct ObsState {
    uint32_t hdr_mask{0};
    uint32_t failed_mask{0};
    int chain_tip{0};
    uint32_t mp_mask{0};
    int orig_state{0};
    int replaced_by{0};
    int bump_stage{0};
    int64_t bump_fee{0};
    int bump_vsize{0};
    int bump_has_change{0};
    int64_t bump_change_val{0};
    int bump_extra_coin{0};
    int bump_wstate{0};
    int64_t trusted_bal{0};
    int64_t untrusted_bal{0};
    int can_bump{0};
    int create_ok{1};
    int commit_ok{1};
    int lt_ok{1};
    int64_t mm_last_bf{0};
    int mm_need{0};
    bool operator==(const ObsState&) const = default;
};

struct VarIdx {
    int hdr{-1};
    int failed{-1};
    int chainTip{-1};
    int mp{-1};
    int origState{-1};
    int replacedBy{-1};
    int bumpStage{-1};
    int bumpFee{-1};
    int bumpVsize{-1};
    int bumpHasChange{-1};
    int bumpChangeVal{-1};
    int bumpExtraCoin{-1};
    int bumpWalletState{-1};
    int mmLastBumpFee{-1};
    int act{-1};
    int obs{-1};
};

int OrigStateCode(const char* s)
{
    if (std::strcmp(s, "IN_MEMPOOL") == 0) return 1;
    if (std::strcmp(s, "CONFIRMED") == 0) return 2;
    if (std::strcmp(s, "INACTIVE") == 0) return 3;
    if (std::strcmp(s, "ABANDONED") == 0) return 4;
    std::abort();
}

int BumpWStateCode(const char* s)
{
    if (std::strcmp(s, "NONE") == 0) return 0;
    if (std::strcmp(s, "IN_MEMPOOL") == 0) return 1;
    if (std::strcmp(s, "INACTIVE") == 0) return 2;
    if (std::strcmp(s, "ABANDONED") == 0) return 3;
    if (std::strcmp(s, "CONFLICTED") == 0) return 4;
    std::abort();
}

int BumpStageCode(const char* s)
{
    if (std::strcmp(s, "none") == 0) return 0;
    if (std::strcmp(s, "created") == 0) return 1;
    if (std::strcmp(s, "signed") == 0) return 2;
    if (std::strcmp(s, "committed") == 0) return 3;
    std::abort();
}

int ExtraCoinCode(const char* s)
{
    if (std::strcmp(s, "none") == 0) return 0;
    if (std::strcmp(s, "conf") == 0) return 1;
    if (std::strcmp(s, "unconf") == 0) return 2;
    std::abort();
}

struct FeebumpNodeEnv : tlac_core_env::CoreNodeEnv {
    bool Start(const fs::path& dir, bool with_signals)
    {
        Stop(false);
        tlac_core_env::NodeEnvOptions opts{};
        opts.signals = with_signals ? tlac_core_env::SignalMode::MANUAL : tlac_core_env::SignalMode::NONE;
        opts.mempool_signals = with_signals;
        opts.script_cache_bytes = 1_MiB;
        opts.sig_cache_bytes = 1_MiB;
        opts.make_chain_interface = !with_signals;
        opts.unregister_all_on_stop = true;
        if (!tlac_core_env::CoreNodeEnv::Start(dir, opts)) return false;
        if (with_signals) {
            ctx.netgroupman = std::make_unique<NetGroupManager>(NetGroupManager::NoAsmap());
            ctx.addrman = std::make_unique<AddrMan>(*ctx.netgroupman, true, 0);
            ctx.connman = std::make_unique<CConnman>(0x1337, 0x1337, *ctx.addrman, *ctx.netgroupman, *params);
            ctx.peerman = PeerManager::make(*ctx.connman, *ctx.addrman, nullptr, *ctx.chainman, *ctx.mempool, *ctx.warnings, {});
            chain = interfaces::MakeChain(ctx);
        }
        return true;
    }

    void Stop(bool flush_first)
    {
        chain.reset();
        if (ctx.validation_signals) {
            ctx.validation_signals->UnregisterAllValidationInterfaces();
        }
        ctx.peerman.reset();
        ctx.connman.reset();
        ctx.addrman.reset();
        ctx.netgroupman.reset();
        tlac_core_env::CoreNodeEnv::Stop(flush_first);
    }

    ~FeebumpNodeEnv() { Stop(false); }
};

struct CoreHarness {
    ECC_Context ecc_ctx;
    fs::path root;
    fs::path template_node_dir;
    fs::path template_wallet_dir;
    fs::path run_node_dir;
    fs::path run_wallet_dir;

    CTransactionRef tx_parent;
    CTransactionRef tx_orig;
    CTransactionRef tx_desc;
    CTransactionRef tx_unconf;
    COutPoint op_u1;
    COutPoint op_u2;
    COutPoint op_unconf;
    std::array<std::shared_ptr<const CBlock>, 2> fork_blks;
    std::map<uint256, int> blk_to_id;

    FeebumpNodeEnv node;
    wallet::WalletContext wctx;
    std::shared_ptr<wallet::CWallet> w;

    int bump_stage{0};
    std::optional<CMutableTransaction> pending_mtx;
    CTransactionRef committed_bump;
    int64_t bump_fee{0};
    int bump_vsize{0};
    int bump_has_change{0};
    int64_t bump_change_val{0};
    int bump_extra_coin{0};
    int last_create_ok{1};
    int last_commit_ok{1};
    int lt_ok{1};
    int64_t mm_last_bf{0};
    int mm_need{0};
    bool initialized{false};

    void EnsureInit()
    {
        if (initialized) return;
        initialized = true;
        LogInstance().DisableLogging();
        SelectParams(ChainType::REGTEST);
        root = fs::PathFromString(tlac_common::init_pid_tmp("fb_tlac"));
        template_node_dir = root / "tpl_node";
        template_wallet_dir = root / "tpl_wallet";
        run_node_dir = root / "run_node";
        run_wallet_dir = root / "run_wallet";

        CKey ext_key;
        std::array<unsigned char, 32> extbytes{};
        extbytes[0] = 0x51;
        extbytes[31] = 0x2b;
        ext_key.Set(extbytes.begin(), extbytes.end(), true);
        CPubKey ext_pub = ext_key.GetPubKey();
        CScript spk_ext = GetScriptForDestination(WitnessV0KeyHash(ext_pub));
        FlatSigningProvider ext_sp;
        ext_sp.keys.emplace(ext_pub.GetID(), ext_key);
        ext_sp.pubkeys.emplace(ext_pub.GetID(), ext_pub);

        tlac_core_env::create_dirs(template_wallet_dir);
        FeebumpNodeEnv init_node;
        RequireOk(init_node.Start(template_node_dir, false), "init_node.Start");
        const auto& consensus = init_node.params->GetConsensus();
        std::shared_ptr<const CBlock> cur = std::make_shared<const CBlock>(init_node.params->GenesisBlock());
        SetMockTime(std::chrono::seconds{static_cast<int64_t>(cur->nTime)});

        wallet::DatabaseOptions db_opts;
        db_opts.require_create = true;
        db_opts.use_unsafe_sync = true;
        wallet::DatabaseStatus db_status;
        bilingual_str db_err;
        auto db = wallet::MakeSQLiteDatabase(template_wallet_dir, db_opts, db_status, db_err);
        RequireOk(db != nullptr, "MakeSQLiteDatabase tpl");

        CScript spk_w_ext0;
        CScript spk_w_ext1;
        CScript spk_w_ext2;
        CScript spk_w_chg0;
        CScript spk_w_chg1;

        auto init_w = std::make_unique<wallet::CWallet>(init_node.chain.get(), "", std::move(db));
        {
            LOCK(init_w->cs_wallet);
            init_w->m_keypool_size = 4;
            init_w->SetWalletFlag(wallet::WALLET_FLAG_DESCRIPTORS);
            CExtKey master_key;
            std::array<std::byte, 32> seed{};
            seed[0] = std::byte{0x13};
            seed[31] = std::byte{0x7a};
            master_key.SetSeed(seed);
            {
                wallet::WalletBatch batch(init_w->GetDatabase());
                init_w->SetupDescriptorScriptPubKeyMans(batch, master_key);
            }
            auto d0 = init_w->GetNewDestination(OutputType::BECH32, "ext0");
            RequireOk(bool{d0}, "ext0");
            spk_w_ext0 = GetScriptForDestination(*d0);
            auto d1 = init_w->GetNewDestination(OutputType::BECH32, "ext1");
            RequireOk(bool{d1}, "ext1");
            spk_w_ext1 = GetScriptForDestination(*d1);
            auto d2 = init_w->GetNewDestination(OutputType::BECH32, "ext2");
            RequireOk(bool{d2}, "ext2");
            spk_w_ext2 = GetScriptForDestination(*d2);
            auto c0 = init_w->GetNewChangeDestination(OutputType::BECH32);
            RequireOk(bool{c0}, "chg0");
            spk_w_chg0 = GetScriptForDestination(*c0);
            auto c1 = init_w->GetNewChangeDestination(OutputType::BECH32);
            RequireOk(bool{c1}, "chg1");
            spk_w_chg1 = GetScriptForDestination(*c1);
        }

        int64_t time_lead = (FB_MODE == 2) ? (9 * 3600) : (20 * 60);
        SetMockTime(std::chrono::seconds{static_cast<int64_t>(cur->nTime) + BASE_HEIGHT * 60 + time_lead});
        std::shared_ptr<const CBlock> blk1;
        for (int h = 1; h < BASE_HEIGHT; ++h) {
            cur = tlac_core_env::make_regtest_block(*cur, h, {}, 0, 0, spk_ext, consensus);
            if (h == 1) blk1 = cur;
            RequireOk(init_node.ctx.chainman->ProcessNewBlock(cur, true, true, nullptr), "ProcessNewBlock init");
        }

        COutPoint cb_op{blk1->vtx[0]->GetHash(), 0};
        CAmount cb_val = blk1->vtx[0]->vout[0].nValue;
        std::map<COutPoint, Coin> cb_coins;
        cb_coins.emplace(cb_op, Coin{blk1->vtx[0]->vout[0], 1, true});

        constexpr CAmount FUND_FEE{10000};
        CMutableTransaction mtx_fund;
        mtx_fund.vin.emplace_back(cb_op);
        if (FB_MODE == 2) {
            mtx_fund.vout.emplace_back(300000, spk_ext);
            mtx_fund.vout.emplace_back(cb_val - 300000 - FUND_FEE, spk_ext);
        } else {
            mtx_fund.vout.emplace_back(U1_VAL, spk_w_ext0);
            mtx_fund.vout.emplace_back(U2_VAL, FB_EXTRA_CONF ? spk_w_ext1 : spk_ext);
            mtx_fund.vout.emplace_back(UNCONF_VAL + 1000, spk_ext);
            mtx_fund.vout.emplace_back(cb_val - U1_VAL - U2_VAL - (UNCONF_VAL + 1000) - FUND_FEE, spk_ext);
        }
        std::map<int, bilingual_str> fund_errs;
        RequireOk(SignTransaction(mtx_fund, &ext_sp, cb_coins, SignOptions{}, fund_errs), "sign fund");
        CTransactionRef tx_fund = MakeTransactionRef(std::move(mtx_fund));

        const CBlockIndex* tip_before_base = WITH_LOCK(::cs_main, return init_node.ctx.chainman->ActiveTip());
        cur = tlac_core_env::make_regtest_block(
            *cur, BASE_HEIGHT, {tx_fund}, FUND_FEE, 0, spk_ext, consensus, 0, 0, true, init_node.ctx.chainman.get(), tip_before_base);
        RequireOk(init_node.ctx.chainman->ProcessNewBlock(cur, true, true, nullptr), "ProcessNewBlock base");
        fork_blks[0] = cur;
        blk_to_id[cur->GetHash()] = 0;
        const CBlockIndex* base_idx = WITH_LOCK(::cs_main, return init_node.ctx.chainman->ActiveTip());

        {
            LOCK(init_w->cs_wallet);
            init_w->AddToWalletIfInvolvingMe(tx_fund, wallet::TxStateConfirmed{cur->GetHash(), BASE_HEIGHT, 1}, false);
            init_w->SetLastBlockProcessed(BASE_HEIGHT, cur->GetHash());
            init_w->WriteBestBlock();
        }

        if (FB_MODE == 2) {
            CMutableTransaction mtx_p;
            mtx_p.nLockTime = BASE_HEIGHT;
            mtx_p.vin.emplace_back(COutPoint{tx_fund->GetHash(), 0}, CScript{}, MAX_BIP125_RBF_SEQUENCE);
            mtx_p.vout.emplace_back(U1_VAL, spk_w_ext0);
            mtx_p.vout.emplace_back(300000 - U1_VAL - PARENT_FEE, spk_ext);
            std::map<COutPoint, Coin> p_coins;
            p_coins.emplace(COutPoint{tx_fund->GetHash(), 0}, Coin{tx_fund->vout[0], BASE_HEIGHT, false});
            std::map<int, bilingual_str> p_errs;
            RequireOk(SignTransaction(mtx_p, &ext_sp, p_coins, SignOptions{}, p_errs), "sign parent");
            tx_parent = MakeTransactionRef(std::move(mtx_p));
            RequireOk(GetVirtualTransactionSize(*tx_parent) == 141, "parent vsize 141");
            op_u1 = COutPoint{tx_parent->GetHash(), 0};
        } else {
            op_u1 = COutPoint{tx_fund->GetHash(), 0};
            if (FB_EXTRA_CONF) op_u2 = COutPoint{tx_fund->GetHash(), 1};
            if (FB_UNCONF) {
                CMutableTransaction mtx_u;
                mtx_u.nLockTime = BASE_HEIGHT;
                mtx_u.vin.emplace_back(COutPoint{tx_fund->GetHash(), 2}, CScript{}, MAX_BIP125_RBF_SEQUENCE);
                mtx_u.vout.emplace_back(UNCONF_VAL, spk_w_ext2);
                std::map<COutPoint, Coin> u_coins;
                u_coins.emplace(COutPoint{tx_fund->GetHash(), 2}, Coin{tx_fund->vout[2], BASE_HEIGHT, false});
                std::map<int, bilingual_str> u_errs;
                RequireOk(SignTransaction(mtx_u, &ext_sp, u_coins, SignOptions{}, u_errs), "sign unconf");
                tx_unconf = MakeTransactionRef(std::move(mtx_u));
                op_unconf = COutPoint{tx_unconf->GetHash(), 0};
            }
        }

        {
            LOCK(init_w->cs_wallet);
            if (FB_MODE == 2) {
                init_w->AddToWalletIfInvolvingMe(tx_parent, wallet::TxStateInMempool{}, false);
            }
            CMutableTransaction mtx_o;
            mtx_o.nLockTime = BASE_HEIGHT;
            mtx_o.vin.emplace_back(op_u1, CScript{}, MAX_BIP125_RBF_SEQUENCE);
            if (FB_MODE == 0) {
                mtx_o.vout.emplace_back(195000, spk_ext);
                mtx_o.vout.emplace_back(3000, spk_w_chg0);
            } else if (FB_MODE == 1) {
                mtx_o.vout.emplace_back(100000, spk_w_chg0);
                mtx_o.vout.emplace_back(99400, spk_w_chg1);
            } else {
                mtx_o.vout.emplace_back(150000, spk_ext);
                mtx_o.vout.emplace_back(48000, spk_w_chg0);
            }
            RequireOk(init_w->SignTransaction(mtx_o), "sign orig");
            tx_orig = MakeTransactionRef(std::move(mtx_o));
            RequireOk(GetVirtualTransactionSize(*tx_orig) == 141, "orig vsize 141");
        }

        if (FB_MODE != 1) {
            CMutableTransaction mtx_d;
            mtx_d.nLockTime = BASE_HEIGHT;
            mtx_d.vin.emplace_back(COutPoint{tx_orig->GetHash(), 0}, CScript{}, MAX_BIP125_RBF_SEQUENCE);
            CAmount o0_val = tx_orig->vout[0].nValue;
            mtx_d.vout.emplace_back(o0_val - 1000, spk_ext);
            std::map<COutPoint, Coin> d_coins;
            d_coins.emplace(COutPoint{tx_orig->GetHash(), 0}, Coin{tx_orig->vout[0], BASE_HEIGHT, false});
            std::map<int, bilingual_str> d_errs;
            RequireOk(SignTransaction(mtx_d, &ext_sp, d_coins, SignOptions{}, d_errs), "sign desc");
            tx_desc = MakeTransactionRef(std::move(mtx_d));
        }

        if (FB_MODE == 2) {
            fork_blks[1] = tlac_core_env::make_regtest_block(
                *fork_blks[0], BASE_HEIGHT + 1, {tx_parent}, PARENT_FEE, 1, spk_ext, consensus, 0, 0, true, init_node.ctx.chainman.get(), base_idx);
        } else {
            CAmount orig_fee = (FB_MODE == 1) ? 600 : 2000;
            fork_blks[1] = tlac_core_env::make_regtest_block(
                *fork_blks[0], BASE_HEIGHT + 1, {tx_orig}, orig_fee, 1, spk_ext, consensus, 0, 0, true, init_node.ctx.chainman.get(), base_idx);
        }
        blk_to_id[fork_blks[1]->GetHash()] = 1;

        init_w.reset();
        init_node.Stop(true);
    }

    void FlushSignals()
    {
        if (node.runner) node.runner->flush();
        if (node.chain) {
            tlac_core_env::AutoFlushGuard g(node.runner);
            node.chain->waitForNotifications();
        }
    }

    void UnloadWallet(bool write_best)
    {
        if (!w) return;
        if (write_best) {
            WITH_LOCK(w->cs_wallet, w->WriteBestBlock());
        }
        {
            tlac_core_env::AutoFlushGuard g(node.runner);
            w->DisconnectChainNotifications();
        }
        w.reset();
    }

    void OpenWallet()
    {
        wctx.args = &node.local_args;
        wctx.chain = node.chain.get();
        wallet::DatabaseOptions db_opts;
        db_opts.require_existing = true;
        db_opts.use_unsafe_sync = true;
        wallet::DatabaseStatus db_status;
        bilingual_str db_err;
        auto db = wallet::MakeSQLiteDatabase(run_wallet_dir, db_opts, db_status, db_err);
        RequireOk(db != nullptr, "MakeSQLiteDatabase run");
        bilingual_str load_err;
        std::vector<bilingual_str> load_warns;
        w = wallet::CWallet::LoadExisting(wctx, "", std::move(db), load_err, load_warns);
        RequireOk(w != nullptr, "CWallet::LoadExisting");
        WITH_LOCK(w->cs_wallet, w->chain().requestMempoolTransactions(*w));
        FlushSignals();
    }

    ~CoreHarness()
    {
        UnloadWallet(false);
        node.Stop(false);
    }

    void Reset()
    {
        EnsureInit();
        UnloadWallet(false);
        node.Stop(false);
        tlac_core_env::copy_dir_sparse(template_node_dir, run_node_dir);
        tlac_core_env::copy_dir_sparse(template_wallet_dir, run_wallet_dir);
        RequireOk(node.Start(run_node_dir, true), "node.Start run");
        RequireOk(!node.ctx.chainman->IsInitialBlockDownload(), "not in IBD");
        OpenWallet();

        if (FB_MODE == 2) {
            MempoolAcceptResult res = WITH_LOCK(::cs_main, return node.ctx.chainman->ProcessTransaction(tx_parent));
            RequireOk(res.m_result_type == MempoolAcceptResult::ResultType::VALID, "submit parent");
            FlushSignals();
        }
        if (FB_UNCONF) {
            MempoolAcceptResult res = WITH_LOCK(::cs_main, return node.ctx.chainman->ProcessTransaction(tx_unconf));
            RequireOk(res.m_result_type == MempoolAcceptResult::ResultType::VALID, "submit unconf");
            FlushSignals();
        }
        w->CommitTransaction(tx_orig, std::nullopt, std::nullopt, std::nullopt, {}, {});
        FlushSignals();
        RequireOk(node.ctx.mempool->exists(tx_orig->GetHash()), "orig in mempool at reset");

        bump_stage = 0;
        pending_mtx.reset();
        committed_bump.reset();
        bump_fee = 0;
        bump_vsize = 0;
        bump_has_change = 0;
        bump_change_val = 0;
        bump_extra_coin = 0;
        last_create_ok = 1;
        last_commit_ok = 1;
        lt_ok = 1;
        mm_last_bf = 0;
        mm_need = 0;
    }

    void Apply(const ActDesc& act)
    {
        last_create_ok = 1;
        last_commit_ok = 1;
        if (act.kind == "CreateBump") {
            wallet::CCoinControl cc;
            if (act.arg > 0) {
                cc.m_feerate = CFeeRate(static_cast<CAmount>(act.arg) * 1000);
            }
            auto res = wallet::feebumper::CreateRateBumpTransaction(*w, tx_orig->GetHash(), cc, true, {}, std::nullopt);
            if (res.has_value()) {
                last_create_ok = 1;
                pending_mtx = res->mtx;
                bump_stage = 1;
                bump_fee = res->new_fee;
                {
                    LOCK(w->cs_wallet);
                    bump_vsize = static_cast<int>(wallet::CalculateMaximumSignedTxSize(CTransaction(*pending_mtx), w.get(), nullptr).vsize);
                    bump_has_change = 0;
                    bump_change_val = 0;
                    for (const auto& out : pending_mtx->vout) {
                        if (wallet::OutputIsChange(*w, out)) {
                            bump_change_val += out.nValue;
                            if (FB_MODE != 1) bump_has_change = 1;
                        }
                    }
                    bump_extra_coin = 0;
                    for (const auto& in : pending_mtx->vin) {
                        if (FB_EXTRA_CONF && in.prevout == op_u2) bump_extra_coin = 1;
                        if (FB_UNCONF && in.prevout == op_unconf) bump_extra_coin = 2;
                    }
                    int cur_h = w->GetLastBlockHeight();
                    lt_ok = (pending_mtx->nLockTime >= static_cast<uint32_t>(BASE_HEIGHT) &&
                             pending_mtx->nLockTime <= static_cast<uint32_t>(cur_h)) ? 1 : 0;
                }
                if (FB_MODE == 2) {
                    CFeeRate target_fr = cc.m_feerate.value_or(CFeeRate(2000, 141));
                    node::MiniMiner mm(*node.ctx.mempool, {op_u1});
                    auto bf = mm.CalculateTotalBumpFees(target_fr);
                    mm_last_bf = bf.value_or(0);
                    mm_need = (node.ctx.mempool->exists(tx_parent->GetHash()) && mm_last_bf > 0) ? 1 : 0;
                } else {
                    mm_last_bf = 0;
                    mm_need = 0;
                }
            } else {
                last_create_ok = 0;
            }
        } else if (act.kind == "SignBump") {
            RequireOk(pending_mtx.has_value(), "SignBump pending");
            RequireOk(wallet::feebumper::SignTransaction(*w, *pending_mtx), "SignTransaction");
            bump_stage = 2;
        } else if (act.kind == "CommitBump") {
            RequireOk(pending_mtx.has_value(), "CommitBump pending");
            CTransactionRef tx_ref = MakeTransactionRef(*pending_mtx);
            auto res = wallet::feebumper::CommitTransaction(*w, tx_orig->GetHash(), tx_ref);
            FlushSignals();
            if (res.has_value()) {
                last_commit_ok = 1;
                committed_bump = tx_ref;
                pending_mtx.reset();
                bump_stage = 3;
                if (FB_MODE == 2 && !node.ctx.mempool->exists(tx_parent->GetHash())) mm_need = 0;
            } else {
                last_commit_ok = 0;
                pending_mtx.reset();
                bump_stage = 0;
                bump_fee = 0;
                bump_vsize = 0;
                bump_has_change = 0;
                bump_change_val = 0;
                bump_extra_coin = 0;
                lt_ok = 1;
            }
        } else if (act.kind == "PrioritiseOrig") {
            CAmount delta = (FB_MODE == 2) ? 6000 : 5000;
            node.ctx.mempool->PrioritiseTransaction(tx_orig->GetHash(), delta);
        } else if (act.kind == "PrioritiseParent") {
            RequireOk(tx_parent != nullptr, "PrioritiseParent");
            node.ctx.mempool->PrioritiseTransaction(tx_parent->GetHash(), 4000);
        } else if (act.kind == "AddDesc") {
            RequireOk(tx_desc != nullptr, "AddDesc");
            MempoolAcceptResult res = WITH_LOCK(::cs_main, return node.ctx.chainman->ProcessTransaction(tx_desc));
            RequireOk(res.m_result_type == MempoolAcceptResult::ResultType::VALID, "ProcessTransaction desc");
            FlushSignals();
        } else if (act.kind == "EvictDesc") {
            LOCK(node.ctx.mempool->cs);
            node.ctx.mempool->removeRecursive(*tx_desc, MemPoolRemovalReason::EXPIRY);
        } else if (act.kind == "EvictOrig") {
            LOCK(node.ctx.mempool->cs);
            node.ctx.mempool->removeRecursive(*tx_orig, MemPoolRemovalReason::EXPIRY);
        } else if (act.kind == "MineBlock1") {
            RequireOk(node.ctx.chainman->ProcessNewBlock(fork_blks[1], true, true, nullptr), "ProcessNewBlock 1");
            FlushSignals();
            if (FB_MODE == 2) mm_need = 0;
        } else if (act.kind == "InvalidateBlock1") {
            CBlockIndex* pi = WITH_LOCK(::cs_main, return node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[1]->GetHash()));
            RequireOk(pi != nullptr, "LookupBlockIndex 1");
            BlockValidationState state;
            RequireOk(node.ctx.chainman->ActiveChainstate().InvalidateBlock(state, pi), "InvalidateBlock 1");
            RequireOk(node.ctx.chainman->ActiveChainstate().ActivateBestChain(state), "ActivateBestChain inv");
            FlushSignals();
        } else if (act.kind == "ReconsiderBlock1") {
            {
                LOCK(::cs_main);
                CBlockIndex* pi = node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[1]->GetHash());
                RequireOk(pi != nullptr, "LookupBlockIndex recon");
                node.ctx.chainman->ActiveChainstate().ResetBlockFailureFlags(pi);
                node.ctx.chainman->RecalculateBestHeader();
            }
            BlockValidationState state;
            RequireOk(node.ctx.chainman->ActiveChainstate().ActivateBestChain(state), "ActivateBestChain recon");
            FlushSignals();
            if (FB_MODE == 2) mm_need = 0;
        } else if (act.kind == "AbandonBump") {
            RequireOk(committed_bump != nullptr, "AbandonBump committed");
            RequireOk(w->AbandonTransaction(committed_bump->GetHash()), "AbandonTransaction");
        } else if (act.kind == "ReloadWallet") {
            UnloadWallet(true);
            OpenWallet();
        }
        FlushSignals();
    }

    ObsState Observe() const
    {
        ObsState o;
        {
            LOCK(::cs_main);
            for (int b = 0; b < 2; ++b) {
                const CBlockIndex* pi = node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[b]->GetHash());
                if (pi != nullptr) {
                    o.hdr_mask |= (1u << static_cast<unsigned>(b));
                    if ((pi->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)) != 0) {
                        o.failed_mask |= (1u << static_cast<unsigned>(b));
                    }
                }
            }
            o.chain_tip = blk_to_id.at(node.ctx.chainman->ActiveTip()->GetBlockHash());
        }
        if (tx_parent && node.ctx.mempool->exists(tx_parent->GetHash())) o.mp_mask |= (1u << 0);
        if (node.ctx.mempool->exists(tx_orig->GetHash())) o.mp_mask |= (1u << 1);
        if (committed_bump && node.ctx.mempool->exists(committed_bump->GetHash())) o.mp_mask |= (1u << 2);
        if (tx_desc && node.ctx.mempool->exists(tx_desc->GetHash())) o.mp_mask |= (1u << 3);
        if (tx_unconf && node.ctx.mempool->exists(tx_unconf->GetHash())) o.mp_mask |= (1u << 4);

        {
            LOCK(w->cs_wallet);
            const wallet::CWalletTx* orig_wtx = w->GetWalletTx(tx_orig->GetHash());
            RequireOk(orig_wtx != nullptr, "orig_wtx exists");
            if (orig_wtx->isConfirmed()) o.orig_state = 2;
            else if (orig_wtx->InMempool()) o.orig_state = 1;
            else if (orig_wtx->isAbandoned()) o.orig_state = 4;
            else o.orig_state = 3;
            o.replaced_by = orig_wtx->m_replaced_by_txid.has_value() ? 1 : 0;

            if (!committed_bump) {
                o.bump_wstate = 0;
            } else {
                const wallet::CWalletTx* bwtx = w->GetWalletTx(committed_bump->GetHash());
                if (!bwtx) o.bump_wstate = 0;
                else if (bwtx->isBlockConflicted()) o.bump_wstate = 4;
                else if (bwtx->InMempool()) o.bump_wstate = 1;
                else if (bwtx->isAbandoned()) o.bump_wstate = 3;
                else o.bump_wstate = 2;
            }
        }

        wallet::Balance bal = wallet::GetBalance(*w);
        o.trusted_bal = bal.m_mine_trusted;
        o.untrusted_bal = bal.m_mine_untrusted_pending;
        o.can_bump = wallet::feebumper::TransactionCanBeBumped(*w, tx_orig->GetHash()) ? 1 : 0;
        o.bump_stage = bump_stage;
        o.bump_fee = bump_fee;
        o.bump_vsize = bump_vsize;
        o.bump_has_change = bump_has_change;
        o.bump_change_val = bump_change_val;
        o.bump_extra_coin = bump_extra_coin;
        o.create_ok = last_create_ok;
        o.commit_ok = last_commit_ok;
        o.lt_ok = lt_ok;
        o.mm_last_bf = mm_last_bf;
        o.mm_need = (FB_MODE == 2 && node.ctx.mempool->exists(tx_parent->GetHash()) && mm_need) ? 1 : 0;
        return o;
    }
};

CoreHarness* g_core = nullptr;
VarIdx g_v;

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
    tlac_common::cleanup_pid_tmp();
}

CoreHarness& get_core()
{
    if (!g_core) g_core = new CoreHarness();
    return *g_core;
}

ActDesc ExtractAct(const tlac_v* vs)
{
    using namespace tlac_common;
    ActDesc a;
    tlac_v va = vs[g_v.act];
    tlac_v e1{};
    if (fcn_try_get_int(va, 1, &e1)) a.kind = as_str(e1);
    tlac_v e2{};
    if (tlac_v_len(va) >= 2 && fcn_try_get_int(va, 2, &e2)) a.arg = as_i32(e2);
    return a;
}

ObsState ExtractModel(const tlac_v* vs)
{
    using namespace tlac_common;
    ObsState o;
    o.hdr_mask = to_int_mask32(vs[g_v.hdr]);
    o.failed_mask = to_int_mask32(vs[g_v.failed]);
    o.chain_tip = as_i32(vs[g_v.chainTip]);
    o.mp_mask = to_int_mask32(vs[g_v.mp]);
    o.orig_state = OrigStateCode(as_cstr(vs[g_v.origState]));
    o.replaced_by = as_i32(vs[g_v.replacedBy]);
    o.bump_stage = BumpStageCode(as_cstr(vs[g_v.bumpStage]));
    o.bump_fee = as_int(vs[g_v.bumpFee]);
    o.bump_vsize = as_i32(vs[g_v.bumpVsize]);
    o.bump_has_change = as_bool(vs[g_v.bumpHasChange]) ? 1 : 0;
    o.bump_change_val = as_int(vs[g_v.bumpChangeVal]);
    o.bump_extra_coin = ExtraCoinCode(as_cstr(vs[g_v.bumpExtraCoin]));
    o.bump_wstate = BumpWStateCode(as_cstr(vs[g_v.bumpWalletState]));
    o.mm_last_bf = as_int(vs[g_v.mmLastBumpFee]);
    tlac_v mo = vs[g_v.obs];
    o.trusted_bal = rec_int(mo, "tb");
    o.untrusted_bal = rec_int(mo, "ub");
    o.can_bump = rec_bool(mo, "canBump") ? 1 : 0;
    o.create_ok = rec_bool(mo, "createOk") ? 1 : 0;
    o.commit_ok = rec_bool(mo, "commitOk") ? 1 : 0;
    o.lt_ok = rec_bool(mo, "ltOk") ? 1 : 0;
    o.mm_need = rec_bool(mo, "mmNeed") ? 1 : 0;
    return o;
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    (void)LockedPoolManager::Instance();
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.hdr = tlac_common::var_index("hdr");
    g_v.failed = tlac_common::var_index("failed");
    g_v.chainTip = tlac_common::var_index("chainTip");
    g_v.mp = tlac_common::var_index("mp");
    g_v.origState = tlac_common::var_index("origState");
    g_v.replacedBy = tlac_common::var_index("replacedBy");
    g_v.bumpStage = tlac_common::var_index("bumpStage");
    g_v.bumpFee = tlac_common::var_index("bumpFee");
    g_v.bumpVsize = tlac_common::var_index("bumpVsize");
    g_v.bumpHasChange = tlac_common::var_index("bumpHasChange");
    g_v.bumpChangeVal = tlac_common::var_index("bumpChangeVal");
    g_v.bumpExtraCoin = tlac_common::var_index("bumpExtraCoin");
    g_v.bumpWalletState = tlac_common::var_index("bumpWalletState");
    g_v.mmLastBumpFee = tlac_common::var_index("mmLastBumpFee");
    g_v.act = tlac_common::var_index("act");
    g_v.obs = tlac_common::var_index("obs");
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            CoreHarness& h = get_core();
            h.Reset();
            std::array<tlac_v, 32> vs{};
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            ObsState c_obs = h.Observe();
            ObsState m_obs = ExtractModel(vs.data());
            if (!(c_obs == m_obs)) {
                return tlac_common::mismatch(
                    false,
                    "feebump init mismatch: core=(hdr=%u fail=%u tip=%d mp=%u ost=%d repl=%d stg=%d fee=%lld vsz=%d hchg=%d cval=%lld ext=%d bw=%d tb=%lld ub=%lld cb=%d cok=%d cmok=%d lt=%d mm=%lld/%d) model=(hdr=%u fail=%u tip=%d mp=%u ost=%d repl=%d stg=%d fee=%lld vsz=%d hchg=%d cval=%lld ext=%d bw=%d tb=%lld ub=%lld cb=%d cok=%d cmok=%d lt=%d mm=%lld/%d)",
                    c_obs.hdr_mask, c_obs.failed_mask, c_obs.chain_tip, c_obs.mp_mask, c_obs.orig_state, c_obs.replaced_by,
                    c_obs.bump_stage, static_cast<long long>(c_obs.bump_fee), c_obs.bump_vsize, c_obs.bump_has_change,
                    static_cast<long long>(c_obs.bump_change_val), c_obs.bump_extra_coin, c_obs.bump_wstate,
                    static_cast<long long>(c_obs.trusted_bal), static_cast<long long>(c_obs.untrusted_bal),
                    c_obs.can_bump, c_obs.create_ok, c_obs.commit_ok, c_obs.lt_ok, static_cast<long long>(c_obs.mm_last_bf), c_obs.mm_need,
                    m_obs.hdr_mask, m_obs.failed_mask, m_obs.chain_tip, m_obs.mp_mask, m_obs.orig_state, m_obs.replaced_by,
                    m_obs.bump_stage, static_cast<long long>(m_obs.bump_fee), m_obs.bump_vsize, m_obs.bump_has_change,
                    static_cast<long long>(m_obs.bump_change_val), m_obs.bump_extra_coin, m_obs.bump_wstate,
                    static_cast<long long>(m_obs.trusted_bal), static_cast<long long>(m_obs.untrusted_bal),
                    m_obs.can_bump, m_obs.create_ok, m_obs.commit_ok, m_obs.lt_ok, static_cast<long long>(m_obs.mm_last_bf), m_obs.mm_need);
            }
            return true;
        },
        [](const char* act_name, size_t step_idx) {
            std::array<tlac_v, 32> vs{};
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            ActDesc act = ExtractAct(vs.data());
            CoreHarness& h = get_core();
            h.Apply(act);
            ObsState c_obs = h.Observe();
            ObsState m_obs = ExtractModel(vs.data());
            if (!(c_obs == m_obs)) {
                return tlac_common::mismatch(
                    false,
                    "feebump mismatch step %zu (%s/%s %d): core=(hdr=%u fail=%u tip=%d mp=%u ost=%d repl=%d stg=%d fee=%lld vsz=%d hchg=%d cval=%lld ext=%d bw=%d tb=%lld ub=%lld cb=%d cok=%d cmok=%d lt=%d mm=%lld/%d) model=(hdr=%u fail=%u tip=%d mp=%u ost=%d repl=%d stg=%d fee=%lld vsz=%d hchg=%d cval=%lld ext=%d bw=%d tb=%lld ub=%lld cb=%d cok=%d cmok=%d lt=%d mm=%lld/%d)",
                    step_idx, act_name ? act_name : "", act.kind.c_str(), act.arg,
                    c_obs.hdr_mask, c_obs.failed_mask, c_obs.chain_tip, c_obs.mp_mask, c_obs.orig_state, c_obs.replaced_by,
                    c_obs.bump_stage, static_cast<long long>(c_obs.bump_fee), c_obs.bump_vsize, c_obs.bump_has_change,
                    static_cast<long long>(c_obs.bump_change_val), c_obs.bump_extra_coin, c_obs.bump_wstate,
                    static_cast<long long>(c_obs.trusted_bal), static_cast<long long>(c_obs.untrusted_bal),
                    c_obs.can_bump, c_obs.create_ok, c_obs.commit_ok, c_obs.lt_ok, static_cast<long long>(c_obs.mm_last_bf), c_obs.mm_need,
                    m_obs.hdr_mask, m_obs.failed_mask, m_obs.chain_tip, m_obs.mp_mask, m_obs.orig_state, m_obs.replaced_by,
                    m_obs.bump_stage, static_cast<long long>(m_obs.bump_fee), m_obs.bump_vsize, m_obs.bump_has_change,
                    static_cast<long long>(m_obs.bump_change_val), m_obs.bump_extra_coin, m_obs.bump_wstate,
                    static_cast<long long>(m_obs.trusted_bal), static_cast<long long>(m_obs.untrusted_bal),
                    m_obs.can_bump, m_obs.create_ok, m_obs.commit_ok, m_obs.lt_ok, static_cast<long long>(m_obs.mm_last_bf), m_obs.mm_need);
            }
            return true;
        },
        cleanup_all);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    CoreHarness& h = get_core();
    std::array<tlac_v, 32> vs{};
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            h.Reset();
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            if (!(h.Observe() == ExtractModel(vs.data()))) std::abort();
        },
        [&](const char*, size_t step_idx) {
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            ActDesc act = ExtractAct(vs.data());
            h.Apply(act);
            if (!(h.Observe() == ExtractModel(vs.data()))) {
                tlac_common::mismatch(true, "feebump fuzz mismatch step %zu (%s)", step_idx, act.kind.c_str());
            }
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
