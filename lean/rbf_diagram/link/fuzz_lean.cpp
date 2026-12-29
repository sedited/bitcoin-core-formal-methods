#include <consensus/consensus.h>
#include <kernel/cs_main.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <policy/feerate.h>
#include <policy/packages.h>
#include <policy/policy.h>
#include <policy/rbf.h>
#include <node/mining_types.h>
#include <primitives/transaction.h>
#include <sync.h>
#include <test/util/mining.h>
#include <test/util/script.h>
#include <test/util/setup_common.h>
#include <test/util/txmempool.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/feefrac.h>
#include <util/rbf.h>
#include <util/time.h>
#include <util/translation.h>
#include <validation.h>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"rbf_diagram_fuzz_lean"};
};

#include <algorithm>
#include <compare>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <memory>
#include <numeric>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_rbf__diagram_Ffi(uint8_t builtin);
lean_object* lean_mempool_compare_chunks(lean_object* rec);
lean_object* lean_mempool_improve_diagram(lean_object* rec);
lean_object* lean_mempool_get_fee(lean_object* rec);
lean_object* lean_mempool_pays_for_rbf(lean_object* rec);
lean_object* lean_mempool_accept_single(lean_object* rec);
lean_object* lean_mempool_accept_package(lean_object* rec);
}

using DiagErr = std::optional<std::pair<DiagramCheckError, std::string>>;

bool g_tape_on{false};
uint32_t g_tape_calls{0};
std::vector<std::pair<std::vector<FeeFrac>, std::vector<FeeFrac>>> g_tape;

extern "C" DiagErr __real__Z22ImprovesFeerateDiagramB5cxx11RN10CTxMemPool9ChangeSetE(CTxMemPool::ChangeSet& changeset);

extern "C" DiagErr __wrap__Z22ImprovesFeerateDiagramB5cxx11RN10CTxMemPool9ChangeSetE(CTxMemPool::ChangeSet& changeset)
{
    if (g_tape_on) {
        ++g_tape_calls;
        auto chunks = changeset.CalculateChunksForRBF();
        if (chunks) g_tape.push_back(*chunks);
    }
    return __real__Z22ImprovesFeerateDiagramB5cxx11RN10CTxMemPool9ChangeSetE(changeset);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_chunks_allow_equal = false;
bool g_cal_feerate_offbyone = false;
bool g_cal_zero_relay_feerate = false;
bool g_cal_rbf_ignore_min_fee = false;
bool g_cal_pkgrbf_skip_min_fee = false;
bool g_cal_diagram_allow_eq = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_rbf__diagram_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"chunks", "feerate", "pays", "rbf", "pkgrbf", "diagram_api"});
        g_cal_chunks_allow_equal = lean_fuzz::cal_eq("chunks_allow_equal");
        g_cal_feerate_offbyone = lean_fuzz::cal_eq("feerate_offbyone");
        g_cal_zero_relay_feerate = lean_fuzz::cal_eq("zero_relay_feerate");
        g_cal_rbf_ignore_min_fee = lean_fuzz::cal_eq("rbf_ignore_min_fee");
        g_cal_pkgrbf_skip_min_fee = lean_fuzz::cal_eq("pkgrbf_skip_min_fee");
        g_cal_diagram_allow_eq = lean_fuzz::cal_eq("diagram_allow_eq");
    });
}

struct Wr : lean_fuzz::Wr {
    void feefrac(const FeeFrac& f)
    {
        i64(f.fee);
        i32(f.size);
    }
    void u32_vec(const std::vector<uint32_t>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (uint32_t x : xs) u32(x);
    }
    void ff_vec(const std::vector<FeeFrac>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (const auto& f : xs) feefrac(f);
    }
};

uint8_t part_ord_u8(std::partial_ordering o)
{
    if (std::is_lt(o)) return 0;
    if (std::is_eq(o)) return 1;
    if (std::is_gt(o)) return 2;
    return 3;
}

uint8_t pays_code(const std::string& debug)
{
    if (debug.find("less fees than conflicting txs") != std::string::npos) return 1;
    if (debug.find("not enough additional fees to relay") != std::string::npos) return 2;
    return 0;
}

int64_t bounded_fee(FuzzIn& in)
{
    int64_t raw = in.i64();
    constexpr int64_t LIM = 100000000000000LL;
    if (raw == std::numeric_limits<int64_t>::min()) return -LIM;
    return raw % LIM;
}

int64_t small_fee(FuzzIn& in)
{
    uint8_t kind = in.u8() % 4;
    if (kind == 0) return static_cast<int64_t>(in.u8()) - 32;
    if (kind == 1) return static_cast<int64_t>(in.u32() % 20001U) - 2000;
    if (kind == 2) return static_cast<int64_t>(in.u32() % 2000001U) - 50000;
    return bounded_fee(in);
}

int32_t pos_size(FuzzIn& in)
{
    uint8_t kind = in.u8() % 4;
    if (kind == 0) return 1 + static_cast<int32_t>(in.u8() % 32);
    if (kind == 1) return 1 + static_cast<int32_t>(in.u32() % 1000U);
    if (kind == 2) return 1 + static_cast<int32_t>(in.u32() % 100000U);
    return 1 + static_cast<int32_t>(in.u32() % 10000000U);
}

void fuzz_chunks_and_diagram(FuzzIn& in)
{
    uint8_t variant = in.u8() % 6;
    std::vector<FeeFrac> c0, c1;
    if (variant == 0) {
        uint32_t n = in.u8() % 12;
        for (uint32_t i = 0; i < n; ++i) {
            FeeFrac f{small_fee(in), pos_size(in)};
            c0.push_back(f);
            c1.push_back(f);
        }
    } else if (variant == 1) {
        uint32_t n = 1 + in.u8() % 10;
        for (uint32_t i = 0; i < n; ++i) {
            FeeFrac f{small_fee(in), pos_size(in)};
            c0.push_back(f);
            c1.push_back(f);
        }
        uint32_t k = in.u8() % n;
        c1[k].fee += static_cast<int64_t>(in.u8() % 5) - 2;
    } else if (variant == 2) {
        uint32_t k = 1 + (in.u8() % 5);
        for (uint32_t i = 0; i < k; ++i) {
            int32_t s1 = 1 + static_cast<int32_t>(in.u8() % 64);
            int32_t s2 = 1 + static_cast<int32_t>(in.u8() % 64);
            int64_t f1 = small_fee(in);
            int64_t f2 = small_fee(in);
            c0.push_back(FeeFrac{f1, s1});
            c0.push_back(FeeFrac{f2, s2});
            int64_t delta = ((in.u8() & 3) == 0) ? 0 : (static_cast<int64_t>(in.u8()) - 128);
            c1.push_back(FeeFrac{f1 + f2 + delta, s1 + s2});
        }
    } else {
        uint32_t n0 = in.u8() % 18;
        uint32_t n1 = in.u8() % 18;
        for (uint32_t i = 0; i < n0; ++i) c0.push_back(FeeFrac{small_fee(in), pos_size(in)});
        for (uint32_t i = 0; i < n1; ++i) c1.push_back(FeeFrac{small_fee(in), pos_size(in)});
    }

    Wr rec;
    rec.ff_vec(c0);
    rec.ff_vec(c1);

    Wr core_cmp;
    auto ord01 = CompareChunks(c0, c1);
    core_cmp.u8(part_ord_u8(ord01));
    check_eq("compare_chunks", core_cmp.b, call(lean_mempool_compare_chunks, rec));

    Wr core_imp;
    auto imp_ord = CompareChunks(c1, c0);
    core_imp.bl(g_cal_chunks_allow_equal ? std::is_gteq(imp_ord) : std::is_gt(imp_ord));
    check_eq("improve_diagram", core_imp.b, call(lean_mempool_improve_diagram, rec));
}

void fuzz_feerate(FuzzIn& in)
{
    uint8_t kind = in.u8() % 4;
    int64_t fee = 0;
    int32_t sz = 0;
    int32_t vsize = 0;
    if (kind == 0) {
        fee = static_cast<int64_t>(in.i32());
        sz = -(in.u8() % 10);
        vsize = static_cast<int32_t>(in.u32() % 400000U);
    } else if (kind == 1) {
        fee = static_cast<int64_t>(in.u32() % 100000000U) - 1000000;
        sz = 1000;
        vsize = static_cast<int32_t>(in.u32() % 500000U);
    } else if (kind == 2) {
        sz = 1 + static_cast<int32_t>(in.u32() % 10000000U);
        fee = bounded_fee(in);
        vsize = static_cast<int32_t>(in.u32() % (static_cast<uint32_t>(sz) + 1U));
    } else {
        sz = 1 + static_cast<int32_t>(in.u32() % 100000U);
        fee = static_cast<int64_t>(in.i32());
        vsize = static_cast<int32_t>(in.u32() % 1000000U);
    }

    CFeeRate fr(fee, sz);
    CAmount core_fee = fr.GetFee(g_cal_feerate_offbyone ? (vsize + 1) : vsize);

    Wr rec;
    rec.feefrac(FeeFrac{fee, sz});
    rec.i32(vsize);

    Wr core;
    core.i64(core_fee);

    check_eq("get_fee", core.b, call(lean_mempool_get_fee, rec));
}

void fuzz_pays_for_rbf(FuzzIn& in)
{
    int64_t orig_fee = small_fee(in);
    int32_t repl_vsize = static_cast<int32_t>(in.u32() % 400000U);
    uint8_t bsel = in.u8() % 6;
    int32_t rate_sz = ((in.u8() % 5) == 0) ? -(in.u8() % 4) : (1 + static_cast<int32_t>(in.u32() % 10000U));
    int64_t rate_fee = static_cast<int64_t>(in.u32() % 2000000U) - 1000;
    if (bsel == 0) {
        rate_fee = 0;
        rate_sz = 1000;
    } else if (bsel == 1) {
        repl_vsize = 0;
    }
    CFeeRate relay_fee(rate_fee, rate_sz);
    CAmount req_add = relay_fee.GetFee(repl_vsize);
    int64_t repl_fee = small_fee(in);
    if (bsel == 0 || bsel == 1) {
        repl_fee = orig_fee;
    } else if (bsel == 2) {
        repl_fee = orig_fee + req_add;
    } else if (bsel == 3) {
        repl_fee = orig_fee + req_add - 1;
    } else if ((in.u8() & 1) != 0) {
        repl_fee = orig_fee + static_cast<int64_t>(in.u32() % 5000U) - 500;
    }

    Txid dummy_txid;
    CFeeRate core_relay_fee = g_cal_zero_relay_feerate ? CFeeRate(0) : relay_fee;
    auto core_err = PaysForRBF(orig_fee, repl_fee, static_cast<size_t>(repl_vsize), core_relay_fee, dummy_txid);

    Wr rec;
    rec.i64(orig_fee);
    rec.i64(repl_fee);
    rec.i32(repl_vsize);
    rec.feefrac(FeeFrac{rate_fee, rate_sz});

    Wr core;
    core.u8(core_err ? pays_code(*core_err) : 0);

    check_eq("pays_for_rbf", core.b, call(lean_mempool_pays_for_rbf, rec));
}

struct PoolChainstate : public Chainstate {
    void SetMempool(CTxMemPool* mempool) { m_mempool = mempool; }
};

const TestingSetup* g_setup = nullptr;
std::vector<COutPoint> g_coins;
std::vector<CAmount> g_coin_vals;

void ensure_setup()
{
    if (g_setup) return;
    static const auto setup = MakeNoLogFileContext<const TestingSetup>();
    g_setup = setup.get();
    SetMockTime(WITH_LOCK(g_setup->m_node.chainman->GetMutex(), return g_setup->m_node.chainman->ActiveTip()->Time()));
    constexpr int MATURE{170};
    for (int i = 0; i < COINBASE_MATURITY + MATURE; ++i) {
        COutPoint prevout{MineBlock(g_setup->m_node, {.coinbase_output_script = P2WSH_OP_TRUE})};
        if (i < MATURE) g_coins.push_back(prevout);
    }
    g_setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
    LOCK(cs_main);
    auto& chainstate = g_setup->m_node.chainman->ActiveChainstate();
    for (const auto& op : g_coins) g_coin_vals.push_back(chainstate.CoinsTip().AccessCoin(op).out.nValue);
}

struct AccOut {
    uint8_t rtype{0};
    uint8_t txres{0};
    std::string reason;
    uint8_t pays{0};
    std::vector<uint32_t> replaced;
    bool operator==(const AccOut&) const = default;
};

struct StepOut {
    uint8_t pkg_res{0};
    std::string pkg_reason;
    uint8_t pkg_pays{0};
    std::vector<std::pair<uint32_t, AccOut>> results;
    std::vector<uint32_t> pool;
    uint32_t tape{0};
    bool operator==(const StepOut&) const = default;
};

struct BTx {
    CTransactionRef tx;
    std::vector<std::pair<uint32_t, uint32_t>> ins;
    std::vector<CAmount> outs;
    int64_t fee{0};
    int64_t vsize{0};
    int64_t weight{0};
};

struct LeanRd : lean_fuzz::Rd {
    using lean_fuzz::Rd::Rd;
    std::string str()
    {
        Bytes v = bytes();
        return std::string(reinterpret_cast<const char*>(v.data()), v.size());
    }
    std::vector<uint32_t> ids()
    {
        uint32_t n = u32();
        std::vector<uint32_t> v;
        for (uint32_t i = 0; i < n; ++i) v.push_back(u32());
        std::sort(v.begin(), v.end());
        return v;
    }
    AccOut acc()
    {
        AccOut a;
        a.rtype = u8();
        a.txres = u8();
        a.reason = str();
        a.pays = u8();
        a.replaced = ids();
        return a;
    }
};

void print_acc(const char* who, const AccOut& a)
{
    std::fprintf(stderr, "  %s rtype=%u txres=%u reason='%s' pays=%u replaced=[", who, a.rtype, a.txres, a.reason.c_str(), a.pays);
    for (uint32_t x : a.replaced) std::fprintf(stderr, " %u", x);
    std::fprintf(stderr, " ]\n");
}

void print_step(const char* who, const StepOut& s)
{
    std::fprintf(stderr, " %s pkg_res=%u pkg_reason='%s' pkg_pays=%u tape=%u pool=[", who, s.pkg_res, s.pkg_reason.c_str(), s.pkg_pays, s.tape);
    for (uint32_t x : s.pool) std::fprintf(stderr, " %u", x);
    std::fprintf(stderr, " ]\n");
    for (const auto& [i, a] : s.results) {
        std::fprintf(stderr, "  tx %u:", i);
        print_acc(who, a);
    }
}

struct World {
    CTxMemPool* pool{nullptr};
    PoolChainstate* chainstate{nullptr};
    std::vector<BTx> txs;
    std::map<Txid, uint32_t> id_of;
    uint32_t next_coin{0};
    uint32_t lock_ctr{0};
    std::vector<std::pair<uint32_t, uint32_t>> fan_coins;

    uint32_t base() const { return static_cast<uint32_t>(g_coins.size()); }

    bool is_coin(uint32_t id) const { return id < base(); }

    const BTx& btx(uint32_t id) const { return txs.at(id - base()); }

    CAmount value(const std::pair<uint32_t, uint32_t>& op) const
    {
        return is_coin(op.first) ? g_coin_vals.at(op.first) : btx(op.first).outs.at(op.second);
    }

    COutPoint outpoint(const std::pair<uint32_t, uint32_t>& op) const
    {
        return is_coin(op.first) ? g_coins.at(op.first) : COutPoint{btx(op.first).tx->GetHash(), op.second};
    }

    bool in_pool(uint32_t id) const { return pool->exists(btx(id).tx->GetHash()); }

    std::vector<uint32_t> pool_ids() const
    {
        std::vector<uint32_t> v;
        for (uint32_t i = 0; i < txs.size(); ++i) {
            if (in_pool(base() + i)) v.push_back(base() + i);
        }
        return v;
    }

    std::optional<uint32_t> build(const std::vector<std::pair<uint32_t, uint32_t>>& ins, int64_t fee_req, uint32_t nout, uint32_t pad)
    {
        if (ins.empty()) return std::nullopt;
        CAmount in_val = 0;
        for (const auto& op : ins) in_val += value(op);
        nout = std::max<uint32_t>(1, nout);
        while (nout > 1 && in_val < static_cast<CAmount>(nout) * 2000) --nout;
        if (in_val < 1000) return std::nullopt;
        CAmount fee = std::clamp<CAmount>(fee_req, 0, in_val - static_cast<CAmount>(nout) * 1000);
        CMutableTransaction m;
        m.version = 2;
        m.nLockTime = lock_ctr++ % 200;
        for (const auto& op : ins) {
            CTxIn txin{outpoint(op)};
            txin.nSequence = MAX_BIP125_RBF_SEQUENCE;
            txin.scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{WITNESS_STACK_ELEM_OP_TRUE}};
            m.vin.push_back(txin);
        }
        CAmount each = (in_val - fee) / nout;
        std::vector<CAmount> outs(nout, each);
        outs[0] += (in_val - fee) - each * nout;
        for (CAmount v : outs) m.vout.emplace_back(v, P2WSH_OP_TRUE);
        if (pad > 0) {
            CScript spk;
            spk << OP_RETURN << std::vector<unsigned char>(pad, static_cast<unsigned char>(lock_ctr & 0xff));
            m.vout.emplace_back(0, spk);
        }
        CTransactionRef tx = MakeTransactionRef(std::move(m));
        if (id_of.contains(tx->GetHash())) return std::nullopt;
        BTx b;
        b.tx = tx;
        b.ins = ins;
        b.outs = outs;
        b.fee = fee;
        b.vsize = GetVirtualTransactionSize(*tx);
        b.weight = GetTransactionWeight(*tx);
        uint32_t id = base() + static_cast<uint32_t>(txs.size());
        id_of.emplace(tx->GetHash(), id);
        txs.push_back(std::move(b));
        return id;
    }

    std::optional<uint32_t> build_no_inputs()
    {
        CMutableTransaction m;
        m.version = 2;
        m.nLockTime = lock_ctr++ % 200;
        m.vout.emplace_back(1000, P2WSH_OP_TRUE);
        CTransactionRef tx = MakeTransactionRef(std::move(m));
        if (id_of.contains(tx->GetHash())) return std::nullopt;
        BTx b;
        b.tx = tx;
        b.outs = {1000};
        b.fee = -1000;
        b.vsize = GetVirtualTransactionSize(*tx);
        b.weight = GetTransactionWeight(*tx);
        uint32_t id = base() + static_cast<uint32_t>(txs.size());
        id_of.emplace(tx->GetHash(), id);
        txs.push_back(std::move(b));
        return id;
    }

    void enc_tx(Wr& w, uint32_t id) const
    {
        const BTx& b = btx(id);
        w.u32(id);
        w.u32(static_cast<uint32_t>(b.ins.size()));
        for (const auto& [t, n] : b.ins) {
            w.u32(t);
            w.u32(n);
        }
        w.u32(static_cast<uint32_t>(b.tx->vout.size()));
        w.i64(b.fee);
        w.i64(b.vsize);
        w.i64(b.weight);
    }

    void enc_pre(Wr& w) const
    {
        LOCK(pool->cs);
        const auto& o = pool->m_opts;
        auto fr = [&](const CFeeRate& r) {
            FeePerVSize f = r.GetFeePerVSize();
            w.i64(f.fee);
            w.i32(f.size);
        };
        fr(g_cal_rbf_ignore_min_fee ? CFeeRate{CAmount{0}} : o.min_relay_feerate);
        fr(g_cal_pkgrbf_skip_min_fee ? CFeeRate{CAmount{0}} : o.incremental_relay_feerate);
        fr(pool->GetMinFee());
        w.u32(o.limits.cluster_count);
        w.i64(o.limits.cluster_size_vbytes);
        w.u32(base());
        for (uint32_t i = 0; i < base(); ++i) {
            w.u32(i);
            w.u32(0);
        }
        std::vector<uint32_t> p = pool_ids();
        w.u32(static_cast<uint32_t>(p.size()));
        for (uint32_t id : p) enc_tx(w, id);
    }

    AccOut core_acc(const MempoolAcceptResult& r) const
    {
        AccOut a;
        a.rtype = static_cast<uint8_t>(r.m_result_type);
        a.txres = static_cast<uint8_t>(r.m_state.GetResult());
        a.reason = r.m_state.GetRejectReason();
        a.pays = pays_code(r.m_state.GetDebugMessage());
        for (const auto& t : r.m_replaced_transactions) a.replaced.push_back(id_of.at(t->GetHash()));
        std::sort(a.replaced.begin(), a.replaced.end());
        return a;
    }

    void enc_tape(Wr& w) const
    {
        w.u32(static_cast<uint32_t>(g_tape.size()));
        for (const auto& [o, n] : g_tape) {
            w.ff_vec(o);
            w.ff_vec(n);
        }
    }

    void compare(const char* what, const StepOut& core, const StepOut& lean) const
    {
        if (core == lean) return;
        std::fprintf(stderr, "MISMATCH in %s\n", what);
        print_step("core", core);
        print_step("lean", lean);
        if (g_setup) fs::remove_all(g_setup->m_path_root);
        std::abort();
    }

    void submit(uint32_t id)
    {
        Wr rec;
        enc_pre(rec);
        g_tape.clear();
        g_tape_calls = 0;
        g_tape_on = true;
        const auto res = WITH_LOCK(::cs_main, return AcceptToMemoryPool(*chainstate, btx(id).tx, GetTime(), false, false));
        g_tape_on = false;
        enc_tape(rec);
        enc_tx(rec, id);
        StepOut core;
        core.results.emplace_back(id, core_acc(res));
        core.pool = pool_ids();
        core.tape = g_tape_calls;
        Bytes lb = call(lean_mempool_accept_single, rec);
        LeanRd rd{lb};
        StepOut lean;
        lean.results.emplace_back(id, rd.acc());
        lean.pool = rd.ids();
        lean.tape = rd.u32();
        compare("accept_single", core, lean);
    }

    void submit_package(const std::vector<uint32_t>& pkg)
    {
        Wr rec;
        enc_pre(rec);
        Package package;
        for (uint32_t id : pkg) package.push_back(btx(id).tx);
        g_tape.clear();
        g_tape_calls = 0;
        g_tape_on = true;
        const auto res = WITH_LOCK(::cs_main, return ProcessNewPackage(*chainstate, *pool, package, false, std::nullopt));
        g_tape_on = false;
        enc_tape(rec);
        rec.u32(static_cast<uint32_t>(pkg.size()));
        for (uint32_t id : pkg) enc_tx(rec, id);
        StepOut core;
        core.pkg_res = static_cast<uint8_t>(res.m_state.GetResult());
        core.pkg_reason = res.m_state.GetRejectReason();
        core.pkg_pays = pays_code(res.m_state.GetDebugMessage());
        for (uint32_t id : pkg) {
            auto it = res.m_tx_results.find(btx(id).tx->GetWitnessHash());
            if (it != res.m_tx_results.end()) core.results.emplace_back(id, core_acc(it->second));
        }
        core.pool = pool_ids();
        core.tape = g_tape_calls;
        Bytes lb = call(lean_mempool_accept_package, rec);
        LeanRd rd{lb};
        StepOut lean;
        lean.pkg_res = rd.u8();
        lean.pkg_reason = rd.str();
        lean.pkg_pays = rd.u8();
        uint32_t n = rd.u32();
        for (uint32_t i = 0; i < n; ++i) {
            uint32_t id = rd.u32();
            lean.results.emplace_back(id, rd.acc());
        }
        lean.pool = rd.ids();
        lean.tape = rd.u32();
        compare("accept_package", core, lean);
    }

    uint32_t fresh_coin(FuzzIn& in)
    {
        if (next_coin < base()) return next_coin++;
        return in.u32() % base();
    }

    std::pair<uint32_t, uint32_t> pick_input(FuzzIn& in)
    {
        uint8_t sel = in.u8() % 8;
        if (!txs.empty()) {
            if (sel == 2 || sel == 3 || sel == 7) {
                uint32_t b = (sel == 7) ? static_cast<uint32_t>(txs.size() - 1) : in.u32() % static_cast<uint32_t>(txs.size());
                return {base() + b, in.u8() % static_cast<uint32_t>(txs[b].outs.size())};
            }
            if (sel == 4 || sel == 5) {
                std::vector<uint32_t> p = pool_ids();
                if (!p.empty()) {
                    const BTx& b = btx(p[in.u32() % p.size()]);
                    return b.ins[in.u8() % b.ins.size()];
                }
            }
        }
        if (sel == 6) return {in.u32() % base(), 0};
        return {fresh_coin(in), 0};
    }

    std::vector<std::pair<uint32_t, uint32_t>> pick_inputs(FuzzIn& in, uint32_t n)
    {
        std::vector<std::pair<uint32_t, uint32_t>> ins;
        for (uint32_t i = 0; i < n; ++i) {
            auto op = pick_input(in);
            if (std::find(ins.begin(), ins.end(), op) == ins.end()) ins.push_back(op);
        }
        return ins;
    }

    int64_t conflict_fees(const std::vector<std::pair<uint32_t, uint32_t>>& ins) const
    {
        int64_t sum = 0;
        for (uint32_t id : pool_ids()) {
            const BTx& b = btx(id);
            bool hit = false;
            for (const auto& op : b.ins) hit = hit || std::find(ins.begin(), ins.end(), op) != ins.end();
            if (hit) sum += b.fee;
        }
        return sum;
    }

    int64_t pick_fee(FuzzIn& in, const std::vector<std::pair<uint32_t, uint32_t>>& ins, uint32_t pad)
    {
        uint8_t sel = in.u8() % 7;
        int64_t est = 60 + 70 * static_cast<int64_t>(ins.size()) + 130 + pad;
        int64_t incr = WITH_LOCK(pool->cs, return pool->m_opts.incremental_relay_feerate.GetFee(static_cast<int32_t>(est)));
        if (sel == 0) return in.u8();
        if (sel == 1) return in.u16() % 5000;
        if (sel == 2) return in.u32() % 1000000;
        if (sel == 3) return conflict_fees(ins) + static_cast<int64_t>(in.u8()) - 128;
        if (sel == 4) return conflict_fees(ins) + incr + static_cast<int64_t>(in.u8() % 16) - 8;
        if (sel == 5) return conflict_fees(ins) + incr * static_cast<int64_t>(1 + in.u8() % 8) + in.u16() % 3000;
        return 0;
    }

    uint32_t pick_pad(FuzzIn& in)
    {
        uint8_t sel = in.u8() % 8;
        if (sel < 3) return 0;
        if (sel < 6) return 1 + in.u8();
        if (sel == 6) return 1 + in.u16() % 3000;
        return 1 + in.u16() % 20000;
    }

    std::optional<uint32_t> new_tx(FuzzIn& in, uint32_t big_pad = 0)
    {
        auto ins = pick_inputs(in, 1 + in.u8() % 3);
        uint32_t pad = big_pad ? big_pad : pick_pad(in);
        int64_t fee = pick_fee(in, ins, pad);
        return build(ins, fee, 1 + in.u8() % 3, pad);
    }

    void fanout(FuzzIn& in)
    {
        uint32_t k = 98 + in.u8() % 8;
        std::vector<std::pair<uint32_t, uint32_t>> coins;
        for (uint32_t i = 0; i < k && next_coin < base(); ++i) {
            std::pair<uint32_t, uint32_t> op{next_coin++, 0};
            if (auto id = build({op}, 200 + in.u8(), 1, 0)) {
                submit(*id);
                coins.push_back(op);
            }
        }
        fan_coins = coins;
        int64_t fee = conflict_fees(coins) + 100000 + in.u16();
        if (auto id = build(coins, fee, 1, 0)) submit(*id);
    }

    void package_step(FuzzIn& in)
    {
        uint8_t shape = in.u8();
        uint32_t np = (shape % 5 == 3) ? 2 : 1;
        if (shape % 41 == 7) np = 24 + in.u8() % 3;
        uint32_t big = (shape % 23 == 1) ? 52000 + in.u16() % 8000 : 0;
        std::vector<uint32_t> parents;
        for (uint32_t i = 0; i < np; ++i) {
            if (!txs.empty() && in.u8() % 4 == 3) {
                parents.push_back(base() + in.u32() % static_cast<uint32_t>(txs.size()));
            } else if (auto id = new_tx(in, big)) {
                parents.push_back(*id);
            }
        }
        if (parents.empty()) return;
        std::vector<std::pair<uint32_t, uint32_t>> ins;
        for (uint32_t p : parents) {
            std::pair<uint32_t, uint32_t> op{p, in.u8() % static_cast<uint32_t>(btx(p).outs.size())};
            if (std::find(ins.begin(), ins.end(), op) == ins.end()) ins.push_back(op);
        }
        if (in.u8() % 3 == 2) {
            auto op = pick_input(in);
            if (std::find(ins.begin(), ins.end(), op) == ins.end()) ins.push_back(op);
        }
        if (!fan_coins.empty() && in.u8() % 4 == 3) {
            for (const auto& op : fan_coins) {
                if (std::find(ins.begin(), ins.end(), op) == ins.end()) ins.push_back(op);
            }
        }
        uint32_t pad = pick_pad(in);
        int64_t fee = pick_fee(in, ins, pad);
        if (in.u8() % 2 == 1) {
            int64_t pkg_conf = 0;
            for (uint32_t p : parents) pkg_conf += conflict_fees(btx(p).ins);
            fee = pkg_conf + in.u32() % 200000;
        }
        auto child = build(ins, fee, 1 + in.u8() % 2, pad);
        if (!child) return;
        std::vector<uint32_t> pkg = parents;
        pkg.push_back(*child);
        uint8_t perturb = in.u8() % 24;
        if (perturb == 23) std::reverse(pkg.begin(), pkg.end());
        if (perturb == 22) pkg.push_back(*child);
        if (perturb == 21 && !txs.empty()) pkg.insert(pkg.end() - 1, base() + in.u32() % static_cast<uint32_t>(txs.size()));
        if (perturb == 20) {
            if (auto e = build_no_inputs()) pkg.insert(pkg.begin(), *e);
        }
        submit_package(pkg);
    }
};

void fuzz_accept(FuzzIn& in, bool packages)
{
    ensure_setup();
    CTxMemPool::Options opts{MemPoolOptionsForTest(g_setup->m_node)};
    opts.signals = nullptr;
    uint8_t c0 = in.u8();
    if (c0 % 4 == 1) opts.limits.cluster_count = 2 + in.u8() % 6;
    if (c0 % 4 == 2) opts.limits.cluster_count = 1 + in.u8() % 3;
    uint8_t c1 = in.u8();
    if (c1 % 4 == 1) opts.limits.cluster_size_vbytes = 300 + in.u16() % 3000;
    uint8_t c2 = in.u8();
    if (c2 % 4 == 1) opts.min_relay_feerate = CFeeRate{CAmount{0}};
    if (c2 % 4 == 2) opts.min_relay_feerate = CFeeRate{CAmount{1000 + in.u16() % 4000}};
    uint8_t c3 = in.u8();
    if (c3 % 4 == 1) opts.incremental_relay_feerate = CFeeRate{CAmount{0}};
    if (c3 % 4 == 2) opts.incremental_relay_feerate = CFeeRate{CAmount{1000 + in.u16() % 4000}};
    bilingual_str error;
    auto pool = std::make_unique<CTxMemPool>(std::move(opts), error);
    if (!error.empty()) std::abort();
    Chainstate* active{nullptr};
    {
        LOCK(::cs_main);
        active = &g_setup->m_node.chainman->ActiveChainstate();
    }
    auto& chainstate = static_cast<PoolChainstate&>(*active);
    CTxMemPool* orig = WITH_LOCK(::cs_main, return chainstate.GetMempool());
    chainstate.SetMempool(pool.get());
    World w;
    w.pool = pool.get();
    w.chainstate = &chainstate;
    uint32_t nsteps = 1 + in.u8() % 12;
    for (uint32_t s = 0; s < nsteps && in.o < in.n; ++s) {
        uint8_t k = in.u8();
        if (k % 37 == 19) {
            w.fanout(in);
        } else if (packages && k % 3 != 1) {
            w.package_step(in);
        } else if (k % 11 == 5 && !w.txs.empty()) {
            uint32_t id = w.base() + in.u32() % static_cast<uint32_t>(w.txs.size());
            if (!w.btx(id).ins.empty()) w.submit(id);
        } else if (auto id = w.new_tx(in)) {
            w.submit(*id);
        }
    }
    chainstate.SetMempool(orig);
}

CTransactionRef make_synth_tx(uint32_t tag, const std::vector<Txid>& parent_txids, uint32_t pad_bytes)
{
    CMutableTransaction mtx;
    mtx.version = 2;
    mtx.nLockTime = tag;
    if (parent_txids.empty()) {
        uint256 raw_hash{};
        uint8_t* p = raw_hash.begin();
        p[0] = static_cast<uint8_t>(tag & 0xff);
        p[1] = static_cast<uint8_t>((tag >> 8) & 0xff);
        p[2] = static_cast<uint8_t>((tag >> 16) & 0xff);
        p[3] = static_cast<uint8_t>((tag >> 24) & 0xff);
        p[4] = 0x5a;
        mtx.vin.emplace_back(COutPoint{Txid::FromUint256(raw_hash), 0});
    } else {
        for (const auto& pid : parent_txids) {
            mtx.vin.emplace_back(COutPoint{pid, 0});
        }
    }
    CScript spk;
    spk << OP_RETURN << std::vector<unsigned char>(pad_bytes, static_cast<unsigned char>(tag & 0xff));
    mtx.vout.emplace_back(1000, spk);
    return MakeTransactionRef(std::move(mtx));
}

void fuzz_improves_diagram(FuzzIn& in)
{
    bilingual_str error;
    CTxMemPool pool{CTxMemPool::Options{}, error};
    if (!error.empty()) return;

    LOCK2(cs_main, pool.cs);
    uint32_t n_init = 1 + (in.u8() % 6);
    std::vector<Txid> txids;
    std::vector<CAmount> tx_fees;
    std::vector<uint32_t> tx_pads;
    uint32_t next_tag = 1;

    for (uint32_t i = 0; i < n_init; ++i) {
        std::vector<Txid> parents;
        for (uint32_t p = 0; p < txids.size(); ++p) {
            if ((in.u8() & 3) == 0) {
                parents.push_back(txids[p]);
                break;
            }
        }
        uint32_t pad = 1 + (in.u8() % 64);
        CAmount fee = static_cast<CAmount>(in.u32() % 20000U);
        CTransactionRef tx = make_synth_tx(next_tag++, parents, pad);
        auto cs = pool.GetChangeSet();
        cs->StageAddition(tx, fee, 1, 1, i + 1, false, 0, LockPoints{});
        if (!cs->CheckMemPoolPolicyLimits()) continue;
        cs->Apply();
        txids.push_back(tx->GetHash());
        tx_fees.push_back(fee);
        tx_pads.push_back(pad);
    }
    if (txids.empty()) return;

    CTxMemPool::setEntries direct_conflicts;
    uint32_t first_idx = in.u8() % static_cast<uint32_t>(txids.size());
    if (auto it = pool.GetIter(txids[first_idx])) {
        direct_conflicts.insert(*it);
    }
    for (uint32_t i = 0; i < txids.size(); ++i) {
        if (i != first_idx && (in.u8() % 4) == 0) {
            if (auto it = pool.GetIter(txids[i])) {
                direct_conflicts.insert(*it);
            }
        }
    }
    if (direct_conflicts.empty()) return;

    CTxMemPool::setEntries all_conflicts;
    for (auto it : direct_conflicts) {
        pool.CalculateDescendants(it, all_conflicts);
    }
    CAmount orig_fee_sum = 0;
    for (auto it : all_conflicts) {
        orig_fee_sum += it->GetModifiedFee();
    }

    auto changeset = pool.GetChangeSet();
    for (auto it : all_conflicts) {
        changeset->StageRemoval(it);
    }

    uint8_t repl_kind = in.u8() % 4;
    if (repl_kind == 0) {
        CTransactionRef rtx = make_synth_tx(next_tag++, {}, tx_pads[first_idx]);
        changeset->StageAddition(rtx, orig_fee_sum, 1, 1, 100, false, 0, LockPoints{});
    } else if (repl_kind == 1) {
        CAmount delta = static_cast<CAmount>(in.u8() % 5) - 2;
        CAmount rfee = std::max<CAmount>(0, orig_fee_sum + delta);
        CTransactionRef rtx = make_synth_tx(next_tag++, {}, tx_pads[first_idx]);
        changeset->StageAddition(rtx, rfee, 1, 1, 100, false, 0, LockPoints{});
    } else if (repl_kind == 2) {
        uint32_t rpad = 1 + (in.u8() % 80);
        CAmount rfee = static_cast<CAmount>(in.u32() % 40000U);
        CTransactionRef rtx = make_synth_tx(next_tag++, {}, rpad);
        changeset->StageAddition(rtx, rfee, 1, 1, 100, false, 0, LockPoints{});
    } else {
        uint32_t pad1 = 1 + (in.u8() % 40);
        uint32_t pad2 = 1 + (in.u8() % 40);
        CAmount fee1 = static_cast<CAmount>(in.u32() % 20000U);
        CAmount fee2 = static_cast<CAmount>(in.u32() % 20000U);
        CTransactionRef ptx = make_synth_tx(next_tag++, {}, pad1);
        CTransactionRef ctx = make_synth_tx(next_tag++, {ptx->GetHash()}, pad2);
        changeset->StageAddition(ptx, fee1, 1, 1, 100, false, 0, LockPoints{});
        changeset->StageAddition(ctx, fee2, 1, 1, 101, false, 0, LockPoints{});
    }

    auto calc = changeset->CalculateChunksForRBF();
    auto err = ImprovesFeerateDiagram(*changeset);
    if (!calc.has_value()) {
        if (!err.has_value() || err->first != DiagramCheckError::UNCALCULABLE) {
            std::fprintf(stderr, "MISMATCH in improves_feerate_diagram_uncalc\n");
            std::abort();
        }
        return;
    }

    Wr rec;
    rec.ff_vec(calc->first);
    rec.ff_vec(calc->second);

    Wr core;
    bool core_ok = g_cal_diagram_allow_eq ? std::is_gteq(CompareChunks(calc->second, calc->first)) : !err.has_value();
    core.bl(core_ok);

    check_eq("improves_feerate_diagram", core.b, call(lean_mempool_improve_diagram, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 2) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 6);
    switch (mode) {
    case 0:
        fuzz_chunks_and_diagram(in);
        break;
    case 1:
        fuzz_feerate(in);
        break;
    case 2:
        fuzz_pays_for_rbf(in);
        break;
    case 3:
        fuzz_accept(in, false);
        break;
    case 4:
        fuzz_accept(in, true);
        break;
    default:
        fuzz_improves_diagram(in);
        break;
    }
    return 0;
}
