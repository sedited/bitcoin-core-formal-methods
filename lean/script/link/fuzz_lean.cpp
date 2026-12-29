#include <addresstype.h>
#include <coins.h>
#include <consensus/tx_verify.h>
#include <crypto/sha256.h>
#include <hash.h>
#include <key.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <script/descriptor.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <script/script_error.h>
#include <script/sigcache.h>
#include <script/sign.h>
#include <script/signingprovider.h>
#include <script/solver.h>
#include <uint256.h>
#include <util/strencodings.h>
#include <util/translation.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <vector>

extern "C" {
lean_object* initialize_script_Ffi(uint8_t builtin);
lean_object* lean_script_num(lean_object* rec);
lean_object* lean_timelock(lean_object* rec);
lean_object* lean_sighash(lean_object* rec);
lean_object* lean_verify(lean_object* rec);
lean_object* lean_verify_e2e(lean_object* rec);
lean_object* lean_sigops(lean_object* rec);
lean_object* lean_sigcache(lean_object* rec);
lean_object* lean_solver(lean_object* rec);
lean_object* lean_sign(lean_object* rec);
lean_object* lean_descriptor(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_idx = -1;
bool g_cal_drop_cltv_flag = false;
bool g_cal_scriptnum_ignore_minimal = false;
bool g_cal_sighash_force_all = false;
bool g_cal_verify_drop_minimaldata = false;
bool g_cal_verify_e2e_wrong_amount = false;
bool g_cal_sigops_drop_witness = false;
bool g_cal_sigcache_disable_store = false;
bool g_cal_solver_skip_multia = false;
bool g_cal_sign_skip_update_input = false;
bool g_cal_descriptor_require_checksum = false;
std::unique_ptr<ECC_Context> g_ecc_ctx;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_script_Ffi, [] {
        g_ecc_ctx = std::make_unique<ECC_Context>();
        g_forced_idx = lean_fuzz::forced_mode({"scriptnum", "timelock", "sighash", "verify", "verify_e2e", "sigops", "sigcache", "solver", "sign", "descriptor"});
        g_cal_drop_cltv_flag = lean_fuzz::cal_eq("drop_cltv_flag");
        g_cal_scriptnum_ignore_minimal = lean_fuzz::cal_eq("scriptnum_ignore_minimal");
        g_cal_sighash_force_all = lean_fuzz::cal_eq("sighash_force_all");
        g_cal_verify_drop_minimaldata = lean_fuzz::cal_eq("verify_drop_minimaldata");
        g_cal_verify_e2e_wrong_amount = lean_fuzz::cal_eq("verify_e2e_wrong_amount");
        g_cal_sigops_drop_witness = lean_fuzz::cal_eq("sigops_drop_witness");
        g_cal_sigcache_disable_store = lean_fuzz::cal_eq("sigcache_disable_store");
        g_cal_solver_skip_multia = lean_fuzz::cal_eq("solver_skip_multia");
        g_cal_sign_skip_update_input = lean_fuzz::cal_eq("sign_skip_update_input");
        g_cal_descriptor_require_checksum = lean_fuzz::cal_eq("descriptor_require_checksum");
    });
}

Bytes call_lean(uint32_t mode, const Bytes& rec)
{
    ensure_lean_init();
    if (mode == 0) return call(lean_script_num, rec);
    if (mode == 1) return call(lean_timelock, rec);
    if (mode == 2) return call(lean_sighash, rec);
    if (mode == 3) return call(lean_verify, rec);
    if (mode == 5) return call(lean_verify_e2e, rec);
    if (mode == 6) return call(lean_sigops, rec);
    if (mode == 7) return call(lean_sigcache, rec);
    if (mode == 8) return call(lean_solver, rec);
    if (mode == 9) return call(lean_sign, rec);
    return call(lean_descriptor, rec);
}

struct FuzzIn : lean_fuzz::FuzzIn {
    using lean_fuzz::FuzzIn::FuzzIn;
    Bytes bytes(size_t max_len) { return exact_upto(max_len); }
};

struct W : lean_fuzz::Wr {
    void bytes(const Bytes& v) { bytes64(v); }
    void list_bytes(const std::vector<Bytes>& vs)
    {
        u64(vs.size());
        for (const auto& v : vs) bytes64(v);
    }
    void opt_bytes(const std::optional<Bytes>& o)
    {
        if (!o.has_value()) {
            u64(0);
        } else {
            u64(1);
            bytes64(*o);
        }
    }
};

struct R : lean_fuzz::Rd {
    using lean_fuzz::Rd::Rd;
    Bytes bytes() { return bytes64(); }
    std::vector<Bytes> list_bytes()
    {
        uint64_t n = u64();
        std::vector<Bytes> out;
        out.reserve(n);
        for (uint64_t i = 0; i < n; ++i) out.push_back(bytes64());
        return out;
    }
};

Bytes u256_bytes(const uint256& u) { return Bytes(u.begin(), u.end()); }

uint256 bytes_u256(const Bytes& v)
{
    uint256 u;
    if (v.size() == 32) std::memcpy(u.begin(), v.data(), 32);
    return u;
}

uint160 bytes_u160(const Bytes& v)
{
    uint160 u;
    if (v.size() == 20) std::memcpy(u.begin(), v.data(), 20);
    return u;
}

void write_tx(W& w, const CMutableTransaction& tx)
{
    w.u64(tx.version);
    w.u64(tx.nLockTime);
    w.u64(tx.vin.size());
    for (const auto& ti : tx.vin) {
        w.raw(ti.prevout.hash.ToUint256().begin(), 32);
        w.u64(ti.prevout.n);
        w.bytes(Bytes(ti.scriptSig.begin(), ti.scriptSig.end()));
        w.u64(ti.nSequence);
        w.list_bytes(ti.scriptWitness.ToVectors());
    }
    w.u64(tx.vout.size());
    for (const auto& to : tx.vout) {
        w.u64(static_cast<uint64_t>(to.nValue));
        w.bytes(Bytes(to.scriptPubKey.begin(), to.scriptPubKey.end()));
    }
}

CMutableTransaction read_tx(R& r)
{
    CMutableTransaction tx;
    tx.version = static_cast<uint32_t>(r.u64());
    tx.nLockTime = static_cast<uint32_t>(r.u64());
    uint64_t nin = r.u64();
    tx.vin.resize(nin);
    for (uint64_t i = 0; i < nin; ++i) {
        Bytes h = r.raw(32);
        uint32_t n = static_cast<uint32_t>(r.u64());
        Bytes ss = r.bytes();
        uint32_t seq = static_cast<uint32_t>(r.u64());
        auto wit = r.list_bytes();
        tx.vin[i].prevout = COutPoint(Txid::FromUint256(bytes_u256(h)), n);
        tx.vin[i].scriptSig = CScript(ss.begin(), ss.end());
        tx.vin[i].nSequence = seq;
        tx.vin[i].scriptWitness = CScriptWitness(wit);
    }
    uint64_t nout = r.u64();
    tx.vout.resize(nout);
    for (uint64_t i = 0; i < nout; ++i) {
        int64_t val = static_cast<int64_t>(r.u64());
        Bytes spk = r.bytes();
        tx.vout[i] = CTxOut(val, CScript(spk.begin(), spk.end()));
    }
    return tx;
}

void write_txouts(W& w, const std::vector<CTxOut>& outs)
{
    w.u64(outs.size());
    for (const auto& o : outs) {
        w.u64(static_cast<uint64_t>(o.nValue));
        w.bytes(Bytes(o.scriptPubKey.begin(), o.scriptPubKey.end()));
    }
}

std::vector<CTxOut> read_txouts(R& r)
{
    uint64_t n = r.u64();
    std::vector<CTxOut> outs;
    outs.reserve(n);
    for (uint64_t i = 0; i < n; ++i) {
        int64_t val = static_cast<int64_t>(r.u64());
        Bytes spk = r.bytes();
        outs.emplace_back(val, CScript(spk.begin(), spk.end()));
    }
    return outs;
}

void write_sigmap(W& w, const std::vector<std::pair<Bytes, Bytes>>& sm)
{
    w.u64(sm.size());
    for (const auto& kv : sm) {
        w.bytes(kv.first);
        w.bytes(kv.second);
    }
}

std::vector<std::pair<Bytes, Bytes>> read_sigmap(R& r)
{
    uint64_t n = r.u64();
    std::vector<std::pair<Bytes, Bytes>> out;
    out.reserve(n);
    for (uint64_t i = 0; i < n; ++i) {
        Bytes pk = r.bytes();
        Bytes sig = r.bytes();
        out.emplace_back(std::move(pk), std::move(sig));
    }
    return out;
}

CKey fuzz_key(FuzzIn& f, bool compressed)
{
    Bytes seed = f.exact(32);
    uint256 h;
    CSHA256().Write(seed.data(), seed.size()).Finalize(h.begin());
    CKey k;
    k.Set(h.begin(), h.end(), compressed);
    if (!k.IsValid()) {
        unsigned char one[32] = {0};
        one[31] = 1;
        k.Set(one, one + 32, compressed);
    }
    return k;
}

Bytes negate_der_s(const Bytes& sig_with_ht)
{
    if (sig_with_ht.size() < 9 || sig_with_ht[0] != 0x30 || sig_with_ht[2] != 0x02) return sig_with_ht;
    size_t rlen = sig_with_ht[3];
    if (5 + rlen >= sig_with_ht.size() || sig_with_ht[4 + rlen] != 0x02) return sig_with_ht;
    size_t slen = sig_with_ht[5 + rlen];
    if (6 + rlen + slen + 1 != sig_with_ht.size()) return sig_with_ht;
    static const unsigned char N[32] = {
        0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xfe,
        0xba,0xae,0xdc,0xe6,0xaf,0x48,0xa0,0x3b,0xbf,0xd2,0x5e,0x8c,0xd0,0x36,0x41,0x41
    };
    unsigned char sb[32] = {0};
    size_t s_off = 6 + rlen;
    size_t s_len = slen;
    while (s_len > 0 && sig_with_ht[s_off] == 0) { ++s_off; --s_len; }
    if (s_len > 32) return sig_with_ht;
    std::memcpy(sb + (32 - s_len), sig_with_ht.data() + s_off, s_len);
    unsigned char ns[32] = {0};
    int borrow = 0;
    for (int i = 31; i >= 0; --i) {
        int diff = static_cast<int>(N[i]) - static_cast<int>(sb[i]) - borrow;
        if (diff < 0) { diff += 256; borrow = 1; } else { borrow = 0; }
        ns[i] = static_cast<unsigned char>(diff);
    }
    size_t ns_start = 0;
    while (ns_start < 31 && ns[ns_start] == 0) ++ns_start;
    Bytes ns_vec;
    if (ns[ns_start] & 0x80) ns_vec.push_back(0x00);
    ns_vec.insert(ns_vec.end(), ns + ns_start, ns + 32);
    Bytes out;
    out.push_back(0x30);
    out.push_back(static_cast<unsigned char>(2 + rlen + 2 + ns_vec.size()));
    out.push_back(0x02);
    out.push_back(static_cast<unsigned char>(rlen));
    out.insert(out.end(), sig_with_ht.begin() + 4, sig_with_ht.begin() + 4 + rlen);
    out.push_back(0x02);
    out.push_back(static_cast<unsigned char>(ns_vec.size()));
    out.insert(out.end(), ns_vec.begin(), ns_vec.end());
    out.push_back(sig_with_ht.back());
    return out;
}

Bytes sign_ecdsa_tx(const CKey& key, const CScript& scriptCode, const CMutableTransaction& mtx,
                    unsigned int nIn, int32_t ht, int64_t amount, SigVersion sv,
                    const PrecomputedTransactionData* pre)
{
    uint256 h = SignatureHash(scriptCode, mtx, nIn, ht, amount, sv, pre);
    Bytes sig;
    key.Sign(h, sig);
    sig.push_back(static_cast<unsigned char>(ht));
    return sig;
}

Bytes sign_schnorr_tx(FuzzIn& f, const CKey& key, const CMutableTransaction& mtx, unsigned int nIn,
                      uint8_t ht, SigVersion sv, const PrecomputedTransactionData& pre,
                      const ScriptExecutionData& ed_in, const uint256* merkle_root)
{
    ScriptExecutionData ed = ed_in;
    uint256 h;
    if (!SignatureHashSchnorr(h, ed, mtx, nIn, ht, sv, pre, MissingDataBehavior::FAIL)) {
        return f.exact(64);
    }
    Bytes sig(64);
    uint256 aux = bytes_u256(f.exact(32));
    key.SignSchnorr(h, sig, merkle_root, aux);
    if (ht != SIGHASH_DEFAULT) sig.push_back(ht);
    return sig;
}

std::optional<Bytes> run_num_op(opcodetype op, std::vector<Bytes> stk, bool req_min)
{
    BaseSignatureChecker checker;
    script_verify_flags flags = req_min ? script_verify_flags{SCRIPT_VERIFY_MINIMALDATA} : SCRIPT_VERIFY_NONE;
    CScript s;
    s << op;
    ScriptError err = SCRIPT_ERR_UNKNOWN_ERROR;
    if (!EvalScript(stk, s, flags, checker, SigVersion::BASE, &err)) return std::nullopt;
    if (stk.empty()) return std::nullopt;
    return stk.back();
}

W eval_scriptnum(const Bytes& rec)
{
    R r{rec};
    Bytes vch1 = r.bytes();
    Bytes vch2 = r.bytes();
    int64_t raw_val = static_cast<int64_t>(r.u64());
    bool req_min = g_cal_scriptnum_ignore_minimal ? false : (r.u64() != 0);
    size_t max_n = static_cast<size_t>(r.u64());
    W w;
    try {
        CScriptNum cn(vch1, req_min, 4);
        w.u64(1);
        w.u64(static_cast<uint64_t>(cn.GetInt64()));
        w.u64(static_cast<uint64_t>(static_cast<int64_t>(cn.getint())));
    } catch (const scriptnum_error&) {
        w.u64(0);
        w.u64(0);
        w.u64(0);
    }
    try {
        CScriptNum cn(vch1, req_min, max_n);
        w.u64(1);
        w.u64(static_cast<uint64_t>(cn.GetInt64()));
    } catch (const scriptnum_error&) {
        w.u64(0);
        w.u64(0);
    }
    w.bytes(CScriptNum::serialize(raw_val));
    w.opt_bytes(run_num_op(OP_1ADD, {vch1}, req_min));
    w.opt_bytes(run_num_op(OP_1SUB, {vch1}, req_min));
    w.opt_bytes(run_num_op(OP_NEGATE, {vch1}, req_min));
    w.opt_bytes(run_num_op(OP_ABS, {vch1}, req_min));
    w.opt_bytes(run_num_op(OP_ADD, {vch1, vch2}, req_min));
    w.opt_bytes(run_num_op(OP_SUB, {vch1, vch2}, req_min));
    return w;
}

W eval_timelock(const Bytes& rec)
{
    R r{rec};
    uint32_t ver = static_cast<uint32_t>(r.u64());
    uint32_t lt = static_cast<uint32_t>(r.u64());
    uint32_t seq = static_cast<uint32_t>(r.u64());
    script_verify_flags flags = script_verify_flags::from_int(r.u64());
    auto stk = r.list_bytes();
    int64_t direct_val = static_cast<int64_t>(r.u64());

    CMutableTransaction mtx;
    mtx.version = ver;
    mtx.nLockTime = lt;
    mtx.vin.emplace_back(COutPoint(Txid::FromUint256(uint256::ONE), 0), CScript(), seq);
    mtx.vout.emplace_back(1000, CScript());
    CTransaction tx(mtx);
    TransactionSignatureChecker checker(&tx, 0, 1000, MissingDataBehavior::FAIL);

    bool cltv_ok = checker.CheckLockTime(CScriptNum(direct_val));
    bool csv_ok = checker.CheckSequence(CScriptNum(direct_val));

    auto stk1 = stk;
    ScriptError err1 = SCRIPT_ERR_UNKNOWN_ERROR;
    CScript s_cltv;
    s_cltv << OP_CHECKLOCKTIMEVERIFY;
    script_verify_flags cltv_flags = g_cal_drop_cltv_flag ? (flags & ~SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY) : flags;
    EvalScript(stk1, s_cltv, cltv_flags, checker, SigVersion::BASE, &err1);

    auto stk2 = stk;
    ScriptError err2 = SCRIPT_ERR_UNKNOWN_ERROR;
    CScript s_csv;
    s_csv << OP_CHECKSEQUENCEVERIFY;
    EvalScript(stk2, s_csv, flags, checker, SigVersion::BASE, &err2);

    W w;
    w.u64(cltv_ok ? 1 : 0);
    w.u64(csv_ok ? 1 : 0);
    w.u64(static_cast<uint64_t>(err1));
    w.u64(stk1.size());
    w.u64(static_cast<uint64_t>(err2));
    w.u64(stk2.size());
    return w;
}

bool stub_verify(uint64_t mode, const uint256& sighash)
{
    if (mode == 0) return false;
    if (mode == 1) return true;
    return (sighash.begin()[0] & 1) == 0;
}

class DiffVerifyChecker : public TransactionSignatureChecker {
    uint64_t ecdsa_mode;
    uint64_t schnorr_mode;

protected:
    bool VerifyECDSASignature(const std::vector<unsigned char>&, const CPubKey&, const uint256& sighash) const override
    {
        return stub_verify(ecdsa_mode, sighash);
    }
    bool VerifySchnorrSignature(std::span<const unsigned char>, const XOnlyPubKey&, const uint256& sighash) const override
    {
        return stub_verify(schnorr_mode, sighash);
    }

public:
    DiffVerifyChecker(const CTransaction* tx, const PrecomputedTransactionData& pre, uint64_t em, uint64_t sm)
        : TransactionSignatureChecker(tx, 0, 1000, pre, MissingDataBehavior::FAIL), ecdsa_mode(em), schnorr_mode(sm) {}
};

class SighashCaptureChecker : public TransactionSignatureChecker {
public:
    mutable std::optional<uint256> captured;
    using TransactionSignatureChecker::TransactionSignatureChecker;

protected:
    bool VerifySchnorrSignature(std::span<const unsigned char>, const XOnlyPubKey&, const uint256& sighash) const override
    {
        captured = sighash;
        return true;
    }
};

W eval_sighash(const Bytes& rec)
{
    R r{rec};
    uint64_t mode = r.u64();
    W w;
    if (mode == 2) {
        Bytes sc_b = r.bytes();
        Bytes sub_b = r.bytes();
        CScript sc(sc_b.begin(), sc_b.end());
        CScript sub(sub_b.begin(), sub_b.end());
        int found = FindAndDelete(sc, sub);
        w.u64(static_cast<uint64_t>(found));
        w.bytes(Bytes(sc.begin(), sc.end()));
        return w;
    }
    auto mtx = read_tx(r);
    auto spent = read_txouts(r);
    bool force = r.u64() != 0;
    bool use_pre = r.u64() != 0;
    uint32_t nIn = static_cast<uint32_t>(r.u64());
    int64_t amt = static_cast<int64_t>(r.u64());
    CTransaction tx(mtx);
    PrecomputedTransactionData pre;
    pre.Init(tx, std::vector<CTxOut>(spent), force);
    const PrecomputedTransactionData* ppre = use_pre ? &pre : nullptr;
    if (mode == 0) {
        SigVersion sv = (r.u64() == 1) ? SigVersion::WITNESS_V0 : SigVersion::BASE;
        uint64_t nq = r.u64();
        std::vector<std::pair<CScript, int32_t>> qs;
        for (uint64_t i = 0; i < nq; ++i) {
            Bytes sc = r.bytes();
            int32_t ht = static_cast<int32_t>(static_cast<int64_t>(r.u64()));
            qs.emplace_back(CScript(sc.begin(), sc.end()), ht);
        }
        for (const auto& [sc, ht] : qs) {
            int32_t core_ht = g_cal_sighash_force_all ? SIGHASH_ALL : ht;
            uint256 h = SignatureHash(sc, tx, nIn, core_ht, amt, sv, ppre, nullptr);
            w.bytes(u256_bytes(h));
        }
        SigHashCache shc;
        for (const auto& [sc, ht] : qs) {
            int32_t core_ht = g_cal_sighash_force_all ? SIGHASH_ALL : ht;
            uint256 h = SignatureHash(sc, tx, nIn, core_ht, amt, sv, ppre, &shc);
            w.bytes(u256_bytes(h));
        }
        return w;
    } else {
        SigVersion sv = (r.u64() == 3) ? SigVersion::TAPSCRIPT : SigVersion::TAPROOT;
        bool annex_pres = r.u64() != 0;
        Bytes annex_data = r.bytes();
        uint8_t leaf_ver = static_cast<uint8_t>(r.u64());
        Bytes leaf_script = r.bytes();
        uint32_t csep = static_cast<uint32_t>(r.u64());
        Bytes sig_bytes = r.bytes();
        uint8_t direct_ht = static_cast<uint8_t>(r.u64());
        Bytes ctrl = r.bytes();

        uint256 tapleaf = ComputeTapleafHash(leaf_ver, leaf_script);
        w.bytes(u256_bytes(tapleaf));
        if (ctrl.size() >= TAPROOT_CONTROL_BASE_SIZE && ctrl.size() <= TAPROOT_CONTROL_MAX_SIZE &&
            ((ctrl.size() - TAPROOT_CONTROL_BASE_SIZE) % TAPROOT_CONTROL_NODE_SIZE) == 0) {
            uint256 mr = ComputeTaprootMerkleRoot(ctrl, tapleaf);
            w.opt_bytes(u256_bytes(mr));
        } else {
            w.opt_bytes(std::nullopt);
        }

        ScriptExecutionData ed;
        ed.m_annex_init = true;
        ed.m_annex_present = annex_pres;
        ed.m_annex_hash = (HashWriter{} << annex_data).GetSHA256();
        if (sv == SigVersion::TAPSCRIPT) {
            ed.m_tapleaf_hash_init = true;
            ed.m_tapleaf_hash = tapleaf;
            ed.m_codeseparator_pos_init = true;
            ed.m_codeseparator_pos = csep;
        }
        uint256 h_direct;
        ScriptExecutionData ed1 = ed;
        uint8_t core_dht = g_cal_sighash_force_all ? static_cast<uint8_t>(SIGHASH_ALL) : direct_ht;
        if (SignatureHashSchnorr(h_direct, ed1, tx, nIn, core_dht, sv, pre, MissingDataBehavior::FAIL)) {
            w.opt_bytes(u256_bytes(h_direct));
        } else {
            w.opt_bytes(std::nullopt);
        }

        SighashCaptureChecker cap(&tx, nIn, amt, pre, MissingDataBehavior::FAIL);
        ScriptExecutionData ed2 = ed;
        ScriptError serr = SCRIPT_ERR_OK;
        const Bytes cap_pk(32, 0x02);
        if (cap.CheckSchnorrSignature(sig_bytes, cap_pk, sv, ed2, &serr)) {
            w.u64(0);
            w.opt_bytes(cap.captured ? std::optional<Bytes>(u256_bytes(*cap.captured)) : std::nullopt);
        } else {
            w.u64(static_cast<uint64_t>(serr));
            w.opt_bytes(std::nullopt);
        }
        return w;
    }
}

W eval_verify(const Bytes& rec)
{
    R r{rec};
    Bytes ss_b = r.bytes();
    Bytes spk_b = r.bytes();
    auto wit_v = r.list_bytes();
    script_verify_flags flags = script_verify_flags::from_int(r.u64());
    uint32_t ver = static_cast<uint32_t>(r.u64());
    uint32_t lt = static_cast<uint32_t>(r.u64());
    uint32_t seq = static_cast<uint32_t>(r.u64());
    uint64_t em = r.u64();
    uint64_t sm = r.u64();

    CScript ss(ss_b.begin(), ss_b.end());
    CScript spk(spk_b.begin(), spk_b.end());
    CScriptWitness wit(wit_v);
    CMutableTransaction mtx;
    mtx.version = ver;
    mtx.nLockTime = lt;
    mtx.vin.emplace_back(COutPoint(Txid::FromUint256(uint256::ONE), 0), CScript(), seq);
    mtx.vout.emplace_back(1000, CScript());
    CTransaction tx(mtx);
    PrecomputedTransactionData pre;
    pre.Init(tx, std::vector<CTxOut>{CTxOut(1000, spk)}, true);
    DiffVerifyChecker checker(&tx, pre, em, sm);
    ScriptError err = SCRIPT_ERR_UNKNOWN_ERROR;
    script_verify_flags core_flags = g_cal_verify_drop_minimaldata ? (flags & ~SCRIPT_VERIFY_MINIMALDATA) : flags;
    bool ok = VerifyScript(ss, spk, &wit, core_flags, checker, &err);
    W w;
    w.u64(ok ? 1 : 0);
    w.u64(static_cast<uint64_t>(err));
    return w;
}

W eval_verify_e2e(const Bytes& rec)
{
    R r{rec};
    auto mtx = read_tx(r);
    auto spent = read_txouts(r);
    uint32_t nIn = static_cast<uint32_t>(r.u64());
    int64_t amount = static_cast<int64_t>(r.u64());
    script_verify_flags flags = script_verify_flags::from_int(r.u64());
    bool use_pre = r.u64() != 0;

    CTransaction tx(mtx);
    std::vector<CTxOut> core_spent = spent;
    int64_t core_amount = amount;
    if (g_cal_verify_e2e_wrong_amount) {
        core_amount += 1;
        if (nIn < core_spent.size()) core_spent[nIn].nValue += 1;
    }
    PrecomputedTransactionData pre;
    pre.Init(tx, std::move(core_spent), true);
    ScriptError err = SCRIPT_ERR_UNKNOWN_ERROR;
    bool ok = false;
    if (use_pre) {
        TransactionSignatureChecker checker(&tx, nIn, core_amount, pre, MissingDataBehavior::FAIL);
        ok = VerifyScript(tx.vin[nIn].scriptSig, spent[nIn].scriptPubKey, &tx.vin[nIn].scriptWitness, flags, checker, &err);
    } else {
        TransactionSignatureChecker checker(&tx, nIn, core_amount, MissingDataBehavior::FAIL);
        ok = VerifyScript(tx.vin[nIn].scriptSig, spent[nIn].scriptPubKey, &tx.vin[nIn].scriptWitness, flags, checker, &err);
    }
    W w;
    w.u64(ok ? 1 : 0);
    w.u64(static_cast<uint64_t>(err));
    return w;
}

W eval_sigops(const Bytes& rec)
{
    R r{rec};
    uint64_t mode = r.u64();
    W w;
    if (mode == 0) {
        Bytes ss_b = r.bytes();
        Bytes spk_b = r.bytes();
        auto wit_v = r.list_bytes();
        script_verify_flags flags = script_verify_flags::from_int(r.u64());
        CScript ss(ss_b.begin(), ss_b.end());
        CScript spk(spk_b.begin(), spk_b.end());
        CScriptWitness wit(wit_v);
        w.u64(spk.GetSigOpCount(false));
        w.u64(spk.GetSigOpCount(true));
        w.u64(spk.GetSigOpCount(ss));
        script_verify_flags core_flags = g_cal_sigops_drop_witness ? (flags & ~SCRIPT_VERIFY_WITNESS) : flags;
        w.u64(CountWitnessSigOps(ss, spk, wit, core_flags));
        return w;
    } else {
        auto mtx = read_tx(r);
        auto spent = read_txouts(r);
        script_verify_flags flags = script_verify_flags::from_int(r.u64());
        CTransaction tx(mtx);
        CCoinsViewCache view(&CoinsViewEmpty::Get());
        if (!tx.IsCoinBase()) {
            for (size_t k = 0; k < tx.vin.size() && k < spent.size(); ++k) {
                view.AddCoin(tx.vin[k].prevout, Coin(spent[k], 1, false), false);
            }
        }
        w.u64(GetLegacySigOpCount(tx));
        w.u64(GetP2SHSigOpCount(tx, view));
        script_verify_flags core_flags = g_cal_sigops_drop_witness ? (flags & ~SCRIPT_VERIFY_WITNESS) : flags;
        w.u64(static_cast<uint64_t>(GetTransactionSigOpCost(tx, view, core_flags)));
        return w;
    }
}

W eval_sigcache(const Bytes& rec)
{
    R r{rec};
    auto mtx = read_tx(r);
    auto spent = read_txouts(r);
    uint32_t nIn = static_cast<uint32_t>(r.u64());
    int64_t amount = static_cast<int64_t>(r.u64());
    uint64_t nsteps = r.u64();

    CTransaction tx(mtx);
    PrecomputedTransactionData pre;
    pre.Init(tx, std::vector<CTxOut>(spent), true);
    SignatureCache sigcache(1 << 16);
    CachingTransactionSignatureChecker chk_store(&tx, nIn, amount, !g_cal_sigcache_disable_store, sigcache, pre);
    CachingTransactionSignatureChecker chk_nostore(&tx, nIn, amount, false, sigcache, pre);

    W w;
    for (uint64_t s = 0; s < nsteps; ++s) {
        uint64_t kind = r.u64();
        bool store = r.u64() != 0;
        const auto& chk = store ? chk_store : chk_nostore;
        if (kind == 0) {
            Bytes sig = r.bytes();
            Bytes pk_b = r.bytes();
            Bytes sc_b = r.bytes();
            SigVersion sv = (r.u64() == 1) ? SigVersion::WITNESS_V0 : SigVersion::BASE;
            CScript sc(sc_b.begin(), sc_b.end());
            bool ok = chk.CheckECDSASignature(sig, pk_b, sc, sv);
            bool in_cache = false;
            CPubKey pk(pk_b);
            if (pk.IsValid() && !sig.empty()) {
                int ht = sig.back();
                Bytes sig_no_ht(sig.begin(), sig.end() - 1);
                uint256 sh = SignatureHash(sc, tx, nIn, ht, amount, sv, &pre);
                uint256 entry;
                sigcache.ComputeEntryECDSA(entry, sh, sig_no_ht, pk);
                in_cache = sigcache.Get(entry, false);
            }
            w.u64(ok ? 1 : 0);
            w.u64(in_cache ? 1 : 0);
        } else {
            Bytes sig = r.bytes();
            Bytes pk_b = r.bytes();
            SigVersion sv = (r.u64() == 3) ? SigVersion::TAPSCRIPT : SigVersion::TAPROOT;
            Bytes leaf_b = r.bytes();
            ScriptExecutionData ed;
            ed.m_annex_init = true;
            ed.m_annex_present = false;
            if (sv == SigVersion::TAPSCRIPT) {
                ed.m_tapleaf_hash_init = true;
                ed.m_tapleaf_hash = bytes_u256(leaf_b);
                ed.m_codeseparator_pos_init = true;
                ed.m_codeseparator_pos = 0xffffffffU;
            }
            ScriptExecutionData ed_run = ed;
            ScriptError err = SCRIPT_ERR_UNKNOWN_ERROR;
            bool ok = chk.CheckSchnorrSignature(sig, pk_b, sv, ed_run, &err);
            bool in_cache = false;
            if ((sig.size() == 64 || (sig.size() == 65 && sig[64] != 0)) && pk_b.size() == 32) {
                uint8_t ht = (sig.size() == 65) ? sig[64] : SIGHASH_DEFAULT;
                uint256 sh;
                ScriptExecutionData ed_probe = ed;
                if (SignatureHashSchnorr(sh, ed_probe, tx, nIn, ht, sv, pre, MissingDataBehavior::FAIL)) {
                    uint256 entry;
                    sigcache.ComputeEntrySchnorr(entry, sh, std::span{sig}.first(64), XOnlyPubKey{pk_b});
                    in_cache = sigcache.Get(entry, false);
                }
            }
            w.u64(ok ? 1 : 0);
            w.u64(in_cache ? 1 : 0);
        }
    }
    return w;
}

W eval_solver(const Bytes& rec)
{
    R r{rec};
    uint64_t mode = r.u64();
    W w;
    if (mode == 0) {
        Bytes sc_b = r.bytes();
        CScript sc(sc_b.begin(), sc_b.end());
        std::vector<Bytes> sols;
        TxoutType t = Solver(sc, sols);
        w.u64(static_cast<uint64_t>(t));
        w.list_bytes(sols);
        auto ma = g_cal_solver_skip_multia ? std::nullopt : MatchMultiA(sc);
        if (!ma.has_value()) {
            w.u64(0);
        } else {
            w.u64(1);
            w.u64(static_cast<uint64_t>(ma->first));
            std::vector<Bytes> ks;
            for (const auto& sp : ma->second) ks.emplace_back(sp.begin(), sp.end());
            w.list_bytes(ks);
        }
        return w;
    } else {
        uint64_t dk = r.u64();
        Bytes arg1 = r.bytes();
        uint64_t arg2 = r.u64();
        auto keys = r.list_bytes();
        CScript spk;
        if (dk == 0) spk = GetScriptForDestination(PKHash(bytes_u160(arg1)));
        else if (dk == 1) spk = GetScriptForDestination(ScriptHash(bytes_u160(arg1)));
        else if (dk == 2) spk = GetScriptForDestination(WitnessV0KeyHash(bytes_u160(arg1)));
        else if (dk == 3) spk = GetScriptForDestination(WitnessV0ScriptHash(bytes_u256(arg1)));
        else if (dk == 4) spk = GetScriptForDestination(WitnessV1Taproot(XOnlyPubKey{arg1}));
        else if (dk == 5) spk = GetScriptForDestination(PayToAnchor{});
        else if (dk == 6) spk = GetScriptForRawPubKey(CPubKey(arg1));
        else if (dk == 7) {
            std::vector<CPubKey> pks;
            for (const auto& k : keys) pks.emplace_back(k);
            spk = GetScriptForMultisig(static_cast<int>(arg2), pks);
        } else {
            spk = GetScriptForDestination(WitnessUnknown(static_cast<unsigned int>(arg2), arg1));
        }
        std::vector<Bytes> sols;
        TxoutType t = Solver(spk, sols);
        w.bytes(Bytes(spk.begin(), spk.end()));
        w.u64(static_cast<uint64_t>(t));
        w.list_bytes(sols);
        return w;
    }
}

void write_extracted(W& w, const SignatureData& ex)
{
    w.u64(ex.complete ? 1 : 0);
    w.bytes(Bytes(ex.redeem_script.begin(), ex.redeem_script.end()));
    w.bytes(Bytes(ex.witness_script.begin(), ex.witness_script.end()));
    w.u64(ex.signatures.size());
    for (const auto& [kid, sp] : ex.signatures) {
        w.bytes(Bytes(kid.begin(), kid.end()));
        w.bytes(Bytes(sp.first.begin(), sp.first.end()));
        w.bytes(sp.second);
    }
}

W eval_sign(const Bytes& rec)
{
    R r{rec};
    uint64_t mode = r.u64();
    CMutableTransaction mtx = read_tx(r);
    std::vector<CTxOut> spent = read_txouts(r);
    size_t nIn = static_cast<size_t>(r.u64());
    int64_t amount = static_cast<int64_t>(r.u64());
    auto pks = r.list_bytes();
    auto scripts = r.list_bytes();
    auto sigsA = read_sigmap(r);
    auto sigsB = read_sigmap(r);
    Bytes trKpSig = r.bytes();
    Bytes trIntKey = r.bytes();
    Bytes trMroot = r.bytes();
    Bytes trLeafScript = r.bytes();
    Bytes trCtrl = r.bytes();
    Bytes trLeafPk = r.bytes();
    Bytes trLeafSig = r.bytes();

    CScript spk = (nIn < spent.size()) ? spent[nIn].scriptPubKey : CScript{};
    FlatSigningProvider provider;
    for (const auto& pkb : pks) {
        CPubKey pk(pkb);
        provider.pubkeys.emplace(pk.GetID(), pk);
    }
    for (const auto& scb : scripts) {
        CScript sc(scb.begin(), scb.end());
        provider.scripts.emplace(CScriptID(sc), sc);
    }
    if (!trIntKey.empty()) {
        std::vector<Bytes> sols;
        if (Solver(spk, sols) == TxoutType::WITNESS_V1_TAPROOT && !sols.empty()) {
            TaprootBuilder tb;
            if (!trLeafScript.empty()) {
                tb.Add(0, trLeafScript, TAPROOT_LEAF_TAPSCRIPT, true);
            } else if (trMroot.size() == 32) {
                tb.AddOmitted(0, bytes_u256(trMroot));
            }
            tb.Finalize(XOnlyPubKey{trIntKey});
            provider.tr_trees.emplace(XOnlyPubKey{sols[0]}, std::move(tb));
        }
    }

    W w;
    if (mode == 0) {
        PrecomputedTransactionData pre;
        pre.Init(mtx, std::vector<CTxOut>(spent), true);
        MutableTransactionSignatureCreator creator(mtx, static_cast<unsigned int>(nIn), amount, &pre, SignOptions{});
        SignatureData sdA;
        for (const auto& kv : sigsA) {
            CPubKey pk(kv.first);
            sdA.signatures.emplace(pk.GetID(), SigPair(pk, kv.second));
        }
        sdA.taproot_key_path_sig = trKpSig;
        if (!trLeafSig.empty()) {
            uint256 lh = ComputeTapleafHash(TAPROOT_LEAF_TAPSCRIPT, trLeafScript);
            sdA.taproot_script_sigs.emplace(std::make_pair(XOnlyPubKey{trLeafPk}, lh), trLeafSig);
        }
        SignatureData sdB;
        for (const auto& kv : sigsB) {
            CPubKey pk(kv.first);
            sdB.signatures.emplace(pk.GetID(), SigPair(pk, kv.second));
        }
        sdA.MergeSignatureData(std::move(sdB));
        bool ok = ProduceSignature(provider, creator, spk, sdA);
        w.u64(ok ? 1 : 0);
        w.u64(sdA.complete ? 1 : 0);
        w.u64(sdA.witness ? 1 : 0);
        w.bytes(Bytes(sdA.scriptSig.begin(), sdA.scriptSig.end()));
        w.list_bytes(sdA.scriptWitness.ToVectors());
        if (!g_cal_sign_skip_update_input) UpdateInput(mtx.vin[nIn], sdA);
        SignatureData ex = DataFromTransaction(mtx, static_cast<unsigned int>(nIn), spent[nIn]);
        write_extracted(w, ex);
        return w;
    } else if (mode == 3) {
        SignatureData ex = DataFromTransaction(mtx, static_cast<unsigned int>(nIn), spent[nIn]);
        write_extracted(w, ex);
        return w;
    } else if (mode == 2) {
        SignatureData sd0;
        sd0.complete = true;
        bool ok = ProduceSignature(provider, DUMMY_SIGNATURE_CREATOR, spk, sd0);
        w.u64(ok ? 1 : 0);
        w.u64(sd0.complete ? 1 : 0);
        w.u64(sd0.witness ? 1 : 0);
        w.bytes(Bytes(sd0.scriptSig.begin(), sd0.scriptSig.end()));
        w.list_bytes(sd0.scriptWitness.ToVectors());
        return w;
    } else {
        SignatureData sd0;
        bool ok = ProduceSignature(provider, DUMMY_SIGNATURE_CREATOR, spk, sd0);
        w.u64(ok ? 1 : 0);
        w.u64(sd0.complete ? 1 : 0);
        w.u64(sd0.witness ? 1 : 0);
        w.bytes(Bytes(sd0.scriptSig.begin(), sd0.scriptSig.end()));
        w.list_bytes(sd0.scriptWitness.ToVectors());
        return w;
    }
}

W eval_descriptor(const Bytes& rec)
{
    R r{rec};
    uint64_t mode = r.u64();
    Bytes sb = r.bytes();
    std::string s(sb.begin(), sb.end());
    W w;
    if (mode == 0) {
        std::string cs = GetDescriptorChecksum(s);
        w.bytes(Bytes(cs.begin(), cs.end()));
        return w;
    } else {
        FlatSigningProvider keys;
        std::string err;
        auto descs = Parse(s, keys, err, g_cal_descriptor_require_checksum);
        if (descs.empty()) {
            w.u64(0);
            return w;
        }
        w.u64(1);
        std::string ts = descs[0]->ToString();
        w.bytes(Bytes(ts.begin(), ts.end()));
        std::vector<CScript> scripts;
        FlatSigningProvider out;
        descs[0]->Expand(0, keys, scripts, out, nullptr);
        std::vector<Bytes> sb_list;
        for (const auto& sc : scripts) sb_list.emplace_back(sc.begin(), sc.end());
        w.list_bytes(sb_list);
        return w;
    }
}

Bytes gen_internal_xonly()
{
    static const unsigned char G[32] = {
        0x79,0xbe,0x66,0x7e,0xf9,0xdc,0xbb,0xac,0x55,0xa0,0x62,0x95,0xce,0x87,0x0b,0x07,
        0x02,0x9b,0xfc,0xdb,0x2d,0xce,0x28,0xd9,0x59,0xf2,0x81,0x5b,0x16,0xf8,0x17,0x98
    };
    return Bytes(G, G + 32);
}

Bytes push_bytes(const Bytes& v)
{
    CScript s;
    s << v;
    return Bytes(s.begin(), s.end());
}

Bytes make_p2sh(const Bytes& redeem)
{
    uint160 h = Hash160(redeem);
    Bytes spk = {OP_HASH160, 0x14};
    spk.insert(spk.end(), h.begin(), h.end());
    spk.push_back(OP_EQUAL);
    return spk;
}

Bytes make_wit_prog(int ver, const Bytes& prog)
{
    Bytes spk;
    spk.push_back(ver == 0 ? OP_0 : static_cast<unsigned char>(OP_1 + ver - 1));
    spk.push_back(static_cast<unsigned char>(prog.size()));
    spk.insert(spk.end(), prog.begin(), prog.end());
    return spk;
}

CMutableTransaction fuzz_tx(FuzzIn& f, size_t nin, size_t nout, bool with_wit)
{
    CMutableTransaction tx;
    tx.version = static_cast<uint32_t>(1 + f.pick(3));
    tx.nLockTime = f.u32();
    tx.vin.resize(nin);
    for (size_t i = 0; i < nin; ++i) {
        tx.vin[i].prevout = COutPoint(Txid::FromUint256(bytes_u256(f.exact(32))), f.u32());
        Bytes ss = f.bytes(16);
        tx.vin[i].scriptSig = CScript(ss.begin(), ss.end());
        tx.vin[i].nSequence = f.u32();
        if (with_wit && f.bit()) {
            size_t wn = f.pick(3);
            std::vector<Bytes> ws;
            for (size_t k = 0; k < wn; ++k) ws.push_back(f.bytes(16));
            tx.vin[i].scriptWitness = CScriptWitness(ws);
        }
    }
    tx.vout.resize(nout);
    for (size_t i = 0; i < nout; ++i) {
        Bytes spk = f.bytes(36);
        tx.vout[i] = CTxOut(static_cast<int64_t>(f.u64() % 100000000ULL), CScript(spk.begin(), spk.end()));
    }
    return tx;
}

Bytes build_scriptnum_rec(FuzzIn& f)
{
    static const Bytes num_edges[] = {
        {}, {0x00}, {0x80}, {0x00, 0x80}, {0x80, 0x00}, {0x00, 0x00},
        {0x01}, {0x81}, {0x7f}, {0xff}, {0xff, 0x00}, {0xff, 0x80},
        {0x00, 0x00, 0x00, 0x80}, {0xff, 0xff, 0xff, 0x7f}, {0xff, 0xff, 0xff, 0xff},
        {0x01, 0x00, 0x00, 0x00, 0x00}
    };
    W w;
    Bytes v1 = f.bit() ? num_edges[f.pick(sizeof(num_edges) / sizeof(num_edges[0]))] : f.bytes(7);
    Bytes v2 = f.bit() ? num_edges[f.pick(sizeof(num_edges) / sizeof(num_edges[0]))] : f.bytes(7);
    w.bytes(v1);
    w.bytes(v2);
    static const int64_t edges[] = {
        0, 1, -1, 127, -127, 128, -128, 255, -255, 256, -256,
        2147483647LL, -2147483648LL, 549755813887LL, -549755813887LL,
        std::numeric_limits<int64_t>::max(), std::numeric_limits<int64_t>::min()
    };
    int64_t raw_val = f.bit() ? edges[f.pick(sizeof(edges) / sizeof(edges[0]))] : static_cast<int64_t>(f.u64());
    w.u64(static_cast<uint64_t>(raw_val));
    w.u64(f.bit() ? 1 : 0);
    w.u64(1 + f.pick(7));
    return w.b;
}

Bytes build_timelock_rec(FuzzIn& f)
{
    static const uint32_t vers[] = {0, 1, 2, 3, 0x7fffffffU, 0x80000000U, 0xffffffffU};
    static const uint32_t lts[] = {0, 1, 499999999U, 500000000U, 500000001U, 0x7fffffffU, 0xffffffffU};
    static const uint32_t seqs[] = {0, 1, 0xffffU, 0x00400000U, 0x0040ffffU, 0x80000000U, 0xfffffffeU, 0xffffffffU};
    uint32_t ver = f.bit() ? vers[f.pick(7)] : f.u32();
    uint32_t lt = f.bit() ? lts[f.pick(7)] : f.u32();
    uint32_t seq = f.bit() ? seqs[f.pick(8)] : f.u32();
    script_verify_flags fl = SCRIPT_VERIFY_NONE;
    if (f.bit()) fl |= SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY;
    if (f.bit()) fl |= SCRIPT_VERIFY_CHECKSEQUENCEVERIFY;
    if (f.bit()) fl |= SCRIPT_VERIFY_MINIMALDATA;
    if (f.bit()) fl |= SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_NOPS;
    size_t depth = f.pick(4);
    std::vector<Bytes> stk;
    for (size_t i = 0; i < depth; ++i) stk.push_back(f.bytes(7));
    int64_t dv = static_cast<int64_t>(f.u64());
    W w;
    w.u64(ver);
    w.u64(lt);
    w.u64(seq);
    w.u64(fl.as_int());
    w.list_bytes(stk);
    w.u64(static_cast<uint64_t>(dv));
    return w.b;
}

Bytes fuzz_script_code(FuzzIn& f)
{
    if (f.bit()) return f.bytes(48);
    Bytes sc;
    size_t ops = f.pick(12);
    for (size_t i = 0; i < ops; ++i) {
        size_t k = f.pick(6);
        if (k == 0) sc.push_back(OP_CODESEPARATOR);
        else if (k == 1) {
            Bytes d = f.bytes(8);
            if (!d.empty()) {
                sc.push_back(static_cast<unsigned char>(d.size()));
                sc.insert(sc.end(), d.begin(), d.end());
            }
        } else if (k == 2) sc.push_back(OP_CHECKSIG);
        else if (k == 3) sc.push_back(OP_DUP);
        else if (k == 4) sc.push_back(OP_1);
        else sc.push_back(f.u8());
    }
    return sc;
}

Bytes build_sighash_rec(FuzzIn& f)
{
    uint64_t submode = f.pick(3);
    W w;
    w.u64(submode);
    if (submode == 2) {
        w.bytes(fuzz_script_code(f));
        w.bytes(f.bytes(12));
        return w.b;
    }
    size_t nin = 1 + f.pick(4);
    size_t nout = f.pick(4);
    CMutableTransaction tx = fuzz_tx(f, nin, nout, true);
    std::vector<CTxOut> spent;
    if (f.bit()) {
        for (size_t i = 0; i < nin; ++i) {
            Bytes spk = f.bytes(36);
            spent.emplace_back(static_cast<int64_t>(f.u64()), CScript(spk.begin(), spk.end()));
        }
    }
    write_tx(w, tx);
    write_txouts(w, spent);
    w.u64(f.bit() ? 1 : 0);
    w.u64(f.bit() ? 1 : 0);
    w.u64(f.pick(nin));
    w.u64(f.u64());
    if (submode == 0) {
        w.u64(f.bit() ? 1 : 0);
        size_t nq = 1 + f.pick(4);
        w.u64(nq);
        for (size_t q = 0; q < nq; ++q) {
            w.bytes(fuzz_script_code(f));
            int32_t ht = static_cast<int32_t>(f.u32());
            w.u64(static_cast<uint64_t>(static_cast<int64_t>(ht)));
        }
    } else {
        w.u64(f.bit() ? 3 : 2);
        w.u64(f.bit() ? 1 : 0);
        Bytes annex = f.bytes(20);
        if (!annex.empty() && f.bit()) annex[0] = 0x50;
        w.bytes(annex);
        w.u64(f.bit() ? 0xc0 : (f.u8() & 0xfe));
        w.bytes(fuzz_script_code(f));
        w.u64(f.bit() ? 0xffffffffULL : f.u32());
        size_t slen = f.pick(5);
        Bytes sig = (slen == 0) ? f.exact(64) : (slen == 1 ? f.exact(65) : f.bytes(70));
        w.bytes(sig);
        w.u64(f.u8());
        size_t depth = f.pick(4);
        Bytes ctrl = f.bit() ? f.exact(33 + 32 * depth) : f.bytes(40);
        w.bytes(ctrl);
    }
    return w.b;
}

script_verify_flags fuzz_valid_flags(FuzzIn& f)
{
    uint32_t bits = f.u32();
    script_verify_flags fl = SCRIPT_VERIFY_NONE;
    bool p2sh = (bits & (1U << 0)) != 0;
    bool wit = p2sh && ((bits & (1U << 1)) != 0);
    bool cs = wit && ((bits & (1U << 2)) != 0);
    if (p2sh) fl |= SCRIPT_VERIFY_P2SH;
    if (wit) fl |= SCRIPT_VERIFY_WITNESS;
    if (cs) fl |= SCRIPT_VERIFY_CLEANSTACK;
    if (bits & (1U << 3)) fl |= SCRIPT_VERIFY_STRICTENC;
    if (bits & (1U << 4)) fl |= SCRIPT_VERIFY_DERSIG;
    if (bits & (1U << 5)) fl |= SCRIPT_VERIFY_LOW_S;
    if (bits & (1U << 6)) fl |= SCRIPT_VERIFY_NULLDUMMY;
    if (bits & (1U << 7)) fl |= SCRIPT_VERIFY_SIGPUSHONLY;
    if (bits & (1U << 8)) fl |= SCRIPT_VERIFY_MINIMALDATA;
    if (bits & (1U << 9)) fl |= SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_NOPS;
    if (bits & (1U << 10)) fl |= SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY;
    if (bits & (1U << 11)) fl |= SCRIPT_VERIFY_CHECKSEQUENCEVERIFY;
    if (bits & (1U << 12)) fl |= SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM;
    if (bits & (1U << 13)) fl |= SCRIPT_VERIFY_MINIMALIF;
    if (bits & (1U << 14)) fl |= SCRIPT_VERIFY_NULLFAIL;
    if (bits & (1U << 15)) fl |= SCRIPT_VERIFY_WITNESS_PUBKEYTYPE;
    if (bits & (1U << 16)) fl |= SCRIPT_VERIFY_CONST_SCRIPTCODE;
    if (bits & (1U << 17)) fl |= SCRIPT_VERIFY_TAPROOT;
    if (bits & (1U << 18)) fl |= SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_TAPROOT_VERSION;
    if (bits & (1U << 19)) fl |= SCRIPT_VERIFY_DISCOURAGE_OP_SUCCESS;
    if (bits & (1U << 20)) fl |= SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_PUBKEYTYPE;
    return fl;
}

Bytes fuzz_script_body(FuzzIn& f, size_t max_len)
{
    if (f.bit()) return f.bytes(max_len);
    static const uint8_t vocab[] = {
        OP_0, OP_1NEGATE, OP_1, OP_2, OP_3, OP_16,
        OP_NOP, OP_IF, OP_NOTIF, OP_ELSE, OP_ENDIF, OP_VERIFY, OP_RETURN,
        OP_TOALTSTACK, OP_FROMALTSTACK, OP_2DROP, OP_2DUP, OP_3DUP, OP_2OVER, OP_2ROT, OP_2SWAP,
        OP_IFDUP, OP_DEPTH, OP_DROP, OP_DUP, OP_NIP, OP_OVER, OP_PICK, OP_ROLL, OP_ROT, OP_SWAP, OP_TUCK,
        OP_SIZE, OP_EQUAL, OP_EQUALVERIFY,
        OP_1ADD, OP_1SUB, OP_NEGATE, OP_ABS, OP_NOT, OP_0NOTEQUAL,
        OP_ADD, OP_SUB, OP_BOOLAND, OP_BOOLOR, OP_NUMEQUAL, OP_NUMEQUALVERIFY, OP_NUMNOTEQUAL,
        OP_LESSTHAN, OP_GREATERTHAN, OP_LESSTHANOREQUAL, OP_GREATERTHANOREQUAL, OP_MIN, OP_MAX, OP_WITHIN,
        OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160, OP_HASH256, OP_CODESEPARATOR,
        OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY,
        OP_NOP1, OP_CHECKLOCKTIMEVERIFY, OP_CHECKSEQUENCEVERIFY, OP_CHECKSIGADD,
        OP_VER, OP_VERIF, OP_VERNOTIF, OP_RESERVED, OP_RESERVED1, OP_RESERVED2,
        OP_CAT, 0x50
    };
    Bytes s;
    size_t steps = f.pick(24);
    for (size_t i = 0; i < steps && s.size() < max_len; ++i) {
        uint8_t sel = f.u8();
        if ((sel & 7) == 0) {
            static const Bytes push_edges[] = {
                {}, {0x00}, {0x80}, {0x00, 0x80}, {0x80, 0x00}, {0x01}, {0x00, 0x01}, {0x81}
            };
            Bytes d = f.bit() ? push_edges[f.pick(sizeof(push_edges) / sizeof(push_edges[0]))] : f.bytes(10);
            Bytes p = push_bytes(d);
            s.insert(s.end(), p.begin(), p.end());
        } else {
            s.push_back(vocab[sel % (sizeof(vocab) / sizeof(vocab[0]))]);
        }
    }
    return s;
}

Bytes build_verify_rec(FuzzIn& f)
{
    script_verify_flags fl = fuzz_valid_flags(f);
    uint32_t ver = f.bit() ? static_cast<uint32_t>(f.pick(4)) : f.u32();
    uint32_t lt = f.bit() ? (f.bit() ? 100U : 500000100U) : f.u32();
    uint32_t seq = f.bit() ? (f.bit() ? CTxIn::SEQUENCE_FINAL : 10U) : f.u32();
    uint64_t em = f.pick(3);
    uint64_t sm = f.pick(3);

    Bytes ss;
    Bytes spk;
    std::vector<Bytes> wit;

    size_t kind = f.pick(8);
    if (kind == 0) {
        ss = fuzz_script_body(f, 48);
        spk = fuzz_script_body(f, 64);
        size_t wn = f.pick(4);
        for (size_t i = 0; i < wn; ++i) wit.push_back(f.bytes(40));
    } else if (kind == 7) {
        static const Bytes bool_edges[] = {
            {}, {0x00}, {0x80}, {0x00, 0x80}, {0x80, 0x00}, {0x00, 0x00},
            {0x01}, {0x00, 0x01}, {0x01, 0x00}, {0x81}, {0x00, 0x00, 0x80}
        };
        Bytes bval = bool_edges[f.pick(sizeof(bool_edges) / sizeof(bool_edges[0]))];
        ss = push_bytes(bval);
        size_t bop = f.pick(4);
        if (bop == 0) spk = {};
        else if (bop == 1) spk = {OP_IF, OP_1, OP_ELSE, OP_0, OP_ENDIF};
        else if (bop == 2) spk = {OP_VERIFY, OP_1};
        else spk = {OP_NOTIF, OP_1, OP_ENDIF};
    } else if (kind == 1) {
        Bytes redeem = fuzz_script_body(f, 48);
        spk = make_p2sh(redeem);
        ss = fuzz_script_body(f, 24);
        Bytes pr = push_bytes(redeem);
        ss.insert(ss.end(), pr.begin(), pr.end());
        if (f.bit()) wit.push_back(f.bytes(16));
    } else if (kind == 2) {
        Bytes pk = f.bit() ? Bytes(33, 0x02) : Bytes(65, 0x04);
        if (f.bit()) pk = f.bytes(65);
        uint160 kh = Hash160(pk);
        Bytes prog(kh.begin(), kh.end());
        spk = make_wit_prog(0, prog);
        if (f.bit()) {
            ss = push_bytes(spk);
            spk = make_p2sh(spk);
        }
        static const Bytes good_sig = {0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x01};
        static const Bytes bad_ht_sig = {0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x04};
        size_t ssel = f.pick(3);
        Bytes sig;
        if (ssel == 0) sig = good_sig;
        else if (ssel == 1) sig = bad_ht_sig;
        else sig = f.bytes(74);
        wit = {sig, pk};
    } else if (kind == 3) {
        Bytes wscript = fuzz_script_body(f, 64);
        uint256 sh;
        CSHA256().Write(wscript.data(), wscript.size()).Finalize(sh.begin());
        Bytes prog(sh.begin(), sh.end());
        spk = make_wit_prog(0, prog);
        if (f.bit()) {
            ss = push_bytes(spk);
            spk = make_p2sh(spk);
        }
        size_t wn = f.pick(4);
        for (size_t i = 0; i < wn; ++i) wit.push_back(f.bytes(36));
        wit.push_back(wscript);
    } else if (kind == 4) {
        Bytes int_x = gen_internal_xonly();
        spk = make_wit_prog(1, int_x);
        if (f.bit()) {
            ss = push_bytes(spk);
            spk = make_p2sh(spk);
        }
        size_t wn = f.pick(3);
        for (size_t i = 0; i < wn; ++i) {
            if (i == 0 && f.bit()) wit.push_back(f.exact(f.bit() ? 64 : 65));
            else wit.push_back(f.bytes(66));
        }
    } else if (kind == 5) {
        static const Bytes int_x = gen_internal_xonly();
        static const XOnlyPubKey int_pk(int_x);
        size_t ts_kind = f.pick(3);
        if (f.bit()) fl |= SCRIPT_VERIFY_P2SH | SCRIPT_VERIFY_WITNESS | SCRIPT_VERIFY_TAPROOT;
        uint8_t leaf_ver = (ts_kind == 1 || f.bit()) ? 0xc0 : (f.u8() & 0xfe);
        Bytes leaf_script;
        if (ts_kind == 1) {
            static const size_t pk_lens[] = {0, 1, 2, 31, 32, 33};
            Bytes pk = f.exact(pk_lens[f.pick(6)]);
            leaf_script = push_bytes(pk);
            if (f.bit()) {
                leaf_script.push_back(OP_CHECKSIG);
            } else {
                leaf_script.push_back(OP_CHECKSIGADD);
            }
        } else {
            leaf_script = fuzz_script_body(f, 64);
        }
        size_t depth = f.pick(3);
        Bytes ctrl;
        ctrl.push_back(leaf_ver);
        ctrl.insert(ctrl.end(), int_x.begin(), int_x.end());
        for (size_t d = 0; d < depth; ++d) {
            Bytes node = f.exact(32);
            ctrl.insert(ctrl.end(), node.begin(), node.end());
        }
        uint256 tapleaf = ComputeTapleafHash(leaf_ver, leaf_script);
        uint256 mroot = ComputeTaprootMerkleRoot(ctrl, tapleaf);
        auto tweaked = int_pk.CreateTapTweak(&mroot);
        bool valid_comm = (ts_kind == 1 || f.bit()) && tweaked.has_value();
        Bytes prog(32, 0x11);
        if (valid_comm) {
            if (tweaked->second) ctrl[0] |= 1;
            prog.assign(tweaked->first.begin(), tweaked->first.end());
        }
        spk = make_wit_prog(1, prog);
        if (ts_kind == 1) {
            Bytes sig = f.bit() ? f.exact(64) : Bytes{};
            wit.push_back(sig);
            if (!leaf_script.empty() && leaf_script.back() == OP_CHECKSIGADD) {
                wit.push_back(Bytes{});
            }
        } else {
            size_t wn = f.pick(4);
            for (size_t i = 0; i < wn; ++i) wit.push_back(f.bytes(66));
        }
        wit.push_back(leaf_script);
        wit.push_back(ctrl);
        if (f.bit()) {
            Bytes annex = f.bytes(16);
            annex.insert(annex.begin(), 0x50);
            wit.push_back(annex);
        }
    } else {
        int wv = static_cast<int>(f.pick(17));
        static const size_t edge_wlens[] = {0, 1, 2, 20, 32, 40, 41, 42};
        Bytes prog = f.pick(3) == 0 ? Bytes{0x4e, 0x73}
            : (f.bit() ? f.exact(edge_wlens[f.pick(8)]) : f.bytes(44));
        spk = make_wit_prog(wv, prog);
        if (f.bit()) {
            ss = push_bytes(spk);
            spk = make_p2sh(spk);
        }
        size_t wn = f.pick(3);
        for (size_t i = 0; i < wn; ++i) wit.push_back(f.bytes(32));
    }

    W w;
    w.bytes(ss);
    w.bytes(spk);
    w.list_bytes(wit);
    w.u64(fl.as_int());
    w.u64(ver);
    w.u64(lt);
    w.u64(seq);
    w.u64(em);
    w.u64(sm);
    return w.b;
}

Bytes build_verify_e2e_rec(FuzzIn& f)
{
    static const int32_t ecdsa_hts[] = {
        SIGHASH_ALL, SIGHASH_NONE, SIGHASH_SINGLE,
        SIGHASH_ALL | SIGHASH_ANYONECANPAY,
        SIGHASH_NONE | SIGHASH_ANYONECANPAY,
        SIGHASH_SINGLE | SIGHASH_ANYONECANPAY
    };
    static const uint8_t tap_hts[] = {
        SIGHASH_DEFAULT, SIGHASH_ALL, SIGHASH_NONE, SIGHASH_SINGLE,
        SIGHASH_ALL | SIGHASH_ANYONECANPAY,
        SIGHASH_NONE | SIGHASH_ANYONECANPAY,
        SIGHASH_SINGLE | SIGHASH_ANYONECANPAY
    };

    size_t nin = 1 + f.pick(3);
    size_t nout = 1 + f.pick(3);
    size_t nIn = f.pick(nin);
    auto mtx = fuzz_tx(f, nin, nout, false);
    for (auto& ti : mtx.vin) {
        ti.scriptSig.clear();
        ti.scriptWitness = CScriptWitness{};
    }
    std::vector<CTxOut> spent;
    for (size_t k = 0; k < nin; ++k) {
        int64_t val = static_cast<int64_t>(1000 + (f.u64() % 10000000ULL));
        Bytes dspk = {OP_1};
        spent.emplace_back(val, CScript(dspk.begin(), dspk.end()));
    }
    int64_t amount = spent[nIn].nValue;
    script_verify_flags flags = f.bit()
        ? (SCRIPT_VERIFY_P2SH | SCRIPT_VERIFY_DERSIG | SCRIPT_VERIFY_LOW_S |
           SCRIPT_VERIFY_STRICTENC | SCRIPT_VERIFY_NULLDUMMY | SCRIPT_VERIFY_MINIMALDATA |
           SCRIPT_VERIFY_CLEANSTACK | SCRIPT_VERIFY_WITNESS | SCRIPT_VERIFY_WITNESS_PUBKEYTYPE |
           SCRIPT_VERIFY_NULLFAIL | SCRIPT_VERIFY_TAPROOT)
        : fuzz_valid_flags(f);
    bool use_pre = f.bit();
    size_t kind = f.pick(6);

    if (kind == 0) {
        CKey key = fuzz_key(f, f.bit());
        CPubKey pk = key.GetPubKey();
        uint160 pkh = pk.GetID();
        CScript spk;
        spk << OP_DUP << OP_HASH160 << Bytes(pkh.begin(), pkh.end()) << OP_EQUALVERIFY << OP_CHECKSIG;
        spent[nIn].scriptPubKey = spk;
        int32_t ht = ecdsa_hts[f.pick(6)];
        Bytes sig = sign_ecdsa_tx(key, spk, mtx, nIn, ht, amount, SigVersion::BASE, nullptr);
        size_t mut = f.pick(6);
        if (mut == 1) sig = negate_der_s(sig);
        else if (mut == 2 && !sig.empty()) sig[sig.size() / 2] ^= 0x01;
        else if (mut == 3 && !sig.empty()) sig.back() = 0x04;
        else if (mut == 4) sig.clear();
        mtx.vin[nIn].scriptSig = CScript() << sig << Bytes(pk.begin(), pk.end());
    } else if (kind == 1) {
        CKey k1 = fuzz_key(f, true);
        CKey k2 = fuzz_key(f, true);
        CPubKey pk1 = k1.GetPubKey(), pk2 = k2.GetPubKey();
        CScript redeem;
        redeem << OP_2 << Bytes(pk1.begin(), pk1.end()) << Bytes(pk2.begin(), pk2.end()) << OP_2 << OP_CHECKMULTISIG;
        bool wrap = f.bit();
        Bytes spk_b = wrap ? make_p2sh(Bytes(redeem.begin(), redeem.end())) : Bytes(redeem.begin(), redeem.end());
        spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
        int32_t ht = ecdsa_hts[f.pick(6)];
        Bytes s1 = sign_ecdsa_tx(k1, redeem, mtx, nIn, ht, amount, SigVersion::BASE, nullptr);
        Bytes s2 = sign_ecdsa_tx(k2, redeem, mtx, nIn, ht, amount, SigVersion::BASE, nullptr);
        size_t mut = f.pick(5);
        if (mut == 1) s1 = negate_der_s(s1);
        else if (mut == 2) std::swap(s1, s2);
        else if (mut == 3 && !s2.empty()) s2[s2.size() / 2] ^= 0x04;
        CScript ss;
        ss << (mut == 4 ? OP_1 : OP_0) << s1 << s2;
        if (wrap) ss << Bytes(redeem.begin(), redeem.end());
        mtx.vin[nIn].scriptSig = ss;
    } else if (kind == 2) {
        CKey key = fuzz_key(f, f.pick(4) != 0);
        CPubKey pk = key.GetPubKey();
        uint160 pkh = pk.GetID();
        Bytes prog(pkh.begin(), pkh.end());
        Bytes spk_b = make_wit_prog(0, prog);
        bool wrap = f.bit();
        if (wrap) {
            mtx.vin[nIn].scriptSig = CScript() << spk_b;
            spk_b = make_p2sh(spk_b);
        }
        spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
        CScript scriptCode;
        scriptCode << OP_DUP << OP_HASH160 << prog << OP_EQUALVERIFY << OP_CHECKSIG;
        PrecomputedTransactionData pre;
        pre.Init(mtx, std::vector<CTxOut>(spent), true);
        int32_t ht = ecdsa_hts[f.pick(6)];
        int64_t sign_amt = (f.pick(6) == 0) ? amount + 1 : amount;
        Bytes sig = sign_ecdsa_tx(key, scriptCode, mtx, nIn, ht, sign_amt, SigVersion::WITNESS_V0, &pre);
        size_t mut = f.pick(5);
        if (mut == 1) sig = negate_der_s(sig);
        else if (mut == 2 && !sig.empty()) sig[sig.size() / 2] ^= 0x02;
        else if (mut == 3 && !wrap) mtx.vin[nIn].scriptSig = CScript() << OP_1;
        mtx.vin[nIn].scriptWitness = CScriptWitness({sig, Bytes(pk.begin(), pk.end())});
    } else if (kind == 3) {
        CKey k1 = fuzz_key(f, true);
        CPubKey pk1 = k1.GetPubKey();
        CScript wscript;
        bool use_csep = f.bit();
        if (use_csep) wscript << OP_CODESEPARATOR << Bytes(pk1.begin(), pk1.end()) << OP_CHECKSIG;
        else wscript << Bytes(pk1.begin(), pk1.end()) << OP_CHECKSIG;
        Bytes ws_b(wscript.begin(), wscript.end());
        uint256 sh;
        CSHA256().Write(ws_b.data(), ws_b.size()).Finalize(sh.begin());
        Bytes spk_b = make_wit_prog(0, Bytes(sh.begin(), sh.end()));
        if (f.bit()) {
            mtx.vin[nIn].scriptSig = CScript() << spk_b;
            spk_b = make_p2sh(spk_b);
        }
        spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
        PrecomputedTransactionData pre;
        pre.Init(mtx, std::vector<CTxOut>(spent), true);
        int32_t ht = ecdsa_hts[f.pick(6)];
        CScript sc_sign = (use_csep && f.pick(5) != 0) ? CScript(ws_b.begin() + 1, ws_b.end()) : wscript;
        Bytes s1 = sign_ecdsa_tx(k1, sc_sign, mtx, nIn, ht, amount, SigVersion::WITNESS_V0, &pre);
        if (f.pick(5) == 0) s1 = negate_der_s(s1);
        mtx.vin[nIn].scriptWitness = CScriptWitness({s1, ws_b});
    } else if (kind == 4) {
        CKey key = fuzz_key(f, true);
        XOnlyPubKey int_pk(key.GetPubKey());
        bool has_mr = f.bit();
        uint256 mr = has_mr ? bytes_u256(f.exact(32)) : uint256{};
        if (has_mr && mr.IsNull()) mr.begin()[0] = 1;
        auto tweaked = int_pk.CreateTapTweak(has_mr ? &mr : nullptr);
        if (tweaked) {
            Bytes prog(tweaked->first.begin(), tweaked->first.end());
            Bytes spk_b = make_wit_prog(1, prog);
            spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
            PrecomputedTransactionData pre;
            pre.Init(mtx, std::vector<CTxOut>(spent), true);
            bool has_annex = f.pick(3) == 0;
            Bytes annex;
            if (has_annex) {
                annex = f.bytes(12);
                annex.insert(annex.begin(), 0x50);
            }
            ScriptExecutionData ed;
            ed.m_annex_init = true;
            ed.m_annex_present = has_annex;
            if (has_annex) ed.m_annex_hash = (HashWriter{} << annex).GetSHA256();
            uint8_t ht = tap_hts[f.pick(7)];
            Bytes sig = sign_schnorr_tx(f, key, mtx, nIn, ht, SigVersion::TAPROOT, pre, ed, &mr);
            size_t mut = f.pick(7);
            if (mut == 1 && sig.size() >= 64) sig[f.pick(64)] ^= 0x01;
            else if (mut == 2) { sig.resize(64); sig.push_back(0x00); }
            else if (mut == 3) { sig.resize(64); sig.push_back(0x04); }
            else if (mut == 4 && has_annex) annex.back() ^= 0xff;
            else if (mut == 5) sig = sign_schnorr_tx(f, key, mtx, nIn, ht, SigVersion::TAPROOT, pre, ed, nullptr);
            std::vector<Bytes> wit = {sig};
            if (has_annex) wit.push_back(annex);
            mtx.vin[nIn].scriptWitness = CScriptWitness(wit);
        }
    } else {
        CKey int_key = fuzz_key(f, true);
        CKey lk1 = fuzz_key(f, true);
        CKey lk2 = fuzz_key(f, true);
        XOnlyPubKey int_pk(int_key.GetPubKey());
        XOnlyPubKey xpk1(lk1.GetPubKey());
        XOnlyPubKey xpk2(lk2.GetPubKey());
        bool multi_a = f.bit();
        bool with_csep = !multi_a && f.bit();
        CScript leaf_script;
        if (multi_a) {
            leaf_script << Bytes(xpk1.begin(), xpk1.end()) << OP_CHECKSIG
                        << Bytes(xpk2.begin(), xpk2.end()) << OP_CHECKSIGADD
                        << OP_2 << OP_NUMEQUAL;
        } else if (with_csep) {
            leaf_script << OP_CODESEPARATOR << Bytes(xpk1.begin(), xpk1.end()) << OP_CHECKSIG;
        } else {
            leaf_script << Bytes(xpk1.begin(), xpk1.end()) << OP_CHECKSIG;
        }
        Bytes ls_b(leaf_script.begin(), leaf_script.end());
        size_t depth = f.pick(3);
        Bytes ctrl;
        ctrl.push_back(TAPROOT_LEAF_TAPSCRIPT);
        ctrl.insert(ctrl.end(), int_pk.begin(), int_pk.end());
        for (size_t d = 0; d < depth; ++d) {
            Bytes node = f.exact(32);
            ctrl.insert(ctrl.end(), node.begin(), node.end());
        }
        uint256 tapleaf = ComputeTapleafHash(TAPROOT_LEAF_TAPSCRIPT, ls_b);
        uint256 mroot = ComputeTaprootMerkleRoot(ctrl, tapleaf);
        auto tweaked = int_pk.CreateTapTweak(&mroot);
        if (tweaked) {
            if (tweaked->second) ctrl[0] |= 1;
            Bytes spk_b = make_wit_prog(1, Bytes(tweaked->first.begin(), tweaked->first.end()));
            spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
            PrecomputedTransactionData pre;
            pre.Init(mtx, std::vector<CTxOut>(spent), true);
            bool has_annex = f.pick(3) == 0;
            Bytes annex;
            if (has_annex) {
                annex = f.bytes(10);
                annex.insert(annex.begin(), 0x50);
            }
            ScriptExecutionData ed;
            ed.m_annex_init = true;
            ed.m_annex_present = has_annex;
            if (has_annex) ed.m_annex_hash = (HashWriter{} << annex).GetSHA256();
            ed.m_tapleaf_hash_init = true;
            ed.m_tapleaf_hash = tapleaf;
            ed.m_codeseparator_pos_init = true;
            ed.m_codeseparator_pos = with_csep ? 0U : 0xffffffffU;
            uint8_t ht = tap_hts[f.pick(7)];
            size_t mut = f.pick(7);
            if (mut == 1) ctrl[0] ^= 1;
            else if (mut == 2 && depth > 0) ctrl[33] ^= 0x80;
            else if (mut == 3 && with_csep) ed.m_codeseparator_pos = 0xffffffffU;
            std::vector<Bytes> wit;
            if (multi_a) {
                Bytes s1 = sign_schnorr_tx(f, lk1, mtx, nIn, ht, SigVersion::TAPSCRIPT, pre, ed, nullptr);
                Bytes s2 = sign_schnorr_tx(f, lk2, mtx, nIn, ht, SigVersion::TAPSCRIPT, pre, ed, nullptr);
                if (mut == 4 && s2.size() >= 64) s2[0] ^= 0x01;
                else if (mut == 5) s1.clear();
                wit = {s2, s1, ls_b, ctrl};
            } else {
                Bytes s1 = sign_schnorr_tx(f, lk1, mtx, nIn, ht, SigVersion::TAPSCRIPT, pre, ed, nullptr);
                if (mut == 4 && s1.size() >= 64) s1[10] ^= 0x01;
                else if (mut == 5) s1.clear();
                else if (mut == 6) { s1.resize(64); s1.push_back(0x80); }
                wit = {s1, ls_b, ctrl};
            }
            if (has_annex) wit.push_back(annex);
            mtx.vin[nIn].scriptWitness = CScriptWitness(wit);
        }
    }

    W w;
    write_tx(w, mtx);
    write_txouts(w, spent);
    w.u64(nIn);
    w.u64(static_cast<uint64_t>(amount));
    w.u64(flags.as_int());
    w.u64(use_pre ? 1 : 0);
    return w.b;
}

Bytes fuzz_sigop_script(FuzzIn& f)
{
    if (f.pick(4) == 0) return f.bytes(40);
    Bytes s;
    size_t ops = f.pick(12);
    for (size_t i = 0; i < ops; ++i) {
        size_t k = f.pick(12);
        if (k == 0) s.push_back(OP_CHECKSIG);
        else if (k == 1) s.push_back(OP_CHECKSIGVERIFY);
        else if (k == 2) s.push_back(OP_CHECKMULTISIG);
        else if (k == 3) s.push_back(OP_CHECKMULTISIGVERIFY);
        else if (k == 4) s.push_back(static_cast<unsigned char>(OP_1 + f.pick(16)));
        else if (k == 5) s.push_back(OP_0);
        else if (k == 6) s.push_back(OP_1NEGATE);
        else if (k == 7) s.push_back(OP_DUP);
        else if (k == 8) {
            Bytes d = f.bytes(6);
            if (!d.empty()) {
                s.push_back(static_cast<unsigned char>(d.size()));
                s.insert(s.end(), d.begin(), d.end());
            }
        } else if (k == 9) s.push_back(OP_HASH160);
        else if (k == 10) s.push_back(OP_CHECKSIGADD);
        else {
            s.push_back(OP_PUSHDATA1);
            s.push_back(10);
            s.push_back(OP_CHECKSIG);
            break;
        }
    }
    return s;
}

Bytes build_sigops_rec(FuzzIn& f)
{
    static const script_verify_flags flag_choices[4] = {
        SCRIPT_VERIFY_NONE,
        SCRIPT_VERIFY_P2SH,
        SCRIPT_VERIFY_P2SH | SCRIPT_VERIFY_WITNESS,
        SCRIPT_VERIFY_P2SH | SCRIPT_VERIFY_WITNESS | SCRIPT_VERIFY_TAPROOT,
    };
    uint64_t submode = f.bit() ? 1 : 0;
    W w;
    w.u64(submode);
    if (submode == 0) {
        size_t kind = f.pick(9);
        Bytes ss, spk;
        std::vector<Bytes> wit;
        if (kind == 0) {
            spk = fuzz_sigop_script(f);
            ss = fuzz_sigop_script(f);
        } else if (kind == 1) {
            Bytes redeem = fuzz_sigop_script(f);
            spk = make_p2sh(redeem);
            ss = push_bytes(f.bytes(8));
            Bytes pr = push_bytes(redeem);
            ss.insert(ss.end(), pr.begin(), pr.end());
            if (f.pick(4) == 0) ss.insert(ss.begin(), OP_NOP);
            if (f.pick(6) == 0) ss.push_back(OP_1);
        } else if (kind == 2) {
            spk = make_wit_prog(0, f.exact(20));
            wit = {f.bytes(72), f.bytes(33)};
        } else if (kind == 3) {
            Bytes ws = fuzz_sigop_script(f);
            uint256 sh;
            CSHA256().Write(ws.data(), ws.size()).Finalize(sh.begin());
            spk = make_wit_prog(0, Bytes(sh.begin(), sh.end()));
            if (f.pick(5) == 0) wit = {};
            else wit = {f.bytes(10), ws};
        } else if (kind == 4) {
            Bytes inner = make_wit_prog(0, f.exact(20));
            spk = make_p2sh(inner);
            ss = push_bytes(inner);
            if (f.pick(4) == 0) ss.insert(ss.begin(), OP_DUP);
            wit = {f.bytes(72), f.bytes(33)};
        } else if (kind == 5) {
            Bytes ws = fuzz_sigop_script(f);
            uint256 sh;
            CSHA256().Write(ws.data(), ws.size()).Finalize(sh.begin());
            Bytes inner = make_wit_prog(0, Bytes(sh.begin(), sh.end()));
            spk = make_p2sh(inner);
            ss = push_bytes(inner);
            wit = (f.pick(5) == 0) ? std::vector<Bytes>{} : std::vector<Bytes>{{0x01}, ws};
        } else if (kind == 6) {
            spk = make_wit_prog(1, f.exact(32));
            wit = {f.exact(64)};
        } else if (kind == 7) {
            int wv = static_cast<int>(2 + f.pick(15));
            spk = make_wit_prog(wv, f.exact(2 + f.pick(38)));
            wit = {fuzz_sigop_script(f)};
        } else {
            uint8_t ms_op = f.bit() ? OP_CHECKMULTISIG : OP_CHECKMULTISIGVERIFY;
            size_t edge = f.pick(4);
            uint8_t n_op = OP_16;
            if (edge == 0) n_op = OP_16;
            else if (edge == 1) n_op = OP_1;
            else if (edge == 2) n_op = OP_0;
            else n_op = OP_NOP;
            Bytes ms_sc = {n_op, ms_op};
            size_t wrap = f.pick(3);
            if (wrap == 0) {
                spk = ms_sc;
            } else if (wrap == 1) {
                spk = make_p2sh(ms_sc);
                ss = push_bytes(ms_sc);
            } else {
                uint256 sh;
                CSHA256().Write(ms_sc.data(), ms_sc.size()).Finalize(sh.begin());
                spk = make_wit_prog(0, Bytes(sh.begin(), sh.end()));
                wit = {Bytes{0x01}, ms_sc};
            }
        }
        w.bytes(ss);
        w.bytes(spk);
        w.list_bytes(wit);
        w.u64(flag_choices[f.pick(4)].as_int());
        return w.b;
    } else {
        bool is_cb = (f.pick(6) == 0);
        size_t nin = is_cb ? 1 : (1 + f.pick(4));
        size_t nout = 1 + f.pick(3);
        CMutableTransaction mtx;
        mtx.version = 2;
        mtx.nLockTime = 0;
        mtx.vin.resize(nin);
        std::vector<CTxOut> spent;
        for (size_t k = 0; k < nin; ++k) {
            if (is_cb) {
                mtx.vin[k].prevout = COutPoint(Txid::FromUint256(uint256::ZERO), 0xffffffffU);
                Bytes cbss = fuzz_sigop_script(f);
                mtx.vin[k].scriptSig = CScript(cbss.begin(), cbss.end());
                spent.emplace_back(5000, CScript());
            } else {
                Bytes th = f.exact(32);
                th[0] = static_cast<unsigned char>(k);
                mtx.vin[k].prevout = COutPoint(Txid::FromUint256(bytes_u256(th)), static_cast<uint32_t>(k));
                size_t tk = f.pick(7);
                Bytes ss, spk;
                std::vector<Bytes> wit;
                if (tk == 0) {
                    spk = fuzz_sigop_script(f);
                    ss = fuzz_sigop_script(f);
                } else if (tk == 1) {
                    Bytes redeem = fuzz_sigop_script(f);
                    spk = make_p2sh(redeem);
                    ss = push_bytes(redeem);
                    if (f.pick(4) == 0) ss.insert(ss.begin(), OP_ADD);
                } else if (tk == 2) {
                    spk = make_wit_prog(0, f.exact(20));
                    wit = {f.bytes(71), f.bytes(33)};
                } else if (tk == 3) {
                    Bytes ws = fuzz_sigop_script(f);
                    uint256 sh;
                    CSHA256().Write(ws.data(), ws.size()).Finalize(sh.begin());
                    spk = make_wit_prog(0, Bytes(sh.begin(), sh.end()));
                    wit = {f.bytes(5), ws};
                } else if (tk == 4) {
                    Bytes inner = make_wit_prog(0, f.exact(20));
                    spk = make_p2sh(inner);
                    ss = push_bytes(inner);
                    wit = {f.bytes(71), f.bytes(33)};
                } else if (tk == 5) {
                    Bytes ws = fuzz_sigop_script(f);
                    uint256 sh;
                    CSHA256().Write(ws.data(), ws.size()).Finalize(sh.begin());
                    Bytes inner = make_wit_prog(0, Bytes(sh.begin(), sh.end()));
                    spk = make_p2sh(inner);
                    ss = push_bytes(inner);
                    wit = {ws};
                } else {
                    spk = make_wit_prog(1, f.exact(32));
                    wit = {f.exact(64)};
                }
                if (!spk.empty() && spk[0] == OP_RETURN) spk[0] = OP_NOP;
                if (spk.size() > MAX_SCRIPT_SIZE) spk.resize(MAX_SCRIPT_SIZE);
                mtx.vin[k].scriptSig = CScript(ss.begin(), ss.end());
                mtx.vin[k].scriptWitness = CScriptWitness(wit);
                spent.emplace_back(static_cast<int64_t>(1000 + f.pick(10000)), CScript(spk.begin(), spk.end()));
            }
        }
        mtx.vout.resize(nout);
        for (size_t k = 0; k < nout; ++k) {
            Bytes ospk = fuzz_sigop_script(f);
            mtx.vout[k] = CTxOut(1000, CScript(ospk.begin(), ospk.end()));
        }
        write_tx(w, mtx);
        write_txouts(w, spent);
        w.u64(flag_choices[f.pick(4)].as_int());
        return w.b;
    }
}

CKey fuzz_key_short(FuzzIn& f, uint8_t tag, bool compressed)
{
    Bytes seed = f.exact(4);
    seed.push_back(tag);
    uint256 h;
    CSHA256().Write(seed.data(), seed.size()).Finalize(h.begin());
    CKey k;
    k.Set(h.begin(), h.end(), compressed);
    if (!k.IsValid()) {
        unsigned char one[32] = {0};
        one[31] = static_cast<unsigned char>(tag ? tag : 1);
        k.Set(one, one + 32, compressed);
    }
    return k;
}

Bytes build_sigcache_rec(FuzzIn& f)
{
    static const int32_t ecdsa_hts[] = {SIGHASH_ALL, SIGHASH_NONE, SIGHASH_SINGLE, SIGHASH_ALL | SIGHASH_ANYONECANPAY};
    static const uint8_t tap_hts[] = {SIGHASH_DEFAULT, SIGHASH_ALL, SIGHASH_NONE, SIGHASH_ALL | SIGHASH_ANYONECANPAY};

    size_t sc_mode = f.pick(4);
    bool no_store = f.bit();
    uint64_t store2 = f.bit() ? 1 : 0;
    bool alt_sv = f.bit();
    int32_t ht1 = ecdsa_hts[f.pick(4)];
    uint8_t tht1 = tap_hts[f.pick(4)];
    bool extra_bad = f.bit();
    bool compressed = !f.bit();

    size_t nin = 1 + f.pick(2);
    size_t nout = nin + f.pick(2);
    size_t nIn = f.pick(nin);
    CMutableTransaction mtx;
    mtx.version = static_cast<uint32_t>(1 + f.pick(3));
    mtx.nLockTime = f.u32();
    mtx.vin.resize(nin);
    std::vector<CTxOut> spent;
    for (size_t k = 0; k < nin; ++k) {
        Bytes txid_seed = f.exact(4);
        txid_seed.push_back(static_cast<unsigned char>(k));
        uint256 th;
        CSHA256().Write(txid_seed.data(), txid_seed.size()).Finalize(th.begin());
        mtx.vin[k].prevout = COutPoint(Txid::FromUint256(th), static_cast<uint32_t>(k));
        mtx.vin[k].nSequence = f.u32();
        Bytes dspk = make_wit_prog(1, u256_bytes(th));
        spent.emplace_back(static_cast<int64_t>(1000 + (f.u32() % 1000000U)), CScript(dspk.begin(), dspk.end()));
    }
    mtx.vout.resize(nout);
    for (size_t k = 0; k < nout; ++k) {
        Bytes ospk = {OP_1};
        mtx.vout[k] = CTxOut(static_cast<int64_t>(500 + (f.u32() % 1000000U)), CScript(ospk.begin(), ospk.end()));
    }
    int64_t amount = spent[nIn].nValue;
    PrecomputedTransactionData pre;
    pre.Init(mtx, std::vector<CTxOut>(spent), true);

    CKey k1 = fuzz_key_short(f, 1, (sc_mode == 1 || sc_mode == 2) ? true : compressed);
    CPubKey pk1 = k1.GetPubKey();
    XOnlyPubKey xpk1(pk1);
    CScript sc1 = CScript() << Bytes(pk1.begin(), pk1.end()) << OP_CHECKSIG;

    uint256 leaf1 = ComputeTapleafHash(TAPROOT_LEAF_TAPSCRIPT, Bytes{OP_1});
    ScriptExecutionData ed_tr;
    ed_tr.m_annex_init = true;
    ed_tr.m_annex_present = false;
    ScriptExecutionData ed_ts = ed_tr;
    ed_ts.m_tapleaf_hash_init = true;
    ed_ts.m_tapleaf_hash = leaf1;
    ed_ts.m_codeseparator_pos_init = true;
    ed_ts.m_codeseparator_pos = 0xffffffffU;

    W w;
    write_tx(w, mtx);
    write_txouts(w, spent);
    w.u64(nIn);
    w.u64(static_cast<uint64_t>(amount));

    if (sc_mode == 0) {
        SigVersion esv = alt_sv ? SigVersion::WITNESS_V0 : SigVersion::BASE;
        Bytes esig1 = sign_ecdsa_tx(k1, sc1, mtx, nIn, ht1, amount, esv, &pre);
        if (no_store) {
            w.u64(1);
            w.u64(0); w.u64(0);
            w.bytes(esig1); w.bytes(Bytes(pk1.begin(), pk1.end()));
            w.bytes(Bytes(sc1.begin(), sc1.end()));
            w.u64(esv == SigVersion::WITNESS_V0 ? 1 : 0);
        } else {
            w.u64(2);
            w.u64(0); w.u64(1);
            w.bytes(esig1); w.bytes(Bytes(pk1.begin(), pk1.end()));
            w.bytes(Bytes(sc1.begin(), sc1.end()));
            w.u64(esv == SigVersion::WITNESS_V0 ? 1 : 0);
            w.u64(0); w.u64(store2);
            w.bytes(esig1); w.bytes(Bytes(pk1.begin(), pk1.end()));
            w.bytes(Bytes(sc1.begin(), sc1.end()));
            w.u64(esv == SigVersion::WITNESS_V0 ? 1 : 0);
        }
    } else if (sc_mode == 1) {
        SigVersion ssv = alt_sv ? SigVersion::TAPSCRIPT : SigVersion::TAPROOT;
        const ScriptExecutionData& ed = alt_sv ? ed_ts : ed_tr;
        Bytes ssig_bad = sign_schnorr_tx(f, k1, mtx, nIn, tht1, ssv, pre, ed, nullptr);
        if (ssig_bad.size() >= 64) ssig_bad[12] ^= 0x01;
        uint64_t sv_id = alt_sv ? 3 : 2;
        Bytes lb = alt_sv ? u256_bytes(leaf1) : Bytes(32, 0);
        w.u64(extra_bad ? 2 : 1);
        w.u64(1); w.u64(store2);
        w.bytes(ssig_bad); w.bytes(Bytes(xpk1.begin(), xpk1.end()));
        w.u64(sv_id); w.bytes(lb);
        if (extra_bad) {
            w.u64(1); w.u64(1);
            w.bytes(f.bytes(63)); w.bytes(Bytes(xpk1.begin(), xpk1.end()));
            w.u64(sv_id); w.bytes(lb);
        }
    } else if (sc_mode == 2) {
        SigVersion ssv = alt_sv ? SigVersion::TAPSCRIPT : SigVersion::TAPROOT;
        const ScriptExecutionData& ed = alt_sv ? ed_ts : ed_tr;
        Bytes ssig1 = sign_schnorr_tx(f, k1, mtx, nIn, tht1, ssv, pre, ed, nullptr);
        uint64_t sv_id = alt_sv ? 3 : 2;
        Bytes lb = alt_sv ? u256_bytes(leaf1) : Bytes(32, 0);
        if (no_store) {
            w.u64(1);
            w.u64(1); w.u64(0);
            w.bytes(ssig1); w.bytes(Bytes(xpk1.begin(), xpk1.end()));
            w.u64(sv_id); w.bytes(lb);
        } else {
            w.u64(2);
            w.u64(1); w.u64(1);
            w.bytes(ssig1); w.bytes(Bytes(xpk1.begin(), xpk1.end()));
            w.u64(sv_id); w.bytes(lb);
            w.u64(1); w.u64(store2);
            w.bytes(ssig1); w.bytes(Bytes(xpk1.begin(), xpk1.end()));
            w.u64(sv_id); w.bytes(lb);
        }
    } else {
        SigVersion esv = alt_sv ? SigVersion::WITNESS_V0 : SigVersion::BASE;
        Bytes esig_bad = sign_ecdsa_tx(k1, sc1, mtx, nIn, ht1, amount, esv, &pre);
        if (esig_bad.size() > 10) esig_bad[esig_bad.size() / 2] ^= 0x01;
        w.u64(extra_bad ? 2 : 1);
        w.u64(0); w.u64(store2);
        w.bytes(esig_bad); w.bytes(Bytes(pk1.begin(), pk1.end()));
        w.bytes(Bytes(sc1.begin(), sc1.end()));
        w.u64(esv == SigVersion::WITNESS_V0 ? 1 : 0);
        if (extra_bad) {
            w.u64(0); w.u64(1);
            w.bytes(Bytes{}); w.bytes(Bytes{0x05, 0x01});
            w.bytes(Bytes(sc1.begin(), sc1.end()));
            w.u64(esv == SigVersion::WITNESS_V0 ? 1 : 0);
        }
    }
    return w.b;
}

Bytes build_solver_rec(FuzzIn& f)
{
    W w;
    if (f.pick(3) == 2) {
        w.u64(1);
        uint64_t dk = f.pick(9);
        Bytes arg1;
        uint64_t arg2 = 0;
        std::vector<Bytes> keys;
        if (dk == 0 || dk == 1 || dk == 2) {
            arg1 = f.exact(20);
        } else if (dk == 3 || dk == 4) {
            arg1 = f.exact(32);
        } else if (dk == 5) {
            arg1 = {};
        } else if (dk == 6) {
            CPubKey pk = fuzz_key(f, f.bit()).GetPubKey();
            arg1.assign(pk.begin(), pk.end());
        } else if (dk == 7) {
            size_t nk = 1 + f.pick(20);
            arg2 = 1 + f.pick(nk);
            for (size_t j = 0; j < nk; ++j) {
                CPubKey pk = fuzz_key(f, f.pick(3) != 0).GetPubKey();
                keys.emplace_back(pk.begin(), pk.end());
            }
        } else {
            arg2 = 2 + f.pick(15);
            arg1 = f.exact(2 + f.pick(39));
        }
        w.u64(dk);
        w.bytes(arg1);
        w.u64(arg2);
        w.list_bytes(keys);
        return w.b;
    }
    w.u64(0);
    CScript sc;
    size_t kind = f.pick(16);
    if (kind == 0) {
        bool comp = f.bit();
        Bytes pk = f.exact(comp ? 33 : 65);
        if (f.pick(4) != 0) pk[0] = comp ? (f.bit() ? 0x02 : 0x03) : 0x04;
        sc << pk << OP_CHECKSIG;
    } else if (kind == 1) {
        sc << OP_DUP << OP_HASH160 << f.exact(20) << OP_EQUALVERIFY << OP_CHECKSIG;
    } else if (kind == 2) {
        sc << OP_HASH160 << f.exact(20) << OP_EQUAL;
    } else if (kind == 3) {
        size_t nk = 1 + f.pick(5);
        size_t req = 1 + f.pick(nk);
        if (f.pick(6) == 0) req = nk + 1;
        sc << static_cast<int64_t>(req);
        for (size_t j = 0; j < nk; ++j) {
            size_t kl = (f.pick(5) == 0) ? 32 : (f.bit() ? 33 : 65);
            Bytes pk = f.exact(kl);
            if (kl == 33 && f.bit()) pk[0] = f.bit() ? 0x02 : 0x03;
            else if (kl == 65 && f.bit()) pk[0] = 0x04;
            sc << pk;
        }
        sc << static_cast<int64_t>(nk) << OP_CHECKMULTISIG;
    } else if (kind == 4) {
        sc << OP_RETURN;
        size_t np = f.pick(4);
        for (size_t j = 0; j < np; ++j) sc << f.bytes(12);
        if (f.pick(5) == 0) sc << OP_ADD;
    } else if (kind == 5) {
        Bytes b = make_wit_prog(0, f.exact(f.pick(4) == 0 ? 21 : 20));
        sc = CScript(b.begin(), b.end());
    } else if (kind == 6) {
        Bytes b = make_wit_prog(0, f.exact(f.pick(4) == 0 ? 31 : 32));
        sc = CScript(b.begin(), b.end());
    } else if (kind == 7) {
        Bytes b = make_wit_prog(1, f.exact(f.pick(4) == 0 ? 20 : 32));
        sc = CScript(b.begin(), b.end());
    } else if (kind == 8) {
        Bytes b = make_wit_prog(1, {0x4e, 0x73});
        sc = CScript(b.begin(), b.end());
    } else if (kind == 9) {
        int ver = static_cast<int>(f.pick(17));
        size_t esel = f.pick(4);
        size_t plen = 20;
        if (esel == 0) {
            ver = static_cast<int>(2 + f.pick(15));
            plen = 1;
        } else if (esel == 1) {
            ver = static_cast<int>(2 + f.pick(15));
            plen = 41;
        } else if (esel == 2) {
            static const size_t edge_lens[] = {0, 2, 20, 32, 40, 42};
            plen = edge_lens[f.pick(6)];
        } else {
            plen = f.pick(46);
        }
        Bytes b = make_wit_prog(ver, f.exact(plen));
        sc = CScript(b.begin(), b.end());
    } else if (kind == 10 || kind == 11) {
        size_t nk = 1 + f.pick(5);
        size_t req = 1 + f.pick(nk);
        if (f.pick(5) == 0) req = nk + 1;
        for (size_t j = 0; j < nk; ++j) {
            size_t kl = (f.pick(6) == 0) ? 33 : 32;
            sc << f.exact(kl) << (j == 0 ? OP_CHECKSIG : OP_CHECKSIGADD);
        }
        sc << static_cast<int64_t>(req) << (f.pick(6) == 0 ? OP_EQUAL : OP_NUMEQUAL);
    } else if (kind == 12) {
        Bytes raw = f.bytes(48);
        sc = CScript(raw.begin(), raw.end());
    } else if (kind == 14) {
        size_t sub = f.pick(4);
        if (sub == 0 || sub == 1) {
            uint8_t gate = f.u8();
            if ((gate & 0x0f) == 0) {
                Bytes key32(32, f.u8());
                size_t nk = (sub == 0) ? 1000 : 999;
                for (size_t j = 0; j < nk; ++j) {
                    sc << key32 << (j == 0 ? OP_CHECKSIG : OP_CHECKSIGADD);
                }
                sc << static_cast<int64_t>(1 + f.pick(3)) << OP_NUMEQUAL;
            } else {
                Bytes key32(32, gate);
                sc << key32 << OP_CHECKSIG << static_cast<int64_t>(1) << OP_NUMEQUAL;
            }
        } else if (sub == 2) {
            Bytes key32(32, f.u8());
            sc << key32 << OP_CHECKSIG;
            sc.push_back(32);
            sc.insert(sc.end(), key32.begin(), key32.end());
            sc.push_back(OP_NUMEQUAL);
        } else {
            if (f.bit()) sc << OP_1 << OP_NUMEQUAL;
        }
    } else {
        size_t nk = 1 + f.pick(20);
        size_t req = 1 + f.pick(nk);
        std::vector<CPubKey> pks;
        for (size_t j = 0; j < nk; ++j) pks.push_back(fuzz_key(f, true).GetPubKey());
        sc = GetScriptForMultisig(static_cast<int>(req), pks);
    }
    w.bytes(Bytes(sc.begin(), sc.end()));
    return w.b;
}

Bytes build_extract_rec(FuzzIn& f)
{
    size_t nin = 1 + f.pick(2);
    size_t nout = 1 + f.pick(2);
    size_t nIn = f.pick(nin);
    auto mtx = fuzz_tx(f, nin, nout, false);
    for (auto& ti : mtx.vin) {
        ti.scriptSig.clear();
        ti.scriptWitness = CScriptWitness{};
    }
    std::vector<CTxOut> spent;
    for (size_t k = 0; k < nin; ++k) {
        int64_t val = static_cast<int64_t>(1000 + (f.u64() % 1000000ULL));
        spent.emplace_back(val, CScript() << OP_1);
    }
    int64_t amount = spent[nIn].nValue;
    CKey k1 = fuzz_key(f, f.bit()), k2 = fuzz_key(f, true), k3 = fuzz_key(f, true);
    CPubKey pk1 = k1.GetPubKey(), pk2 = k2.GetPubKey(), pk3 = k3.GetPubKey();
    CScript ms = GetScriptForMultisig(1 + static_cast<int>(f.pick(3)), {pk1, pk2, pk3});
    size_t tmpl = f.pick(8);
    CScript spk;
    CScript code;
    CScript inner;
    SigVersion sv = SigVersion::BASE;
    if (tmpl == 0) {
        spk = GetScriptForRawPubKey(pk1);
        code = spk;
    } else if (tmpl == 1) {
        spk = GetScriptForDestination(PKHash(pk1));
        code = spk;
    } else if (tmpl == 2) {
        spk = ms;
        code = ms;
    } else if (tmpl == 3) {
        spk = GetScriptForDestination(ScriptHash(ms));
        code = ms;
        inner = ms;
    } else if (tmpl == 4) {
        spk = GetScriptForDestination(WitnessV0KeyHash(pk1));
        code = GetScriptForDestination(PKHash(pk1));
        sv = SigVersion::WITNESS_V0;
    } else if (tmpl == 5 || tmpl == 6) {
        CScript wsh = GetScriptForDestination(WitnessV0ScriptHash(ms));
        spk = tmpl == 5 ? wsh : GetScriptForDestination(ScriptHash(wsh));
        code = ms;
        inner = wsh;
        sv = SigVersion::WITNESS_V0;
    } else {
        size_t tail = f.pick(3);
        spk = CScript() << ToByteVector(pk1) << OP_CHECKSIGVERIFY;
        if (tail == 0) spk << OP_0;
        else if (tail == 1) spk << ToByteVector(pk2) << OP_CHECKSIG;
        else spk << OP_1;
        code = spk;
    }
    spent[nIn].scriptPubKey = spk;
    PrecomputedTransactionData pre;
    pre.Init(mtx, std::vector<CTxOut>(spent), true);
    const PrecomputedTransactionData* prep = sv == SigVersion::WITNESS_V0 ? &pre : nullptr;
    Bytes s1 = sign_ecdsa_tx(k1, code, mtx, nIn, SIGHASH_ALL, amount, sv, prep);
    Bytes s2 = sign_ecdsa_tx(k2, code, mtx, nIn, SIGHASH_ALL, amount, sv, prep);
    Bytes s3 = sign_ecdsa_tx(k3, code, mtx, nIn, SIGHASH_ALL, amount, sv, prep);
    Bytes bad = s1;
    if (!bad.empty()) bad[bad.size() / 2] ^= 0x01;
    std::vector<Bytes> pool = {s1, s2, s3, ToByteVector(pk1), ToByteVector(pk2), ToByteVector(pk3),
                               Bytes(ms.begin(), ms.end()), Bytes{}, Bytes{0x01}, bad, f.bytes(8)};
    CScript ss;
    size_t nss = f.pick(6);
    for (size_t i = 0; i < nss; ++i) ss << pool[f.pick(pool.size())];
    if (!inner.empty() && f.pick(4) != 0) ss << ToByteVector(inner);
    mtx.vin[nIn].scriptSig = ss;
    if (sv == SigVersion::WITNESS_V0) {
        std::vector<Bytes> wit;
        size_t nw = f.pick(6);
        for (size_t i = 0; i < nw; ++i) wit.push_back(pool[f.pick(pool.size())]);
        if (tmpl != 4 && f.pick(4) != 0) wit.push_back(Bytes(ms.begin(), ms.end()));
        mtx.vin[nIn].scriptWitness = CScriptWitness(wit);
        if ((tmpl == 4 || tmpl == 5) && f.pick(4) != 0) mtx.vin[nIn].scriptSig.clear();
    }
    W w;
    w.u64(3);
    write_tx(w, mtx);
    write_txouts(w, spent);
    w.u64(nIn);
    w.u64(static_cast<uint64_t>(amount));
    w.list_bytes({});
    w.list_bytes({});
    write_sigmap(w, {});
    write_sigmap(w, {});
    for (int i = 0; i < 7; ++i) w.bytes({});
    return w.b;
}

Bytes build_sign_rec(FuzzIn& f)
{
    size_t msel = f.pick(5);
    if (msel == 3) return build_extract_rec(f);
    if (msel == 1) {
        CMutableTransaction mtx;
        mtx.version = 2;
        mtx.nLockTime = 0;
        mtx.vin.resize(1);
        mtx.vin[0].prevout = COutPoint(Txid::FromUint256(uint256::ONE), 0);
        mtx.vin[0].nSequence = CTxIn::SEQUENCE_FINAL;
        mtx.vout.resize(1);
        mtx.vout[0] = CTxOut(1000, CScript() << OP_1);
        std::vector<CTxOut> spent;
        CScript spk = CScript() << OP_DUP << OP_HASH160 << f.exact(20) << OP_EQUALVERIFY << OP_CHECKSIG;
        spent.emplace_back(5000, spk);
        W w;
        w.u64(2);
        write_tx(w, mtx);
        write_txouts(w, spent);
        w.u64(0);
        w.u64(5000);
        w.list_bytes({});
        w.list_bytes({});
        write_sigmap(w, {});
        write_sigmap(w, {});
        w.bytes({});
        w.bytes({});
        w.bytes({});
        w.bytes({});
        w.bytes({});
        w.bytes({});
        w.bytes({});
        return w.b;
    }
    uint64_t mode = 0;
    if (msel == 2) {
        mode = 1;
    } else {
        mode = 0;
    }
    size_t kind = f.pick(11);
    size_t nin = 1 + f.pick(2);
    size_t nout = 1 + f.pick(2);
    size_t nIn = f.pick(nin);
    auto mtx = fuzz_tx(f, nin, nout, false);
    for (auto& ti : mtx.vin) {
        ti.scriptSig.clear();
        ti.scriptWitness = CScriptWitness{};
    }
    std::vector<CTxOut> spent;
    for (size_t k = 0; k < nin; ++k) {
        int64_t val = static_cast<int64_t>(1000 + (f.u64() % 1000000ULL));
        Bytes dspk = {OP_1};
        spent.emplace_back(val, CScript(dspk.begin(), dspk.end()));
    }
    int64_t amount = spent[nIn].nValue;
    std::vector<Bytes> pks;
    std::vector<Bytes> scripts;
    std::vector<std::pair<Bytes, Bytes>> sigsA, sigsB;
    Bytes trKpSig, trIntKey, trMroot, trLeafScript, trCtrl, trLeafPk, trLeafSig;

    if (kind == 0) {
        CKey k = fuzz_key(f, f.bit());
        CPubKey pk = k.GetPubKey();
        Bytes pkb(pk.begin(), pk.end());
        CScript spk = GetScriptForRawPubKey(pk);
        spent[nIn].scriptPubKey = spk;
        pks.push_back(pkb);
        if (mode == 0 && f.pick(4) != 0) {
            Bytes sig = sign_ecdsa_tx(k, spk, mtx, nIn, SIGHASH_ALL, amount, SigVersion::BASE, nullptr);
            if (f.pick(5) == 0 && !sig.empty()) sig[sig.size() / 2] ^= 0x01;
            sigsA.emplace_back(pkb, sig);
        }
    } else if (kind == 1) {
        CKey k = fuzz_key(f, f.bit());
        CPubKey pk = k.GetPubKey();
        Bytes pkb(pk.begin(), pk.end());
        CScript spk = GetScriptForDestination(PKHash(pk));
        spent[nIn].scriptPubKey = spk;
        if (f.pick(6) != 0) pks.push_back(pkb);
        if (mode == 0 && f.pick(4) != 0) {
            Bytes sig = sign_ecdsa_tx(k, spk, mtx, nIn, SIGHASH_ALL, amount, SigVersion::BASE, nullptr);
            sigsA.emplace_back(pkb, sig);
        }
    } else if (kind == 2 || kind == 3) {
        CKey k1 = fuzz_key(f, true), k2 = fuzz_key(f, true), k3 = fuzz_key(f, true);
        CPubKey pk1 = k1.GetPubKey(), pk2 = k2.GetPubKey(), pk3 = k3.GetPubKey();
        Bytes b1(pk1.begin(), pk1.end()), b2(pk2.begin(), pk2.end()), b3(pk3.begin(), pk3.end());
        CScript ms = GetScriptForMultisig(2 + static_cast<int>(f.pick(2)), {pk1, pk2, pk3});
        Bytes msb(ms.begin(), ms.end());
        if (kind == 3) {
            Bytes spk_b = make_p2sh(msb);
            spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
            scripts.push_back(msb);
        } else {
            spent[nIn].scriptPubKey = ms;
        }
        pks.push_back(b1); pks.push_back(b2); pks.push_back(b3);
        if (mode == 0) {
            Bytes s1 = sign_ecdsa_tx(k1, ms, mtx, nIn, SIGHASH_ALL, amount, SigVersion::BASE, nullptr);
            Bytes s2 = sign_ecdsa_tx(k2, ms, mtx, nIn, SIGHASH_ALL, amount, SigVersion::BASE, nullptr);
            Bytes s3 = sign_ecdsa_tx(k3, ms, mtx, nIn, SIGHASH_ALL, amount, SigVersion::BASE, nullptr);
            size_t pat = f.pick(4);
            if (pat == 0) { sigsA.emplace_back(b1, s1); sigsB.emplace_back(b3, s3); }
            else if (pat == 1) { sigsA.emplace_back(b2, s2); }
            else if (pat == 2) { sigsA.emplace_back(b1, s1); sigsB.emplace_back(b1, s1); sigsB.emplace_back(b2, s2); }
            else { sigsA.emplace_back(b1, s1); sigsA.emplace_back(b2, s2); sigsB.emplace_back(b3, s3); }
        }
    } else if (kind == 4 || kind == 5) {
        CKey k = fuzz_key(f, true);
        CPubKey pk = k.GetPubKey();
        Bytes pkb(pk.begin(), pk.end());
        CScript wpkh = GetScriptForDestination(WitnessV0KeyHash(pk));
        Bytes wpkh_b(wpkh.begin(), wpkh.end());
        if (kind == 5) {
            Bytes spk_b = make_p2sh(wpkh_b);
            spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
            scripts.push_back(wpkh_b);
        } else {
            spent[nIn].scriptPubKey = wpkh;
        }
        pks.push_back(pkb);
        if (mode == 0 && f.pick(5) != 0) {
            CScript sc = GetScriptForDestination(PKHash(pk));
            PrecomputedTransactionData pre;
            pre.Init(mtx, std::vector<CTxOut>(spent), true);
            Bytes sig = sign_ecdsa_tx(k, sc, mtx, nIn, SIGHASH_ALL, amount, SigVersion::WITNESS_V0, &pre);
            sigsB.emplace_back(pkb, sig);
        }
    } else if (kind == 6 || kind == 7) {
        CKey k1 = fuzz_key(f, true), k2 = fuzz_key(f, true), k3 = fuzz_key(f, true);
        CPubKey pk1 = k1.GetPubKey(), pk2 = k2.GetPubKey(), pk3 = k3.GetPubKey();
        Bytes b1(pk1.begin(), pk1.end()), b2(pk2.begin(), pk2.end()), b3(pk3.begin(), pk3.end());
        CScript ws = GetScriptForMultisig(2 + static_cast<int>(f.pick(2)), {pk1, pk2, pk3});
        Bytes wsb(ws.begin(), ws.end());
        CScript wsh = GetScriptForDestination(WitnessV0ScriptHash(ws));
        Bytes wsh_b(wsh.begin(), wsh.end());
        if (kind == 7) {
            Bytes spk_b = make_p2sh(wsh_b);
            spent[nIn].scriptPubKey = CScript(spk_b.begin(), spk_b.end());
            scripts.push_back(wsh_b);
        } else {
            spent[nIn].scriptPubKey = wsh;
        }
        scripts.push_back(wsb);
        pks.push_back(b1); pks.push_back(b2); pks.push_back(b3);
        if (mode == 0) {
            PrecomputedTransactionData pre;
            pre.Init(mtx, std::vector<CTxOut>(spent), true);
            Bytes s1 = sign_ecdsa_tx(k1, ws, mtx, nIn, SIGHASH_ALL, amount, SigVersion::WITNESS_V0, &pre);
            Bytes s2 = sign_ecdsa_tx(k2, ws, mtx, nIn, SIGHASH_ALL, amount, SigVersion::WITNESS_V0, &pre);
            if (f.pick(3) != 0) { sigsA.emplace_back(b1, s1); sigsB.emplace_back(b2, s2); }
            else { sigsA.emplace_back(b2, s2); }
        }
    } else if (kind == 8) {
        CKey k = fuzz_key(f, true);
        XOnlyPubKey ik(k.GetPubKey());
        bool has_mr = f.bit();
        uint256 mr = has_mr ? bytes_u256(f.exact(32)) : uint256{};
        if (has_mr && mr.IsNull()) mr.begin()[0] = 1;
        auto tw = ik.CreateTapTweak(has_mr ? &mr : nullptr);
        if (tw) {
            spent[nIn].scriptPubKey = GetScriptForDestination(WitnessV1Taproot(tw->first));
            trIntKey.assign(ik.begin(), ik.end());
            if (has_mr) trMroot.assign(mr.begin(), mr.end());
            if (mode == 0 && f.pick(4) != 0) {
                PrecomputedTransactionData pre;
                pre.Init(mtx, std::vector<CTxOut>(spent), true);
                ScriptExecutionData ed;
                ed.m_annex_init = true;
                ed.m_annex_present = false;
                trKpSig = sign_schnorr_tx(f, k, mtx, nIn, SIGHASH_DEFAULT, SigVersion::TAPROOT, pre, ed, &mr);
                if (f.pick(5) == 0 && !trKpSig.empty()) trKpSig[0] ^= 0x01;
            }
        }
    } else if (kind == 9) {
        CKey ik_key = fuzz_key(f, true);
        CKey lk_key = fuzz_key(f, true);
        XOnlyPubKey ik(ik_key.GetPubKey());
        XOnlyPubKey lx(lk_key.GetPubKey());
        CScript leaf;
        leaf << Bytes(lx.begin(), lx.end()) << OP_CHECKSIG;
        Bytes lb(leaf.begin(), leaf.end());
        uint256 lh = ComputeTapleafHash(TAPROOT_LEAF_TAPSCRIPT, lb);
        auto tw = ik.CreateTapTweak(&lh);
        if (tw) {
            Bytes ctrl;
            ctrl.push_back(static_cast<unsigned char>(TAPROOT_LEAF_TAPSCRIPT | (tw->second ? 1 : 0)));
            ctrl.insert(ctrl.end(), ik.begin(), ik.end());
            spent[nIn].scriptPubKey = GetScriptForDestination(WitnessV1Taproot(tw->first));
            trIntKey.assign(ik.begin(), ik.end());
            trMroot.assign(lh.begin(), lh.end());
            trLeafScript = lb;
            trCtrl = ctrl;
            trLeafPk.assign(lx.begin(), lx.end());
            if (mode == 0 && f.pick(4) != 0) {
                PrecomputedTransactionData pre;
                pre.Init(mtx, std::vector<CTxOut>(spent), true);
                ScriptExecutionData ed;
                ed.m_annex_init = true;
                ed.m_annex_present = false;
                ed.m_tapleaf_hash_init = true;
                ed.m_tapleaf_hash = lh;
                ed.m_codeseparator_pos_init = true;
                ed.m_codeseparator_pos = 0xffffffffU;
                trLeafSig = sign_schnorr_tx(f, lk_key, mtx, nIn, SIGHASH_DEFAULT, SigVersion::TAPSCRIPT, pre, ed, nullptr);
            }
        }
    } else {
        if (f.bit()) spent[nIn].scriptPubKey = GetScriptForDestination(PayToAnchor{});
        else spent[nIn].scriptPubKey = CScript() << OP_RETURN << f.bytes(8);
    }

    W w;
    w.u64(mode);
    write_tx(w, mtx);
    write_txouts(w, spent);
    w.u64(nIn);
    w.u64(static_cast<uint64_t>(amount));
    w.list_bytes(pks);
    w.list_bytes(scripts);
    write_sigmap(w, sigsA);
    write_sigmap(w, sigsB);
    w.bytes(trKpSig);
    w.bytes(trIntKey);
    w.bytes(trMroot);
    w.bytes(trLeafScript);
    w.bytes(trCtrl);
    w.bytes(trLeafPk);
    w.bytes(trLeafSig);
    return w.b;
}

std::string fuzz_hex_key(FuzzIn& f, bool compressed)
{
    CPubKey pk = fuzz_key(f, compressed).GetPubKey();
    return HexStr(pk);
}

std::string fuzz_hex_xonly(FuzzIn& f)
{
    XOnlyPubKey xpk(fuzz_key(f, true).GetPubKey());
    return HexStr(xpk);
}

Bytes build_descriptor_rec(FuzzIn& f)
{
    static const std::string CS =
        "0123456789()[],'/" "*abcdefgh@:$%{}"
        "IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~"
        "ijklmnopqrstuvwxyzABCDEFGH`\"\\ ";
    W w;
    if (f.bit()) {
        w.u64(0);
        if (f.bit()) {
            size_t len = f.pick(80);
            std::string s;
            s.reserve(len);
            for (size_t j = 0; j < len; ++j) s.push_back(CS[f.pick(CS.size())]);
            if (f.pick(8) == 0 && !s.empty()) s[f.pick(s.size())] = static_cast<char>(f.u8());
            w.bytes(Bytes(s.begin(), s.end()));
        } else {
            w.bytes(f.bytes(64));
        }
        return w.b;
    }
    w.u64(1);
    std::string d;
    size_t kind = f.pick(17);
    if (kind == 0) {
        d = "pk(" + fuzz_hex_key(f, f.pick(3) != 0) + ")";
    } else if (kind == 1) {
        d = "pkh(" + fuzz_hex_key(f, f.pick(3) != 0) + ")";
    } else if (kind == 2) {
        d = "wpkh(" + fuzz_hex_key(f, f.pick(5) != 0) + ")";
    } else if (kind == 3) {
        size_t sub = f.pick(4);
        if (sub == 0) d = "sh(wpkh(" + fuzz_hex_key(f, true) + "))";
        else if (sub == 1) d = "sh(pkh(" + fuzz_hex_key(f, f.bit()) + "))";
        else if (sub == 2) d = "sh(multi(2," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + "))";
        else d = "sh(wsh(sortedmulti(2," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + ")))";
    } else if (kind == 4) {
        size_t sub = f.pick(3);
        if (sub == 0) d = "wsh(pk(" + fuzz_hex_key(f, true) + "))";
        else if (sub == 1) d = "wsh(multi(2," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + "))";
        else d = "wsh(sortedmulti(1," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + "))";
    } else if (kind == 5) {
        size_t nk = 1 + f.pick(4);
        size_t req = 1 + f.pick(nk + 1);
        d = "multi(" + std::to_string(req);
        for (size_t j = 0; j < nk; ++j) d += "," + fuzz_hex_key(f, f.pick(3) != 0);
        d += ")";
    } else if (kind == 6) {
        size_t nk = 1 + f.pick(4);
        size_t req = 1 + f.pick(nk + 1);
        d = "sortedmulti(" + std::to_string(req);
        for (size_t j = 0; j < nk; ++j) d += "," + fuzz_hex_key(f, f.pick(3) != 0);
        d += ")";
    } else if (kind == 7) {
        d = "tr(" + (f.bit() ? fuzz_hex_xonly(f) : fuzz_hex_key(f, true)) + ")";
    } else if (kind == 8) {
        std::string ik = f.bit() ? fuzz_hex_xonly(f) : fuzz_hex_key(f, true);
        size_t shape = f.pick(3);
        if (shape == 0) d = "tr(" + ik + ",pk(" + fuzz_hex_xonly(f) + "))";
        else if (shape == 1) d = "tr(" + ik + ",{pk(" + fuzz_hex_xonly(f) + "),pk(" + fuzz_hex_key(f, true) + ")})";
        else d = "tr(" + ik + ",{{pk(" + fuzz_hex_xonly(f) + "),pk(" + fuzz_hex_xonly(f) + ")},pk(" + fuzz_hex_xonly(f) + ")})";
    } else if (kind == 9) {
        Bytes raw = f.bytes(28);
        d = "raw(" + HexStr(raw) + ")";
    } else if (kind == 10) {
        d = "combo(" + fuzz_hex_key(f, f.bit()) + ")";
    } else if (kind == 11) {
        d = "sh(sh(pkh(" + fuzz_hex_key(f, true) + ")))";
    } else if (kind == 12) {
        d = "multi(4," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + "," + fuzz_hex_key(f, true) + ")";
    } else if (kind == 13) {
        d = "wsh(wpkh(" + fuzz_hex_key(f, true) + "))";
    } else if (kind == 14) {
        d = "pk(" + HexStr(f.bytes(34)) + ")";
    } else if (kind == 15) {
        d = f.bit() ? "" : "raw()";
    } else {
        d = "raw(51)";
    }
    size_t trail = f.pick(6);
    if (trail == 0) {
        d += "extra";
    } else if (trail == 1) {
        d += ",trailing";
    } else if (trail == 2) {
        size_t tlen = 1 + f.pick(8);
        for (size_t j = 0; j < tlen; ++j) d.push_back(CS[f.pick(CS.size())]);
    }
    size_t cs_mode = f.pick(4);
    if (cs_mode == 1) {
        d = d + "#" + GetDescriptorChecksum(d);
    } else if (cs_mode == 2) {
        std::string c = GetDescriptorChecksum(d);
        if (!c.empty()) {
            size_t idx = f.pick(c.size());
            c[idx] = (c[idx] == 'q') ? 'p' : 'q';
        }
        d = d + "#" + c;
    } else if (cs_mode == 3) {
        d = d + "#bad";
    }
    w.bytes(Bytes(d.begin(), d.end()));
    return w.b;
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 2) return 0;
    FuzzIn f{data, size, 0};
    static const uint32_t all_modes[10] = {0, 1, 2, 3, 5, 6, 7, 8, 9, 10};
    size_t mode_idx = g_forced_idx >= 0 ? static_cast<size_t>(g_forced_idx) : f.pick(10);
    uint32_t mode = all_modes[mode_idx];
    Bytes rec;
    W c_out;
    if (mode == 0) {
        rec = build_scriptnum_rec(f);
        c_out = eval_scriptnum(rec);
    } else if (mode == 1) {
        rec = build_timelock_rec(f);
        c_out = eval_timelock(rec);
    } else if (mode == 2) {
        rec = build_sighash_rec(f);
        c_out = eval_sighash(rec);
    } else if (mode == 3) {
        rec = build_verify_rec(f);
        c_out = eval_verify(rec);
    } else if (mode == 5) {
        rec = build_verify_e2e_rec(f);
        c_out = eval_verify_e2e(rec);
    } else if (mode == 6) {
        rec = build_sigops_rec(f);
        c_out = eval_sigops(rec);
    } else if (mode == 7) {
        rec = build_sigcache_rec(f);
        c_out = eval_sigcache(rec);
    } else if (mode == 8) {
        rec = build_solver_rec(f);
        c_out = eval_solver(rec);
    } else if (mode == 9) {
        rec = build_sign_rec(f);
        c_out = eval_sign(rec);
    } else {
        rec = build_descriptor_rec(f);
        c_out = eval_descriptor(rec);
    }
    check_eq("script", c_out.b, call_lean(mode, rec));
    return 0;
}
