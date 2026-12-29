#include <chain.h>
#include <coins.h>
#include <consensus/amount.h>
#include <consensus/consensus.h>
#include <consensus/tx_check.h>
#include <consensus/tx_verify.h>
#include <consensus/validation.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <primitives/transaction.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <script/verify_flags.h>
#include <uint256.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <set>
#include <string>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_txcheck_TxCheck_Ffi(uint8_t builtin);
lean_object* lean_txcheck_check_tx(lean_object* rec);
lean_object* lean_txcheck_is_final(lean_object* rec);
lean_object* lean_txcheck_seq_locks(lean_object* rec);
lean_object* lean_txcheck_check_inputs(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_allow_dup_inputs = false;
bool g_cal_locktime_off_by_one = false;
bool g_cal_seqlock_ignore_flag = false;
bool g_cal_maturity_off_by_one = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_txcheck_TxCheck_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"check_tx", "is_final", "seq_locks", "check_inputs"});
        g_cal_allow_dup_inputs = lean_fuzz::cal_eq("allow_dup_inputs");
        g_cal_locktime_off_by_one = lean_fuzz::cal_eq("locktime_off_by_one");
        g_cal_seqlock_ignore_flag = lean_fuzz::cal_eq("seqlock_ignore_flag");
        g_cal_maturity_off_by_one = lean_fuzz::cal_eq("maturity_off_by_one");
    });
}

struct Wr : lean_fuzz::Wr {
    void script(const CScript& s) { lenBytes(s.data(), s.size()); }
    void hash32(const uint256& h) { raw(h.begin(), 32); }
};

void write_tx(Wr& w, const CTransaction& tx)
{
    w.u32(tx.version);
    w.u32(tx.nLockTime);
    w.u32(static_cast<uint32_t>(tx.vin.size()));
    for (const auto& inp : tx.vin) {
        w.hash32(inp.prevout.hash.ToUint256());
        w.u32(inp.prevout.n);
        w.script(inp.scriptSig);
        w.u32(inp.nSequence);
        auto stack = inp.scriptWitness.ToVectors();
        w.u32(static_cast<uint32_t>(stack.size()));
        for (const auto& item : stack) {
            w.lenBytes(item.data(), item.size());
        }
    }
    w.u32(static_cast<uint32_t>(tx.vout.size()));
    for (const auto& out : tx.vout) {
        w.i64(out.nValue);
        w.script(out.scriptPubKey);
    }
}

struct CoinEntry {
    COutPoint op;
    Coin coin;
    bool spent;
};

void write_coins(Wr& w, const std::vector<CoinEntry>& entries)
{
    w.u32(static_cast<uint32_t>(entries.size()));
    for (const auto& e : entries) {
        w.hash32(e.op.hash.ToUint256());
        w.u32(e.op.n);
        w.i64(e.coin.out.nValue);
        w.script(e.coin.out.scriptPubKey);
        w.i64(static_cast<int64_t>(e.coin.nHeight));
        uint8_t fl = (e.coin.IsCoinBase() ? 1U : 0U) | (e.spent ? 2U : 0U);
        w.u8(fl);
    }
}

uint8_t encode_check_tx_err(bool ok, const TxValidationState& state)
{
    if (ok) return 0;
    const std::string& r = state.GetRejectReason();
    if (r == "bad-txns-vin-empty") return 1;
    if (r == "bad-txns-vout-empty") return 2;
    if (r == "bad-txns-oversize") return 3;
    if (r == "bad-txns-vout-negative") return 4;
    if (r == "bad-txns-vout-toolarge") return 5;
    if (r == "bad-txns-txouttotal-toolarge") return 6;
    if (r == "bad-txns-inputs-duplicate") return 7;
    if (r == "bad-cb-length") return 8;
    if (r == "bad-txns-prevout-null") return 9;
    std::fprintf(stderr, "UNKNOWN CheckTransaction reject reason: %s\n", r.c_str());
    std::abort();
}

uint8_t encode_check_inputs_err(bool ok, const TxValidationState& state)
{
    if (ok) return 0;
    const std::string& r = state.GetRejectReason();
    if (r == "bad-txns-inputs-missingorspent") return 1;
    if (r == "bad-txns-premature-spend-of-coinbase") return 2;
    if (r == "bad-txns-inputvalues-outofrange") return 3;
    if (r == "bad-txns-in-belowout") return 5;
    if (r == "bad-txns-fee-outofrange") return 6;
    std::fprintf(stderr, "UNKNOWN CheckTxInputs reject reason: %s\n", r.c_str());
    std::abort();
}

COutPoint fuzz_outpoint(FuzzIn& in, bool allow_null)
{
    uint8_t kind = in.u8() % 8;
    if (allow_null && kind == 0) {
        return COutPoint();
    }
    uint256 h;
    std::memset(h.begin(), 0, 32);
    if (kind <= 5) {
        h.begin()[0] = static_cast<uint8_t>(1 + (in.u8() % 6));
        return COutPoint(Txid::FromUint256(h), in.u8() % 3);
    }
    for (size_t i = 0; i < 32; ++i) h.begin()[i] = in.u8();
    uint32_t idx = in.u32();
    if (!allow_null && h.IsNull() && idx == COutPoint::NULL_INDEX) {
        idx = 0;
    }
    return COutPoint(Txid::FromUint256(h), idx);
}

CScript fuzz_basic_script(FuzzIn& in, int depth)
{
    uint8_t kind = in.u8() % 9;
    if (kind == 0) {
        return CScript();
    }
    if (kind == 1) {
        size_t len = in.u8() % 48;
        Bytes bs = in.exact(len);
        return CScript(bs.begin(), bs.end());
    }
    if (kind == 2) {
        Bytes h = in.exact(20);
        return CScript() << OP_HASH160 << h << OP_EQUAL;
    }
    if (kind == 3) {
        Bytes h = in.exact(20);
        return CScript() << OP_0 << h;
    }
    if (kind == 4) {
        Bytes h = in.exact(32);
        return CScript() << OP_0 << h;
    }
    if (kind == 5) {
        uint8_t ver = in.u8() % 17;
        opcodetype op = (ver == 0) ? OP_0 : static_cast<opcodetype>(OP_1 + ver - 1);
        size_t plen = 2 + (in.u8() % 39);
        Bytes prog = in.exact(plen);
        return CScript() << op << prog;
    }
    if (kind == 6 && depth < 2) {
        CScript s;
        uint8_t pushes = 1 + (in.u8() % 3);
        for (uint8_t i = 0; i < pushes; ++i) {
            CScript sub = fuzz_basic_script(in, depth + 1);
            s << std::vector<unsigned char>(sub.begin(), sub.end());
        }
        uint8_t tail = in.u8() % 4;
        if (tail == 1) s << OP_1;
        else if (tail == 2) s << OP_RESERVED;
        else if (tail == 3) s << OP_NOP;
        return s;
    }
    CScript s;
    uint8_t ops = 1 + (in.u8() % 12);
    static const opcodetype kOps[] = {
        OP_0, OP_1, OP_2, OP_3, OP_8, OP_16, OP_1NEGATE, OP_RESERVED,
        OP_NOP, OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CHECKMULTISIG,
        OP_CHECKMULTISIGVERIFY, OP_HASH160, OP_EQUAL
    };
    for (uint8_t i = 0; i < ops; ++i) {
        uint8_t c = in.u8();
        if (c < 15) {
            s << kOps[c];
        } else if (c < 20) {
            Bytes d = in.exact(in.u8() % 10);
            s << d;
        } else {
            s.push_back(c);
        }
    }
    return s;
}

CAmount fuzz_amount(FuzzIn& in, bool valid_only)
{
    if (valid_only) {
        uint8_t m = in.u8() % 8;
        if (m == 0) return 0;
        if (m == 1) return 1;
        if (m == 2) return COIN;
        if (m == 3) return MAX_MONEY;
        if (m == 4) return MAX_MONEY / 2;
        return static_cast<CAmount>(in.u64() % static_cast<uint64_t>(MAX_MONEY + 1));
    }
    uint8_t m = in.u8() % 9;
    if (m == 0) return 0;
    if (m == 1) return COIN;
    if (m == 2) return MAX_MONEY;
    if (m == 3) return MAX_MONEY / 2 + 1;
    if (m == 4) return -1;
    if (m == 5) return -2;
    if (m == 6) return MAX_MONEY + 1;
    if (m == 7) return -static_cast<CAmount>(1 + (in.u64() % static_cast<uint64_t>(MAX_MONEY)));
    return static_cast<CAmount>(in.u64() % static_cast<uint64_t>(MAX_MONEY + 1));
}

uint32_t fuzz_sequence(FuzzIn& in)
{
    uint8_t m = in.u8() % 8;
    if (m == 0) return CTxIn::SEQUENCE_FINAL;
    if (m == 1) return CTxIn::MAX_SEQUENCE_NONFINAL;
    if (m == 2) return CTxIn::SEQUENCE_LOCKTIME_DISABLE_FLAG | (in.u32() & 0x7fffffffU);
    if (m == 3) return in.u32() & CTxIn::SEQUENCE_LOCKTIME_MASK;
    if (m == 4) return CTxIn::SEQUENCE_LOCKTIME_TYPE_FLAG | (in.u32() & CTxIn::SEQUENCE_LOCKTIME_MASK);
    if (m == 5) return 0;
    if (m == 6) return CTxIn::SEQUENCE_LOCKTIME_TYPE_FLAG;
    return in.u32();
}

void fuzz_check_tx(FuzzIn& in)
{
    CMutableTransaction mtx;
    mtx.version = in.u32();
    mtx.nLockTime = in.u32();
    uint8_t mode_flags = in.u8();
    uint8_t nVin = in.u8() % 7;
    uint8_t nVout = in.u8() % 7;
    if (mode_flags == 0xfd || mode_flags == 0xfe || mode_flags == 0xff) {
        CTxIn inp;
        inp.prevout = fuzz_outpoint(in, false);
        inp.nSequence = CTxIn::SEQUENCE_FINAL;
        mtx.vin.push_back(std::move(inp));
        CTxOut out;
        out.nValue = COIN;
        mtx.vout.push_back(std::move(out));
        size_t base_sz = ::GetSerializeSize(TX_NO_WITNESS(CTransaction(mtx)));
        size_t target = (mode_flags == 0xfd) ? (MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR - 1)
                      : (mode_flags == 0xfe) ? (MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR)
                                             : (MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR + 1);
        if (base_sz + 65540 <= target) {
            Bytes big(target - base_sz - 4, 0x51);
            mtx.vout[0].scriptPubKey = CScript(big.begin(), big.end());
        }
    } else if ((mode_flags & 7) == 0) {
        CTxIn inp;
        inp.prevout = COutPoint();
        uint8_t lm = in.u8() % 6;
        size_t sz = (lm == 0) ? 0 : (lm == 1) ? 1 : (lm == 2) ? 2 : (lm == 3) ? 100 : (lm == 4) ? 101 : (in.u8() % 120);
        Bytes b(sz, in.u8());
        inp.scriptSig = CScript(b.begin(), b.end());
        inp.nSequence = fuzz_sequence(in);
        mtx.vin.push_back(std::move(inp));
        CTxOut out;
        out.nValue = fuzz_amount(in, true);
        out.scriptPubKey = CScript() << OP_TRUE;
        mtx.vout.push_back(std::move(out));
    } else {
        for (uint8_t i = 0; i < nVin; ++i) {
            CTxIn inp;
            inp.prevout = fuzz_outpoint(in, true);
            if (nVin == 1 && inp.prevout.IsNull()) {
                uint8_t lm = in.u8() % 6;
                size_t sz = (lm == 0) ? 0 : (lm == 1) ? 1 : (lm == 2) ? 2 : (lm == 3) ? 100 : (lm == 4) ? 101 : (in.u8() % 120);
                Bytes b(sz, in.u8());
                inp.scriptSig = CScript(b.begin(), b.end());
            } else {
                inp.scriptSig = fuzz_basic_script(in, 0);
            }
            inp.nSequence = fuzz_sequence(in);
            mtx.vin.push_back(std::move(inp));
        }
        for (uint8_t i = 0; i < nVout; ++i) {
            CTxOut out;
            out.nValue = fuzz_amount(in, false);
            out.scriptPubKey = fuzz_basic_script(in, 0);
            mtx.vout.push_back(std::move(out));
        }
    }

    CTransaction tx(mtx);
    Wr rec;
    write_tx(rec, tx);

    TxValidationState state;
    bool ok = CheckTransaction(tx, state);
    if (g_cal_allow_dup_inputs && !ok && state.GetRejectReason() == "bad-txns-inputs-duplicate") {
        ok = true;
    }
    Wr core;
    core.u8(encode_check_tx_err(ok, state));

    check_eq("check_tx", core.b, call(lean_txcheck_check_tx, rec));
}

void fuzz_is_final(FuzzIn& in)
{
    CMutableTransaction mtx;
    mtx.version = in.u32();
    uint8_t lm = in.u8() % 8;
    int nBlockHeight = static_cast<int>(in.u32() % 1000000000U);
    int64_t nBlockTime = static_cast<int64_t>(in.u32()) + static_cast<int64_t>(in.u8() % 3) * 500000000LL;
    if (lm == 0) mtx.nLockTime = 0;
    else if (lm == 1) mtx.nLockTime = LOCKTIME_THRESHOLD - 1;
    else if (lm == 2) mtx.nLockTime = LOCKTIME_THRESHOLD;
    else if (lm == 3) mtx.nLockTime = static_cast<uint32_t>(std::max(0, nBlockHeight - 1));
    else if (lm == 4) mtx.nLockTime = static_cast<uint32_t>(nBlockHeight);
    else if (lm == 5) mtx.nLockTime = static_cast<uint32_t>(std::clamp<int64_t>(nBlockTime - 1, 0, 0xffffffffLL));
    else if (lm == 6) mtx.nLockTime = static_cast<uint32_t>(std::clamp<int64_t>(nBlockTime, 0, 0xffffffffLL));
    else mtx.nLockTime = in.u32();

    uint8_t nVin = in.u8() % 7;
    for (uint8_t i = 0; i < nVin; ++i) {
        CTxIn inp;
        inp.prevout = fuzz_outpoint(in, false);
        inp.nSequence = fuzz_sequence(in);
        mtx.vin.push_back(std::move(inp));
    }

    CTransaction tx(mtx);
    Wr rec;
    write_tx(rec, tx);
    rec.i64(static_cast<int64_t>(nBlockHeight));
    rec.i64(nBlockTime);

    int coreBlockHeight = g_cal_locktime_off_by_one ? (nBlockHeight + 1) : nBlockHeight;
    bool ok = IsFinalTx(tx, coreBlockHeight, nBlockTime);
    Wr core;
    core.bl(ok);

    check_eq("is_final", core.b, call(lean_txcheck_is_final, rec));
}

void fuzz_seq_locks(FuzzIn& in)
{
    CMutableTransaction mtx;
    uint8_t vm = in.u8() % 6;
    if (vm == 0) mtx.version = 2;
    else if (vm == 1) mtx.version = 0;
    else if (vm == 2) mtx.version = 1;
    else if (vm == 3) mtx.version = 3;
    else if (vm == 4) mtx.version = 0xffffffffU;
    else mtx.version = in.u32();
    mtx.nLockTime = in.u32();

    uint8_t fm = in.u8() % 4;
    int flags = (fm == 0) ? static_cast<int>(LOCKTIME_VERIFY_SEQUENCE)
              : (fm == 1) ? 0
                          : static_cast<int>(in.u32() & 0x7fffffffU);

    uint32_t chainLen = 2 + (in.u8() % 24);
    std::deque<CBlockIndex> chain(chainLen);
    std::vector<int64_t> times(chainLen);
    uint32_t baseTime = 500000000U + (in.u32() % 1000000000U);
    for (uint32_t k = 0; k < chainLen; ++k) {
        int32_t jitter = static_cast<int32_t>(in.u32() % 4000) - 1000;
        int64_t t = std::max<int64_t>(0, static_cast<int64_t>(baseTime) + static_cast<int64_t>(k) * 600 + jitter);
        uint32_t t32 = static_cast<uint32_t>(std::min<int64_t>(t, 0xffffffffLL));
        chain[k].nHeight = static_cast<int>(k);
        chain[k].nTime = t32;
        chain[k].pprev = (k > 0) ? &chain[k - 1] : nullptr;
        chain[k].pskip = nullptr;
        chain[k].BuildSkip();
        times[k] = static_cast<int64_t>(t32);
    }

    bool enforce = mtx.version >= 2 && (flags & LOCKTIME_VERIFY_SEQUENCE) != 0;
    int tipH = static_cast<int>(chainLen - 1);
    uint8_t nVin = 1 + (in.u8() % 6);
    if (in.u8() % 8 == 7) nVin = 0;
    std::vector<int> prevHeights(nVin);
    for (uint8_t i = 0; i < nVin; ++i) {
        CTxIn inp;
        inp.prevout = fuzz_outpoint(in, false);
        prevHeights[i] = static_cast<int>(in.u8() % chainLen);
        if (enforce) {
            uint32_t need = static_cast<uint32_t>(tipH - prevHeights[i] + 1);
            uint8_t sm = in.u8() % 8;
            if (sm == 0) inp.nSequence = need;
            else if (sm == 1) inp.nSequence = need - 1;
            else if (sm == 2) inp.nSequence = need + 1;
            else if (sm == 3) inp.nSequence = CTxIn::SEQUENCE_LOCKTIME_TYPE_FLAG | (in.u8() % 16);
            else inp.nSequence = fuzz_sequence(in);
        } else {
            inp.nSequence = fuzz_sequence(in);
        }
        mtx.vin.push_back(std::move(inp));
    }

    CTransaction tx(mtx);
    Wr rec;
    write_tx(rec, tx);
    rec.u32(static_cast<uint32_t>(flags));
    rec.u32(static_cast<uint32_t>(prevHeights.size()));
    for (int h : prevHeights) rec.i64(static_cast<int64_t>(h));
    rec.u32(chainLen);
    for (int64_t t : times) rec.i64(t);

    std::vector<int> ph1 = prevHeights;
    std::vector<int> ph2 = prevHeights;
    const CBlockIndex& tip = chain.back();
    int coreFlags = (g_cal_seqlock_ignore_flag && tx.version == 2) ? (flags & ~static_cast<int>(LOCKTIME_VERIFY_SEQUENCE)) : flags;
    auto locks = CalculateSequenceLocks(tx, coreFlags, ph1, tip);
    bool evalOk = EvaluateSequenceLocks(tip, locks);
    bool seqOk = SequenceLocks(tx, coreFlags, ph2, tip);

    Wr core;
    core.i64(static_cast<int64_t>(locks.first));
    core.i64(locks.second);
    core.bl(evalOk);
    core.bl(seqOk);

    check_eq("seq_locks", core.b, call(lean_txcheck_seq_locks, rec));
}

void fuzz_check_inputs(FuzzIn& in)
{
    CMutableTransaction mtx;
    mtx.version = 2;
    mtx.nLockTime = 0;
    uint8_t nVin = 1 + (in.u8() % 6);
    uint8_t nVout = in.u8() % 6;
    uint8_t sh_mode = in.u8() % 8;
    int spendHeight = (sh_mode == 7) ? static_cast<int>(in.u8() % COINBASE_MATURITY)
                                     : (COINBASE_MATURITY + static_cast<int>(in.u32() % 5000));

    CCoinsViewCache view(&CoinsViewEmpty::Get());
    std::vector<CoinEntry> coinEntries;
    std::set<COutPoint> seen;

    for (uint8_t i = 0; i < nVin; ++i) {
        CTxIn inp;
        inp.prevout = fuzz_outpoint(in, false);
        inp.nSequence = CTxIn::SEQUENCE_FINAL;
        mtx.vin.push_back(inp);
        if (seen.insert(inp.prevout).second) {
            uint8_t presence = in.u8() % 6;
            if (presence == 5) {
                continue;
            }
            bool isSpent = (presence == 4);
            bool isCb = (in.u8() & 1) == 0;
            int coinH = 0;
            if (isCb && !isSpent) {
                uint8_t hm = in.u8() % 6;
                if (hm == 0) coinH = std::max(0, spendHeight - COINBASE_MATURITY);
                else if (hm == 1) coinH = std::max(0, spendHeight - COINBASE_MATURITY + 1);
                else if (hm == 2) coinH = std::max(0, spendHeight - COINBASE_MATURITY - 1);
                else if (hm == 3) coinH = spendHeight;
                else if (hm == 4) coinH = 0;
                else coinH = static_cast<int>(in.u32() % 6000);
            } else {
                coinH = static_cast<int>(in.u32() % 6000);
            }

            CTxOut prevOut;
            prevOut.nValue = fuzz_amount(in, false);
            prevOut.scriptPubKey = CScript() << OP_TRUE;
            Coin c(prevOut, coinH, isCb);
            bool coreSpent = isSpent || c.IsSpent();
            coinEntries.push_back(CoinEntry{inp.prevout, c, coreSpent});
            if (!coreSpent) {
                view.AddCoin(inp.prevout, std::move(c), true);
            }
        }
    }

    CAmount rem = MAX_MONEY;
    for (uint8_t i = 0; i < nVout; ++i) {
        CTxOut out;
        CAmount v = fuzz_amount(in, true);
        if (v > rem) v = rem;
        rem -= v;
        out.nValue = v;
        out.scriptPubKey = CScript() << OP_TRUE;
        mtx.vout.push_back(std::move(out));
    }

    CTransaction tx(mtx);
    Wr rec;
    write_tx(rec, tx);
    write_coins(rec, coinEntries);
    rec.i64(static_cast<int64_t>(spendHeight));

    TxValidationState state;
    CAmount fee = 0;
    int coreSpendHeight = g_cal_maturity_off_by_one ? (spendHeight + 1) : spendHeight;
    bool ok = Consensus::CheckTxInputs(tx, state, view, coreSpendHeight, fee);
    Wr core;
    core.u8(encode_check_inputs_err(ok, state));
    core.i64(ok ? fee : 0);

    check_eq("check_inputs", core.b, call(lean_txcheck_check_inputs, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 4);
    switch (mode) {
    case 0: fuzz_check_tx(in); break;
    case 1: fuzz_is_final(in); break;
    case 2: fuzz_seq_locks(in); break;
    case 3: fuzz_check_inputs(in); break;
    }
    return 0;
}
