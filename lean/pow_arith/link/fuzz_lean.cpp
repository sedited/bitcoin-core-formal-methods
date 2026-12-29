#include <arith_uint256.h>
#include <chain.h>
#include <consensus/params.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <pow.h>
#include <primitives/block.h>
#include <uint256.h>
#include <util/check.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <vector>

extern "C" {
lean_object* initialize_pow__arith_PowArith_Ffi(uint8_t builtin);
lean_object* lean_pow_compact(lean_object* rec);
lean_object* lean_pow_next_work(lean_object* rec);
lean_object* lean_pow_check_pow(lean_object* rec);
lean_object* lean_pow_permitted_diff(lean_object* rec);
lean_object* lean_pow_block_proof(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_ignore_bip94 = false;
bool g_cal_compact_ignore_neg = false;
bool g_cal_check_pow_skip_limit = false;
bool g_cal_permitted_diff_ignore_mindiff = false;
bool g_cal_block_proof_no_plus_one = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_pow__arith_PowArith_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"compact", "next_work", "check_pow", "permitted_diff", "block_proof"});
        g_cal_ignore_bip94 = lean_fuzz::cal_eq("ignore_bip94");
        g_cal_compact_ignore_neg = lean_fuzz::cal_eq("compact_ignore_neg");
        g_cal_check_pow_skip_limit = lean_fuzz::cal_eq("check_pow_skip_limit");
        g_cal_permitted_diff_ignore_mindiff = lean_fuzz::cal_eq("permitted_diff_ignore_mindiff");
        g_cal_block_proof_no_plus_one = lean_fuzz::cal_eq("block_proof_no_plus_one");
    });
}

struct FuzzIn : lean_fuzz::FuzzIn {
    using lean_fuzz::FuzzIn::FuzzIn;
    arith_uint256 u256()
    {
        uint256 u;
        for (size_t i = 0; i < 32; ++i) u.begin()[i] = u8();
        return UintToArith256(u);
    }
};

struct Wr : lean_fuzz::Wr {
    void u256(const arith_uint256& v)
    {
        uint256 u = ArithToUint256(v);
        b.insert(b.end(), u.begin(), u.end());
    }
};

Consensus::Params fuzz_params(FuzzIn& in, uint32_t maxInterval)
{
    Consensus::Params p{};
    uint8_t limSel = in.u8() % 4;
    arith_uint256 lim;
    if (limSel == 0) {
        lim.SetCompact(0x1d00ffffU);
    } else if (limSel == 1) {
        lim.SetCompact(0x207fffffU);
    } else {
        lim = in.u256();
        if (lim == 0) lim = arith_uint256(1);
    }
    p.powLimit = ArithToUint256(lim);
    int64_t interval = 2 + static_cast<int64_t>(in.u32() % maxInterval);
    int64_t spacing = 1 + static_cast<int64_t>(in.u32() % 3600);
    p.nPowTargetSpacing = spacing;
    p.nPowTargetTimespan = interval * spacing;
    uint8_t f = in.u8();
    p.fPowAllowMinDifficultyBlocks = (f & 1) != 0;
    p.fPowNoRetargeting = (f & 2) != 0;
    p.enforce_BIP94 = (f & 4) != 0;
    return p;
}

uint32_t fuzz_nbits(FuzzIn& in, const arith_uint256* lim)
{
    uint8_t kind = in.u8() % 16;
    if (kind < 5) {
        uint32_t exp = 1U + (in.u8() % 32U);
        uint32_t mant = in.u32() & 0x007fffffU;
        if (exp == 1U) mant = (mant & 0x007f0000U) | 0x00010000U;
        else if (exp == 2U) mant = (mant & 0x007fff00U) | 0x00000100U;
        else if (mant == 0U) mant = 1U;
        return (exp << 24) | mant;
    }
    if (kind < 10 && lim != nullptr) {
        uint8_t sub = in.u8() % 4;
        if (sub == 0) return lim->GetCompact();
        if (sub == 1) {
            arith_uint256 t = (*lim) >> static_cast<int>(in.u8() % 64);
            if (t == 0) t = arith_uint256(1);
            return t.GetCompact();
        }
        if (sub == 2) {
            uint32_t c = lim->GetCompact();
            uint32_t d = in.u8() % 8;
            return (in.u8() & 1) ? (c + d) : (c > d ? c - d : c);
        }
        arith_uint256 t = in.u256();
        if (t > *lim) t = (*lim) >> static_cast<int>(in.u8() % 16);
        if (t == 0) t = arith_uint256(1);
        return t.GetCompact();
    }
    if (kind < 12) {
        static constexpr uint32_t kEdge[] = {
            0x00000000U, 0x00800000U, 0x01000000U, 0x01010000U, 0x017f0000U,
            0x01800000U, 0x02000100U, 0x027fff00U, 0x03000001U, 0x037fffffU,
            0x03800001U, 0x04008000U, 0x1d00ffffU, 0x1e0fffffU, 0x207fffffU,
            0x20800000U, 0x21000001U, 0x2100ffffU, 0x22000001U, 0x23000001U,
            0xff7fffffU, 0xffffffffU,
        };
        return kEdge[in.u8() % (sizeof(kEdge) / sizeof(kEdge[0]))];
    }
    return in.u32();
}

void write_params(Wr& w, const Consensus::Params& p)
{
    w.u256(UintToArith256(p.powLimit));
    w.u64(static_cast<uint64_t>(p.nPowTargetTimespan));
    w.u64(static_cast<uint64_t>(p.nPowTargetSpacing));
    uint32_t flags = (p.fPowAllowMinDifficultyBlocks ? 1U : 0U)
                   | (p.fPowNoRetargeting ? 2U : 0U)
                   | (p.enforce_BIP94 ? 4U : 0U);
    w.u32(flags);
}

void fuzz_compact(FuzzIn& in)
{
    uint32_t nCompact = (in.u8() & 1) ? fuzz_nbits(in, nullptr) : in.u32();
    arith_uint256 a = in.u256();
    arith_uint256 b = in.u256();
    uint32_t shift = in.u32() % 512;
    uint32_t fNegU = in.u8() & 1;

    Wr rec;
    rec.u32(nCompact);
    rec.u256(a);
    rec.u256(b);
    rec.u32(shift);
    rec.u32(fNegU);

    bool fNeg = false;
    bool fOvf = false;
    arith_uint256 cr;
    cr.SetCompact(nCompact, &fNeg, &fOvf);
    uint32_t gcA = a.GetCompact(g_cal_compact_ignore_neg ? false : (fNegU != 0));
    uint32_t gcCr = cr.GetCompact(fNeg);
    arith_uint256 q(0);
    if (!(b == 0)) q = a / b;

    Wr core;
    core.u256(cr);
    core.bl(fNeg);
    core.bl(fOvf);
    core.u32(gcA);
    core.u32(gcCr);
    core.u256(a + b);
    core.u256(a - b);
    core.u256(a * b);
    core.u256(q);
    core.u256(~a);
    core.u256(a << static_cast<int>(shift));
    core.u256(a >> static_cast<int>(shift));
    core.u32(a.bits());

    check_eq("compact", core.b, call(lean_pow_compact, rec));
}

void fuzz_next_work(FuzzIn& in)
{
    Consensus::Params p = fuzz_params(in, 16);
    arith_uint256 lim = UintToArith256(p.powLimit);
    int64_t interval = p.DifficultyAdjustmentInterval();
    uint32_t lastBits = fuzz_nbits(in, &lim);
    uint32_t firstBits = fuzz_nbits(in, &lim);
    uint32_t tLast = in.u32();
    uint32_t tFirst = in.u32();
    uint32_t tBlock = in.u32();
    uint32_t chainLen = static_cast<uint32_t>(interval) + (in.u8() % 12);
    uint8_t timeSel = in.u8();
    uint8_t timeMode = timeSel & 7;
    if (p.fPowAllowMinDifficultyBlocks && (chainLen % static_cast<uint32_t>(interval)) != 0 && timeMode != 0) {
        if (tLast > 0xffff0000U) tLast &= 0x7fffffffU;
        int64_t base = static_cast<int64_t>(tLast) + 2 * p.nPowTargetSpacing;
        if (timeMode == 1) {
            tBlock = static_cast<uint32_t>(base);
        } else if (timeMode == 2) {
            tBlock = static_cast<uint32_t>(base - 1);
        } else if (timeMode == 3) {
            tBlock = static_cast<uint32_t>(base + 1);
        } else if (timeMode == 4) {
            uint64_t span = static_cast<uint64_t>(p.nPowTargetSpacing) * 4;
            tBlock = tLast + static_cast<uint32_t>(in.u32() % (span + 1));
        }
    }

    std::deque<CBlockIndex> nodes(chainLen);
    Wr rec;
    write_params(rec, p);
    rec.u32(lastBits);
    rec.u32(firstBits);
    rec.u64(tLast);
    rec.u64(tFirst);
    rec.u64(tBlock);
    rec.u32(chainLen);
    for (uint32_t k = 0; k < chainLen; ++k) {
        int64_t h = static_cast<int64_t>(chainLen - 1 - k);
        uint32_t nt = (k == 0) ? tLast : in.u32();
        uint32_t nb = (k == 0) ? lastBits : fuzz_nbits(in, &lim);
        nodes[k].nHeight = static_cast<int>(h);
        nodes[k].nTime = nt;
        nodes[k].nBits = nb;
        nodes[k].pprev = nullptr;
        nodes[k].pskip = nullptr;
        rec.u64(static_cast<uint64_t>(h));
        rec.u64(nt);
        rec.u32(nb);
    }
    for (int k = static_cast<int>(chainLen) - 1; k >= 0; --k) {
        if (k + 1 < static_cast<int>(chainLen)) nodes[k].pprev = &nodes[k + 1];
        nodes[k].BuildSkip();
    }

    Consensus::Params core_p = p;
    if (g_cal_ignore_bip94) core_p.enforce_BIP94 = false;

    uint32_t calcRes = 0;
    if (core_p.enforce_BIP94 && !core_p.fPowNoRetargeting) {
        std::deque<CBlockIndex> calcNodes;
        for (int64_t i = 0; i < interval; ++i) {
            CBlockIndex& cn = calcNodes.emplace_back();
            cn.nHeight = static_cast<int>(i);
            cn.nTime = (i == interval - 1) ? tLast : tFirst;
            cn.nBits = (i == 0) ? firstBits : lastBits;
            cn.pprev = (i > 0) ? &calcNodes[i - 1] : nullptr;
            cn.BuildSkip();
        }
        calcRes = CalculateNextWorkRequired(&calcNodes.back(), static_cast<int64_t>(tFirst), core_p);
    } else {
        CBlockIndex idx;
        idx.nHeight = static_cast<int>(interval - 1);
        idx.nTime = tLast;
        idx.nBits = lastBits;
        calcRes = CalculateNextWorkRequired(&idx, static_cast<int64_t>(tFirst), core_p);
    }
    CBlockHeader hdr;
    hdr.nTime = tBlock;
    uint32_t getRes = GetNextWorkRequired(&nodes[0], &hdr, core_p);

    Wr core;
    core.u32(calcRes);
    core.u32(getRes);

    check_eq("next_work", core.b, call(lean_pow_next_work, rec));
}

void fuzz_check_pow(FuzzIn& in)
{
    Consensus::Params p = fuzz_params(in, 64);
    uint8_t sel = in.u8();
    uint8_t limMode = sel & 3;
    if (limMode == 0) {
        arith_uint256 lim;
        lim.SetCompact(0x1d00ffffU);
        p.powLimit = ArithToUint256(lim);
    } else if (limMode == 1) {
        arith_uint256 lim;
        lim.SetCompact(0x207fffffU);
        p.powLimit = ArithToUint256(lim);
    } else if (limMode == 2) {
        arith_uint256 lim;
        lim.SetCompact(UintToArith256(p.powLimit).GetCompact());
        if (lim == 0) lim = arith_uint256(1);
        p.powLimit = ArithToUint256(lim);
    }
    arith_uint256 h = in.u256();
    uint32_t nBits = in.u32();
    uint8_t bitsMode = (sel >> 2) & 3;
    if (bitsMode == 0) {
        nBits = UintToArith256(p.powLimit).GetCompact();
    } else if (bitsMode == 1) {
        arith_uint256 lim = UintToArith256(p.powLimit);
        if (lim > arith_uint256(1)) {
            lim -= arith_uint256(1);
        }
        nBits = lim.GetCompact();
    } else if (bitsMode == 2) {
        nBits = UintToArith256(p.powLimit).GetCompact() + 1U;
    }
    uint8_t hashMode = (sel >> 4) & 3;
    if (hashMode != 3) {
        arith_uint256 t;
        t.SetCompact(nBits);
        if (hashMode == 0) {
            h = t;
        } else if (hashMode == 1) {
            h = t + arith_uint256(1);
        } else if (!(t == 0)) {
            h = t - arith_uint256(1);
        }
    }

    Wr rec;
    write_params(rec, p);
    rec.u256(h);
    rec.u32(nBits);
    rec.bl(EnableFuzzDeterminism());

    Consensus::Params core_p = p;
    if (g_cal_check_pow_skip_limit) core_p.powLimit = ArithToUint256(~arith_uint256(0));
    auto dt = DeriveTarget(nBits, core_p.powLimit);
    bool ok = CheckProofOfWorkImpl(ArithToUint256(h), nBits, core_p);
    bool ok_pub = CheckProofOfWork(ArithToUint256(h), nBits, core_p);

    Wr core;
    if (!dt) {
        core.bl(false);
        core.u256(arith_uint256(0));
    } else {
        core.bl(true);
        core.u256(*dt);
    }
    core.bl(ok);
    core.bl(ok_pub);

    check_eq("check_pow", core.b, call(lean_pow_check_pow, rec));
}

void fuzz_permitted_diff(FuzzIn& in)
{
    Consensus::Params p = fuzz_params(in, 2016);
    arith_uint256 lim = UintToArith256(p.powLimit);
    int64_t interval = p.DifficultyAdjustmentInterval();
    uint8_t hMode = in.u8() % 8;
    int64_t height = 0;
    if (hMode == 0) {
        height = static_cast<int64_t>(in.u16()) * interval;
    } else if (hMode == 1) {
        int64_t mult = 1 + static_cast<int64_t>(in.u16());
        height = -mult * interval;
    } else if (hMode == 2) {
        int64_t base = (static_cast<int64_t>(UINT32_MAX) / interval + 1 + static_cast<int64_t>(in.u16())) * interval;
        height = base;
    } else if (hMode == 3) {
        int64_t base = static_cast<int64_t>(in.u16()) * interval;
        height = base + ((in.u8() & 1) ? 1 : -1);
    } else if (hMode == 4) {
        height = -static_cast<int64_t>(1 + in.u32());
    } else if (hMode == 5) {
        height = static_cast<int64_t>(UINT32_MAX) + 1 + static_cast<int64_t>(in.u32());
    } else if (hMode == 6) {
        static constexpr int64_t kEdgeH[] = {
            0, 1, -1, INT64_MIN, INT64_MIN + 1, INT64_MAX, INT64_MAX - 1,
            static_cast<int64_t>(UINT32_MAX), static_cast<int64_t>(UINT32_MAX) + 1,
        };
        height = kEdgeH[in.u8() % (sizeof(kEdgeH) / sizeof(kEdgeH[0]))];
    } else {
        height = in.i64();
    }

    uint32_t oldBits = fuzz_nbits(in, &lim);
    uint32_t newBits = 0;
    uint8_t nMode = in.u8() % 6;
    if (nMode == 0) {
        newBits = oldBits;
    } else if (nMode == 1) {
        arith_uint256 oldT;
        oldT.SetCompact(oldBits);
        arith_uint256 scaled = oldT * arith_uint256(1 + (in.u8() % 16)) / arith_uint256(4);
        if (scaled > lim) scaled = lim;
        newBits = scaled.GetCompact();
    } else if (nMode == 2) {
        arith_uint256 oldT;
        oldT.SetCompact(oldBits);
        arith_uint256 bound = (in.u8() & 1) ? (oldT * arith_uint256(4)) : (oldT / arith_uint256(4));
        if (bound > lim) bound = lim;
        uint32_t bc = bound.GetCompact();
        uint8_t off = in.u8() % 3;
        newBits = (off == 0) ? bc : (off == 1 ? bc + 1U : (bc > 0 ? bc - 1U : 0U));
    } else {
        newBits = fuzz_nbits(in, &lim);
    }

    Wr rec;
    write_params(rec, p);
    rec.u64(static_cast<uint64_t>(height));
    rec.u32(oldBits);
    rec.u32(newBits);

    Consensus::Params core_p = p;
    if (g_cal_permitted_diff_ignore_mindiff) core_p.fPowAllowMinDifficultyBlocks = false;
    bool ok = PermittedDifficultyTransition(core_p, height, oldBits, newBits);

    Wr core;
    core.bl(ok);

    check_eq("permitted_diff", core.b, call(lean_pow_permitted_diff, rec));
}

void fuzz_block_proof(FuzzIn& in)
{
    uint32_t nBits = fuzz_nbits(in, nullptr);
    Wr rec;
    rec.u32(nBits);

    arith_uint256 proof = GetBitsProof(nBits);
    if (g_cal_block_proof_no_plus_one) {
        bool fNeg = false;
        bool fOvf = false;
        arith_uint256 t;
        t.SetCompact(nBits, &fNeg, &fOvf);
        if (!fNeg && !fOvf && t != 0) proof = (~t) / (t + 1);
    }
    Wr core;
    core.u256(proof);

    check_eq("block_proof", core.b, call(lean_pow_block_proof, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 5);
    switch (mode) {
    case 0: fuzz_compact(in); break;
    case 1: fuzz_next_work(in); break;
    case 2: fuzz_check_pow(in); break;
    case 3: fuzz_permitted_diff(in); break;
    case 4: fuzz_block_proof(in); break;
    }
    return 0;
}
