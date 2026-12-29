#include <blockfilter.h>
#include <common/bloom.h>
#include <crypto/siphash.h>
#include <hash.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <uint256.h>
#include <undo.h>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ios>
#include <span>
#include <stdexcept>
#include <string>
#include <vector>

template <typename Tag, typename Tag::type M>
struct Rob {
    friend typename Tag::type get(Tag) { return M; }
};
struct RTweak {
    typedef unsigned int CRollingBloomFilter::*type;
    friend type get(RTweak);
};
struct RData {
    typedef std::vector<uint64_t> CRollingBloomFilter::*type;
    friend type get(RData);
};
struct RCnt {
    typedef int CRollingBloomFilter::*type;
    friend type get(RCnt);
};
struct RGen {
    typedef int CRollingBloomFilter::*type;
    friend type get(RGen);
};
struct RHf {
    typedef int CRollingBloomFilter::*type;
    friend type get(RHf);
};
struct REpg {
    typedef int CRollingBloomFilter::*type;
    friend type get(REpg);
};
template struct Rob<RTweak, &CRollingBloomFilter::nTweak>;
template struct Rob<RData, &CRollingBloomFilter::data>;
template struct Rob<RCnt, &CRollingBloomFilter::nEntriesThisGeneration>;
template struct Rob<RGen, &CRollingBloomFilter::nGeneration>;
template struct Rob<RHf, &CRollingBloomFilter::nHashFuncs>;
template struct Rob<REpg, &CRollingBloomFilter::nEntriesPerGeneration>;

extern "C" {
lean_object* initialize_filters_Ffi(uint8_t builtin);
lean_object* lean_filters_sip(lean_object* rec);
lean_object* lean_filters_sipx(lean_object* rec);
lean_object* lean_filters_murmur(lean_object* rec);
lean_object* lean_filters_bloom(lean_object* rec);
lean_object* lean_filters_rolling(lean_object* rec, lean_object* tws);
lean_object* lean_filters_gcs(lean_object* rec);
lean_object* lean_filters_basic(lean_object* side);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::call;
using lean_fuzz::check_eq;
using lean_fuzz::from_lean_bytes;
using lean_fuzz::to_lean_bytes;

int g_forced_mode = -1;
bool g_cal_sip_swap_keys = false;
bool g_cal_sipx_drop_extra = false;
bool g_cal_murmur_zero_seed = false;
bool g_cal_bloom_no_tweak = false;
bool g_cal_rolling_skip_insert = false;
bool g_cal_gcs_wrong_p = false;
bool g_cal_basic_drop_undo = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_filters_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"sip", "sipx", "murmur", "bloom", "rolling", "gcs", "basic"});
        g_cal_sip_swap_keys = lean_fuzz::cal_eq("sip_swap_keys");
        g_cal_sipx_drop_extra = lean_fuzz::cal_eq("sipx_drop_extra");
        g_cal_murmur_zero_seed = lean_fuzz::cal_eq("murmur_zero_seed");
        g_cal_bloom_no_tweak = lean_fuzz::cal_eq("bloom_no_tweak");
        g_cal_rolling_skip_insert = lean_fuzz::cal_eq("rolling_skip_insert");
        g_cal_gcs_wrong_p = lean_fuzz::cal_eq("gcs_wrong_p");
        g_cal_basic_drop_undo = lean_fuzz::cal_eq("basic_drop_undo");
    });
}

struct FuzzIn : lean_fuzz::FuzzIn {
    using lean_fuzz::FuzzIn::FuzzIn;
    Bytes bytes(size_t max_len) { return exact_upto(max_len); }
};

struct W : lean_fuzz::Wr {
    void bytes(const Bytes& v) { bytes64(v); }
};

struct R : lean_fuzz::Rd {
    using lean_fuzz::Rd::Rd;
    Bytes bytes() { return bytes64(); }
};

uint64_t fnv(const unsigned char* p, size_t n)
{
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < n; ++i) h = (h ^ p[i]) * 0x100000001b3ULL;
    return h;
}

uint64_t fnv64(const std::vector<uint64_t>& v)
{
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint64_t x : v) h = (h ^ x) * 0x100000001b3ULL;
    return h;
}

uint64_t dbits(double d)
{
    uint64_t x;
    std::memcpy(&x, &d, 8);
    return x;
}

double bitsd(uint64_t x)
{
    double d;
    std::memcpy(&d, &x, 8);
    return d;
}

uint256 u256(const Bytes& v)
{
    return uint256{std::span<const unsigned char>{v.data(), 32}};
}

Bytes build_sip(FuzzIn& f)
{
    W w;
    w.u64(f.u64());
    w.u64(f.u64());
    uint64_t nops = 1 + f.pick(12);
    w.u64(nops);
    uint64_t count = 0;
    for (uint64_t i = 0; i < nops; ++i) {
        if (count % 8 == 0 && f.pick(3) == 0) {
            w.u64(0);
            w.u64(f.u64());
            count += 8;
        } else {
            Bytes v = f.bytes(80);
            w.u64(1);
            w.bytes(v);
            count += v.size();
        }
    }
    return w.b;
}

W run_sip(const Bytes& rec)
{
    R in{rec};
    W out;
    uint64_t k0 = in.u64(), k1 = in.u64(), nops = in.u64();
    bool swap_k = g_cal_sip_swap_keys && k0 != 0 && k1 != 0;
    CSipHasher h(swap_k ? k1 : k0, swap_k ? k0 : k1);
    for (uint64_t i = 0; i < nops; ++i) {
        if (in.u64() == 0) {
            h.Write(in.u64());
        } else {
            Bytes v = in.bytes();
            h.Write(std::span<const unsigned char>{v});
        }
        uint64_t x = h.Finalize();
        out.u64(x);
        out.u64(x);
    }
    return out;
}

Bytes build_sipx(FuzzIn& f)
{
    W w;
    w.u64(f.u64());
    w.u64(f.u64());
    Bytes val = f.exact(32);
    if (f.pick(5) == 0) std::fill(val.begin() + 8, val.end(), 0);
    w.raw(val.data(), 32);
    w.u64(f.u32());
    w.u64(f.u64());
    uint64_t nops = f.pick(6);
    w.u64(nops);
    for (uint64_t i = 0; i < nops; ++i) {
        if (f.bit()) {
            w.u64(0);
            w.u64(f.u64());
        } else {
            w.u64(1);
            Bytes j = f.exact(32);
            w.raw(j.data(), 32);
        }
    }
    return w.b;
}

W run_sipx(const Bytes& rec)
{
    R in{rec};
    W out;
    uint64_t k0 = in.u64(), k1 = in.u64();
    Bytes val = in.raw(32);
    uint32_t extra = static_cast<uint32_t>(in.u64());
    uint64_t extra64 = in.u64();
    uint64_t nops = in.u64();
    uint256 v = u256(val);
    PresaltedSipHasher ps(k0, k1);
    uint64_t a = ps(v);
    out.u64(a);
    out.u64(a);
    out.u64(CSipHasher(k0, k1).Write(std::span<const unsigned char>{val}).Finalize());
    uint64_t b = (g_cal_sipx_drop_extra && extra != 0) ? ps(v) : ps(v, extra);
    out.u64(b);
    out.u64(b);
    unsigned char le[4] = {
        static_cast<unsigned char>(extra),
        static_cast<unsigned char>(extra >> 8),
        static_cast<unsigned char>(extra >> 16),
        static_cast<unsigned char>(extra >> 24)
    };
    out.u64(CSipHasher(k0, k1).Write(std::span<const unsigned char>{val}).Write(std::span<const unsigned char>{le, 4}).Finalize());
    SipHasher13UJ h(k0, k1);
    for (uint64_t i = 0; i < nops; ++i) {
        if (in.u64() == 0) h.Write(in.u64());
        else h.WriteJumbo(u256(in.raw(32)));
    }
    out.u64(h.Finalize());
    out.u64(h.Hash(v));
    out.u64(h.Hash(v, extra64));
    SipHasher13UJ g1 = h;
    out.u64(g1.WriteJumbo(v).Finalize());
    SipHasher13UJ g2 = h;
    out.u64(g2.WriteJumbo(v).Write(extra64).Finalize());
    return out;
}

Bytes build_murmur(FuzzIn& f)
{
    W w;
    w.u64(f.u32());
    w.bytes(f.bytes(255));
    return w.b;
}

W run_murmur(const Bytes& rec)
{
    R in{rec};
    W out;
    uint32_t seed = static_cast<uint32_t>(in.u64());
    Bytes v = in.bytes();
    uint64_t x = MurmurHash3((g_cal_murmur_zero_seed && !v.empty()) ? 0U : seed, std::span<const unsigned char>{v});
    out.u64(x);
    out.u64(x);
    return out;
}

double fuzz_fp(FuzzIn& f, bool allow_zero_one)
{
    static const double fps[] = {0.5, 0.1, 0.01, 0.001, 0.0001, 0.000001, 1e-12, 0.999, 0.25, 0.0, 1.0, 1e-300};
    size_t n = allow_zero_one ? 12 : 9;
    if (f.pick(3) == 0) return 0.999 / static_cast<double>(1ULL + f.u32());
    return fps[f.pick(n)];
}

Bytes build_bloom(FuzzIn& f)
{
    W w;
    std::vector<Bytes> pool;
    if (f.pick(4) != 3) {
        w.u64(0);
        uint64_t ne = f.pick(4) == 0 ? f.pick(3) : (f.bit() ? f.pick(200) : (f.u32() % 100000));
        if (f.pick(16) == 0) ne = 0xffffffffULL;
        w.u64(ne);
        w.u64(dbits(fuzz_fp(f, true)));
    } else {
        w.u64(1);
        size_t sc = f.pick(4);
        size_t sz = sc == 0 ? f.pick(4) : (sc == 1 ? 253 : f.bytes(200).size());
        w.bytes(f.exact(sz));
        w.u64(f.pick(5) == 0 ? (50 + f.pick(40)) : f.pick(55));
    }
    w.u64(f.u32());
    w.u64(f.pick(4));
    {
        Bytes wireRaw;
        size_t wmode = f.pick(3);
        if (wmode == 0) {
            wireRaw = f.bytes(160);
        } else if (wmode == 1) {
            Bytes vd = f.bytes(80);
            uint32_t hf = f.pick(60);
            uint32_t tw = f.u32();
            unsigned char fl = static_cast<unsigned char>(f.u8());
            DataStream ws{};
            ws << vd << hf << tw << fl;
            wireRaw.resize(ws.size());
            if (!wireRaw.empty()) std::memcpy(wireRaw.data(), ws.data(), wireRaw.size());
            size_t mut_kind = f.pick(4);
            if (mut_kind == 1 && !wireRaw.empty()) {
                wireRaw.resize(f.pick(wireRaw.size()));
            } else if (mut_kind == 2) {
                Bytes tail = f.bytes(8);
                wireRaw.insert(wireRaw.end(), tail.begin(), tail.end());
            } else if (mut_kind == 3 && !wireRaw.empty()) {
                wireRaw[f.pick(wireRaw.size())] ^= static_cast<unsigned char>(1U << f.pick(8));
            }
        } else {
            static const std::vector<Bytes> edge_cs = {
                {0xfd, 0xfc, 0x00},
                {0xfe, 0xff, 0xff, 0x00, 0x00},
                {0xfe, 0x01, 0x00, 0x00, 0x02},
                {0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00},
            };
            wireRaw = edge_cs[f.pick(edge_cs.size())];
            Bytes tail = f.bytes(16);
            wireRaw.insert(wireRaw.end(), tail.begin(), tail.end());
        }
        w.bytes(wireRaw);
    }
    uint64_t nops = 1 + f.pick(24);
    w.u64(nops);
    for (uint64_t i = 0; i < nops; ++i) {
        uint64_t k = f.pick(4);
        w.u64(k);
        if (k < 2) {
            Bytes key = (!pool.empty() && f.bit()) ? pool[f.pick(pool.size())] : f.bytes(48);
            pool.push_back(key);
            w.bytes(key);
        } else {
            Bytes op = f.exact(36);
            if (!pool.empty() && f.bit() && pool.back().size() == 36) op = pool.back();
            pool.push_back(op);
            w.raw(op.data(), 36);
        }
    }
    return w.b;
}

void bloom_state(CBloomFilter& filter, W& out)
{
    DataStream s{};
    s << filter;
    uint64_t sz = ReadCompactSize(s, false);
    Bytes vdata(sz);
    if (sz) s.read(MakeWritableByteSpan(vdata));
    uint32_t hf;
    s >> hf;
    out.u64(sz);
    out.u64(fnv(vdata.data(), vdata.size()));
    out.u64(hf);
}

W run_bloom(const Bytes& rec)
{
    R in{rec};
    W out;
    uint64_t mode = in.u64();
    CBloomFilter filter;
    if (mode == 0) {
        uint64_t ne = in.u64();
        double fp = bitsd(in.u64());
        uint32_t tweak = static_cast<uint32_t>(in.u64());
        unsigned char flags = static_cast<unsigned char>(in.u64());
        filter = CBloomFilter(static_cast<unsigned int>(ne), fp, g_cal_bloom_no_tweak ? 0U : tweak, flags);
    } else {
        Bytes vdata = in.bytes();
        uint32_t hf = static_cast<uint32_t>(in.u64());
        uint32_t tweak = static_cast<uint32_t>(in.u64());
        unsigned char flags = static_cast<unsigned char>(in.u64());
        DataStream s{};
        s << vdata << hf << (g_cal_bloom_no_tweak ? 0U : tweak) << flags;
        s >> filter;
    }
    bloom_state(filter, out);
    out.u64(filter.IsWithinSizeConstraints());
    {
        DataStream ws{};
        ws << filter;
        Bytes raw(ws.size());
        if (!raw.empty()) std::memcpy(raw.data(), ws.data(), raw.size());
        out.bytes(raw);
    }
    {
        Bytes wireRaw = in.bytes();
        DataStream ds{wireRaw};
        CBloomFilter g;
        bool ok = true;
        try {
            ds >> g;
        } catch (const std::ios_base::failure&) {
            ok = false;
        }
        if (!ok) {
            out.u64(0);
        } else {
            out.u64(1);
            bloom_state(g, out);
            DataStream gs{};
            gs << g;
            uint64_t gsz = ReadCompactSize(gs, false);
            gs.ignore(gsz);
            uint32_t ghf = 0, gtw = 0;
            unsigned char gfl = 0;
            gs >> ghf >> gtw >> gfl;
            out.u64(gtw);
            out.u64(gfl);
            out.u64(g.IsWithinSizeConstraints());
            out.u64(ds.size());
        }
    }
    uint64_t nops = in.u64();
    for (uint64_t i = 0; i < nops; ++i) {
        uint64_t k = in.u64();
        uint64_t res = 2;
        if (k < 2) {
            Bytes key = in.bytes();
            if (k == 0) filter.insert(std::span<const unsigned char>{key});
            else res = filter.contains(std::span<const unsigned char>{key});
        } else {
            Bytes op = in.raw(36);
            uint32_t nidx = static_cast<uint32_t>(op[32]) | (static_cast<uint32_t>(op[33]) << 8) |
                            (static_cast<uint32_t>(op[34]) << 16) | (static_cast<uint32_t>(op[35]) << 24);
            COutPoint outpoint{Txid::FromUint256(u256(op)), nidx};
            if (k == 2) filter.insert(outpoint);
            else res = filter.contains(outpoint);
        }
        out.u64(res);
        bloom_state(filter, out);
    }
    return out;
}

Bytes build_rolling(FuzzIn& f)
{
    W w;
    uint64_t ne = 1 + f.pick(32);
    double fp = fuzz_fp(f, false);
    uint64_t nops = 1 + f.pick(48);
    w.u64(ne);
    w.u64(dbits(fp));
    w.u64(nops);
    std::vector<Bytes> hist;
    for (uint64_t i = 0; i < nops; ++i) {
        size_t k = f.pick(20);
        if (k < 11) {
            w.u64(0);
            Bytes key = (!hist.empty() && f.pick(8) == 0) ? hist[f.pick(hist.size())] : f.bytes(36);
            hist.push_back(key);
            w.bytes(key);
        } else if (k < 19 || hist.empty()) {
            w.u64(1);
            Bytes key = (!hist.empty() && f.pick(4) != 0) ? hist[f.pick(hist.size())] : f.bytes(36);
            w.bytes(key);
        } else {
            w.u64(2);
        }
    }
    return w.b;
}

void rolling_state(CRollingBloomFilter& filter, W& out)
{
    out.u64(static_cast<uint64_t>(static_cast<int64_t>(filter.*get(RCnt()))));
    out.u64(static_cast<uint64_t>(static_cast<int64_t>(filter.*get(RGen()))));
    out.u64(fnv64(filter.*get(RData())));
}

void run_rolling(const Bytes& rec, W& out, W& tw)
{
    R in{rec};
    uint64_t ne = in.u64();
    double fp = bitsd(in.u64());
    uint64_t nops = in.u64();
    CRollingBloomFilter filter(static_cast<unsigned int>(ne), fp);
    tw.u64(filter.*get(RTweak()));
    out.u64(static_cast<uint64_t>(static_cast<int64_t>(filter.*get(RHf()))));
    out.u64(static_cast<uint64_t>(static_cast<int64_t>(filter.*get(REpg()))));
    out.u64((filter.*get(RData())).size());
    rolling_state(filter, out);
    for (uint64_t i = 0; i < nops; ++i) {
        uint64_t k = in.u64();
        uint64_t res = 2;
        if (k == 0) {
            Bytes key = in.bytes();
            if (!(g_cal_rolling_skip_insert && i > 0)) {
                filter.insert(std::span<const unsigned char>{key});
            }
        } else if (k == 1) {
            Bytes key = in.bytes();
            res = filter.contains(std::span<const unsigned char>{key});
        } else {
            filter.reset();
            tw.u64(filter.*get(RTweak()));
        }
        out.u64(res);
        rolling_state(filter, out);
    }
}

Bytes build_gcs(FuzzIn& f)
{
    W w;
    uint64_t P, M;
    if (f.pick(3) != 2) {
        P = 19;
        M = 784931;
    } else {
        P = f.pick(41);
        uint64_t cap = P + 6 >= 32 ? 0xffffffffULL : (1ULL << (P + 6));
        M = 1 + (f.u32() % cap);
    }
    w.u64(f.u64());
    w.u64(f.u64());
    w.u64(P);
    w.u64(M);
    uint64_t ne = f.pick(6) == 0 ? 0 : f.pick(24);
    std::vector<Bytes> els;
    for (uint64_t i = 0; i < ne; ++i) {
        Bytes e = (!els.empty() && f.pick(6) == 0) ? els[f.pick(els.size())] : f.bytes(36);
        els.push_back(e);
    }
    w.u64(els.size());
    for (const auto& e : els) w.bytes(e);
    uint64_t nq = 1 + f.pick(6);
    w.u64(nq);
    for (uint64_t i = 0; i < nq; ++i) {
        w.bytes((!els.empty() && f.bit()) ? els[f.pick(els.size())] : f.bytes(36));
    }
    uint64_t na = f.pick(6);
    w.u64(na);
    for (uint64_t i = 0; i < na; ++i) {
        w.bytes((!els.empty() && f.pick(3) == 0) ? els[f.pick(els.size())] : f.bytes(36));
    }
    bool extra_checks = (f.pick(8) == 0);
    uint64_t nm = extra_checks ? 22 : 4;
    w.u64(nm);
    for (uint64_t i = 0; i < 4; ++i) {
        uint64_t kind = f.pick(7);
        w.u64(kind);
        if (kind == 4) w.u64(f.pick(11));
        else if (kind == 5) w.u64(f.pick(70));
        else if (kind == 6) w.u64(f.u8());
        else w.u64(f.u64());
    }
    if (extra_checks) {
        for (uint64_t p = 0; p < 11; ++p) {
            w.u64(4);
            w.u64(p);
        }
        const uint64_t bs_params[4] = {0, 1, 64, 65};
        for (uint64_t p : bs_params) {
            w.u64(5);
            w.u64(p);
        }
        const uint64_t bf_params[3] = {0, 255, 42};
        for (uint64_t p : bf_params) {
            w.u64(6);
            w.u64(p);
        }
    }
    return w.b;
}

bool decode_ok(const GCSFilter::Params& p, const Bytes& enc)
{
    try {
        GCSFilter g(p, enc, false);
        return true;
    } catch (const std::ios_base::failure&) {
        return false;
    }
}

uint64_t match_one(const GCSFilter& g, const Bytes& q)
{
    try {
        return g.Match(q);
    } catch (const std::ios_base::failure&) {
        return 2;
    }
}

uint64_t match_any(const GCSFilter& g, const GCSFilter::ElementSet& s)
{
    try {
        return g.MatchAny(s);
    } catch (const std::ios_base::failure&) {
        return 2;
    }
}

W run_gcs(const Bytes& rec)
{
    R in{rec};
    W out;
    GCSFilter::Params p;
    p.m_siphash_k0 = in.u64();
    p.m_siphash_k1 = in.u64();
    p.m_P = static_cast<uint8_t>(in.u64());
    if (g_cal_gcs_wrong_p) p.m_P = (p.m_P == 19) ? 18 : 19;
    p.m_M = static_cast<uint32_t>(in.u64());
    GCSFilter::ElementSet els;
    uint64_t ne = in.u64();
    for (uint64_t i = 0; i < ne; ++i) els.insert(in.bytes());
    std::vector<Bytes> qs;
    uint64_t nq = in.u64();
    for (uint64_t i = 0; i < nq; ++i) qs.push_back(in.bytes());
    GCSFilter::ElementSet any;
    uint64_t na = in.u64();
    for (uint64_t i = 0; i < na; ++i) any.insert(in.bytes());
    GCSFilter g(p, els);
    out.u64(g.GetN());
    out.bytes(g.GetEncoded());
    for (const auto& q : qs) out.u64(match_one(g, q));
    out.u64(match_any(g, any));
    out.u64(decode_ok(p, g.GetEncoded()));
    uint64_t nm = in.u64();
    for (uint64_t i = 0; i < nm; ++i) {
        uint64_t kind = in.u64(), param = in.u64();
        if (kind == 4) {
            static const std::vector<Bytes> cs_vecs = {
                {0xfc},
                {0xfd, 0xfd, 0x00},
                {0xfd, 0xff, 0xff},
                {0xfe, 0x00, 0x00, 0x01, 0x00},
                {0xfe, 0xff, 0xff, 0xff, 0xff},
                {0xff, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00},
                {0xfd, 0xfc, 0x00},
                {0xfe, 0xff, 0xff, 0x00, 0x00},
                {0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00},
                {0xfe, 0x00, 0x00, 0x00, 0x02},
                {0xfe, 0x01, 0x00, 0x00, 0x02},
            };
            const Bytes& raw = cs_vecs[param % cs_vecs.size()];
            for (int rc_flag = 0; rc_flag < 2; ++rc_flag) {
                try {
                    SpanReader sr{raw};
                    uint64_t v = ReadCompactSize(sr, rc_flag != 0);
                    out.u64(1);
                    out.u64(v);
                } catch (const std::ios_base::failure&) {
                    out.u64(0);
                    out.u64(0);
                }
            }
            continue;
        }
        if (kind == 5) {
            Bytes buf(16, 0xaa);
            SpanReader sr{buf};
            BitStreamReader<SpanReader> br{sr};
            try {
                uint64_t v = br.Read(static_cast<int>(param));
                out.u64(1);
                out.u64(v);
            } catch (const std::out_of_range&) {
                out.u64(0);
                out.u64(0);
            }
            DataStream ds{};
            BitStreamWriter<DataStream> bw{ds};
            try {
                bw.Write(0x0123456789abcdefULL, static_cast<int>(param));
                bw.Flush();
                out.u64(1);
                out.bytes(Bytes(UCharCast(ds.data()), UCharCast(ds.data()) + ds.size()));
            } catch (const std::out_of_range&) {
                out.u64(0);
                out.bytes({});
            }
            continue;
        }
        if (kind == 6) {
            BlockFilterType ft = (param == 0) ? BlockFilterType::BASIC : (param == 255 ? BlockFilterType::INVALID : static_cast<BlockFilterType>(param));
            try {
                BlockFilter bf(ft, uint256{}, Bytes{0x00}, false);
                out.u64(1);
            } catch (const std::invalid_argument&) {
                out.u64(0);
            }
            continue;
        }
        Bytes e = g.GetEncoded();
        if (kind == 0) e[(param / 8) % e.size()] ^= static_cast<unsigned char>(1 << (param % 8));
        else if (kind == 1) e.resize(param % (e.size() + 1));
        else if (kind == 2) e.push_back(static_cast<unsigned char>(param));
        else e[0] = static_cast<unsigned char>(param);
        out.bytes(e);
        out.u64(decode_ok(p, e));
        try {
            GCSFilter h(p, e, true);
            out.u64(1);
            for (const auto& q : qs) out.u64(match_one(h, q));
            out.u64(match_any(h, any));
        } catch (const std::ios_base::failure&) {
            out.u64(0);
        }
    }
    return out;
}

CScript fuzz_script(FuzzIn& f, std::vector<CScript>& pool)
{
    size_t k = f.pick(10);
    if (!pool.empty() && k == 0) return pool[f.pick(pool.size())];
    if (k == 1) return CScript{};
    Bytes b = f.bytes(k == 2 ? 4 : 40);
    if (k == 3 && !b.empty()) b[0] = OP_RETURN;
    CScript s(b.begin(), b.end());
    pool.push_back(s);
    return s;
}

void run_basic(FuzzIn& f, W& c_out, W& lean_side)
{
    CBlock block;
    block.nVersion = static_cast<int32_t>(f.u32());
    block.hashPrevBlock = u256(f.exact(32));
    block.hashMerkleRoot = u256(f.exact(32));
    block.nTime = f.u32();
    block.nBits = f.u32();
    block.nNonce = f.u32();
    std::vector<CScript> pool;
    CBlockUndo undo;
    size_t ntx = 1 + f.pick(8);
    for (size_t t = 0; t < ntx; ++t) {
        CMutableTransaction tx;
        size_t nin = (t == 0) ? 1 : (1 + f.pick(3));
        CTxUndo tu;
        for (size_t i = 0; i < nin; ++i) {
            CTxIn in;
            in.prevout = (t == 0) ? COutPoint() : COutPoint(Txid::FromUint256(u256(f.exact(32))), f.u32());
            tx.vin.push_back(in);
            if (t > 0) {
                tu.vprevout.emplace_back(CTxOut(0, fuzz_script(f, pool)), 1, false);
            }
        }
        if (t > 0) undo.vtxundo.push_back(std::move(tu));
        size_t nout = f.pick(4);
        for (size_t o = 0; o < nout; ++o) {
            tx.vout.emplace_back(static_cast<CAmount>(f.pick(100000)), fuzz_script(f, pool));
        }
        block.vtx.push_back(MakeTransactionRef(std::move(tx)));
    }
    CBlockUndo core_undo = undo;
    if (g_cal_basic_drop_undo) {
        for (auto& tu : core_undo.vtxundo) {
            for (auto& c : tu.vprevout) c.out.scriptPubKey.clear();
        }
    }
    BlockFilter bf(BlockFilterType::BASIC, block, core_undo);
    uint256 h = block.GetHash();
    lean_side.raw(h.begin(), 32);
    lean_side.u64(block.vtx.size());
    for (const auto& tx : block.vtx) {
        lean_side.u64(tx->vout.size());
        for (const auto& o : tx->vout) {
            lean_side.bytes(Bytes(o.scriptPubKey.begin(), o.scriptPubKey.end()));
        }
    }
    lean_side.u64(undo.vtxundo.size());
    for (const auto& tu : undo.vtxundo) {
        lean_side.u64(tu.vprevout.size());
        for (const auto& c : tu.vprevout) {
            lean_side.bytes(Bytes(c.out.scriptPubKey.begin(), c.out.scriptPubKey.end()));
        }
    }
    c_out.bytes(bf.GetEncodedFilter());
    c_out.bytes(bf.GetEncodedFilter());
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    FuzzIn f{data, size, 0};
    uint32_t mode = g_forced_mode >= 0 ? static_cast<uint32_t>(g_forced_mode) : static_cast<uint32_t>(f.pick(7));
    W c_out;
    Bytes l_out;
    if (mode == 0) {
        Bytes rec = build_sip(f);
        c_out = run_sip(rec);
        l_out = call(lean_filters_sip, rec);
    } else if (mode == 1) {
        Bytes rec = build_sipx(f);
        c_out = run_sipx(rec);
        l_out = call(lean_filters_sipx, rec);
    } else if (mode == 2) {
        Bytes rec = build_murmur(f);
        c_out = run_murmur(rec);
        l_out = call(lean_filters_murmur, rec);
    } else if (mode == 3) {
        Bytes rec = build_bloom(f);
        c_out = run_bloom(rec);
        l_out = call(lean_filters_bloom, rec);
    } else if (mode == 4) {
        Bytes rec = build_rolling(f);
        W tw;
        run_rolling(rec, c_out, tw);
        l_out = from_lean_bytes(lean_filters_rolling(to_lean_bytes(rec), to_lean_bytes(tw.b)));
    } else if (mode == 5) {
        Bytes rec = build_gcs(f);
        c_out = run_gcs(rec);
        l_out = call(lean_filters_gcs, rec);
    } else {
        W side;
        run_basic(f, c_out, side);
        l_out = call(lean_filters_basic, side);
    }
    check_eq("filters", c_out.b, l_out);
    return 0;
}
