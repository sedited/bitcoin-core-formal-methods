#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <script/miniscript.h>
#include <script/script.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <optional>
#include <span>
#include <string>
#include <vector>

extern "C" {
lean_object* initialize_miniscript_Ffi(uint8_t builtin);
lean_object* lean_miniscript_parse_type(lean_object* rec);
lean_object* lean_miniscript_to_script(lean_object* rec);
lean_object* lean_miniscript_satisfy(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using miniscript::Availability;
using miniscript::MiniscriptContext;
using miniscript::Type;
using miniscript::operator""_mst;

int g_forced_mode = -1;
bool g_cal_ignore_tapscript_ctx = false;
bool g_cal_script_ignore_tap = false;
bool g_cal_sat_ignore_nonmal = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_miniscript_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"parse_type", "to_script", "satisfy"});
        g_cal_ignore_tapscript_ctx = lean_fuzz::cal_eq("ignore_tapscript_ctx");
        g_cal_script_ignore_tap = lean_fuzz::cal_eq("script_ignore_tap");
        g_cal_sat_ignore_nonmal = lean_fuzz::cal_eq("sat_ignore_nonmal");
    });
}

uint32_t type_to_bits(Type t)
{
    uint32_t b = 0;
    if (t << "B"_mst) b |= (1U << 0);
    if (t << "V"_mst) b |= (1U << 1);
    if (t << "K"_mst) b |= (1U << 2);
    if (t << "W"_mst) b |= (1U << 3);
    if (t << "z"_mst) b |= (1U << 4);
    if (t << "o"_mst) b |= (1U << 5);
    if (t << "n"_mst) b |= (1U << 6);
    if (t << "d"_mst) b |= (1U << 7);
    if (t << "u"_mst) b |= (1U << 8);
    if (t << "e"_mst) b |= (1U << 9);
    if (t << "f"_mst) b |= (1U << 10);
    if (t << "s"_mst) b |= (1U << 11);
    if (t << "m"_mst) b |= (1U << 12);
    if (t << "x"_mst) b |= (1U << 13);
    if (t << "g"_mst) b |= (1U << 14);
    if (t << "h"_mst) b |= (1U << 15);
    if (t << "i"_mst) b |= (1U << 16);
    if (t << "j"_mst) b |= (1U << 17);
    if (t << "k"_mst) b |= (1U << 18);
    return b;
}

std::vector<unsigned char> make_sig(MiniscriptContext ctx, uint8_t id)
{
    size_t len = miniscript::IsTapscript(ctx) ? 64 : 71;
    std::vector<unsigned char> sig(len, 0x55);
    sig[len - 1] = id;
    return sig;
}

std::vector<unsigned char> make_preimage(uint8_t tag, const std::vector<unsigned char>& h)
{
    std::vector<unsigned char> out;
    out.reserve(32);
    out.push_back(tag);
    size_t take = std::min<size_t>(16, h.size());
    out.insert(out.end(), h.begin(), h.begin() + take);
    out.insert(out.end(), 31 - take, 0x33);
    return out;
}

struct TestCtx {
    using Key = uint32_t;
    MiniscriptContext m_ctx;
    uint64_t sig_mask = 0;
    uint32_t older_max = 0;
    uint32_t after_max = 0;
    uint8_t hash_mask = 0;
    bool maybe_mode = false;

    explicit TestCtx(MiniscriptContext c) : m_ctx(c) {}

    MiniscriptContext MsContext() const { return m_ctx; }
    bool KeyCompare(const Key& a, const Key& b) const { return a < b; }

    std::optional<Key> FromString(std::span<const char> in) const
    {
        if (in.size() < 2 || in[0] != 'k') return std::nullopt;
        if (in.size() > 2 && in[1] == '0') return std::nullopt;
        uint32_t acc = 0;
        for (size_t i = 1; i < in.size(); ++i) {
            if (in[i] < '0' || in[i] > '9') return std::nullopt;
            acc = acc * 10 + static_cast<uint32_t>(in[i] - '0');
            if (acc > 255) return std::nullopt;
        }
        return acc;
    }

    std::vector<unsigned char> ToPKBytes(const Key& id) const
    {
        if (!miniscript::IsTapscript(m_ctx)) {
            std::vector<unsigned char> pk(33, 0);
            pk[0] = 0x02;
            pk[32] = static_cast<unsigned char>(id);
            return pk;
        }
        std::vector<unsigned char> pk(32, 0);
        pk[31] = static_cast<unsigned char>(id);
        return pk;
    }

    std::vector<unsigned char> ToPKHBytes(const Key& id) const
    {
        std::vector<unsigned char> h(20, 0);
        h[0] = miniscript::IsTapscript(m_ctx) ? 0x22 : 0x11;
        h[19] = static_cast<unsigned char>(id);
        return h;
    }

    Availability ok_av() const { return maybe_mode ? Availability::MAYBE : Availability::YES; }

    Availability Sign(const Key& id, std::vector<unsigned char>& sig) const
    {
        if (((sig_mask >> (id % 64)) & 1ULL) != 0) {
            sig = make_sig(m_ctx, static_cast<uint8_t>(id));
            return ok_av();
        }
        return Availability::NO;
    }

    bool CheckOlder(uint32_t k) const
    {
        constexpr uint32_t TYPE_FLAG = 1U << 22;
        bool same = ((k & TYPE_FLAG) == (older_max & TYPE_FLAG));
        return same && ((k & 0x0000ffffU) <= (older_max & 0x0000ffffU));
    }

    bool CheckAfter(uint32_t k) const
    {
        constexpr uint32_t THRESH = 500000000U;
        bool same = ((k >= THRESH) == (after_max >= THRESH));
        return same && (k <= after_max);
    }

    Availability SatSHA256(const std::vector<unsigned char>& hash, std::vector<unsigned char>& pre) const
    {
        if ((hash_mask & 1) != 0) {
            pre = make_preimage(0x01, hash);
            return ok_av();
        }
        return Availability::NO;
    }

    Availability SatRIPEMD160(const std::vector<unsigned char>& hash, std::vector<unsigned char>& pre) const
    {
        if ((hash_mask & 2) != 0) {
            pre = make_preimage(0x02, hash);
            return ok_av();
        }
        return Availability::NO;
    }

    Availability SatHASH256(const std::vector<unsigned char>& hash, std::vector<unsigned char>& pre) const
    {
        if ((hash_mask & 4) != 0) {
            pre = make_preimage(0x03, hash);
            return ok_av();
        }
        return Availability::NO;
    }

    Availability SatHASH160(const std::vector<unsigned char>& hash, std::vector<unsigned char>& pre) const
    {
        if ((hash_mask & 8) != 0) {
            pre = make_preimage(0x04, hash);
            return ok_av();
        }
        return Availability::NO;
    }
};

struct SatParams {
    uint64_t sigMask;
    uint32_t olderMax;
    uint32_t afterMax;
    uint8_t hashMask;
    uint8_t nonMal;
    uint8_t maybeU;
};

SatParams read_sat_params(FuzzIn& in)
{
    uint64_t sm16 = in.u16();
    uint64_t sigMask = sm16 | (sm16 << 16) | (sm16 << 32) | (sm16 << 48);
    uint16_t om16 = in.u16();
    uint32_t olderMax = ((om16 & 0x8000U) ? (1U << 22) : 0U) | (om16 & 0x03ffU);
    uint16_t am16 = in.u16();
    uint32_t afterMax = ((am16 & 0x8000U) ? 500000000U : 0U) + (am16 & 0x03ffU);
    uint8_t sflags = in.u8();
    return SatParams{
        sigMask,
        olderMax,
        afterMax,
        static_cast<uint8_t>(sflags & 0x0fU),
        static_cast<uint8_t>((sflags >> 4) & 1U),
        static_cast<uint8_t>((sflags >> 5) & 1U),
    };
}

struct Wr : lean_fuzz::Wr {
    void bytes(const Bytes& v) { bytes64(v); }
    void str_bytes(const std::string& s) { bytes64(s); }
    void list_bytes(const std::vector<std::vector<unsigned char>>& vs)
    {
        u64(vs.size());
        for (const auto& v : vs) bytes64(v);
    }
};

std::string hex_from_byte(uint8_t b, size_t nbytes)
{
    static const char* H = "0123456789abcdef";
    std::string s;
    s.reserve(nbytes * 2);
    for (size_t i = 0; i < nbytes; ++i) {
        uint8_t v = static_cast<uint8_t>(b + i);
        s.push_back(H[v >> 4]);
        s.push_back(H[v & 0xf]);
    }
    return s;
}

std::string gen_key(FuzzIn& in)
{
    return "k" + std::to_string(in.u8() % 16);
}

std::string gen_older(FuzzIn& in)
{
    uint16_t v = in.u16();
    uint32_t base = (v & 0x8000U) ? (1U << 22) : 0U;
    uint32_t off = (v & 0x4000U) ? (1U + (v & 0x1fU)) : (1U + (v % 500U));
    return std::to_string(base + off);
}

std::string gen_after(FuzzIn& in)
{
    uint16_t v = in.u16();
    uint32_t base = (v & 0x8000U) ? 500000000U : 0U;
    uint32_t minv = (base == 0U) ? 1U : 0U;
    uint32_t off = (v & 0x4000U) ? (minv + (v & 0x1fU)) : (minv + (v % 500U));
    return std::to_string(base + off);
}

std::string gen_expr(FuzzIn& in, bool tap, int depth, char want)
{
    if (depth <= 0) {
        if (want == 'V') {
            uint8_t m = in.u8() % 6;
            if (m == 0) return "v:pk(" + gen_key(in) + ")";
            if (m == 1) return "v:pkh(" + gen_key(in) + ")";
            if (m == 2) return "v:older(" + gen_older(in) + ")";
            if (m == 3) return "v:after(" + gen_after(in) + ")";
            if (m == 4) return "v:sha256(" + hex_from_byte(in.u8(), 32) + ")";
            return (in.u8() & 1) ? "v:1" : "v:0";
        }
        if (want == 'W') {
            uint8_t m = in.u8() % 6;
            if (m == 0) return "s:pk(" + gen_key(in) + ")";
            if (m == 1) return "a:pkh(" + gen_key(in) + ")";
            if (m == 2) return "s:sha256(" + hex_from_byte(in.u8(), 32) + ")";
            if (m == 3) return "a:0";
            if (m == 4) return "s:d:v:older(" + gen_older(in) + ")";
            return "a:d:v:after(" + gen_after(in) + ")";
        }
        if (want == 'K') {
            return (in.u8() & 1) ? ("pk_k(" + gen_key(in) + ")") : ("pk_h(" + gen_key(in) + ")");
        }
        uint8_t m = in.u8() % 12;
        if (m == 0) return "pk(" + gen_key(in) + ")";
        if (m == 1) return "pkh(" + gen_key(in) + ")";
        if (m == 2) return "older(" + gen_older(in) + ")";
        if (m == 3) return "after(" + gen_after(in) + ")";
        if (m == 4) return "sha256(" + hex_from_byte(in.u8(), 32) + ")";
        if (m == 5) return "hash256(" + hex_from_byte(in.u8(), 32) + ")";
        if (m == 6) return "ripemd160(" + hex_from_byte(in.u8(), 20) + ")";
        if (m == 7) return "hash160(" + hex_from_byte(in.u8(), 20) + ")";
        if (m == 8) return (in.u8() & 1) ? "1" : "0";
        if (m == 9) {
            uint8_t nb = in.u8();
            size_t n = (nb >= 224) ? (1 + (nb % 20)) : (1 + (nb % 4));
            size_t k = 1 + (in.u8() % n);
            std::string s = std::string(tap ? "multi_a(" : "multi(") + std::to_string(k);
            uint8_t kmod = (n > 4) ? 24 : 16;
            for (size_t i = 0; i < n; ++i) s += ",k" + std::to_string(in.u8() % kmod);
            return s + ")";
        }
        if (m == 10) return "d:v:older(" + gen_older(in) + ")";
        return "d:v:after(" + gen_after(in) + ")";
    }
    if (want == 'V') {
        uint8_t m = in.u8() % 6;
        if (m == 0) return "v:" + gen_expr(in, tap, depth - 1, 'B');
        if (m == 1) return "and_v(" + gen_expr(in, tap, depth - 1, 'V') + "," + gen_expr(in, tap, depth - 1, 'V') + ")";
        if (m == 2) return "or_c(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'V') + ")";
        if (m == 3) return "or_i(" + gen_expr(in, tap, depth - 1, 'V') + "," + gen_expr(in, tap, depth - 1, 'V') + ")";
        if (m == 4) return "andor(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'V') + "," + gen_expr(in, tap, depth - 1, 'V') + ")";
        return gen_expr(in, tap, 0, 'V');
    }
    if (want == 'W') {
        uint8_t m = in.u8() % 3;
        if (m == 0) return "a:" + gen_expr(in, tap, depth - 1, 'B');
        if (m == 1) return "s:" + gen_expr(in, tap, depth - 1, 'B');
        return gen_expr(in, tap, 0, 'W');
    }
    if (want == 'K') {
        uint8_t m = in.u8() % 4;
        if (m == 0) return gen_expr(in, tap, 0, 'K');
        if (m == 1) return "and_v(" + gen_expr(in, tap, depth - 1, 'V') + "," + gen_expr(in, tap, depth - 1, 'K') + ")";
        if (m == 2) return "or_i(" + gen_expr(in, tap, depth - 1, 'K') + "," + gen_expr(in, tap, depth - 1, 'K') + ")";
        return "andor(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'K') + "," + gen_expr(in, tap, depth - 1, 'K') + ")";
    }
    uint8_t m = in.u8() % 16;
    if (m == 0) return "and_v(" + gen_expr(in, tap, depth - 1, 'V') + "," + gen_expr(in, tap, depth - 1, 'B') + ")";
    if (m == 1) return "and_b(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'W') + ")";
    if (m == 2) return "and_n(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'B') + ")";
    if (m == 3) return "or_b(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'W') + ")";
    if (m == 4) return "or_d(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'B') + ")";
    if (m == 5) return "or_i(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'B') + ")";
    if (m == 6) return "andor(" + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'B') + "," + gen_expr(in, tap, depth - 1, 'B') + ")";
    if (m == 7) {
        size_t n = 1 + (in.u8() % 4);
        size_t k = 1 + (in.u8() % n);
        std::string s = "thresh(" + std::to_string(k) + "," + gen_expr(in, tap, depth - 1, 'B');
        for (size_t i = 1; i < n; ++i) s += "," + gen_expr(in, tap, depth - 1, 'W');
        return s + ")";
    }
    if (m == 8) return "c:" + gen_expr(in, tap, depth - 1, 'K');
    if (m == 9) return "d:" + gen_expr(in, tap, depth - 1, 'V');
    if (m == 10) return "j:" + gen_expr(in, tap, depth - 1, 'B');
    if (m == 11) return "n:" + gen_expr(in, tap, depth - 1, 'B');
    if (m == 12) return "t:" + gen_expr(in, tap, depth - 1, 'V');
    if (m == 13) return "l:" + gen_expr(in, tap, depth - 1, 'B');
    if (m == 14) return "u:" + gen_expr(in, tap, depth - 1, 'B');
    return gen_expr(in, tap, 0, 'B');
}

std::string build_expr(FuzzIn& in, bool tap, int depth)
{
    uint8_t sel = in.u8();
    if (depth <= 0 || sel < 80) {
        uint8_t k = sel % 13;
        std::string key = "k" + std::to_string(in.u8() % 16);
        if (k == 0) return "pk(" + key + ")";
        if (k == 1) return "pkh(" + key + ")";
        if (k == 2) return "pk_k(" + key + ")";
        if (k == 3) return "pk_h(" + key + ")";
        if (k == 4) return "older(" + std::to_string(1 + (in.u32() & 0x00400fffU)) + ")";
        if (k == 5) return "after(" + std::to_string((in.u8() & 1) ? (1 + (in.u32() % 10000)) : (500000000U + (in.u32() % 10000))) + ")";
        if (k == 6) return "sha256(" + hex_from_byte(in.u8(), 32) + ")";
        if (k == 7) return "hash256(" + hex_from_byte(in.u8(), 32) + ")";
        if (k == 8) return "ripemd160(" + hex_from_byte(in.u8(), 20) + ")";
        if (k == 9) return "hash160(" + hex_from_byte(in.u8(), 20) + ")";
        if (k == 10) return "0";
        if (k == 11) return "1";
        size_t n = 1 + (in.u8() % 4);
        size_t kv = 1 + (in.u8() % n);
        bool use_a = (in.u8() & 1) != 0;
        std::string s = std::string(use_a ? "multi_a(" : "multi(") + std::to_string(kv);
        for (size_t i = 0; i < n; ++i) s += ",k" + std::to_string(in.u8() % 16);
        return s + ")";
    }
    uint8_t op = sel % 18;
    static const char* wraps = "ascdvjnutl";
    if (op < 10) {
        return std::string(1, wraps[op]) + ":" + build_expr(in, tap, depth - 1);
    }
    if (op == 10) return "and_v(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    if (op == 11) return "and_b(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    if (op == 12) return "and_n(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    if (op == 13) return "or_b(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    if (op == 14) return "or_c(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    if (op == 15) return "or_d(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    if (op == 16) return "or_i(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    if (in.u8() & 1) {
        return "andor(" + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + "," + build_expr(in, tap, depth - 1) + ")";
    }
    size_t n = 1 + (in.u8() % 4);
    size_t kv = 1 + (in.u8() % n);
    std::string s = "thresh(" + std::to_string(kv);
    for (size_t i = 0; i < n; ++i) s += "," + build_expr(in, tap, depth - 1);
    return s + ")";
}

uint8_t encode_avail(Availability a)
{
    switch (a) {
    case Availability::NO: return 0;
    case Availability::YES: return 1;
    case Availability::MAYBE: return 2;
    }
    return 0;
}

void check_eq(const char* name, const std::string& expr, const Bytes& core, const Bytes& lean)
{
    if (core != lean) {
        std::fprintf(stderr, "expr='%s'\n", expr.c_str());
        lean_fuzz::check_eq(name, core, lean);
    }
}

bool fuzz_parse_type(bool tap, const std::string& expr)
{
    Wr rec;
    rec.u8(tap ? 1 : 0);
    rec.str_bytes(expr);

    MiniscriptContext core_ctx = (tap && !g_cal_ignore_tapscript_ctx) ? MiniscriptContext::TAPSCRIPT : MiniscriptContext::P2WSH;
    TestCtx ctx(core_ctx);
    auto node = miniscript::FromString(expr, ctx);
    Wr core;
    if (!node) {
        core.bl(false);
    } else {
        core.bl(true);
        core.u32(type_to_bits(node->GetType()));
        core.u64(node->ScriptSize());
        core.bl(node->IsValid());
        core.bl(node->IsValidTopLevel());
        core.bl(node->IsSane());
        core.bl(node->IsSaneSubexpression());
        core.bl(node->CheckOpsLimit());
        core.bl(node->CheckStackSize());
        core.bl(node->CheckDuplicateKey());
        core.bl(node->CheckTimeLocksMix());
        if (auto ops = node->GetOps()) {
            core.bl(true);
            core.u64(*ops);
        } else {
            core.bl(false);
            core.u64(0);
        }
        if (auto ss = node->GetStackSize()) {
            core.bl(true);
            core.u64(static_cast<uint64_t>(static_cast<int64_t>(*ss)));
        } else {
            core.bl(false);
            core.u64(0);
        }
        if (auto ess = node->GetExecStackSize()) {
            core.bl(true);
            core.u64(static_cast<uint64_t>(static_cast<int64_t>(*ess)));
        } else {
            core.bl(false);
            core.u64(0);
        }
        if (auto ws = node->GetWitnessSize()) {
            core.bl(true);
            core.u64(*ws);
        } else {
            core.bl(false);
            core.u64(0);
        }
    }

    check_eq("parse_type", expr, core.b, call(lean_miniscript_parse_type, rec));
    return static_cast<bool>(node);
}

void fuzz_to_script(bool tap, const std::string& expr)
{
    Wr rec;
    rec.u8(tap ? 1 : 0);
    rec.str_bytes(expr);

    MiniscriptContext core_ctx = (tap && !g_cal_script_ignore_tap) ? MiniscriptContext::TAPSCRIPT : MiniscriptContext::P2WSH;
    TestCtx ctx(core_ctx);
    auto node = miniscript::FromString(expr, ctx);
    Wr core;
    if (!node) {
        core.bl(false);
    } else {
        CScript sc = node->ToScript(ctx);
        Bytes sb(sc.begin(), sc.end());
        core.bl(true);
        core.bytes(sb);
    }

    check_eq("to_script", expr, core.b, call(lean_miniscript_to_script, rec));
}

void fuzz_satisfy(bool tap, const std::string& expr, const SatParams& sp)
{
    Wr rec;
    rec.u8(tap ? 1 : 0);
    rec.str_bytes(expr);
    rec.u64(sp.sigMask);
    rec.u32(sp.olderMax);
    rec.u32(sp.afterMax);
    rec.u8(sp.hashMask);
    rec.u8(sp.nonMal);
    rec.u8(sp.maybeU);

    MiniscriptContext core_ctx = (tap && !g_cal_script_ignore_tap) ? MiniscriptContext::TAPSCRIPT : MiniscriptContext::P2WSH;
    TestCtx ctx(core_ctx);
    ctx.sig_mask = sp.sigMask;
    ctx.older_max = sp.olderMax;
    ctx.after_max = sp.afterMax;
    ctx.hash_mask = sp.hashMask;
    ctx.maybe_mode = (sp.maybeU != 0);

    auto node = miniscript::FromString(expr, ctx);
    Wr core;
    if (!node || !node->IsValid()) {
        core.bl(false);
    } else {
        std::vector<std::vector<unsigned char>> stack;
        Availability av = node->Satisfy(ctx, stack, g_cal_sat_ignore_nonmal ? false : (sp.nonMal != 0));
        core.bl(true);
        core.u8(encode_avail(av));
        core.list_bytes(stack);
    }

    check_eq("satisfy", expr, core.b, call(lean_miniscript_satisfy, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 2) return 0;
    FuzzIn in{data, size, 0};
    uint8_t hdr = in.u8();
    bool tap = (hdr & 1) != 0;
    uint8_t kind = (hdr >> 1) & 15;
    int depth = static_cast<int>((hdr >> 5) & 3);
    SatParams sp = read_sat_params(in);
    std::string expr;
    if (kind < 11) {
        expr = gen_expr(in, tap, depth, 'B');
    } else if (kind == 11) {
        static const char nonb[3] = {'V', 'W', 'K'};
        expr = gen_expr(in, tap, depth, nonb[in.u8() % 3]);
    } else if (kind < 14) {
        expr = build_expr(in, tap, depth);
    } else if (kind == 14) {
        static const char* bads[] = {
            "", "vv:pk(k0)", "older(0)", "older(2147483648)", "after(0)", "after(01)",
            "multi(1,k0)", "multi_a(1,k0)", "thresh(2,pk(k0))", "pk(k01)", "pk(k256)",
            "sha256(00)", "and_v(pk(k0))", "z:pk(k0)", "pk(k0)extra",
            "older(16)", "older(2147483647)", "after(499999999)", "after(500000000)",
            "thresh(0,pk(k0))", "multi(0,k0)", "multi(2,k0)"
        };
        expr = bads[in.u8() % (sizeof(bads) / sizeof(bads[0]))];
    } else {
        expr = in.rest_str(512);
    }
    if (g_forced_mode == 0) {
        fuzz_parse_type(tap, expr);
    } else if (g_forced_mode == 1) {
        fuzz_to_script(tap, expr);
    } else if (g_forced_mode == 2) {
        fuzz_satisfy(tap, expr, sp);
    } else {
        if (fuzz_parse_type(tap, expr)) {
            fuzz_to_script(tap, expr);
            fuzz_satisfy(tap, expr, sp);
        }
    }
    return 0;
}
