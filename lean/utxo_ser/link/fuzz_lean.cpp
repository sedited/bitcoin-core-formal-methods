#include <chain.h>
#include <coins.h>
#include <compressor.h>
#include <consensus/amount.h>
#include <flatfile.h>
#include <kernel/cs_main.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <sync.h>
#include <uint256.h>
#include <undo.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ios>
#include <limits>
#include <span>
#include <vector>

extern "C" {
lean_object* initialize_utxo__ser_UtxoSer_Ffi(uint8_t builtin);
lean_object* lean_utxo_ser_amount_comp(lean_object* rec);
lean_object* lean_utxo_ser_script_comp(lean_object* rec);
lean_object* lean_utxo_ser_coin_undo(lean_object* rec);
lean_object* lean_utxo_ser_disk_index(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

static constexpr uint32_t kMaxCoinHeight = 0x7fffffffU;

static constexpr uint8_t kGx[32] = {
    0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac,
    0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07,
    0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9,
    0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98,
};
static constexpr uint8_t kGy[32] = {
    0x48, 0x3a, 0xda, 0x77, 0x26, 0xa3, 0xc4, 0x65,
    0x5d, 0xa4, 0xfb, 0xfc, 0x0e, 0x11, 0x08, 0xa8,
    0xfd, 0x17, 0xb4, 0x48, 0xa6, 0x85, 0x54, 0x19,
    0x9c, 0x47, 0xd0, 0x8f, 0xfb, 0x10, 0xd4, 0xb8,
};
static constexpr uint8_t kNegGy[32] = {
    0xb7, 0xc5, 0x25, 0x88, 0xd9, 0x5c, 0x3b, 0x9a,
    0xa2, 0x5b, 0x04, 0x03, 0xf1, 0xee, 0xf7, 0x57,
    0x02, 0xe8, 0x4b, 0xb7, 0x59, 0x7a, 0xab, 0xe6,
    0x63, 0xb8, 0x2f, 0x6f, 0x04, 0xef, 0x27, 0x77,
};
static constexpr uint8_t k2Gx[32] = {
    0xc6, 0x04, 0x7f, 0x94, 0x41, 0xed, 0x7d, 0x6d,
    0x30, 0x45, 0x40, 0x6e, 0x95, 0xc0, 0x7c, 0xd8,
    0x5c, 0x77, 0x8e, 0x4b, 0x8c, 0xef, 0x3c, 0xa7,
    0xab, 0xac, 0x09, 0xb9, 0x5c, 0x70, 0x9e, 0xe5,
};
static constexpr uint8_t k2Gy[32] = {
    0x1a, 0xe1, 0x68, 0xfe, 0xa6, 0x3d, 0xc3, 0x39,
    0xa3, 0xc5, 0x84, 0x19, 0x46, 0x6c, 0xea, 0xef,
    0x7f, 0x63, 0x26, 0x53, 0x26, 0x6d, 0x0e, 0x12,
    0x36, 0x43, 0x1a, 0x95, 0x0c, 0xfe, 0x52, 0xa4,
};
static constexpr uint8_t kNeg2Gy[32] = {
    0xe5, 0x1e, 0x97, 0x01, 0x59, 0xc2, 0x3c, 0xc6,
    0x5c, 0x3a, 0x7b, 0xe6, 0xb9, 0x93, 0x15, 0x10,
    0x80, 0x9c, 0xd9, 0xac, 0xd9, 0x92, 0xf1, 0xed,
    0xc9, 0xbc, 0xe5, 0x6a, 0xf3, 0x01, 0xa9, 0x8b,
};

int g_forced_mode = -1;
bool g_cal_amount_off_by_one = false;
bool g_cal_script_no_special = false;
bool g_cal_drop_coinbase_flag = false;
bool g_cal_disk_drop_undo_flag = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_utxo__ser_UtxoSer_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"amount_comp", "script_comp", "coin_undo", "disk_index"});
        g_cal_amount_off_by_one = lean_fuzz::cal_eq("amount_off_by_one");
        g_cal_script_no_special = lean_fuzz::cal_eq("script_no_special");
        g_cal_drop_coinbase_flag = lean_fuzz::cal_eq("drop_coinbase_flag");
        g_cal_disk_drop_undo_flag = lean_fuzz::cal_eq("disk_drop_undo_flag");
    });
}

struct Wr : lean_fuzz::Wr {
    void lenScript(const CScript& s) { lenBytes(s.data(), s.size()); }
    void lenStream(const DataStream& ds)
    {
        lenBytes(reinterpret_cast<const uint8_t*>(ds.data()), ds.size());
    }
};

Bytes ds_to_bytes(const DataStream& ds)
{
    const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
    return Bytes(p, p + ds.size());
}

CScript make_p2pkh(const Bytes& hash20)
{
    CScript s;
    s.push_back(OP_DUP);
    s.push_back(OP_HASH160);
    s.push_back(20);
    s.insert(s.end(), hash20.begin(), hash20.end());
    s.push_back(OP_EQUALVERIFY);
    s.push_back(OP_CHECKSIG);
    return s;
}

CScript make_p2sh(const Bytes& hash20)
{
    CScript s;
    s.push_back(OP_HASH160);
    s.push_back(20);
    s.insert(s.end(), hash20.begin(), hash20.end());
    s.push_back(OP_EQUAL);
    return s;
}

CScript make_p2pk_comp(uint8_t prefix, const uint8_t x32[32])
{
    CScript s;
    s.push_back(33);
    s.push_back(prefix);
    s.insert(s.end(), x32, x32 + 32);
    s.push_back(OP_CHECKSIG);
    return s;
}

CScript make_p2pk_uncomp(const uint8_t x32[32], const uint8_t y32[32])
{
    CScript s;
    s.push_back(65);
    s.push_back(0x04);
    s.insert(s.end(), x32, x32 + 32);
    s.insert(s.end(), y32, y32 + 32);
    s.push_back(OP_CHECKSIG);
    return s;
}

CScript gen_fuzz_script(FuzzIn& in)
{
    uint8_t kind = in.u8() % 8;
    if (kind == 0) {
        return make_p2pkh(in.exact(20));
    } else if (kind == 1) {
        return make_p2sh(in.exact(20));
    } else if (kind == 2) {
        Bytes x = in.exact(32);
        return make_p2pk_comp(in.bit() ? 0x02 : 0x03, x.data());
    } else if (kind == 3) {
        switch (in.u8() % 4) {
        case 0: return make_p2pk_uncomp(kGx, kGy);
        case 1: return make_p2pk_uncomp(kGx, kNegGy);
        case 2: return make_p2pk_uncomp(k2Gx, k2Gy);
        default: return make_p2pk_uncomp(k2Gx, kNeg2Gy);
        }
    } else if (kind == 4) {
        CScript s;
        switch (in.u8() % 4) {
        case 0: s = make_p2pkh(in.exact(20)); break;
        case 1: s = make_p2sh(in.exact(20)); break;
        case 2: {
            Bytes x = in.exact(32);
            s = make_p2pk_comp(in.bit() ? 0x02 : 0x03, x.data());
            break;
        }
        default: s = make_p2pk_uncomp(kGx, kGy); break;
        }
        if (!s.empty()) {
            size_t idx = in.u8() % s.size();
            s[idx] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
        }
        return s;
    } else if (kind == 5) {
        return CScript{};
    } else {
        size_t len = (in.u8() % 20 == 0) ? (120 + (in.u8() % 20)) : (in.u8() % 80);
        Bytes raw = in.exact(len);
        return CScript(raw.begin(), raw.end());
    }
}

void check_amount_compress(uint64_t n)
{
    Wr rec;
    rec.u8(0);
    rec.u64(n);

    Wr core;
    uint64_t core_n = (g_cal_amount_off_by_one && n > 0) ? (n - 1) : n;
    uint64_t comp = CompressAmount(core_n);
    uint64_t decomp = DecompressAmount(comp);
    core.u64(comp);
    core.u64(decomp);
    DataStream ds;
    CAmount amt = static_cast<CAmount>(n);
    ds << Using<AmountCompression>(amt);
    core.lenStream(ds);

    check_eq("amount_comp(compress)", core.b, call(lean_utxo_ser_amount_comp, rec));
}

void check_amount_decompress(uint64_t x)
{
    Wr rec;
    rec.u8(1);
    rec.u64(x);

    Wr core;
    uint64_t decomp = DecompressAmount(x);
    uint64_t recomp = CompressAmount(decomp);
    core.u64(decomp);
    core.u64(recomp);

    check_eq("amount_comp(decompress)", core.b, call(lean_utxo_ser_amount_comp, rec));
}

void check_amount_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(2);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CAmount amt = 0;
        ds >> Using<AmountCompression>(amt);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.i64(amt);
        DataStream out;
        out << Using<AmountCompression>(amt);
        core.lenStream(out);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("amount_comp(wire)", core.b, call(lean_utxo_ser_amount_comp, rec));
}

void run_amount_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    static const uint64_t kAmounts[] = {
        0ULL, 1ULL, 2ULL, 8ULL, 9ULL, 10ULL, 11ULL, 19ULL, 20ULL,
        89ULL, 90ULL, 99ULL, 100ULL, 101ULL, 999ULL, 1000ULL,
        123456789ULL,
        static_cast<uint64_t>(COIN),
        static_cast<uint64_t>(10 * COIN),
        static_cast<uint64_t>(50 * COIN),
        static_cast<uint64_t>(100 * COIN),
        static_cast<uint64_t>(MAX_MONEY - 1),
        static_cast<uint64_t>(MAX_MONEY),
        static_cast<uint64_t>(MAX_MONEY + 1),
        static_cast<uint64_t>(std::numeric_limits<int64_t>::max()),
        (1ULL << 63),
        std::numeric_limits<uint64_t>::max() - 1,
        std::numeric_limits<uint64_t>::max(),
    };
    for (uint64_t n : kAmounts) {
        check_amount_compress(n);
        uint64_t c = CompressAmount(n);
        check_amount_decompress(c);
        DataStream ds;
        CAmount amt = static_cast<CAmount>(n);
        ds << Using<AmountCompression>(amt);
        Bytes w = ds_to_bytes(ds);
        check_amount_wire(w);
        Bytes wt = w;
        wt.push_back(0xaa);
        check_amount_wire(wt);
    }

    uint64_t pow10 = 1;
    for (int e = 0; e <= 9; ++e) {
        for (uint64_t d = 1; d <= 9; ++d) {
            check_amount_compress(d * pow10);
            check_amount_compress((10 + d) * pow10);
        }
        if (e < 9) pow10 *= 10;
    }

    for (uint64_t x = 0; x <= 25; ++x) check_amount_decompress(x);
    for (uint64_t x = 99; x <= 115; ++x) check_amount_decompress(x);
    check_amount_decompress(21000000ULL);
    check_amount_decompress(std::numeric_limits<uint64_t>::max());

    check_amount_wire({});
    check_amount_wire({0x80});
    check_amount_wire({0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f});
    check_amount_wire({0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00});
}

void fuzz_amount_comp(FuzzIn& in)
{
    if (!g_cal_amount_off_by_one) run_amount_boundaries_once();
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        uint64_t n = in.u64();
        if (in.bit()) n %= (static_cast<uint64_t>(MAX_MONEY) + 1);
        check_amount_compress(n);
        DataStream ds;
        CAmount amt = static_cast<CAmount>(n);
        ds << Using<AmountCompression>(amt);
        Bytes w = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes tail = in.exact(in.u8() % 4);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_amount_wire(w);
    } else if (kind == 1) {
        check_amount_decompress(in.u64());
    } else if (kind == 2) {
        uint64_t base = in.u32();
        uint8_t exp = in.u8() % 11;
        uint64_t n = base;
        for (uint8_t i = 0; i < exp; ++i) n *= 10;
        check_amount_compress(n);
    } else {
        check_amount_wire(in.rest_capped(32));
    }
}

void check_script_compress(const CScript& script)
{
    Wr rec;
    rec.u8(0);
    rec.lenScript(script);

    Wr core;
    CompressedScript compr;
    if (!g_cal_script_no_special && CompressScript(script, compr)) {
        core.u8(1);
        core.u8(compr.empty() ? 0 : compr[0]);
        if (compr.size() > 1) {
            core.lenBytes(compr.data() + 1, compr.size() - 1);
        } else {
            core.lenBytes(nullptr, 0);
        }
    } else {
        core.u8(0);
    }
    DataStream ds;
    ds << Using<ScriptCompression>(script);
    core.lenStream(ds);

    check_eq("script_comp(compress)", core.b, call(lean_utxo_ser_script_comp, rec));
}

void check_script_decompress(uint32_t nSize, const Bytes& data)
{
    Wr rec;
    rec.u8(1);
    rec.u32(nSize);
    rec.lenBytes(data);

    Wr core;
    unsigned int expected = GetSpecialScriptSize(nSize);
    core.u32(expected);

    CScript out;
    bool ok = false;
    if (nSize < ScriptCompression::nSpecialScripts && data.size() == expected) {
        CompressedScript in_buf(data.begin(), data.end());
        ok = DecompressScript(out, nSize, in_buf);
    } else if (nSize >= ScriptCompression::nSpecialScripts) {
        CompressedScript in_buf;
        ok = DecompressScript(out, nSize, in_buf);
    }
    if (ok) {
        core.u8(1);
        core.lenScript(out);
    } else {
        core.u8(0);
    }

    check_eq("script_comp(decompress)", core.b, call(lean_utxo_ser_script_comp, rec));
}

void check_script_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(2);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CScript script;
        ds >> Using<ScriptCompression>(script);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.lenScript(script);
        DataStream out;
        out << Using<ScriptCompression>(script);
        core.lenStream(out);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("script_comp(wire)", core.b, call(lean_utxo_ser_script_comp, rec));
}

void run_script_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    Bytes h20(20);
    for (size_t i = 0; i < 20; ++i) h20[i] = static_cast<uint8_t>(0x10 + i);

    auto check_roundtrip = [](const CScript& sc) {
        check_script_compress(sc);
        DataStream ds;
        ds << Using<ScriptCompression>(sc);
        Bytes w = ds_to_bytes(ds);
        check_script_wire(w);
        if (!w.empty()) {
            Bytes trunc = w;
            trunc.pop_back();
            check_script_wire(trunc);
        }
        Bytes with_tail = w;
        with_tail.push_back(0x55);
        check_script_wire(with_tail);
    };

    CScript p2pkh = make_p2pkh(h20);
    check_roundtrip(p2pkh);
    for (size_t pos : {size_t{0}, size_t{1}, size_t{2}, size_t{23}, size_t{24}}) {
        CScript bad = p2pkh;
        bad[pos] ^= 1;
        check_roundtrip(bad);
    }
    {
        CScript short_p2pkh(p2pkh.begin(), p2pkh.end() - 1);
        check_roundtrip(short_p2pkh);
        CScript long_p2pkh = p2pkh;
        long_p2pkh.push_back(0x00);
        check_roundtrip(long_p2pkh);
    }

    CScript p2sh = make_p2sh(h20);
    check_roundtrip(p2sh);
    for (size_t pos : {size_t{0}, size_t{1}, size_t{22}}) {
        CScript bad = p2sh;
        bad[pos] ^= 1;
        check_roundtrip(bad);
    }
    {
        CScript short_p2sh(p2sh.begin(), p2sh.end() - 1);
        check_roundtrip(short_p2sh);
        CScript long_p2sh = p2sh;
        long_p2sh.push_back(0x00);
        check_roundtrip(long_p2sh);
    }

    CScript p2pk_02 = make_p2pk_comp(0x02, kGx);
    CScript p2pk_03 = make_p2pk_comp(0x03, k2Gx);
    check_roundtrip(p2pk_02);
    check_roundtrip(p2pk_03);
    for (size_t pos : {size_t{0}, size_t{1}, size_t{34}}) {
        CScript bad = p2pk_02;
        bad[pos] ^= 0x04;
        check_roundtrip(bad);
    }
    {
        CScript bad_tag = make_p2pk_comp(0x04, kGx);
        check_roundtrip(bad_tag);
        CScript bad_tag0 = make_p2pk_comp(0x00, kGx);
        check_roundtrip(bad_tag0);
        CScript short_pk(p2pk_02.begin(), p2pk_02.end() - 1);
        check_roundtrip(short_pk);
    }

    CScript p2pk_g = make_p2pk_uncomp(kGx, kGy);
    CScript p2pk_ng = make_p2pk_uncomp(kGx, kNegGy);
    CScript p2pk_2g = make_p2pk_uncomp(k2Gx, k2Gy);
    CScript p2pk_n2g = make_p2pk_uncomp(k2Gx, kNeg2Gy);
    check_roundtrip(p2pk_g);
    check_roundtrip(p2pk_ng);
    check_roundtrip(p2pk_2g);
    check_roundtrip(p2pk_n2g);
    {
        uint8_t bad_y[32];
        std::memcpy(bad_y, kGy, 32);
        bad_y[31] ^= 1;
        check_roundtrip(make_p2pk_uncomp(kGx, bad_y));

        uint8_t big_x[32];
        std::memset(big_x, 0xff, 32);
        check_roundtrip(make_p2pk_uncomp(big_x, kGy));

        for (size_t pos : {size_t{0}, size_t{1}, size_t{66}}) {
            CScript bad = p2pk_g;
            bad[pos] ^= 1;
            check_roundtrip(bad);
        }
        CScript short_u(p2pk_g.begin(), p2pk_g.end() - 1);
        check_roundtrip(short_u);
    }

    Bytes gx_vec(kGx, kGx + 32);
    Bytes g2x_vec(k2Gx, k2Gx + 32);
    Bytes bad_x_ge_p(32, 0xff);
    Bytes bad_x_nonres(32, 0x00);
    bad_x_nonres[31] = 5;
    check_script_decompress(0, h20);
    check_script_decompress(1, h20);
    check_script_decompress(2, gx_vec);
    check_script_decompress(3, g2x_vec);
    check_script_decompress(4, gx_vec);
    check_script_decompress(5, gx_vec);
    check_script_decompress(4, g2x_vec);
    check_script_decompress(5, g2x_vec);
    check_script_decompress(4, bad_x_ge_p);
    check_script_decompress(5, bad_x_ge_p);
    check_script_decompress(4, bad_x_nonres);
    check_script_decompress(5, bad_x_nonres);
    check_script_decompress(6, {});
    check_script_decompress(7, {});
    check_script_decompress(100, {});

    for (uint8_t tag : {uint8_t{4}, uint8_t{5}}) {
        Bytes w = {tag};
        w.insert(w.end(), bad_x_ge_p.begin(), bad_x_ge_p.end());
        check_script_wire(w);
        Bytes w2 = {tag};
        w2.insert(w2.end(), bad_x_nonres.begin(), bad_x_nonres.end());
        w2.push_back(0x99);
        check_script_wire(w2);
    }

    for (size_t len : {size_t{0}, size_t{1}, size_t{6}, size_t{100}, size_t{121}, size_t{122}, size_t{10000}}) {
        Bytes raw(len);
        for (size_t i = 0; i < len; ++i) raw[i] = static_cast<uint8_t>((i * 7 + 3) & 0xff);
        CScript sc(raw.begin(), raw.end());
        check_roundtrip(sc);
    }
    {
        Bytes raw(MAX_SCRIPT_SIZE + 1, 0x42);
        CScript big(raw.begin(), raw.end());
        check_script_compress(big);
        DataStream ds;
        ds << Using<ScriptCompression>(big);
        Bytes w = ds_to_bytes(ds);
        check_script_wire(w);
        Bytes wt = w;
        wt.push_back(0x77);
        check_script_wire(wt);
        Bytes trunc = w;
        trunc.pop_back();
        check_script_wire(trunc);
    }

    check_script_wire({});
}

void fuzz_script_comp(FuzzIn& in)
{
    if (!g_cal_script_no_special) run_script_boundaries_once();
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        CScript sc = gen_fuzz_script(in);
        check_script_compress(sc);
        DataStream ds;
        ds << Using<ScriptCompression>(sc);
        Bytes w = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes tail = in.exact(in.u8() % 8);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_script_wire(w);
    } else if (kind == 1) {
        uint32_t nSize = in.u8() % 8;
        unsigned int need = GetSpecialScriptSize(nSize);
        Bytes data = (need > 0) ? in.exact(need) : Bytes{};
        check_script_decompress(nSize, data);
    } else if (kind == 2) {
        CScript sc = gen_fuzz_script(in);
        DataStream ds;
        ds << Using<ScriptCompression>(sc);
        Bytes w = ds_to_bytes(ds);
        if (!w.empty()) {
            if (in.bit()) {
                w[in.u16() % w.size()] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
            } else {
                w.resize(in.u16() % w.size());
            }
        }
        check_script_wire(w);
    } else {
        check_script_wire(in.rest_capped(256));
    }
}

void write_txout_input(Wr& w, const CTxOut& out)
{
    w.i64(out.nValue);
    w.lenScript(out.scriptPubKey);
}

void write_coin_input(Wr& w, const Coin& c)
{
    write_txout_input(w, c.out);
    w.u32(c.nHeight);
    w.bl(c.fCoinBase);
}

void write_coin_core_fields(Wr& w, const Coin& c)
{
    w.i64(c.out.nValue);
    w.lenScript(c.out.scriptPubKey);
    w.u32(c.nHeight);
    w.bl(c.fCoinBase);
    w.bl(c.IsSpent());
}

void check_txout_comp(const CTxOut& out)
{
    Wr rec;
    rec.u8(0);
    write_txout_input(rec, out);

    Wr core;
    DataStream ds;
    ds << Using<TxOutCompression>(out);
    core.lenStream(ds);

    check_eq("coin_undo(txout_ser)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_txout_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(1);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CTxOut out;
        ds >> Using<TxOutCompression>(out);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.i64(out.nValue);
        core.lenScript(out.scriptPubKey);
        DataStream re;
        re << Using<TxOutCompression>(out);
        core.lenStream(re);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("coin_undo(txout_wire)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_coin_struct(const Coin& c)
{
    Wr rec;
    rec.u8(2);
    write_coin_input(rec, c);

    Coin core_c = c;
    if (g_cal_drop_coinbase_flag) core_c.fCoinBase = false;

    Wr core;
    core.bl(core_c.IsSpent());
    if (!core_c.IsSpent()) {
        DataStream ds_coin;
        ds_coin << core_c;
        core.lenStream(ds_coin);
    } else {
        core.lenBytes(nullptr, 0);
    }
    DataStream ds_undo;
    ds_undo << Using<TxInUndoFormatter>(core_c);
    core.lenStream(ds_undo);

    check_eq("coin_undo(coin_ser)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_coin_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(3);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        Coin c;
        ds >> c;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        write_coin_core_fields(core, c);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("coin_undo(coin_wire)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_txin_undo_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(4);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        Coin c;
        ds >> Using<TxInUndoFormatter>(c);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        write_coin_core_fields(core, c);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("coin_undo(txin_undo_wire)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_tx_undo_struct(const CTxUndo& u)
{
    Wr rec;
    rec.u8(5);
    rec.u32(static_cast<uint32_t>(u.vprevout.size()));
    for (const auto& c : u.vprevout) write_coin_input(rec, c);

    Wr core;
    DataStream ds;
    ds << u;
    core.lenStream(ds);

    check_eq("coin_undo(tx_undo_ser)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_tx_undo_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(6);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CTxUndo u;
        ds >> u;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.u32(static_cast<uint32_t>(u.vprevout.size()));
        for (const auto& c : u.vprevout) write_coin_core_fields(core, c);
        DataStream re;
        re << u;
        core.lenStream(re);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("coin_undo(tx_undo_wire)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_block_undo_struct(const CBlockUndo& bu)
{
    Wr rec;
    rec.u8(7);
    rec.u32(static_cast<uint32_t>(bu.vtxundo.size()));
    for (const auto& u : bu.vtxundo) {
        rec.u32(static_cast<uint32_t>(u.vprevout.size()));
        for (const auto& c : u.vprevout) write_coin_input(rec, c);
    }

    Wr core;
    DataStream ds;
    ds << bu;
    core.lenStream(ds);

    check_eq("coin_undo(block_undo_ser)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

void check_block_undo_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(8);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CBlockUndo bu;
        ds >> bu;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.u32(static_cast<uint32_t>(bu.vtxundo.size()));
        for (const auto& u : bu.vtxundo) {
            core.u32(static_cast<uint32_t>(u.vprevout.size()));
            for (const auto& c : u.vprevout) write_coin_core_fields(core, c);
        }
        DataStream re;
        re << bu;
        core.lenStream(re);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("coin_undo(block_undo_wire)", core.b, call(lean_utxo_ser_coin_undo, rec));
}

Coin make_coin(CAmount val, const CScript& script, uint32_t height, bool cb)
{
    Coin c;
    c.out = CTxOut(val, script);
    c.nHeight = height & kMaxCoinHeight;
    c.fCoinBase = cb;
    return c;
}

void run_coin_undo_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    Bytes h20(20, 0x33);
    CScript p2pkh = make_p2pkh(h20);
    CScript p2sh = make_p2sh(h20);
    CScript p2pk = make_p2pk_uncomp(kGx, kNegGy);
    CScript raw = CScript() << OP_RETURN << Bytes{0xde, 0xad, 0xbe, 0xef};

    check_coin_struct(make_coin(-1, p2pkh, 0, false));
    check_coin_struct(make_coin(-1, p2pkh, 100, true));

    static const uint32_t kHeights[] = {0U, 1U, 2U, 63U, 64U, 100U, 840000U, kMaxCoinHeight};
    static const CAmount kVals[] = {0, 1, 546, COIN, 50 * COIN, MAX_MONEY};

    std::vector<Coin> sample_coins;
    for (uint32_t h : kHeights) {
        for (bool cb : {false, true}) {
            CAmount v = kVals[(h + (cb ? 1 : 0)) % (sizeof(kVals) / sizeof(kVals[0]))];
            const CScript& sc = (h == 0) ? p2pkh : (h == 1 ? p2sh : (h == 100 ? p2pk : raw));
            Coin c = make_coin(v, sc, h, cb);
            sample_coins.push_back(c);

            check_txout_comp(c.out);
            {
                DataStream ds;
                ds << Using<TxOutCompression>(c.out);
                check_txout_wire(ds_to_bytes(ds));
            }
            check_coin_struct(c);
            {
                DataStream ds;
                ds << c;
                Bytes w = ds_to_bytes(ds);
                check_coin_wire(w);
                Bytes trunc = w;
                trunc.pop_back();
                check_coin_wire(trunc);
            }
            {
                DataStream ds;
                ds << Using<TxInUndoFormatter>(c);
                Bytes w = ds_to_bytes(ds);
                check_txin_undo_wire(w);
                Bytes trunc = w;
                trunc.pop_back();
                check_txin_undo_wire(trunc);
            }

            if (h > 0) {
                for (unsigned int dummy_ver : {0U, 1U, 2U, 127U, 128U, 70015U, 0xffffffffU}) {
                    DataStream ds;
                    uint32_t code = (h << 1) | (cb ? 1U : 0U);
                    ds << VARINT(code);
                    ds << VARINT(dummy_ver);
                    ds << Using<TxOutCompression>(c.out);
                    check_txin_undo_wire(ds_to_bytes(ds));
                }
            }
        }
    }

    CTxUndo txu_empty;
    check_tx_undo_struct(txu_empty);
    {
        DataStream ds;
        ds << txu_empty;
        check_tx_undo_wire(ds_to_bytes(ds));
    }

    CTxUndo txu_multi;
    txu_multi.vprevout = sample_coins;
    check_tx_undo_struct(txu_multi);
    {
        DataStream ds;
        ds << txu_multi;
        Bytes w = ds_to_bytes(ds);
        check_tx_undo_wire(w);
        Bytes trunc = w;
        trunc.pop_back();
        check_tx_undo_wire(trunc);
    }

    CBlockUndo bu_empty;
    check_block_undo_struct(bu_empty);
    {
        DataStream ds;
        ds << bu_empty;
        check_block_undo_wire(ds_to_bytes(ds));
    }

    CBlockUndo bu_multi;
    CTxUndo txu_one;
    txu_one.vprevout.push_back(make_coin(COIN, p2pkh, 0, false));
    txu_one.vprevout.push_back(make_coin(50 * COIN, p2sh, 1, true));
    bu_multi.vtxundo.push_back(txu_empty);
    bu_multi.vtxundo.push_back(txu_one);
    bu_multi.vtxundo.push_back(txu_multi);
    check_block_undo_struct(bu_multi);
    {
        DataStream ds;
        ds << bu_multi;
        Bytes w = ds_to_bytes(ds);
        check_block_undo_wire(w);
        Bytes wt = w;
        wt.push_back(0xee);
        check_block_undo_wire(wt);
        Bytes trunc = w;
        trunc.pop_back();
        check_block_undo_wire(trunc);
    }

    check_txout_wire({});
    check_coin_wire({});
    check_txin_undo_wire({});
    check_tx_undo_wire({});
    check_tx_undo_wire({254, 0x01, 0x00, 0x00, 0x02});
    check_block_undo_wire({});
    check_block_undo_wire({254, 0x01, 0x00, 0x00, 0x02});
}

Coin gen_fuzz_coin(FuzzIn& in)
{
    CAmount val = static_cast<CAmount>(in.u64());
    if (in.bit()) {
        val = static_cast<CAmount>(static_cast<uint64_t>(val) % (static_cast<uint64_t>(MAX_MONEY) + 1));
    }
    uint32_t h = (in.u8() % 4 == 0) ? 0U : (in.u32() & kMaxCoinHeight);
    bool cb = in.bit();
    return make_coin(val, gen_fuzz_script(in), h, cb);
}

void fuzz_coin_undo(FuzzIn& in)
{
    if (!g_cal_drop_coinbase_flag) run_coin_undo_boundaries_once();
    uint8_t kind = in.u8() % 6;
    if (kind == 0) {
        Coin c = gen_fuzz_coin(in);
        check_txout_comp(c.out);
        check_coin_struct(c);
        if (!c.IsSpent()) {
            DataStream ds;
            ds << c;
            Bytes w = ds_to_bytes(ds);
            if (in.bit()) {
                Bytes tail = in.exact(in.u8() % 6);
                w.insert(w.end(), tail.begin(), tail.end());
            }
            check_coin_wire(w);
        }
        DataStream dsu;
        dsu << Using<TxInUndoFormatter>(c);
        check_txin_undo_wire(ds_to_bytes(dsu));
    } else if (kind == 1) {
        CTxUndo u;
        size_t cnt = in.u8() % 6;
        for (size_t i = 0; i < cnt; ++i) u.vprevout.push_back(gen_fuzz_coin(in));
        check_tx_undo_struct(u);
        DataStream ds;
        ds << u;
        Bytes w = ds_to_bytes(ds);
        check_tx_undo_wire(w);
    } else if (kind == 2) {
        CBlockUndo bu;
        size_t tcnt = in.u8() % 4;
        for (size_t t = 0; t < tcnt; ++t) {
            CTxUndo u;
            size_t icnt = in.u8() % 4;
            for (size_t i = 0; i < icnt; ++i) u.vprevout.push_back(gen_fuzz_coin(in));
            bu.vtxundo.push_back(std::move(u));
        }
        check_block_undo_struct(bu);
        DataStream ds;
        ds << bu;
        Bytes w = ds_to_bytes(ds);
        if (!w.empty() && in.bit()) {
            w.resize(in.u16() % w.size());
        }
        check_block_undo_wire(w);
    } else if (kind == 3) {
        check_coin_wire(in.rest_capped(192));
    } else if (kind == 4) {
        check_txin_undo_wire(in.rest_capped(192));
    } else {
        Bytes raw = in.rest_capped(256);
        check_txout_wire(raw);
        check_tx_undo_wire(raw);
        check_block_undo_wire(raw);
    }
}

void check_flat_file_pos_struct(const FlatFilePos& pos)
{
    Wr rec;
    rec.u8(0);
    rec.i32(pos.nFile);
    rec.u64(pos.nPos);

    Wr core;
    core.bl(pos.IsNull());
    DataStream ds;
    ds << pos;
    core.lenStream(ds);

    check_eq("disk_index(flatfilepos_ser)", core.b, call(lean_utxo_ser_disk_index, rec));
}

void check_flat_file_pos_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(1);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        FlatFilePos pos;
        ds >> pos;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.i32(pos.nFile);
        core.u64(pos.nPos);
        core.bl(pos.IsNull());
        DataStream re;
        re << pos;
        core.lenStream(re);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("disk_index(flatfilepos_wire)", core.b, call(lean_utxo_ser_disk_index, rec));
}

void check_disk_index_struct(CDiskBlockIndex& idx)
{
    LOCK(::cs_main);
    Wr rec;
    rec.u8(2);
    rec.i32(idx.nHeight);
    rec.u32(idx.nStatus);
    rec.u32(idx.nTx);
    rec.i32(idx.nFile);
    rec.u64(idx.nDataPos);
    rec.u64(idx.nUndoPos);
    rec.i32(idx.nVersion);
    rec.raw(idx.hashPrev.begin(), 32);
    rec.raw(idx.hashMerkleRoot.begin(), 32);
    rec.u32(idx.nTime);
    rec.u32(idx.nBits);
    rec.u32(idx.nNonce);

    uint32_t saved_status = idx.nStatus;
    if (g_cal_disk_drop_undo_flag) {
        idx.nStatus &= ~static_cast<uint32_t>(BLOCK_HAVE_UNDO);
    }

    Wr core;
    DataStream ds;
    ds << idx;
    core.lenStream(ds);
    FlatFilePos bp = idx.GetBlockPos();
    core.i32(bp.nFile);
    core.u64(bp.nPos);
    core.bl(bp.IsNull());
    FlatFilePos up = idx.GetUndoPos();
    core.i32(up.nFile);
    core.u64(up.nPos);
    core.bl(up.IsNull());
    idx.nStatus = saved_status;

    check_eq("disk_index(idx_ser)", core.b, call(lean_utxo_ser_disk_index, rec));
}

void check_disk_index_wire(const Bytes& wire)
{
    LOCK(::cs_main);
    Wr rec;
    rec.u8(3);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CDiskBlockIndex idx;
        ds >> idx;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.i32(idx.nHeight);
        core.u32(idx.nStatus);
        core.u32(idx.nTx);
        core.i32(idx.nFile);
        core.u64(idx.nDataPos);
        core.u64(idx.nUndoPos);
        core.i32(idx.nVersion);
        core.raw(idx.hashPrev.begin(), 32);
        core.raw(idx.hashMerkleRoot.begin(), 32);
        core.u32(idx.nTime);
        core.u32(idx.nBits);
        core.u32(idx.nNonce);
        FlatFilePos bp = idx.GetBlockPos();
        core.i32(bp.nFile);
        core.u64(bp.nPos);
        FlatFilePos up = idx.GetUndoPos();
        core.i32(up.nFile);
        core.u64(up.nPos);
        DataStream re;
        re << idx;
        core.lenStream(re);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("disk_index(idx_wire)", core.b, call(lean_utxo_ser_disk_index, rec));
}

void run_disk_index_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    static const int32_t kFiles[] = {-2, -1, 0, 1, 127, 128, 16511, 16512, std::numeric_limits<int32_t>::max()};
    static const uint64_t kPositions[] = {0ULL, 1ULL, 127ULL, 128ULL, 65536ULL, 0xffffffffULL, std::numeric_limits<uint64_t>::max()};
    for (int32_t f : kFiles) {
        for (uint64_t p : kPositions) {
            FlatFilePos pos(f, p);
            check_flat_file_pos_struct(pos);
            DataStream ds;
            ds << pos;
            Bytes w = ds_to_bytes(ds);
            check_flat_file_pos_wire(w);
            Bytes trunc = w;
            trunc.pop_back();
            check_flat_file_pos_wire(trunc);
        }
    }
    check_flat_file_pos_wire({});
    check_flat_file_pos_wire({0x87, 0xff, 0xff, 0xff, 0x00, 0x00});
    check_flat_file_pos_wire({0x88, 0x80, 0x80, 0x80, 0x00, 0x00});

    static const uint32_t kHaveCombos[4] = {
        0U,
        static_cast<uint32_t>(BLOCK_HAVE_DATA),
        static_cast<uint32_t>(BLOCK_HAVE_UNDO),
        static_cast<uint32_t>(BLOCK_HAVE_DATA | BLOCK_HAVE_UNDO),
    };
    static const uint32_t kExtraFlags[] = {
        static_cast<uint32_t>(BLOCK_VALID_UNKNOWN),
        static_cast<uint32_t>(BLOCK_VALID_TREE),
        static_cast<uint32_t>(BLOCK_VALID_TRANSACTIONS),
        static_cast<uint32_t>(BLOCK_VALID_CHAIN),
        static_cast<uint32_t>(BLOCK_VALID_SCRIPTS | BLOCK_OPT_WITNESS),
        static_cast<uint32_t>(BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD | BLOCK_STATUS_RESERVED),
    };

    for (size_t c = 0; c < 4; ++c) {
        for (uint32_t extra : kExtraFlags) {
            CDiskBlockIndex idx;
            {
                LOCK(::cs_main);
                idx.nHeight = (c == 0) ? 0 : (c == 1 ? 127 : (c == 2 ? 840000 : std::numeric_limits<int32_t>::max()));
                idx.nStatus = kHaveCombos[c] | extra;
                idx.nTx = (c == 3) ? std::numeric_limits<uint32_t>::max() : static_cast<uint32_t>(c * 1000 + 42);
                idx.nFile = (c == 0) ? 0 : static_cast<int32_t>(c * 128 + 5);
                idx.nDataPos = (kHaveCombos[c] & BLOCK_HAVE_DATA) ? (0x123456789ULL + c) : 0ULL;
                idx.nUndoPos = (kHaveCombos[c] & BLOCK_HAVE_UNDO) ? (0xabcdef01ULL + c) : 0ULL;
                idx.nVersion = (c == 2) ? -1 : 0x20000000;
                for (size_t i = 0; i < 32; ++i) {
                    idx.hashPrev.begin()[i] = static_cast<uint8_t>((i + c * 17) & 0xff);
                    idx.hashMerkleRoot.begin()[i] = static_cast<uint8_t>((0xff - i + c * 13) & 0xff);
                }
                idx.nTime = 1700000000U + static_cast<uint32_t>(c);
                idx.nBits = 0x1d00ffffU;
                idx.nNonce = 0x12345678U + static_cast<uint32_t>(c);
            }
            check_disk_index_struct(idx);

            DataStream ds;
            ds << idx;
            Bytes w = ds_to_bytes(ds);
            check_disk_index_wire(w);
            Bytes wt = w;
            wt.push_back(0xcc);
            check_disk_index_wire(wt);

            if (c == 3 && extra == static_cast<uint32_t>(BLOCK_VALID_SCRIPTS | BLOCK_OPT_WITNESS)) {
                for (size_t k = 0; k < w.size(); ++k) {
                    check_disk_index_wire(Bytes(w.begin(), w.begin() + k));
                }
            }
        }
    }

    {
        CDiskBlockIndex idx;
        {
            LOCK(::cs_main);
            idx.nHeight = 10;
            idx.nStatus = BLOCK_HAVE_DATA | BLOCK_HAVE_UNDO | BLOCK_VALID_SCRIPTS;
            idx.nTx = 5;
            idx.nFile = 2;
            idx.nDataPos = 100;
            idx.nUndoPos = 200;
            idx.nVersion = 1;
        }
        DataStream base;
        base << idx;
        Bytes base_w = ds_to_bytes(base);
        DataStream dv;
        int dummy = 259900;
        dv << VARINT_MODE(dummy, VarIntMode::NONNEGATIVE_SIGNED);
        size_t prefix_len = dv.size();
        for (int32_t custom_ver : {0, 1, 127, 128, std::numeric_limits<int32_t>::max()}) {
            DataStream cv;
            cv << VARINT_MODE(custom_ver, VarIntMode::NONNEGATIVE_SIGNED);
            Bytes w = ds_to_bytes(cv);
            w.insert(w.end(), base_w.begin() + prefix_len, base_w.end());
            check_disk_index_wire(w);
        }
    }
    check_disk_index_wire({});
}

void fuzz_disk_index(FuzzIn& in)
{
    if (!g_cal_disk_drop_undo_flag) run_disk_index_boundaries_once();
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        int32_t nFile = in.i32();
        if (in.bit()) nFile &= 0x7fffffff;
        FlatFilePos pos(nFile, in.u64());
        check_flat_file_pos_struct(pos);
        DataStream ds;
        ds << pos;
        Bytes w = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes tail = in.exact(in.u8() % 6);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_flat_file_pos_wire(w);
    } else if (kind == 1) {
        CDiskBlockIndex idx;
        {
            LOCK(::cs_main);
            idx.nHeight = in.i32() & 0x7fffffff;
            uint32_t flags = (in.bit() ? static_cast<uint32_t>(BLOCK_HAVE_DATA) : 0U) |
                             (in.bit() ? static_cast<uint32_t>(BLOCK_HAVE_UNDO) : 0U);
            idx.nStatus = (in.u32() & ~static_cast<uint32_t>(BLOCK_HAVE_MASK)) | flags;
            idx.nTx = in.u32();
            idx.nFile = in.i32() & 0x7fffffff;
            idx.nDataPos = in.u64();
            idx.nUndoPos = in.u64();
            idx.nVersion = in.i32();
            for (size_t i = 0; i < 32; ++i) idx.hashPrev.begin()[i] = in.u8();
            for (size_t i = 0; i < 32; ++i) idx.hashMerkleRoot.begin()[i] = in.u8();
            idx.nTime = in.u32();
            idx.nBits = in.u32();
            idx.nNonce = in.u32();
        }
        check_disk_index_struct(idx);
        DataStream ds;
        ds << idx;
        Bytes w = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes tail = in.exact(in.u8() % 6);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_disk_index_wire(w);
    } else if (kind == 2) {
        check_flat_file_pos_wire(in.rest_capped(32));
    } else {
        check_disk_index_wire(in.rest_capped(192));
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 4);
    switch (mode) {
    case 0: fuzz_amount_comp(in); break;
    case 1: fuzz_script_comp(in); break;
    case 2: fuzz_coin_undo(in); break;
    case 3: fuzz_disk_index(in); break;
    }
    return 0;
}
