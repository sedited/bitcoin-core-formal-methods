#include <addresstype.h>
#include <base58.h>
#include <bech32.h>
#include <chainparams.h>
#include <common/signmessage.h>
#include <crypto/hex_base.h>
#include <hash.h>
#include <key.h>
#include <key_io.h>
#include <pubkey.h>
#include <span.h>
#include <uint256.h>
#include <util/strencodings.h>
#include <util/translation.h>

#include <lean/lean.h>
#include <lean_fuzz_common.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

const TranslateFn G_TRANSLATION_FUN{nullptr};

extern "C" {
lean_object* initialize_strencodings_StrEncodingsFfi(uint8_t builtin);
lean_object* lean_strencodings_run(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

struct Wr : lean_fuzz::Wr {
    void opt_bytes(const std::optional<Bytes>& ov)
    {
        if (!ov) {
            bl(false);
        } else {
            bl(true);
            bytes(*ov);
        }
    }
};

int g_mode = -1;
uint8_t g_cal = 0;
std::unique_ptr<ECC_Context> g_ecc;

void ensure_init()
{
    lean_fuzz::ensure_init(initialize_strencodings_StrEncodingsFfi, [] {
        g_ecc = std::make_unique<ECC_Context>();
        SelectParams(ChainType::MAIN);
        g_mode = lean_fuzz::forced_mode({"base64", "base32", "hex_bits", "parsers", "signmessage"});
        g_cal = static_cast<uint8_t>(lean_fuzz::cal_index({
            "base64_skip_pad_check", "split_allow_port0", "msg_wrong_magic",
        }));
    });
}

Bytes read_var_bytes(FuzzIn& in, size_t max_len) { return in.take_upto(max_len); }

std::string bytes_to_str(const Bytes& v)
{
    return std::string(reinterpret_cast<const char*>(v.data()), v.size());
}

Bytes str_to_bytes(std::string_view s)
{
    return Bytes(reinterpret_cast<const uint8_t*>(s.data()),
                 reinterpret_cast<const uint8_t*>(s.data()) + s.size());
}

ByteUnit byte_unit_of_u8(uint8_t b)
{
    switch (b % 9) {
    case 0: return ByteUnit::NOOP;
    case 1: return ByteUnit::k;
    case 2: return ByteUnit::K;
    case 3: return ByteUnit::m;
    case 4: return ByteUnit::M;
    case 5: return ByteUnit::g;
    case 6: return ByteUnit::G;
    case 7: return ByteUnit::t;
    default: return ByteUnit::T;
    }
}

uint8_t verify_res_to_u8(MessageVerificationResult r)
{
    switch (r) {
    case MessageVerificationResult::ERR_INVALID_ADDRESS: return 0;
    case MessageVerificationResult::ERR_ADDRESS_NO_KEY: return 1;
    case MessageVerificationResult::ERR_MALFORMED_SIGNATURE: return 2;
    case MessageVerificationResult::ERR_PUBKEY_NOT_RECOVERED: return 3;
    case MessageVerificationResult::ERR_NOT_SIGNED: return 4;
    case MessageVerificationResult::OK: return 5;
    }
    return 255;
}

std::string format_int_candidate(FuzzIn& in, size_t base)
{
    uint8_t kind = in.u8() % 8;
    if (kind == 0) return bytes_to_str(read_var_bytes(in, 32));
    if (kind == 1) {
        static const char* kEdge[] = {
            "", "-", "+", "-0", "0", "000", "65535", "65536", "00065535",
            "9223372036854775807", "9223372036854775808",
            "-9223372036854775808", "-9223372036854775809",
            "18446744073709551615", "18446744073709551616",
            " 42", "42 ", "+42", "0x10", "ffff", "FFFF", "-8000000000000000",
            "7fffffffffffffff", "ffffffffffffffff", "10000000000000000",
        };
        return kEdge[in.u8() % (sizeof(kEdge) / sizeof(kEdge[0]))];
    }
    if (base == 16) {
        Bytes raw = read_var_bytes(in, 9);
        std::string s = HexStr(raw);
        if (in.bit()) {
            for (char& c : s) {
                if (c >= 'a' && c <= 'f' && in.bit()) c = static_cast<char>(c - 'a' + 'A');
            }
        }
        if (in.bit()) s = "-" + s;
        return s;
    }
    int64_t v = in.i64();
    if (kind == 2) return std::to_string(v);
    if (kind == 3) return std::to_string(static_cast<uint64_t>(v));
    if (kind == 4) return std::to_string(in.u16());
    std::string s = std::to_string(static_cast<uint64_t>(v));
    if (kind == 5) s.insert(s.begin(), ' ');
    else if (kind == 6) s.push_back(' ');
    else if (kind == 7) s.insert(s.begin(), '+');
    return s;
}

std::string build_hostport_candidate(FuzzIn& in)
{
    uint8_t kind = in.u8() % 7;
    if (kind == 0) return bytes_to_str(read_var_bytes(in, 48));
    std::string host = bytes_to_str(read_var_bytes(in, 24));
    uint16_t port = in.u16();
    if (kind == 1) return host + ":" + std::to_string(port);
    if (kind == 2) return "[" + host + "]:" + std::to_string(port);
    if (kind == 3) return "[" + host + "]:0";
    if (kind == 4) return host + ":0";
    if (kind == 5) return ":" + std::to_string(port);
    return "[" + host + "]";
}

std::string build_byteunits_candidate(FuzzIn& in)
{
    uint8_t kind = in.u8() % 5;
    if (kind == 0) return bytes_to_str(read_var_bytes(in, 32));
    static constexpr char kSuffixes[] = {'k', 'K', 'm', 'M', 'g', 'G', 't', 'T', 'x', ' '};
    char suf = kSuffixes[in.u8() % sizeof(kSuffixes)];
    if (kind == 1) return std::string(1, suf);
    uint64_t v = in.u64();
    if (kind == 2) v = v % 20000000ULL;
    else if (kind == 3) v = std::numeric_limits<uint64_t>::max() / 1000ULL + (in.u8() % 5);
    std::string s = std::to_string(v);
    if (in.bit()) s.push_back(suf);
    return s;
}

void run_base64(FuzzIn& in, Wr& req, Wr& expected)
{
    Bytes raw = read_var_bytes(in, 64);
    std::string enc = EncodeBase64(raw);
    std::string enc_in;
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        enc_in = bytes_to_str(read_var_bytes(in, 64));
    } else if (kind == 1) {
        enc_in = enc;
        if (!enc_in.empty()) {
            size_t pos = in.u8() % enc_in.size();
            enc_in[pos] = static_cast<char>(in.u8());
        }
    } else if (kind == 2) {
        static const char kB64[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=";
        size_t blocks = 1 + (in.u8() % 4);
        enc_in.resize(blocks * 4);
        for (size_t i = 0; i < enc_in.size(); ++i) enc_in[i] = kB64[in.u8() % 65];
        uint8_t pad = in.u8() % 5;
        for (uint8_t i = 0; i < pad && i < enc_in.size(); ++i) {
            enc_in[enc_in.size() - 1 - i] = '=';
        }
    } else {
        enc_in = enc;
    }

    req.bytes(raw);
    req.bytes(enc_in);

    auto dec_in = DecodeBase64(enc_in);
    auto dec_rt = DecodeBase64(enc);
    expected.bytes(enc);
    expected.opt_bytes(dec_in);
    expected.opt_bytes(dec_rt);
}

void run_base32(FuzzIn& in, Wr& req, Wr& expected)
{
    bool pad = in.bit();
    Bytes raw = read_var_bytes(in, 64);
    std::string enc = EncodeBase32(raw, pad);
    std::string enc_in;
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        enc_in = bytes_to_str(read_var_bytes(in, 64));
    } else if (kind == 1) {
        enc_in = EncodeBase32(raw, true);
        for (char& c : enc_in) {
            if (c >= 'a' && c <= 'z' && in.bit()) c = static_cast<char>(c - 'a' + 'A');
        }
        if (!enc_in.empty() && in.bit()) {
            enc_in[in.u8() % enc_in.size()] = static_cast<char>(in.u8());
        }
    } else if (kind == 2) {
        static const char kB32[] = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ234567=";
        size_t blocks = 1 + (in.u8() % 3);
        enc_in.resize(blocks * 8);
        for (size_t i = 0; i < enc_in.size(); ++i) enc_in[i] = kB32[in.u8() % 59];
        uint8_t npad = in.u8() % 8;
        for (uint8_t i = 0; i < npad && i < enc_in.size(); ++i) {
            enc_in[enc_in.size() - 1 - i] = '=';
        }
    } else {
        enc_in = enc;
    }

    req.bl(pad);
    req.bytes(raw);
    req.bytes(enc_in);

    auto dec_in = DecodeBase32(enc_in);
    auto dec_rt = DecodeBase32(enc);
    expected.bytes(enc);
    expected.opt_bytes(dec_in);
    expected.opt_bytes(dec_rt);
}

void run_hex_bits(FuzzIn& in, Wr& req, Wr& expected)
{
    uint8_t ch = in.u8();
    Bytes raw = read_var_bytes(in, 48);
    std::string hs = HexStr(raw);
    std::string hex_in;
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        hex_in = bytes_to_str(read_var_bytes(in, 48));
    } else if (kind == 1) {
        hex_in = hs;
        for (char& c : hex_in) {
            if (c >= 'a' && c <= 'f' && in.bit()) c = static_cast<char>(c - 'a' + 'A');
        }
    } else if (kind == 2) {
        for (size_t i = 0; i < hs.size(); i += 2) {
            if (in.bit()) hex_in.push_back(' ');
            hex_in.push_back(hs[i]);
            if (i + 1 < hs.size()) hex_in.push_back(hs[i + 1]);
        }
        if (in.bit() && !hex_in.empty()) hex_in.pop_back();
    } else {
        hex_in = hs;
        if (!hex_in.empty()) hex_in[in.u8() % hex_in.size()] = static_cast<char>(in.u8());
    }
    Bytes bits_in = read_var_bytes(in, 40);
    Bytes from5_in = read_var_bytes(in, 40);
    Bytes from5_norm;
    from5_norm.reserve(from5_in.size());
    for (uint8_t b : from5_in) from5_norm.push_back(b % 32);

    req.u8(ch);
    req.bytes(raw);
    req.bytes(hex_in);
    req.bytes(bits_in);
    req.bytes(from5_in);

    expected.i32(static_cast<int32_t>(HexDigit(static_cast<char>(ch))));
    expected.bytes(hs);
    expected.bl(IsHex(hex_in));
    auto tph = TryParseHex<uint8_t>(hex_in);
    expected.opt_bytes(tph);
    auto ph = ParseHex<uint8_t>(hex_in);
    expected.bytes(ph);

    auto run_cb = [&]<int fb, int tb, bool pad>(const Bytes& src) {
        Bytes out;
        bool ok = ConvertBits<fb, tb, pad>([&](unsigned char v) { out.push_back(v); }, src.begin(), src.end());
        expected.opt_bytes(ok ? std::optional<Bytes>(out) : std::nullopt);
    };
    run_cb.template operator()<8, 5, true>(bits_in);
    run_cb.template operator()<8, 5, false>(bits_in);
    run_cb.template operator()<5, 8, false>(from5_norm);
    run_cb.template operator()<5, 8, true>(from5_norm);
}

void run_parsers(FuzzIn& in, Wr& req, Wr& expected)
{
    uint16_t init_port = in.u16();
    std::string hp_in = build_hostport_candidate(in);
    uint8_t base_byte = in.u8() & 1;
    size_t base = base_byte == 0 ? 10 : 16;
    std::string int_in = format_int_candidate(in, base);
    std::string bu_in = build_byteunits_candidate(in);
    uint8_t bu_def = in.u8();

    req.u16(init_port);
    req.bytes(hp_in);
    req.bytes(int_in);
    req.u8(base_byte);
    req.bytes(bu_in);
    req.u8(bu_def);

    uint16_t port_out = init_port;
    std::string host_out;
    bool ok = SplitHostPort(hp_in, port_out, host_out);
    auto u16r = ToIntegral<uint16_t>(int_in, base);
    auto u64r = ToIntegral<uint64_t>(int_in, base);
    auto i64r = ToIntegral<int64_t>(int_in, base);
    auto bur = ParseByteUnits(bu_in, byte_unit_of_u8(bu_def));

    expected.bl(ok);
    expected.u16(port_out);
    expected.bytes(host_out);
    if (u16r) { expected.bl(true); expected.u16(*u16r); } else { expected.bl(false); }
    if (u64r) { expected.bl(true); expected.u64(*u64r); } else { expected.bl(false); }
    if (i64r) { expected.bl(true); expected.i64(*i64r); } else { expected.bl(false); }
    if (bur) { expected.bl(true); expected.u64(*bur); } else { expected.bl(false); }
}

void run_signmessage(FuzzIn& in, Wr& req, Wr& expected)
{
    uint8_t scenario = in.u8() % 9;
    bool compressed = in.bit();
    Bytes privkey = in.exact(32);
    if (scenario == 8) {
        uint8_t bad_kind = in.u8() % 4;
        if (bad_kind == 0) {
            privkey.assign(32, 0x00);
        } else if (bad_kind == 1) {
            privkey.assign(32, 0xff);
        } else if (bad_kind == 2) {
            static constexpr uint8_t kSecpN[32] = {
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
                0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b,
                0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
            };
            privkey.assign(kSecpN, kSecpN + 32);
        } else {
            static constexpr uint8_t kSecpNPlus1[32] = {
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
                0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b,
                0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x42,
            };
            privkey.assign(kSecpNPlus1, kSecpNPlus1 + 32);
        }
    } else if (scenario != 0) {
        privkey[0] &= 0x7f;
        privkey[31] |= 0x01;
    }
    Bytes msg_bytes;
    if ((in.u8() & 3) == 0) {
        size_t len = 252 + static_cast<size_t>(in.u8() % 49);
        msg_bytes = in.exact(len);
    } else {
        size_t len = static_cast<size_t>(in.u16()) % 301;
        msg_bytes = in.take(len);
    }
    std::string msg = bytes_to_str(msg_bytes);

    CKey key;
    key.Set(privkey.begin(), privkey.end(), compressed);
    bool do_sign = (scenario == 8) || (scenario == 0 && in.bit()) ||
                   (key.IsValid() && (scenario == 1 || scenario == 2 || scenario == 5 || scenario == 6));

    std::string addr;
    std::string sig;
    if (scenario == 0 || scenario == 8) {
        addr = bytes_to_str(read_var_bytes(in, 48));
        sig = bytes_to_str(read_var_bytes(in, 96));
    } else if (scenario == 1 && key.IsValid()) {
        CPubKey pk = key.GetPubKey();
        addr = EncodeDestination(PKHash(pk));
        MessageSign(key, msg, sig);
    } else if (scenario == 2 && key.IsValid()) {
        CPubKey pk = key.GetPubKey();
        addr = EncodeDestination(PKHash(pk));
        MessageSign(key, msg, sig);
        auto sb = DecodeBase64(sig);
        if (sb && !sb->empty()) {
            size_t idx = in.u8() % sb->size();
            (*sb)[idx] ^= (in.u8() | 1);
            sig = EncodeBase64(*sb);
        }
    } else if (scenario == 3) {
        Bytes h20 = in.exact(20);
        ScriptHash sh(uint160{h20});
        addr = EncodeDestination(sh);
        sig = bytes_to_str(read_var_bytes(in, 48));
    } else if (scenario == 4) {
        uint8_t sub = in.u8() % 3;
        if (sub == 0) {
            Bytes h20 = in.exact(20);
            addr = EncodeDestination(WitnessV0KeyHash(uint160{h20}));
        } else if (sub == 1) {
            Bytes h32 = in.exact(32);
            addr = EncodeDestination(WitnessV1Taproot(XOnlyPubKey{h32}));
        } else {
            addr = EncodeDestination(PayToAnchor());
        }
        sig = bytes_to_str(read_var_bytes(in, 48));
    } else if (scenario == 5 && key.IsValid()) {
        CPubKey pk = key.GetPubKey();
        addr = EncodeDestination(PKHash(pk));
        sig = bytes_to_str(read_var_bytes(in, 64));
    } else if (scenario == 6 && key.IsValid()) {
        CPubKey pk = key.GetPubKey();
        addr = EncodeDestination(PKHash(pk));
        MessageSign(key, msg, sig);
        msg.push_back('x');
    } else {
        Bytes h20 = in.exact(20);
        addr = EncodeDestination(PKHash(uint160{h20}));
        Bytes raw_sig = read_var_bytes(in, 70);
        sig = EncodeBase64(raw_sig);
    }

    req.bl(do_sign);
    req.bl(compressed);
    req.bytes(privkey);
    req.bytes(addr);
    req.bytes(sig);
    req.bytes(msg);

    uint256 mh = MessageHash(msg);
    expected.bytes(mh.begin(), mh.size());
    if (do_sign) {
        std::string core_sig;
        bool sok = MessageSign(key, msg, core_sig);
        if (sok) {
            expected.bl(true);
            expected.bytes(core_sig);
        } else {
            expected.bl(false);
        }
    } else {
        expected.bl(false);
    }
    MessageVerificationResult vr = MessageVerify(addr, sig, msg);
    expected.u8(verify_res_to_u8(vr));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    if (size < 2) return 0;
    ensure_init();
    FuzzIn in(data, size);
    int mode = g_mode >= 0 ? g_mode : static_cast<int>(in.u8() % 5);

    Wr req;
    Wr expected;
    req.u8(static_cast<uint8_t>(mode));
    req.u8(g_cal);

    switch (mode) {
    case 0: run_base64(in, req, expected); break;
    case 1: run_base32(in, req, expected); break;
    case 2: run_hex_bits(in, req, expected); break;
    case 3: run_parsers(in, req, expected); break;
    default: run_signmessage(in, req, expected); break;
    }

    check_eq("strencodings", expected.b, call(lean_strencodings_run, req));
    return 0;
}
