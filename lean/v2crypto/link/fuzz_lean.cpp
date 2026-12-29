#include <bip324.h>
#include <chainparams.h>
#include <crypto/chacha20.h>
#include <crypto/chacha20poly1305.h>
#include <crypto/hkdf_sha256_32.h>
#include <key.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <util/chaintype.h>
#include <util/translation.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <span>
#include <string>
#include <vector>

const TranslateFn G_TRANSLATION_FUN{nullptr};

extern "C" {
lean_object* initialize_v2crypto_Ffi(uint8_t builtin);
lean_object* lean_v2transport_hkdf(lean_object* rec);
lean_object* lean_v2transport_aead(lean_object* rec);
lean_object* lean_v2transport_fs_aead(lean_object* rec);
lean_object* lean_v2transport_bip324_packet(lean_object* rec);
lean_object* lean_v2transport_bip324_raw_hdr(lean_object* rec);
lean_object* initialize_secp256k1_Ffi_Area_EllCore(uint8_t builtin);
lean_object* lean_secp_area_ell_core(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::Wr;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_rekey_off_by_one = false;
bool g_cal_hkdf_empty_salt = false;
bool g_cal_aead_empty_aad = false;
bool g_cal_bip324_flip_initiator = false;
bool g_cal_bip324_hdr_drop_ignore_bit = false;
bool g_cal_bip324_len_trunc_16bit = false;
std::unique_ptr<ECC_Context> g_ecc;

lean_object* init_models(uint8_t builtin)
{
    lean_object* res = initialize_v2crypto_Ffi(builtin);
    if (!lean_io_result_is_ok(res)) return res;
    lean_dec_ref(res);
    return initialize_secp256k1_Ffi_Area_EllCore(builtin);
}

void ensure_init()
{
    lean_fuzz::ensure_init(init_models, [] {
        g_ecc = std::make_unique<ECC_Context>();
        SelectParams(ChainType::MAIN);
        g_forced_mode = lean_fuzz::forced_mode({"hkdf", "aead", "fs_aead", "bip324", "bip324_hdr", "bip324_len"});
        g_cal_rekey_off_by_one = lean_fuzz::cal_eq("rekey_off_by_one");
        g_cal_hkdf_empty_salt = lean_fuzz::cal_eq("hkdf_empty_salt");
        g_cal_aead_empty_aad = lean_fuzz::cal_eq("aead_empty_aad");
        g_cal_bip324_flip_initiator = lean_fuzz::cal_eq("bip324_flip_initiator");
        g_cal_bip324_hdr_drop_ignore_bit = lean_fuzz::cal_eq("bip324_hdr_drop_ignore_bit");
        g_cal_bip324_len_trunc_16bit = lean_fuzz::cal_eq("bip324_len_trunc_16bit");
    });
}

std::span<const std::byte> as_cspan(const Bytes& v)
{
    return std::span<const std::byte>(reinterpret_cast<const std::byte*>(v.data()), v.size());
}

std::span<std::byte> as_mspan(Bytes& v)
{
    return std::span<std::byte>(reinterpret_cast<std::byte*>(v.data()), v.size());
}

void fuzz_hkdf(FuzzIn& in)
{
    Bytes ikm = in.exact(in.u8() % 80);
    Bytes salt = in.exact(in.u8() % 80);
    uint32_t n_infos = 1 + (in.u8() % 5);
    Wr rec;
    rec.bytes(ikm);
    rec.bytes(salt);
    rec.u32(n_infos);

    std::string salt_s = g_cal_hkdf_empty_salt ? std::string{} : std::string(reinterpret_cast<const char*>(salt.data()), salt.size());
    CHKDF_HMAC_SHA256_L32 hkdf(ikm.data(), ikm.size(), salt_s);
    Wr core;
    for (uint32_t j = 0; j < n_infos; ++j) {
        Bytes info = in.exact(in.u8() % 129);
        rec.bytes(info);
        std::string info_s(reinterpret_cast<const char*>(info.data()), info.size());
        unsigned char out[32];
        hkdf.Expand32(info_s, out);
        core.raw(out, 32);
    }

    check_eq("hkdf", core.b, call(lean_v2transport_hkdf, rec));
}

void fuzz_aead(FuzzIn& in)
{
    Bytes key = in.exact(32);
    uint32_t nf = in.u32();
    uint64_t ns = in.u64();
    Bytes plain = in.exact(in.u8() % 140);
    Bytes aad = in.exact(in.u8() % 80);
    uint32_t tidx = in.u32() % static_cast<uint32_t>(plain.size() + 16);
    uint8_t tmask = in.u8();

    Wr rec;
    rec.raw(key);
    rec.u32(nf);
    rec.u64(ns);
    rec.bytes(plain);
    rec.bytes(aad);
    rec.u32(tidx);
    rec.u8(tmask);

    AEADChaCha20Poly1305 aead(as_cspan(key));
    std::span<const std::byte> core_aad = g_cal_aead_empty_aad ? std::span<const std::byte>{} : as_cspan(aad);
    Bytes ct(plain.size() + AEADChaCha20Poly1305::EXPANSION);
    aead.Encrypt(as_cspan(plain), core_aad, {nf, ns}, as_mspan(ct));
    Bytes pt(plain.size());
    bool ok = aead.Decrypt(as_cspan(ct), core_aad, {nf, ns}, as_mspan(pt));
    Bytes tampered = ct;
    if (tmask != 0 && tidx < tampered.size()) tampered[tidx] ^= tmask;
    Bytes pt2(plain.size());
    bool ok2 = aead.Decrypt(as_cspan(tampered), core_aad, {nf, ns}, as_mspan(pt2));

    Wr core;
    core.bytes(ct);
    core.bl(ok);
    core.bytes(ok ? pt : Bytes{});
    core.bl(ok2);
    core.bytes(ok2 ? pt2 : Bytes{});

    check_eq("aead", core.b, call(lean_v2transport_aead, rec));
}

void fuzz_fs_aead(FuzzIn& in)
{
    Bytes key = in.exact(32);
    uint8_t sel = in.u8();
    uint32_t ri = ((sel & 3) == 0) ? 224U : (1U + (sel % 6));
    uint32_t skip = (ri == 224U) ? (222U + (in.u8() % 3)) : (in.u8() % 8);
    uint32_t npkt = 1U + (in.u8() % 5);

    Wr rec;
    rec.raw(key);
    rec.u32(ri);
    rec.u32(skip);
    rec.u32(npkt);

    uint32_t core_ri = g_cal_rekey_off_by_one ? (ri + 1U) : ri;
    FSChaCha20Poly1305 enc(as_cspan(key), core_ri);
    FSChaCha20Poly1305 dec(as_cspan(key), core_ri);
    FSChaCha20 fl1(as_cspan(key), core_ri);
    FSChaCha20 fl2(as_cspan(key), core_ri);
    for (uint32_t s = 0; s < skip; ++s) {
        std::byte ct[FSChaCha20Poly1305::EXPANSION];
        enc.Encrypt({}, {}, ct);
        (void)dec.Decrypt(ct, {}, {});
        std::byte z3[3] = {std::byte{0}, std::byte{0}, std::byte{0}};
        std::byte e3[3], d3[3];
        fl1.Crypt(z3, e3);
        fl2.Crypt(e3, d3);
    }

    Wr core;
    for (uint32_t j = 0; j < npkt; ++j) {
        Bytes plain = in.exact(in.u8() % 64);
        Bytes aad = in.exact(in.u8() % 40);
        uint8_t tflag = (in.u8() % 4 == 0) ? in.u8() : 0;
        rec.bytes(plain);
        rec.bytes(aad);
        rec.u8(tflag);

        std::byte l3[3] = {
            std::byte{static_cast<uint8_t>(plain.size() & 0xff)},
            std::byte{static_cast<uint8_t>((plain.size() >> 8) & 0xff)},
            std::byte{static_cast<uint8_t>((plain.size() >> 16) & 0xff)}
        };
        std::byte el3[3], dl3[3];
        fl1.Crypt(l3, el3);
        fl2.Crypt(el3, dl3);
        Bytes ct(plain.size() + FSChaCha20Poly1305::EXPANSION);
        enc.Encrypt(as_cspan(plain), as_cspan(aad), as_mspan(ct));
        Bytes ct_in = ct;
        if (tflag != 0 && !ct_in.empty()) ct_in.back() ^= tflag;
        Bytes pt(plain.size());
        bool ok = dec.Decrypt(as_cspan(ct_in), as_cspan(aad), as_mspan(pt));
        core.raw(el3);
        core.raw(dl3);
        core.bytes(ct);
        core.bl(ok);
        core.bytes(ok ? pt : Bytes{});
    }

    check_eq("fs_aead", core.b, call(lean_v2transport_fs_aead, rec));
}

CKey make_valid_key(Bytes seed)
{
    seed.resize(32, 0);
    CKey k;
    k.Set(seed.begin(), seed.end(), true);
    if (!k.IsValid()) {
        seed[31] = 1;
        seed[0] &= 0x7f;
        k.Set(seed.begin(), seed.end(), true);
    }
    return k;
}

Bytes expand32(const Bytes& seed, uint8_t tag)
{
    Bytes out(32, 0);
    for (size_t i = 0; i < 32; ++i) {
        uint8_t b = seed.empty() ? 0 : seed[i % seed.size()];
        out[i] = static_cast<uint8_t>(b ^ static_cast<uint8_t>(tag + i * 31U));
    }
    return out;
}

Bytes key_bytes(const CKey& k)
{
    return Bytes(reinterpret_cast<const uint8_t*>(k.begin()), reinterpret_cast<const uint8_t*>(k.end()));
}

Bytes pub_bytes(const EllSwiftPubKey& p)
{
    Bytes out(p.size());
    std::memcpy(out.data(), p.data(), p.size());
    return out;
}

struct Side {
    CKey key;
    Bytes ent;
    std::unique_ptr<BIP324Cipher> cipher;
};

struct ModelKeys {
    Bytes pub_s;
    Bytes pub_r;
    Bytes sec_s;
    Bytes sec_r;
};

ModelKeys model_keys(const Side& s, const Side& r, bool initiator)
{
    const Side& a = initiator ? s : r;
    const Side& b = initiator ? r : s;
    Wr q;
    q.u8(3);
    q.u8(0);
    q.raw(key_bytes(a.key));
    q.raw(key_bytes(b.key));
    q.raw(a.ent);
    q.raw(b.ent);
    Bytes out = call(lean_secp_area_ell_core, q);
    if (out.size() != 1 + 64 + 64 + 32 + 32 || out[0] != 1) {
        std::fprintf(stderr, "MISMATCH in bip324 ecdh: model returned %zu bytes\n", out.size());
        std::abort();
    }
    Bytes ea(out.begin() + 1, out.begin() + 65);
    Bytes eb(out.begin() + 65, out.begin() + 129);
    Bytes si(out.begin() + 129, out.begin() + 161);
    Bytes sr(out.begin() + 161, out.begin() + 193);
    if (initiator) return {ea, eb, si, sr};
    return {eb, ea, sr, si};
}

Side make_side(FuzzIn& in, uint8_t key_tag, uint8_t ent_tag)
{
    Side sd;
    sd.key = make_valid_key(expand32(in.exact(8), key_tag));
    sd.ent = expand32(in.exact(8), ent_tag);
    sd.cipher = std::make_unique<BIP324Cipher>(sd.key, as_cspan(sd.ent));
    return sd;
}

Bytes magic_bytes()
{
    const auto& mh = Params().MessageStart();
    return Bytes{mh[0], mh[1], mh[2], mh[3]};
}

uint32_t content_len(FuzzIn& in, uint8_t cls)
{
    if (cls == 2) return 256U + (in.u32() % 70000U);
    if (cls == 3) return in.u32() & 0xffffffU;
    return in.u8() % 64;
}

void run_bip324(FuzzIn& in, bool full_len)
{
    uint8_t opts = in.u8();
    uint8_t skip_sel = in.u8();
    uint8_t npkt_sel = in.u8();
    uint8_t base_flags = in.u8();
    bool initiator = (opts & 1) != 0;
    bool sd_s = (opts & 4) != 0;
    bool sd_r = (opts & 8) != 0;
    uint32_t skip = full_len ? 0U : (((opts & 2) != 0) ? 222U : (skip_sel % 4));
    uint32_t npkt = full_len ? 1U : ((skip == 222U) ? 4U : (1U + (npkt_sel % 8)));

    Side s = make_side(in, 0x33, 0x11);
    Side r = make_side(in, 0x44, 0x22);
    ModelKeys mk = model_keys(s, r, initiator);
    BIP324Cipher& cs = *s.cipher;
    BIP324Cipher& cr = *r.cipher;

    Wr core;
    Wr lean_pre;
    core.raw(pub_bytes(cs.GetOurPubKey()));
    core.raw(pub_bytes(cr.GetOurPubKey()));
    lean_pre.raw(mk.pub_s);
    lean_pre.raw(mk.pub_r);

    bool core_init = g_cal_bip324_flip_initiator ? !initiator : initiator;
    cs.Initialize(cr.GetOurPubKey(), core_init, sd_s);
    cr.Initialize(cs.GetOurPubKey(), !core_init, sd_r);

    Wr rec;
    rec.raw(mk.sec_s);
    rec.raw(mk.sec_r);
    rec.raw(magic_bytes());
    rec.u8(initiator ? 1 : 0);
    rec.u8(static_cast<uint8_t>((sd_s ? 1 : 0) | (sd_r ? 2 : 0)));
    rec.u32(skip);
    rec.u32(npkt);

    core.raw(cs.GetSessionID());
    core.raw(cs.GetSendGarbageTerminator());
    core.raw(cs.GetReceiveGarbageTerminator());
    core.raw(cr.GetSessionID());
    core.raw(cr.GetSendGarbageTerminator());
    core.raw(cr.GetReceiveGarbageTerminator());

    for (uint32_t k = 0; k < skip; ++k) {
        std::byte pkt[BIP324Cipher::EXPANSION];
        cs.Encrypt({}, {}, false, pkt);
        (void)cr.DecryptLength(std::span<const std::byte>{pkt}.first(BIP324Cipher::LENGTH_LEN));
        bool ign = false;
        (void)cr.Decrypt(std::span<const std::byte>{pkt}.subspan(BIP324Cipher::LENGTH_LEN), {}, ign, {});
    }

    for (uint32_t j = 0; j < npkt; ++j) {
        uint8_t flags = (j == 0) ? base_flags : in.u8();
        bool ignore = (flags & 1) != 0;
        bool tamper = (flags & 2) != 0;
        uint8_t cls = full_len ? 3 : static_cast<uint8_t>((flags >> 2) & 7);
        if (!full_len && cls == 3) cls = 2;
        if (!full_len && cls > 3) cls = 0;
        Bytes lenx = ((flags & 0x20) != 0 || full_len) ? in.exact(3) : Bytes(3, 0);
        Bytes contents = in.exact(content_len(in, cls));
        Bytes aad = in.exact(in.u8() % 40);
        rec.bytes(contents);
        rec.bytes(aad);
        rec.u8(static_cast<uint8_t>(flags & 3));
        rec.raw(lenx);

        Bytes pkt(contents.size() + BIP324Cipher::EXPANSION);
        cs.Encrypt(as_cspan(contents), as_cspan(aad), ignore, as_mspan(pkt));
        Bytes enc_len(pkt.begin(), pkt.begin() + BIP324Cipher::LENGTH_LEN);
        for (size_t i = 0; i < 3; ++i) enc_len[i] ^= lenx[i];
        uint32_t dec_len = cr.DecryptLength(as_cspan(enc_len));
        if (g_cal_bip324_len_trunc_16bit) dec_len &= 0xffffU;
        Bytes payload(pkt.begin() + BIP324Cipher::LENGTH_LEN, pkt.end());
        if (tamper && !payload.empty()) payload.back() ^= 1;
        bool dec_ign = !ignore;
        Bytes dec_contents(contents.size());
        bool ok = cr.Decrypt(as_cspan(payload), as_cspan(aad), dec_ign, as_mspan(dec_contents));

        core.bytes(pkt);
        core.u32(dec_len);
        core.bl(ok);
        core.bl(ok ? dec_ign : false);
        core.bytes(ok ? dec_contents : Bytes{});
    }

    Bytes lean = lean_pre.b;
    Bytes body = call(lean_v2transport_bip324_packet, rec);
    lean.insert(lean.end(), body.begin(), body.end());
    check_eq(full_len ? "bip324_len" : "bip324", core.b, lean);
}

void fuzz_bip324(FuzzIn& in) { run_bip324(in, false); }

void fuzz_bip324_len(FuzzIn& in) { run_bip324(in, true); }

void fuzz_bip324_raw_hdr(FuzzIn& in)
{
    bool initiator = (in.u8() & 1) != 0;
    uint8_t h1 = in.u8();
    uint8_t h3 = in.u8();
    uint8_t h4 = in.u8();
    Side s = make_side(in, 0x55, 0x77);
    Side r = make_side(in, 0x66, 0x88);
    ModelKeys mk = model_keys(s, r, initiator);
    BIP324Cipher& cs = *s.cipher;
    BIP324Cipher& cr = *r.cipher;

    Wr core;
    Wr lean_pre;
    core.raw(pub_bytes(cs.GetOurPubKey()));
    core.raw(pub_bytes(cr.GetOurPubKey()));
    lean_pre.raw(mk.pub_s);
    lean_pre.raw(mk.pub_r);

    ECDHSecret ecdh = s.key.ComputeBIP324ECDHSecret(cr.GetOurPubKey(), cs.GetOurPubKey(), initiator);
    cr.Initialize(cs.GetOurPubKey(), !initiator, false);

    Bytes magic = magic_bytes();
    std::string salt = std::string{"bitcoin_v2_shared_secret"} + std::string(reinterpret_cast<const char*>(magic.data()), 4);
    CHKDF_HMAC_SHA256_L32 hkdf(UCharCast(ecdh.data()), ecdh.size(), salt);
    std::array<std::byte, 32> send_p_key;
    hkdf.Expand32(initiator ? "initiator_P" : "responder_P", UCharCast(send_p_key.data()));
    FSChaCha20Poly1305 raw_send_p(send_p_key, BIP324Cipher::REKEY_INTERVAL);

    uint32_t npkt = 5U;
    Wr rec;
    rec.raw(mk.sec_s);
    rec.raw(mk.sec_r);
    rec.raw(magic);
    rec.u8(initiator ? 1 : 0);
    rec.u32(npkt);

    for (uint32_t j = 0; j < npkt; ++j) {
        uint8_t hdr_byte = h4;
        if (j == 0) hdr_byte = 0x00;
        else if (j == 1) hdr_byte = static_cast<uint8_t>((h1 & 0x7f) | 0x01);
        else if (j == 2) hdr_byte = 0x80;
        else if (j == 3) hdr_byte = static_cast<uint8_t>(h3 | 0x81);
        Bytes contents = in.exact(in.u8() % 48);
        Bytes aad = in.exact(in.u8() % 32);
        uint8_t tamper = (j == 4 && (in.u8() & 3) == 0) ? static_cast<uint8_t>(1 | in.u8()) : 0;

        rec.u8(hdr_byte);
        rec.bytes(contents);
        rec.bytes(aad);
        rec.u8(tamper);

        uint8_t core_hdr = g_cal_bip324_hdr_drop_ignore_bit ? static_cast<uint8_t>(hdr_byte & 0x7f) : hdr_byte;
        std::byte hdr_arr[1] = {std::byte{core_hdr}};
        Bytes enc_payload(1 + contents.size() + FSChaCha20Poly1305::EXPANSION);
        raw_send_p.Encrypt(hdr_arr, as_cspan(contents), as_cspan(aad), as_mspan(enc_payload));
        Bytes payload = enc_payload;
        if (tamper != 0 && !payload.empty()) payload.back() ^= tamper;
        bool dec_ign = (hdr_byte & 0x80) == 0;
        Bytes dec_contents(contents.size());
        bool ok = cr.Decrypt(as_cspan(payload), as_cspan(aad), dec_ign, as_mspan(dec_contents));

        core.bytes(enc_payload);
        core.bl(ok);
        core.bl(ok ? dec_ign : false);
        core.bytes(ok ? dec_contents : Bytes{});
    }

    Bytes lean = lean_pre.b;
    Bytes body = call(lean_v2transport_bip324_raw_hdr, rec);
    lean.insert(lean.end(), body.begin(), body.end());
    check_eq("bip324_raw_hdr", core.b, lean);
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_init();
    if (size < 2) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 6);
    switch (mode) {
    case 0: fuzz_hkdf(in); break;
    case 1: fuzz_aead(in); break;
    case 2: fuzz_fs_aead(in); break;
    case 3: fuzz_bip324(in); break;
    case 4: fuzz_bip324_raw_hdr(in); break;
    case 5: fuzz_bip324_len(in); break;
    }
    return 0;
}
