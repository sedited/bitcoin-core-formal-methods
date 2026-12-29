#include <crypto/aes.h>
#include <crypto/hmac_sha256.h>
#include <crypto/hmac_sha512.h>
#include <crypto/sha3.h>
#include <crypto/sha512.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <span>
#include <vector>

extern "C" {
lean_object* initialize_crypto__prim_Ffi(uint8_t builtin);
lean_object* lean_crypto_prim_sha512(lean_object* rec);
lean_object* lean_crypto_prim_hmac_sha256(lean_object* rec);
lean_object* lean_crypto_prim_hmac_sha512(lean_object* rec);
lean_object* lean_crypto_prim_sha3(lean_object* rec);
lean_object* lean_crypto_prim_aes256(lean_object* rec);
lean_object* lean_crypto_prim_aes256_cbc(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::Wr;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_hmac_truncate_key = false;
bool g_cal_cbc_skip_pad = false;
bool g_cal_sha3_no_reset = false;

void ensure_init()
{
    lean_fuzz::ensure_init(initialize_crypto__prim_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"sha512", "hmac_sha256", "hmac_sha512", "sha3", "aes256", "aes256_cbc"});
        g_cal_hmac_truncate_key = lean_fuzz::cal_eq("hmac_truncate_key");
        g_cal_cbc_skip_pad = lean_fuzz::cal_eq("cbc_skip_pad");
        g_cal_sha3_no_reset = lean_fuzz::cal_eq("sha3_no_reset");
    });
}

const uint8_t* nonnull_data(const Bytes& v)
{
    static const uint8_t empty = 0;
    return v.empty() ? &empty : v.data();
}

void fuzz_sha512(FuzzIn& in)
{
    uint32_t nc1 = in.u8() % 6;
    Wr rec;
    rec.u32(nc1);
    CSHA512 h;
    for (uint32_t i = 0; i < nc1; ++i) {
        size_t len = (in.u8() % 3 == 0) ? (120U + (in.u8() % 140U)) : (in.u8() % 140U);
        Bytes chunk = in.exact(len);
        rec.bytes(chunk);
        h.Write(nonnull_data(chunk), chunk.size());
    }
    uint64_t sz1 = h.Size();
    unsigned char out1[CSHA512::OUTPUT_SIZE];
    h.Finalize(out1);
    h.Reset();

    uint32_t nc2 = in.u8() % 5;
    rec.u32(nc2);
    for (uint32_t i = 0; i < nc2; ++i) {
        Bytes chunk = in.exact(in.u8() % 150U);
        rec.bytes(chunk);
        h.Write(nonnull_data(chunk), chunk.size());
    }
    uint64_t sz2 = h.Size();
    unsigned char out2[CSHA512::OUTPUT_SIZE];
    h.Finalize(out2);

    Wr core;
    core.u64(sz1);
    core.raw(out1, CSHA512::OUTPUT_SIZE);
    core.u64(sz2);
    core.raw(out2, CSHA512::OUTPUT_SIZE);

    check_eq("sha512", core.b, call(lean_crypto_prim_sha512, rec));
}

void fuzz_hmac_sha256(FuzzIn& in)
{
    size_t klen = (in.u8() & 1) ? (65U + (in.u8() % 100U)) : (in.u8() % 65U);
    Bytes key = in.exact(klen);
    uint32_t nc = in.u8() % 6;
    Wr rec;
    rec.bytes(key);
    rec.u32(nc);

    size_t core_klen = g_cal_hmac_truncate_key ? std::min<size_t>(key.size(), 64) : key.size();
    CHMAC_SHA256 h(nonnull_data(key), core_klen);
    for (uint32_t i = 0; i < nc; ++i) {
        Bytes chunk = in.exact(in.u8() % 96U);
        rec.bytes(chunk);
        h.Write(nonnull_data(chunk), chunk.size());
    }
    unsigned char out[CHMAC_SHA256::OUTPUT_SIZE];
    h.Finalize(out);

    Wr core;
    core.raw(out, CHMAC_SHA256::OUTPUT_SIZE);

    check_eq("hmac_sha256", core.b, call(lean_crypto_prim_hmac_sha256, rec));
}

void fuzz_hmac_sha512(FuzzIn& in)
{
    size_t klen = (in.u8() & 1) ? (129U + (in.u8() % 128U)) : (in.u8() % 129U);
    Bytes key = in.exact(klen);
    uint32_t nc = in.u8() % 6;
    Wr rec;
    rec.bytes(key);
    rec.u32(nc);

    CHMAC_SHA512 h(nonnull_data(key), key.size());
    for (uint32_t i = 0; i < nc; ++i) {
        Bytes chunk = in.exact(in.u8() % 160U);
        rec.bytes(chunk);
        h.Write(nonnull_data(chunk), chunk.size());
    }
    unsigned char out[CHMAC_SHA512::OUTPUT_SIZE];
    h.Finalize(out);

    Wr core;
    core.raw(out, CHMAC_SHA512::OUTPUT_SIZE);

    check_eq("hmac_sha512", core.b, call(lean_crypto_prim_hmac_sha512, rec));
}

void fuzz_sha3(FuzzIn& in)
{
    uint32_t nc1 = in.u8() % 6;
    Wr rec;
    rec.u32(nc1);
    SHA3_256 h;
    for (uint32_t i = 0; i < nc1; ++i) {
        size_t len = (in.u8() % 3 == 0) ? (128U + (in.u8() % 32U)) : (in.u8() % 160U);
        Bytes chunk = in.exact(len);
        rec.bytes(chunk);
        h.Write(chunk);
    }
    unsigned char out1[SHA3_256::OUTPUT_SIZE];
    h.Finalize(out1);
    if (!g_cal_sha3_no_reset) {
        h.Reset();
    }

    uint32_t nc2 = in.u8() % 5;
    rec.u32(nc2);
    for (uint32_t i = 0; i < nc2; ++i) {
        Bytes chunk = in.exact(in.u8() % 160U);
        rec.bytes(chunk);
        h.Write(chunk);
    }
    unsigned char out2[SHA3_256::OUTPUT_SIZE];
    h.Finalize(out2);

    Wr core;
    core.raw(out1, SHA3_256::OUTPUT_SIZE);
    core.raw(out2, SHA3_256::OUTPUT_SIZE);

    check_eq("sha3", core.b, call(lean_crypto_prim_sha3, rec));
}

void fuzz_aes256(FuzzIn& in)
{
    Bytes key = in.exact(AES256_KEYSIZE);
    Bytes blk = in.exact(AES_BLOCKSIZE);
    Wr rec;
    rec.raw(key);
    rec.raw(blk);

    AES256Encrypt enc(key.data());
    AES256Decrypt dec(key.data());
    unsigned char ct[AES_BLOCKSIZE];
    unsigned char pt[AES_BLOCKSIZE];
    unsigned char raw_dec[AES_BLOCKSIZE];
    enc.Encrypt(ct, blk.data());
    dec.Decrypt(pt, ct);
    dec.Decrypt(raw_dec, blk.data());

    Wr core;
    core.raw(ct, AES_BLOCKSIZE);
    core.raw(pt, AES_BLOCKSIZE);
    core.raw(raw_dec, AES_BLOCKSIZE);

    check_eq("aes256", core.b, call(lean_crypto_prim_aes256, rec));
}

void fuzz_aes256_cbc(FuzzIn& in)
{
    Bytes key = in.exact(AES256_KEYSIZE);
    Bytes iv = in.exact(AES_BLOCKSIZE);
    bool pad = in.bit();
    uint8_t plen_sel = in.u8();
    size_t plen = (plen_sel % 5 == 0) ? (16U * (in.u8() % 5U)) : (in.u8() % 70U);
    Bytes plain = in.exact(plen);
    size_t rlen = (in.u8() & 1) ? (16U * (in.u8() % 4U)) : (in.u8() % 48U);
    Bytes raw_ct = in.exact(rlen);
    uint32_t tidx = in.u32() % static_cast<uint32_t>(std::max<size_t>(plain.size() + 16U, 16U));
    uint8_t tmask = in.u8();

    Wr rec;
    rec.raw(key);
    rec.raw(iv);
    rec.bl(pad);
    rec.bytes(plain);
    rec.bytes(raw_ct);
    rec.u32(tidx);
    rec.u8(tmask);

    AES256CBCEncrypt enc(key.data(), iv.data(), pad);
    bool core_dec_pad = g_cal_cbc_skip_pad ? false : pad;
    AES256CBCDecrypt dec(key.data(), iv.data(), core_dec_pad);

    Bytes ct_buf(std::max<size_t>(plain.size() + AES_BLOCKSIZE, AES_BLOCKSIZE), 0);
    int ct_len = enc.Encrypt(plain.data(), static_cast<int>(plain.size()), ct_buf.data());
    Bytes ct(ct_buf.begin(), ct_buf.begin() + ct_len);

    Bytes dec_buf(std::max<size_t>(ct.size(), AES_BLOCKSIZE), 0);
    int dec_len = dec.Decrypt(ct.data(), static_cast<int>(ct.size()), dec_buf.data());
    Bytes dec_ok(dec_buf.begin(), dec_buf.begin() + dec_len);

    Bytes tampered = ct;
    if (tmask != 0 && tidx < tampered.size()) tampered[tidx] ^= tmask;
    Bytes dec_t_buf(std::max<size_t>(tampered.size(), AES_BLOCKSIZE), 0);
    int dec_t_len = dec.Decrypt(tampered.data(), static_cast<int>(tampered.size()), dec_t_buf.data());
    Bytes dec_tamper(dec_t_buf.begin(), dec_t_buf.begin() + dec_t_len);

    Bytes dec_r_buf(std::max<size_t>(raw_ct.size(), AES_BLOCKSIZE), 0);
    int dec_r_len = dec.Decrypt(raw_ct.data(), static_cast<int>(raw_ct.size()), dec_r_buf.data());
    Bytes dec_raw(dec_r_buf.begin(), dec_r_buf.begin() + dec_r_len);

    Wr core;
    core.bytes(ct);
    core.bytes(dec_ok);
    core.bytes(dec_tamper);
    core.bytes(dec_raw);

    check_eq("aes256_cbc", core.b, call(lean_crypto_prim_aes256_cbc, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_init();
    if (size < 2) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 6);
    switch (mode) {
    case 0: fuzz_sha512(in); break;
    case 1: fuzz_hmac_sha256(in); break;
    case 2: fuzz_hmac_sha512(in); break;
    case 3: fuzz_sha3(in); break;
    case 4: fuzz_aes256(in); break;
    case 5: fuzz_aes256_cbc(in); break;
    }
    return 0;
}
