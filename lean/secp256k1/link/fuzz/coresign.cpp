#include "cpp_area.h"

#include <key.h>
#include <pubkey.h>
#include <secp256k1.h>
#include <uint256.h>

#include <cstdint>
#include <cstring>
#include <memory>
#include <span>
#include <utility>
#include <vector>

namespace {

const unsigned char ORDER[32] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
                                 0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

std::unique_ptr<ECC_Context> g_ecc;

void fillr(unsigned char* p, size_t n)
{
    for (size_t i = 0; i < n; ++i) p[i] = fin_u8(secp_f);
}

void put64(unsigned char* p, uint64_t x)
{
    for (int i = 0; i < 8; ++i) p[i] = (unsigned char)(x >> (8 * i));
}

void key32(unsigned char* k)
{
    switch (fin_u8(secp_f) % 12) {
    case 0: memset(k, 0, 32); k[31] = 1; break;
    case 1: memcpy(k, ORDER, 32); k[31] -= 1; break;
    case 2: memset(k, 0, 32); break;
    case 3: memcpy(k, ORDER, 32); break;
    case 4: memset(k, 0xFF, 32); break;
    default: fillr(k, 32); break;
    }
}

bool g_bad = false;

bool seckey_ok(const unsigned char* k)
{
    return secp256k1_ec_seckey_verify(secp256k1_context_static, k);
}

CKey mkkey(const unsigned char* k, bool compressed)
{
    CKey key;
    key.Set(k, k + 32, compressed);
    if (key.IsValid() != seckey_ok(k)) {
        g_bad = true;
        return CKey();
    }
    return key;
}

void valid_key(unsigned char* k)
{
    fillr(k, 32);
    if (!seckey_ok(k)) {
        k[0] &= 0x7F;
        k[31] |= 1;
    }
}

uint256 u256(const unsigned char* p)
{
    uint256 h;
    memcpy(h.begin(), p, 32);
    return h;
}

const secp_sub coresign_subs[] = {
    {"pub", 33, 73},
    {"sign", 70, 88},
    {"compact", 65, 73},
    {"schnorr", 129, 72},
    {"verifypub", 67, 8},
    {"recover", 134, 259},
    {"keypair", 130, 144},
    {"set", 76, 145},
};

bool g_cal_coresign_flip_recid = false;

void coresign_init()
{
    if (!g_ecc) g_ecc = std::make_unique<ECC_Context>();
    g_cal_coresign_flip_recid = secp_cal_eq("coresign_flip_recid") != 0;
}

void gen_schnorr_tail(unsigned char* r)
{
    r[64] = (unsigned char)(fin_u8(secp_f) % 3);
    bool zero_mr = fin_u8(secp_f) % 4 == 0;
    fillr(r + 32, 32);
    fillr(r + 65, 32);
    if (zero_mr) memset(r + 65, 0, 32);
    fillr(r + 97, 32);
}

void gen_schnorr_key(unsigned char* r)
{
    unsigned char s = fin_u8(secp_f);
    if (s % 7 == 0) { memset(r, 0, 32); r[31] = (unsigned char)(1 + s % 3); }
    else valid_key(r);
}

int coresign_gen(int sub, unsigned char* r)
{
    switch (sub) {
    case 0:
        r[32] = (unsigned char)(fin_u8(secp_f) % 2);
        key32(r);
        return 1;
    case 1: {
        unsigned char s = fin_u8(secp_f);
        if (s % 8 == 0) {
            unsigned i = (s / 8) % 4;
            r[31] = 1;
            r[32] = (unsigned char)(i & 1);
            uint32_t tag = (i < 2) ? 504U : 953U;
            r[33] = (unsigned char)(tag & 0xff);
            r[34] = (unsigned char)((tag >> 8) & 0xff);
            r[65] = (unsigned char)(i == 0 || i == 3);
            return 1;
        }
        r[32] = (unsigned char)(fin_u8(secp_f) % 2);
        r[65] = (unsigned char)((fin_u8(secp_f) % 4) != 0);
        r[66] = (fin_u8(secp_f) % 3 == 0) ? (unsigned char)(fin_u8(secp_f) % 5) : 0;
        key32(r);
        fillr(r + 33, 32);
        return 1;
    }
    case 2:
        r[32] = (unsigned char)(fin_u8(secp_f) % 2);
        key32(r);
        fillr(r + 33, 32);
        return 1;
    case 3:
        gen_schnorr_key(r);
        gen_schnorr_tail(r);
        return 1;
    case 4:
        r[32] = (unsigned char)(fin_u8(secp_f) % 2);
        r[33] = (unsigned char)(fin_u8(secp_f) % 3);
        r[66] = (unsigned char)(fin_u8(secp_f) % 2);
        key32(r);
        valid_key(r + 34);
        return 1;
    case 5:
        r[65] = (unsigned char)(fin_u8(secp_f) % 8);
        r[66] = fin_u8(secp_f);
        r[67] = fin_u8(secp_f);
        r[68] = fin_u8(secp_f);
        r[32] = (unsigned char)(fin_u8(secp_f) % 2);
        if (fin_u8(secp_f) % 4 == 0) key32(r);
        else valid_key(r);
        fillr(r + 33, 32);
        fillr(r + 69, 65);
        return 1;
    case 6:
        r[129] = (unsigned char)(fin_u8(secp_f) % 6);
        valid_key(r);
        gen_schnorr_tail(r);
        return 1;
    default:
        key32(r);
        fillr(r + 32, 8);
        r[40] = fin_u8(secp_f);
        r[41] = (unsigned char)(fin_u8(secp_f) % 2);
        r[42] = (unsigned char)(fin_u8(secp_f) % 3);
        r[43] = (unsigned char)(fin_u8(secp_f) % 2);
        valid_key(r + 44);
        return 1;
    }
}

void run_pub(const unsigned char* r, unsigned char* o)
{
    CKey key = mkkey(r, r[32] != 0);
    if (!key.IsValid()) { put64(o, 2); return; }
    CPubKey pk = key.GetPubKey();
    CKey flip = mkkey(r, r[32] == 0);
    CPubKey fpk = flip.GetPubKey();
    if (!key.VerifyPubKey(pk) || key.VerifyPubKey(fpk)) { put64(o, 0); return; }
    put64(o, pk.size());
    memcpy(o + 8, pk.data(), pk.size());
}

void run_sign(const unsigned char* r, unsigned char* o)
{
    CKey key = mkkey(r, r[32] != 0);
    std::vector<unsigned char> sig;
    uint32_t tc = (uint32_t)r[66] | (uint32_t)r[67] << 8 | (uint32_t)r[68] << 16 | (uint32_t)r[69] << 24;
    bool ok = key.Sign(u256(r + 33), sig, r[65] != 0, tc);
    if (ok) {
        secp256k1_ecdsa_signature esig;
        if (!secp256k1_ecdsa_signature_parse_der(secp256k1_context_static, &esig, sig.data(), sig.size())) {
            ok = false;
        } else {
            unsigned char buf[72];
            size_t exact_len = sig.size();
            if (!secp256k1_ecdsa_signature_serialize_der(secp256k1_context_static, buf, &exact_len, &esig) ||
                exact_len != sig.size() || memcmp(buf, sig.data(), sig.size()) != 0) {
                ok = false;
            }
            size_t short_len = sig.size() - 1;
            if (secp256k1_ecdsa_signature_serialize_der(secp256k1_context_static, buf, &short_len, &esig)) {
                ok = false;
            }
        }
    }
    put64(o, ok);
    put64(o + 8, sig.size());
    if (ok) memcpy(o + 16, sig.data(), sig.size());
}

void run_compact(const unsigned char* r, unsigned char* o)
{
    CKey key = mkkey(r, r[32] != 0);
    std::vector<unsigned char> sig;
    bool ok = key.SignCompact(u256(r + 33), sig);
    put64(o, ok);
    if (ok) memcpy(o + 8, sig.data(), 65);
}

void run_schnorr(const unsigned char* r, unsigned char* o)
{
    CKey key = mkkey(r, true);
    unsigned char sig[64];
    memset(sig, 0xAA, 64);
    uint256 mr = u256(r + 65);
    bool ok = key.SignSchnorr(u256(r + 32), sig, r[64] == 0 ? nullptr : &mr, u256(r + 97));
    put64(o, ok);
    memcpy(o + 8, sig, 64);
}

void run_verifypub(const unsigned char* r, unsigned char* o)
{
    CKey key = mkkey(r, r[32] != 0);
    if (!key.IsValid()) { put64(o, 2); return; }
    CKey other = mkkey(r + 34, r[66] != 0);
    CPubKey pk = r[33] == 1 ? other.GetPubKey() : key.GetPubKey();
    if (r[33] == 2) {
        CKey flip = mkkey(r, r[32] == 0);
        pk = flip.GetPubKey();
    }
    put64(o, key.VerifyPubKey(pk));
}

void run_recover(const unsigned char* r, unsigned char* o)
{
    CKey key = mkkey(r, r[32] != 0);
    int mode = r[65] % 8;
    unsigned pos = r[66], val = r[67];
    std::vector<unsigned char> sig(r + 69, r + 134);
    uint64_t sok = 2;
    if (key.IsValid() && mode != 4 && mode != 6 && mode != 7) {
        sok = key.SignCompact(u256(r + 33), sig);
    }
    if (mode == 2) sig[1 + pos % 64] ^= (unsigned char)(val ? val : 1);
    if (mode == 3) sig[0] = (unsigned char)val;
    if (mode == 6) {
        memset(sig.data() + 1, 0, 16);
        sig[0] = (unsigned char)(29 + (val & 5));
    }
    if (mode == 7) {
        sig[0] = (unsigned char)(27 + ((val >> 2) & 7));
        unsigned char* part = sig.data() + 1 + ((val & 1) ? 32 : 0);
        if (val & 2) memcpy(part, ORDER, 32);
        else memset(part, 0, 32);
    }
    if (mode == 5 || (r[68] >> 2) % 3 == 1) sig.resize(pos % 66 == 65 ? 66 : pos % 66);
    uint256 h = u256(r + 33);
    if ((r[68] & 3) == 1) h.begin()[0] ^= 1;
    CPubKey pk;
    std::vector<unsigned char> core_sig = sig;
    if (g_cal_coresign_flip_recid && !core_sig.empty()) core_sig[0] ^= 1;
    bool rok = pk.RecoverCompact(h, core_sig);
    put64(o, sok);
    put64(o + 8, rok);
    put64(o + 16, pk.size());
    memcpy(o + 24, pk.data(), pk.size());
    put64(o + 89, key.IsValid() && rok && pk == key.GetPubKey());
    std::vector<unsigned char> hdr = sig;
    if (!hdr.empty()) hdr[0] ^= 2;
    std::vector<unsigned char> cut = sig;
    cut.resize(64);
    CPubKey hpk, cpk;
    put64(o + 97, hpk.RecoverCompact(h, hdr));
    put64(o + 105, hpk.size());
    memcpy(o + 113, hpk.data(), hpk.size());
    put64(o + 178, cpk.RecoverCompact(h, cut));
    put64(o + 186, cpk.size());
    memcpy(o + 194, cpk.data(), cpk.size());
}

void put_kp_sign(const KeyPair& kp, const unsigned char* r, unsigned char* o)
{
    unsigned char sig[64];
    memset(sig, 0xAA, 64);
    bool ok = kp.SignSchnorr(u256(r + 32), sig, u256(r + 97));
    put64(o, ok);
    memcpy(o + 8, sig, 64);
}

void run_keypair(const unsigned char* r, unsigned char* o)
{
    CKey key = mkkey(r, true);
    int mode = r[129] % 6;
    uint256 mr = u256(r + 65);
    const uint256* mrp = r[64] == 0 ? nullptr : &mr;
    const uint256* alt = r[64] == 0 ? &mr : nullptr;
    KeyPair kp, other;
    if (mode == 0) {
        KeyPair cp(kp);
        other = std::move(cp);
    } else if (mode == 1) {
        KeyPair src = key.ComputeKeyPair(mrp);
        kp = std::move(src);
        other = key.ComputeKeyPair(alt);
        other = src;
    } else if (mode == 2) {
        KeyPair src = key.ComputeKeyPair(mrp);
        KeyPair cp(src);
        kp = cp;
        other = std::move(src);
    } else if (mode == 3) {
        KeyPair src;
        kp = key.ComputeKeyPair(mrp);
        kp = src;
        other = KeyPair(src);
    } else if (mode == 4) {
        KeyPair src = key.ComputeKeyPair(mrp);
        kp = key.ComputeKeyPair(alt);
        kp = src;
        other = src;
    } else {
        KeyPair src = key.ComputeKeyPair(mrp);
        KeyPair mv(std::move(src));
        kp = std::move(mv);
        other = key.ComputeKeyPair(alt);
        other = src;
    }
    put_kp_sign(kp, r, o);
    put_kp_sign(other, r, o + 72);
}

void run_set(const unsigned char* r, unsigned char* o)
{
    CKey key;
    int pre = r[42] % 3;
    if (pre != 0) key.Set(r + 44, r + 76, r[43] != 0);
    if (pre == 2) key.Set(r + 44, r + 75, r[43] == 0);
    memset(o, 0, 145);
    put64(o + 129, key.IsValid());
    put64(o + 137, key.IsCompressed());
    size_t len = r[40] % 4 == 0 ? r[40] / 4 % 41 : 32;
    key.Set(r, r + len, r[41] != 0);
    put64(o, key.IsValid());
    put64(o + 8, key.IsCompressed());
    put64(o + 16, key.size());
    if (key.size()) memcpy(o + 24, key.data(), key.size());
    if (!key.IsValid()) return;
    if (!seckey_ok(reinterpret_cast<const unsigned char*>(key.data()))) {
        g_bad = true;
        return;
    }
    CPubKey pk = key.GetPubKey();
    put64(o + 56, pk.size());
    memcpy(o + 64, pk.data(), pk.size());
}

void coresign_run(int sub, const unsigned char* r, unsigned char* o)
{
    g_bad = false;
    switch (sub) {
    case 0: run_pub(r, o); break;
    case 1: run_sign(r, o); break;
    case 2: run_compact(r, o); break;
    case 3: run_schnorr(r, o); break;
    case 4: run_verifypub(r, o); break;
    case 5: run_recover(r, o); break;
    case 6: run_keypair(r, o); break;
    default: run_set(r, o); break;
    }
    if (g_bad) put64(o, 0xBAD);
}

}

SECP_CPP_AREA_DEFINE(coresign, coresign_subs, coresign_init, coresign_gen, coresign_run)
