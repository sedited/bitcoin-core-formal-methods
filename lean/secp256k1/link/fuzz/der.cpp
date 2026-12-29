#include "cpp_area.h"

#include <script/interpreter.cpp>

#include <pubkey.h>
#include <secp256k1.h>

#include <cstdint>
#include <cstring>
#include <vector>

int ecdsa_signature_parse_der_lax(secp256k1_ecdsa_signature* sig, const unsigned char* input, size_t inputlen);

namespace {

const unsigned char NBE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

const unsigned char NHBE[32] = {
    0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0x5D, 0x57, 0x6E, 0x73, 0x57, 0xA4, 0x50, 0x1D, 0xDF, 0xE9, 0x2F, 0x46, 0x68, 0x1B, 0x20, 0xA0};

const secp_sub der_subs[] = {{"der", 88, 88}, {"der_legacy", 88, 88}};

unsigned char u8() { return fin_u8(secp_f); }

size_t pick(size_t m) { return m == 0 ? 0 : u8() % m; }

bool bit() { return (u8() & 1) != 0; }

void put64(unsigned char* p, uint64_t x)
{
    for (int i = 0; i < 8; ++i) p[i] = static_cast<unsigned char>(x >> (8 * i));
}

uint64_t get64(const unsigned char* p)
{
    uint64_t x = 0;
    for (int i = 0; i < 8; ++i) x |= uint64_t{p[i]} << (8 * i);
    return x;
}

size_t der_value(unsigned char* v)
{
    size_t n, i;
    size_t sel = pick(11);
    if (sel == 0 || sel == 10) {
        std::memcpy(v, sel == 0 ? NBE : NHBE, 32);
        n = 32;
        if (bit()) {
            int carry = static_cast<int>(pick(3));
            for (i = 32; i-- > 0 && carry;) {
                int t = v[i] + carry;
                v[i] = static_cast<unsigned char>(t);
                carry = t >> 8;
            }
        } else {
            int borrow = static_cast<int>(pick(3));
            for (i = 32; i-- > 0 && borrow;) {
                int t = v[i] - borrow;
                v[i] = static_cast<unsigned char>(t);
                borrow = t < 0;
            }
        }
    } else if (sel == 1) {
        n = 32;
        std::memset(v, 0xFF, n);
    } else if (sel == 2) {
        n = 1 + pick(3);
        for (i = 0; i < n; ++i) v[i] = static_cast<unsigned char>(pick(3));
    } else if (sel == 3) {
        n = 33 + pick(4);
        for (i = 0; i < n; ++i) v[i] = u8();
    } else {
        n = 1 + pick(32);
        for (i = 0; i < n; ++i) v[i] = u8();
        if (pick(4) == 0) v[0] |= 0x80;
    }
    return n;
}

size_t der_int_strict(unsigned char* o, const unsigned char* v, size_t n)
{
    size_t k = 0, m = 0;
    while (k + 1 < n && v[k] == 0) k++;
    o[m++] = 0x02;
    o[m++] = static_cast<unsigned char>(n - k + ((v[k] & 0x80) ? 1 : 0));
    if (v[k] & 0x80) o[m++] = 0x00;
    for (size_t j = k; j < n; ++j) o[m++] = v[j];
    return m;
}

size_t der_len_lax(unsigned char* o, size_t len)
{
    size_t m = 0;
    size_t sel = pick(8);
    if (sel < 4 && len < 0x80) {
        o[m++] = static_cast<unsigned char>(len);
    } else if (sel == 4) {
        o[m++] = 0x80;
    } else {
        size_t pad = pick(3), nb = len > 0xFF ? 2 : 1;
        if (pick(6) == 0) nb = 4 + pick(2);
        o[m++] = static_cast<unsigned char>(0x80 | (pad + nb));
        for (size_t j = 0; j < pad; ++j) o[m++] = 0;
        for (size_t j = nb; j-- > 0;) o[m++] = static_cast<unsigned char>(j < 8 ? (len >> (8 * j)) : 0);
    }
    return m;
}

size_t der_gen_sig(unsigned char* o, bool lax)
{
    unsigned char r[40], s[40], body[120];
    size_t rn = der_value(r), sn = der_value(s), bm = 0, m = 0;
    if (!lax) {
        bm += der_int_strict(body + bm, r, rn);
        bm += der_int_strict(body + bm, s, sn);
    } else {
        unsigned char* vs[2] = {r, s};
        size_t ns[2] = {rn, sn};
        for (size_t q = 0; q < 2; ++q) {
            size_t pad = pick(3) == 0 ? pick(4) : 0, L = pad + ns[q];
            int dl = pick(6) == 0 ? static_cast<int>(pick(5)) - 2 : 0;
            body[bm++] = pick(12) == 0 ? u8() : 0x02;
            bm += der_len_lax(body + bm, static_cast<size_t>(static_cast<int>(L) + dl < 0 ? 0 : static_cast<int>(L) + dl));
            for (size_t j = 0; j < pad; ++j) body[bm++] = 0;
            for (size_t j = 0; j < ns[q]; ++j) body[bm++] = vs[q][j];
        }
    }
    o[m++] = (lax && pick(12) == 0) ? u8() : 0x30;
    if (!lax) {
        o[m++] = static_cast<unsigned char>(bm);
    } else {
        int dl = pick(5) == 0 ? static_cast<int>(pick(7)) - 3 : 0;
        m += der_len_lax(o + m, static_cast<size_t>(static_cast<int>(bm) + dl < 0 ? 0 : static_cast<int>(bm) + dl));
    }
    for (size_t j = 0; j < bm; ++j) o[m++] = body[j];
    return m;
}

size_t der_gen(unsigned char* b)
{
    size_t n = 0;
    size_t sel = pick(10);
    if (sel == 0) {
        n = pick(81);
        for (size_t j = 0; j < n; ++j) b[j] = u8();
        if (n && bit()) b[0] = 0x30;
    } else {
        n = der_gen_sig(b, sel >= 6);
        if (pick(3) != 0) b[n++] = u8();
        switch (pick(8)) {
        case 0:
            if (n) b[pick(n)] ^= static_cast<unsigned char>(1 << pick(8));
            break;
        case 1:
            if (n) n = pick(n);
            break;
        case 2: {
            size_t g = pick(4);
            for (size_t j = 0; j < g; ++j) b[n++] = u8();
        } break;
        case 3:
            if (n > 3) b[1 + pick(3)] += static_cast<unsigned char>(bit() ? 1 : 0xFF);
            break;
        default:
            break;
        }
    }
    if (n > 80) n = pick(81);
    return n;
}

void sub_be(unsigned char* out, const unsigned char* a, const unsigned char* b)
{
    int borrow = 0;
    for (int i = 31; i >= 0; --i) {
        int d = static_cast<int>(a[i]) - static_cast<int>(b[i]) - borrow;
        borrow = d < 0;
        out[i] = static_cast<unsigned char>(d + (borrow ? 256 : 0));
    }
}

size_t enc_len(unsigned char* out, size_t len, int longform)
{
    if (longform == 0 && len < 128) {
        out[0] = static_cast<unsigned char>(len);
        return 1;
    }
    size_t k = 0;
    out[k++] = static_cast<unsigned char>(0x80 | (longform > 1 ? 2 : 1));
    if (longform > 1) out[k++] = 0;
    out[k++] = static_cast<unsigned char>(len);
    return k;
}

size_t enc_int(unsigned char* out, const unsigned char* v, int pad, int longform, bool neg)
{
    unsigned char body[80];
    size_t b = 0, i = 0;
    while (i < 31 && v[i] == 0) ++i;
    for (int k = 0; k < pad; ++k) body[b++] = 0;
    if (!neg && (v[i] & 0x80)) body[b++] = 0;
    while (i < 32) body[b++] = v[i++];
    size_t k = 0;
    out[k++] = 0x02;
    k += enc_len(out + k, b, longform);
    std::memcpy(out + k, body, b);
    return k + b;
}

size_t legacy_gen(unsigned char* out)
{
    if (bit()) {
        size_t n = u8() % 81;
        for (size_t j = 0; j < n; ++j) out[j] = u8();
        return n;
    }
    unsigned char r[32], s[32], garbage[4];
    for (auto& x : r) x = u8();
    for (auto& x : s) x = u8();
    if (bit()) sub_be(s, NBE, s);
    int padR = static_cast<int>(pick(3)), padS = static_cast<int>(pick(3));
    int longSeq = static_cast<int>(pick(3)), longR = static_cast<int>(pick(3)), longS = static_cast<int>(pick(3));
    int seqDelta = static_cast<int>(pick(5)) - 2;
    bool negR = bit();
    size_t ng = u8() % 5;
    for (size_t j = 0; j < ng; ++j) garbage[j] = u8();
    unsigned char content[200], full[260];
    size_t c = enc_int(content, r, padR, longR, negR);
    c += enc_int(content + c, s, padS, longS, false);
    size_t k = 0;
    full[k++] = 0x30;
    k += enc_len(full + k, static_cast<size_t>(static_cast<long>(c) + seqDelta) & 0xFF, longSeq);
    std::memcpy(full + k, content, c);
    k += c;
    for (size_t j = 0; j < ng; ++j) full[k++] = garbage[j];
    if (k > 79) k = 79;
    std::memcpy(out, full, k);
    if (bit()) out[k++] = u8();
    return k;
}

bool g_cal_der_skip_low_s = false;

void der_init() { g_cal_der_skip_low_s = secp_cal_eq("der_skip_low_s") != 0; }

int der_gen_rec(int sub, unsigned char* rec)
{
    unsigned char b[200] = {};
    size_t n = sub == 0 ? der_gen(b) : legacy_gen(b);
    put64(rec, n);
    std::memcpy(rec + 8, b, n);
    return 1;
}

void der_run(int, const unsigned char* rec, unsigned char* o)
{
    size_t len = get64(rec);
    std::vector<unsigned char> v(rec + 8, rec + 8 + len);
    secp256k1_ecdsa_signature sig;
    std::memset(&sig, 0xA5, sizeof(sig));
    int ret = ecdsa_signature_parse_der_lax(&sig, v.data(), v.size());
    put64(o, static_cast<uint64_t>(static_cast<int64_t>(ret)));
    std::memcpy(o + 8, sig.data, 64);
    bool valid_enc = IsValidSignatureEncoding(v);
    put64(o + 72, valid_enc ? 1 : 0);
    put64(o + 80, (g_cal_der_skip_low_s ? valid_enc : CPubKey::CheckLowS(v)) ? 1 : 0);
}

}

SECP_CPP_AREA_DEFINE(der, der_subs, der_init, der_gen_rec, der_run)
