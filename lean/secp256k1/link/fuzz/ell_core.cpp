#include "cpp_area.h"

#include <key.h>
#include <pubkey.h>

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <span>

namespace {

struct XdhVec {
    const char* priv;
    const char* ours;
    const char* theirs;
    int initiating;
    const char* shared;
};

const XdhVec XDH_VEC[] = {
    {"61062ea5071d800bbfd59e2e8b53d47d194b095ae5a4df04936b49772ef0d4d7", "ec0adff257bbfe500c188c80b4fdd640f6b45a482bbc15fc7cef5931deff0aa186f6eb9bba7b85dc4dcc28b28722de1e3d9108b985e2967045668f66098e475b", "a4a94dfce69b4a2a0a099313d10f9f7e7d649d60501c9e1d274c300e0d89aafaffffffffffffffffffffffffffffffffffffffffffffffffffffffff8faf88d5", 1, "c6992a117f5edbea70c3f511d32d26b9798be4b81a62eaee1a5acaa8459a3592"},
    {"1f9c581b35231838f0f17cf0c979835baccb7f3abbbb96ffcc318ab71e6e126f", "a1855e10e94e00baa23041d916e259f7044e491da6171269694763f018c7e63693d29575dcb464ac816baa1be353ba12e3876cba7628bd0bd8e755e721eb0140", "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f0000000000000000000000000000000000000000000000000000000000000000", 0, "a0138f564f74d0ad70bc337dacc9d0bf1d2349364caf1188a1e6e8ddb3b7b184"},
    {"0286c41cd30913db0fdff7a64ebda5c8e3e7cef10f2aebc00a7650443cf4c60d", "d1ee8a93a01130cbf299249a258f94feb5f469e7d0f2f28f69ee5e9aa8f9b54a60f2c3ff2d023634ec7f4127a96cc11662e402894cf1f694fb9a7eaa5f1d9244", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff22d5e441524d571a52b3def126189d3f416890a99d4da6ede2b0cde1760ce2c3f98457ae", 1, "250b93570d411149105ab8cb0bc5079914906306368c23e9d77c2a33265b994c"},
    {"6c77432d1fda31e9f942f8af44607e10f3ad38a65f8a4bddae823e5eff90dc38", "d2685070c1e6376e633e825296634fd461fa9e5bdf2109bcebd735e5a91f3e587c5cb782abb797fbf6bb5074fd1542a474f2a45b673763ec2db7fb99b737bbb9", "56bd0c06f10352c3a1a9f4b4c92f6fa2b26df124b57878353c1fc691c51abea77c8817daeeb9fa546b77c8daf79d89b22b0e1b87574ece42371f00237aa9d83a", 0, "1918b741ef5f9d1d7670b050c152b4a4ead2c31be9aecb0681c0cd4324150853"},
    {"a6ec25127ca1aa4cf16b20084ba1e6516baae4d32422288e9b36d8bddd2de35a", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff053d7ecca53e33e185a8b9be4e7699a97c6ff4c795522e5918ab7cd6b6884f67e683f3dc", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffa7730be30000000000000000000000000000000000000000000000000000000000000000", 1, "dd210aa6629f20bb328e5d89daa6eb2ac3d1c658a725536ff154f31b536c23b2"},
    {"0af952659ed76f80f585966b95ab6e6fd68654672827878684c8b547b1b94f5a", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc81017fd92fd31637c26c906b42092e11cc0d3afae8d9019d2578af22735ce7bc469c72d", "9652d78baefc028cd37a6a92625b8b8f85fde1e4c944ad3f20e198bef8c02f19fffffffffffffffffffffffffffffffffffffffffffffffffffffffff2e91870", 0, "3568f2aea2e14ef4ee4a3c2a8b8d31bc5e3187ba86db10739b4ff8ec92ff6655"},
    {"f90e080c64b05824c5a24b2501d5aeaf08af3872ee860aa80bdcd430f7b63494", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff115173765dc202cf029ad3f15479735d57697af12b0131dd21430d5772e4ef11474d58b9", "12a50f3fafea7c1eeada4cf8d33777704b77361453afc83bda91eef349ae044d20126c6200547ea5a6911776c05dee2a7f1a9ba7dfbabbbd273c3ef29ef46e46", 1, "e25461fb0e4c162e18123ecde88342d54d449631e9b75a266fd9260c2bb2f41d"},
};

const unsigned char ORDER[32] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
                                 0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

const unsigned char PRIME[32] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                                 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};

std::unique_ptr<ECC_Context> g_ecc;

void fillr(unsigned char* p, size_t n)
{
    for (size_t i = 0; i < n; ++i) p[i] = fin_u8(secp_f);
}

void hex(unsigned char* out, const char* h, size_t n)
{
    auto nib = [](int c) { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
    for (size_t i = 0; i < n; ++i) out[i] = (unsigned char)(nib(h[2 * i]) * 16 + nib(h[2 * i + 1]));
}

CKey mkkey(const unsigned char* k)
{
    CKey key;
    key.Set(k, k + 32, true);
    return key;
}

void valid_key(unsigned char* k)
{
    switch (fin_u8(secp_f) % 6) {
    case 0: memset(k, 0, 32); k[31] = 1; break;
    case 1: memcpy(k, ORDER, 32); k[31] -= 1; break;
    case 2: memset(k, 0, 32); k[31] = 2; break;
    default:
        for (int t = 0; t < 8; ++t) {
            fillr(k, 32);
            if (mkkey(k).IsValid()) return;
        }
        memset(k, 0, 32);
        k[31] = 3;
        break;
    }
}

void enc64(unsigned char* e)
{
    switch (fin_u8(secp_f) % 6) {
    case 0: memset(e, 0, 64); break;
    case 1: memset(e, 0xFF, 64); break;
    case 2: memcpy(e, PRIME, 32); fillr(e + 32, 32); break;
    case 3: fillr(e, 32); memset(e + 32, 0, 32); break;
    default: fillr(e, 64); break;
    }
}

EllSwiftPubKey ell(const unsigned char* p)
{
    return EllSwiftPubKey{std::as_bytes(std::span<const unsigned char>{p, 64})};
}

std::span<const std::byte> ent(const unsigned char* p)
{
    return std::as_bytes(std::span<const unsigned char>{p, 32});
}

const secp_sub core_subs[] = {{"ckcreate", 64, 64}, {"ckecdh", 161, 32}, {"xdhvec", 193, 33}, {"handshake", 128, 192}};

bool g_cal_ell_core_flip_initiating = false;

void core_init()
{
    if (!g_ecc) g_ecc = std::make_unique<ECC_Context>();
    g_cal_ell_core_flip_initiating = secp_cal_eq("ell_core_flip_initiating") != 0;
}

int core_gen(int sub, unsigned char* r)
{
    switch (sub) {
    case 0: {
        valid_key(r);
        unsigned char s = fin_u8(secp_f);
        fillr(r + 32, 32);
        if (s % 9 == 4) memset(r + 32, 0, 32);
        return 1;
    }
    case 1: {
        valid_key(r);
        unsigned char s = fin_u8(secp_f);
        enc64(r + 32);
        if (s % 7 == 3) memcpy(r + 96, r + 32, 64);
        else enc64(r + 96);
        r[160] = (unsigned char)(fin_u8(secp_f) % 2);
        return 1;
    }
    case 2: {
        const XdhVec& v = XDH_VEC[fin_u8(secp_f) % (sizeof(XDH_VEC) / sizeof(XDH_VEC[0]))];
        hex(r, v.priv, 32);
        hex(r + 32, v.theirs, 64);
        hex(r + 96, v.ours, 64);
        r[160] = (unsigned char)v.initiating;
        hex(r + 161, v.shared, 32);
        return 1;
    }
    default:
        valid_key(r);
        valid_key(r + 32);
        fillr(r + 64, 64);
        return 1;
    }
}

void core_run(int sub, const unsigned char* r, unsigned char* o)
{
    switch (sub) {
    case 0: {
        EllSwiftPubKey e = mkkey(r).EllSwiftCreate(ent(r + 32));
        memcpy(o, e.data(), 64);
        return;
    }
    case 1:
    case 2: {
        bool initiating = g_cal_ell_core_flip_initiating ? (r[160] == 0) : (r[160] != 0);
        ECDHSecret s = mkkey(r).ComputeBIP324ECDHSecret(ell(r + 32), ell(r + 96), initiating);
        memcpy(o, s.data(), 32);
        if (sub == 2) o[32] = (unsigned char)(memcmp(s.data(), r + 161, 32) == 0);
        return;
    }
    default: {
        CKey a = mkkey(r);
        CKey b = mkkey(r + 32);
        EllSwiftPubKey ea = a.EllSwiftCreate(ent(r + 64));
        EllSwiftPubKey eb = b.EllSwiftCreate(ent(r + 96));
        ECDHSecret si = a.ComputeBIP324ECDHSecret(eb, ea, true);
        ECDHSecret sr = b.ComputeBIP324ECDHSecret(ea, eb, false);
        memcpy(o, ea.data(), 64);
        memcpy(o + 64, eb.data(), 64);
        memcpy(o + 128, si.data(), 32);
        memcpy(o + 160, sr.data(), 32);
        return;
    }
    }
}

}

SECP_CPP_AREA_DEFINE(ell_core, core_subs, core_init, core_gen, core_run)
