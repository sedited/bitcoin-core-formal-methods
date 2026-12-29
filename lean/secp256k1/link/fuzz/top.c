#include "area.h"

static secp256k1_context *sctx;

static void put64(unsigned char *p, uint64_t x) {
    int i;
    for (i = 0; i < 8; ++i) p[i] = (unsigned char)(x >> (8 * i));
}

static uint64_t get64(const unsigned char *p) {
    uint64_t x = 0;
    int i;
    for (i = 0; i < 8; ++i) x |= (uint64_t)p[i] << (8 * i);
    return x;
}

static unsigned char r8(void) { return fin_u8(secp_f); }

static unsigned sel(void) {
    unsigned a = r8();
    return a | ((unsigned)r8() << 8);
}

static void fillr(unsigned char *p, size_t n) {
    size_t i;
    for (i = 0; i < n; ++i) p[i] = r8();
}

static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return 0;
}

static size_t unhex(unsigned char *out, const char *s) {
    size_t n = strlen(s) / 2, i;
    for (i = 0; i < n; ++i) out[i] = (unsigned char)(hexval(s[2 * i]) * 16 + hexval(s[2 * i + 1]));
    return n;
}

static const unsigned char P_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};

static const unsigned char N_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

static void add_small_be(unsigned char *x, int d) {
    int i, c = d;
    for (i = 31; i >= 0 && c != 0; --i) {
        int v = x[i] + c;
        x[i] = (unsigned char)(v & 0xFF);
        c = v >> 8;
        if (v < 0) c = -1;
    }
}

static void edge32(unsigned char *x, int k) {
    memset(x, 0, 32);
    switch (k % 12) {
        case 0: break;
        case 1: x[31] = 1; break;
        case 2: memcpy(x, P_BE, 32); add_small_be(x, -1); break;
        case 3: memcpy(x, P_BE, 32); break;
        case 4: memcpy(x, P_BE, 32); add_small_be(x, 1); break;
        case 5: memset(x, 0xFF, 32); break;
        case 6: memcpy(x, N_BE, 32); add_small_be(x, -1); break;
        case 7: memcpy(x, N_BE, 32); break;
        case 8: memcpy(x, N_BE, 32); add_small_be(x, 1); break;
        case 9: x[31] = 7; break;
        case 10: memcpy(x, N_BE, 32); x[0] = 0x7F; break;
        default: fillr(x, 32); break;
    }
}

static void rand_seckey(unsigned char *sk) {
    fillr(sk, 32);
    if (!secp256k1_ec_seckey_verify(sctx, sk)) {
        sk[0] &= 0x7F;
        sk[31] |= 1;
    }
}

static const struct { const char *pk, *msg, *sig; int res; } VECS[] = {
    {"F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9", "0000000000000000000000000000000000000000000000000000000000000000", "E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0", 1},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6896BD60EEAE296DB48A229FF71DFE071BDE413E6D43F917DC8DCF8C78DE33418906D11AC976ABCCB20B091292BFF4EA897EFCB639EA871CFA95F6DE339E4B0A", 1},
    {"DD308AFEC5777E13121FA72B9CC1B7CC0139715309B086C960E18FD969774EB8", "7E2D58D8B3BCDF1ABADEC7829054F90DDA9805AAB56C77333024B9D0A508B75C", "5831AAEED7B44BB74E5EAB94BA9D4294C49BCF2A60728D8B4C200F50DD313C1BAB745879A5AD954A72C45A91C3A51D3C7ADEA98D82F8481E0E1E03674A6F3FB7", 1},
    {"25D1DFF95105F5253C4022F628A996AD3A0D95FBF21D468A1B33F8C160D8F517", "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF", "7EB0509757E246F19449885651611CB965ECC1A187DD51B64FDA1EDC9637D5EC97582B9CB13DB3933705B32BA982AF5AF25FD78881EBB32771FC5922EFC66EA3", 1},
    {"D69C3509BB99E412E68B0FE8544E72837DFA30746D8BE2AA65975F29D22DC7B9", "4DF3C3F68FCC83B27E9D42C90431A72499F17875C81A599B566C9889B9696703", "00000000000000000000003B78CE563F89A0ED9414F5AA28AD0D96D6795F9C6376AFB1548AF603B3EB45C9F8207DEE1060CB71C04E80F593060B07D28308D7F4", 1},
    {"EEFDEA4CDB677750A420FEE807EACF21EB9898AE79B9768766E4FAA04A2D4A34", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E17776969E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "FFF97BD5755EEEA420453A14355235D382F6472F8568A18B2F057A14602975563CC27944640AC607CD107AE10923D9EF7A73C643E166BE5EBEAFA34B1AC553E2", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "1FA62E331EDBC21C394792D2AB1100A7B432B013DF3F6FF4F99FCB33E0E1515F28890B3EDB6E7189B630448B515CE4F8622A954CFE545735AAEA5134FCCDB2BD", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769961764B3AA9B2FFCB6EF947B6887A226E8D7C93E00C5ED0C1834FF0D0C2E6DA6", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "0000000000000000000000000000000000000000000000000000000000000000123DDA8328AF9C23A94C1FEECFD123BA4FB73476F0D594DCB65C6425BD186051", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "00000000000000000000000000000000000000000000000000000000000000017615FBAF5AE28864013C099742DEADB4DBA87F11AC6754F93780D5A1837CF197", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "4A298DACAE57395A15D0795DDBFD1DCB564DA82B0F269BC70A74F8220429BA1D69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 0},
    {"FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC30", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E17776969E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
    {"778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117", "", "71535DB165ECD9FBBC046E5FFAEA61186BB6AD436732FCCC25291A55895464CF6069CE26BF03466228F19A3A62DB8A649F2D560FAC652827D1AF0574E427AB63", 1},
    {"778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117", "11", "08A20A0AFEF64124649232E0693C583AB1B9934AE63B4C3511F3AE1134C6A303EA3173BFEA6683BD101FA5AA5DBC1996FE7CACFC5A577D33EC14564CEC2BACBF", 1},
    {"778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117", "0102030405060708090A0B0C0D0E0F1011", "5130F39A4059B43BC7CAC09A19ECE52B5D8699D1A71E3C52DA9AFDB6B50AC370C4A482B77BF960F8681540E25B6771ECE1E5A37FD80E5A51897C5566A97EA5A5", 1},
    {"778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117", "99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999", "403B12B0D8555A344175EA7EC746566303321E5DBFA8BE6F091635163ECA79A8585ED3E3170807E7C03B720FC54C7B23897FCBA0E9D0B4A06894CFD249F22367", 1},
};

#define NVECS (sizeof(VECS) / sizeof(VECS[0]))

static void pk33(unsigned char *out, const unsigned char *sk) {
    secp256k1_pubkey pk;
    size_t len = 33;
    secp256k1_ec_pubkey_create(sctx, &pk, sk);
    secp256k1_ec_pubkey_serialize(sctx, out, &len, &pk, SECP256K1_EC_COMPRESSED);
}

static void pk65(unsigned char *out, const unsigned char *sk) {
    secp256k1_pubkey pk;
    size_t len = 65;
    secp256k1_ec_pubkey_create(sctx, &pk, sk);
    secp256k1_ec_pubkey_serialize(sctx, out, &len, &pk, SECP256K1_EC_UNCOMPRESSED);
}

static void gen_pkparse(unsigned char *r, unsigned i) {
    unsigned char sk[32], *b = r + 1;
    int k = (int)(i % 16);
    rand_seckey(sk);
    switch (k) {
        case 0: pk33(b, sk); r[0] = 33; break;
        case 1: pk65(b, sk); r[0] = 65; break;
        case 2: pk65(b, sk); b[0] = (unsigned char)(6 + (b[64] & 1)); r[0] = 65; break;
        case 3: pk65(b, sk); b[0] = (unsigned char)(7 - (b[64] & 1)); r[0] = 65; break;
        case 4: pk33(b, sk); b[0] = r8(); if (b[0] == 2 || b[0] == 3) b[0] ^= 0x80; r[0] = 33; break;
        case 5: b[0] = (unsigned char)(2 + (r8() & 1)); edge32(b + 1, (int)(i / 16)); r[0] = 33; break;
        case 6: b[0] = (unsigned char)(2 + (r8() & 1)); fillr(b + 1, 32); r[0] = 33; break;
        case 7: pk65(b, sk); b[33 + (r8() % 32)] ^= (unsigned char)(1 + r8() % 255); r[0] = 65; break;
        case 8: pk65(b, sk); edge32(b + 1 + 32 * (r8() & 1), (int)(i / 16)); r[0] = 65; break;
        case 9: pk65(b, sk); r[0] = (unsigned char)(r8() % 81); if (r[0] == 33 || r[0] == 65) r[0]++; break;
        case 10: pk65(b, sk); b[0] = (unsigned char)(2 + (r8() & 1)); r[0] = 65; break;
        case 11: pk33(b, sk); b[0] = (unsigned char)(4 + (r8() % 4)); r[0] = 33; break;
        case 12: pk65(b, sk); b[0] = (unsigned char)(4 + 2 * (r8() & 1)); edge32(b + 1, (int)(i / 16)); r[0] = 65; break;
        case 13: fillr(b, 65); b[0] = (unsigned char)(4 + (r8() % 4)); r[0] = 65; break;
        case 14: pk65(b, sk); b[0] = (unsigned char)(6 + (r8() & 1)); edge32(b + 33, (int)(i / 16)); r[0] = 65; break;
        default: fillr(b, 80); r[0] = (r8() & 1) ? 33 : 65; break;
    }
}

static void xonly32(unsigned char *out, const unsigned char *sk) {
    secp256k1_keypair kp;
    secp256k1_xonly_pubkey xo;
    secp256k1_keypair_create(sctx, &kp, sk);
    secp256k1_keypair_xonly_pub(sctx, &xo, NULL, &kp);
    secp256k1_xonly_pubkey_serialize(sctx, out, &xo);
}

static void gen_xparse(unsigned char *r, unsigned i) {
    unsigned char sk[32];
    switch (i % 4) {
        case 0: rand_seckey(sk); xonly32(r, sk); break;
        case 1: fillr(r, 32); break;
        case 2: edge32(r, (int)(i / 4)); break;
        default: rand_seckey(sk); xonly32(r, sk); r[r8() % 32] ^= (unsigned char)(1 << (r8() % 8)); break;
    }
}

static void sign_compact(unsigned char *out, unsigned char *msg, unsigned char *pub33) {
    unsigned char sk[32];
    secp256k1_ecdsa_signature sig;
    rand_seckey(sk);
    fillr(msg, 32);
    secp256k1_ecdsa_sign(sctx, &sig, msg, sk, NULL, NULL);
    secp256k1_ecdsa_signature_serialize_compact(sctx, out, &sig);
    if (pub33) pk33(pub33, sk);
}

static void negate_s(unsigned char *c64) {
    secp256k1_scalar s;
    secp256k1_scalar_set_b32(&s, c64 + 32, NULL);
    secp256k1_scalar_negate(&s, &s);
    secp256k1_scalar_get_b32(c64 + 32, &s);
}

static void gen_compact64(unsigned char *c, unsigned i) {
    unsigned char msg[32];
    switch (i % 8) {
        case 0: sign_compact(c, msg, NULL); break;
        case 1: sign_compact(c, msg, NULL); negate_s(c); break;
        case 2: fillr(c, 64); break;
        case 3: sign_compact(c, msg, NULL); edge32(c, (int)(i / 8)); break;
        case 4: sign_compact(c, msg, NULL); edge32(c + 32, (int)(i / 8)); break;
        case 5: edge32(c, (int)(i / 8)); edge32(c + 32, (int)(i / 8 + 5)); break;
        case 6: memset(c, 0xFF, 64); c[r8() % 64] = r8(); break;
        default: sign_compact(c, msg, NULL); c[32] |= 0x80; break;
    }
}

static void sigstruct(unsigned char *out, const unsigned char *c64) {
    secp256k1_ecdsa_signature sig;
    secp256k1_ecdsa_signature_parse_compact(secp256k1_context_static, &sig, c64);
    memcpy(out, sig.data, 64);
}

static void gen_norm(unsigned char *r, unsigned i) {
    unsigned char c[64];
    r[0] = (unsigned char)((i / 2) % 2 == 0);
    if (i % 16 == 15) {
        fillr(r + 1, 64);
        return;
    }
    gen_compact64(c, i / 2);
    sigstruct(r + 1, c);
}

static void pkstruct(unsigned char *out, const unsigned char *in, size_t len) {
    secp256k1_pubkey pk;
    secp256k1_ec_pubkey_parse(secp256k1_context_static, &pk, in, len);
    memcpy(out, pk.data, 64);
}

static int rn_case(unsigned char *c64, unsigned char *msg, unsigned char *pub33, int good) {
    unsigned char rb[32], xb[32];
    secp256k1_scalar r, s, m, sinv, u1, u2, u2inv, t;
    secp256k1_fe x;
    secp256k1_ge R, P;
    secp256k1_gej Rj, Pj;
    size_t len = 33;
    int tries;
    for (tries = 0; tries < 64; ++tries) {
        memset(rb, 0, 32);
        fillr(rb + 16, 16);
        rb[16 + tries % 16] ^= (unsigned char)(1 + tries);
        secp256k1_scalar_set_b32(&r, rb, NULL);
        memcpy(xb, rb, 32);
        {
            int k, c = 0;
            for (k = 31; k >= 0; --k) {
                int v = xb[k] + N_BE[k] + c;
                xb[k] = (unsigned char)(v & 0xFF);
                c = v >> 8;
            }
        }
        if (!secp256k1_fe_set_b32_limit(&x, xb)) continue;
        if (!secp256k1_ge_set_xo_var(&R, &x, (int)(r8() & 1))) continue;
        {
            unsigned char sb[32];
            fillr(sb, 32);
            secp256k1_scalar_set_b32(&s, sb, NULL);
        }
        if (secp256k1_scalar_is_zero(&s)) secp256k1_scalar_set_int(&s, 1);
        if (secp256k1_scalar_is_high(&s)) secp256k1_scalar_negate(&s, &s);
        fillr(msg, 32);
        secp256k1_scalar_set_b32(&m, msg, NULL);
        secp256k1_scalar_inverse_var(&sinv, &s);
        secp256k1_scalar_mul(&u1, &m, &sinv);
        secp256k1_scalar_mul(&u2, &r, &sinv);
        secp256k1_scalar_inverse_var(&u2inv, &u2);
        secp256k1_scalar_mul(&t, &u2inv, &u1);
        secp256k1_scalar_negate(&t, &t);
        secp256k1_gej_set_ge(&Rj, &R);
        secp256k1_ecmult(&Pj, &Rj, &u2inv, &t);
        if (secp256k1_gej_is_infinity(&Pj)) continue;
        secp256k1_ge_set_gej(&P, &Pj);
        {
            secp256k1_pubkey pk;
            secp256k1_pubkey_save(&pk, &P);
            secp256k1_ec_pubkey_serialize(sctx, pub33, &len, &pk, SECP256K1_EC_COMPRESSED);
        }
        if (!good) add_small_be(rb, 1);
        memcpy(c64, rb, 32);
        secp256k1_scalar_get_b32(c64 + 32, &s);
        return 1;
    }
    return 0;
}

static void gen_ecdsa(unsigned char *r, unsigned i) {
    unsigned char c[64], msg[32], pub[65], sk[32];
    int k = (int)(i % 12);
    sign_compact(c, msg, pub);
    switch (k) {
        case 0: case 1: break;
        case 2: negate_s(c); break;
        case 3: msg[r8() % 32] ^= (unsigned char)(1 << (r8() % 8)); break;
        case 4: rand_seckey(sk); pk33(pub, sk); break;
        case 5: edge32(c, (int)(i / 12)); break;
        case 6: edge32(c + 32, (int)(i / 12)); break;
        case 7: rn_case(c, msg, pub, 1); break;
        case 8: rn_case(c, msg, pub, 0); break;
        case 9: c[r8() % 64] ^= (unsigned char)(1 << (r8() % 8)); break;
        case 10: if ((i / 12) % 8 == 0) { memset(pub, 0, 33); } else { fillr(msg, 32); } break;
        default: fillr(c, 64); break;
    }
    sigstruct(r, c);
    memcpy(r + 64, msg, 32);
    pkstruct(r + 96, pub, 33);
}

static void xstruct(unsigned char *out, const unsigned char *x32) {
    secp256k1_xonly_pubkey xo;
    secp256k1_xonly_pubkey_parse(secp256k1_context_static, &xo, x32);
    memcpy(out, xo.data, 64);
}

static void gen_schnorr(unsigned char *r, unsigned i) {
    unsigned char sk[32], pk[32], sig[64], msg[256];
    size_t len;
    int k;
    if (i % 4 == 0) {
        const unsigned v = (i / 4) % NVECS;
        unhex(pk, VECS[v].pk);
        len = unhex(msg, VECS[v].msg);
        unhex(sig, VECS[v].sig);
    } else {
        secp256k1_keypair kp;
        secp256k1_xonly_pubkey xo;
        i /= 4;
        k = (int)(i % 10);
        len = (k == 9) ? (size_t)(rnd() % 257) : 32;
        if (k == 8) len = (size_t)(r8() % 4);
        rand_seckey(sk);
        fillr(msg, len);
        secp256k1_keypair_create(sctx, &kp, sk);
        secp256k1_keypair_xonly_pub(sctx, &xo, NULL, &kp);
        secp256k1_xonly_pubkey_serialize(sctx, pk, &xo);
        secp256k1_schnorrsig_sign_custom(sctx, sig, msg, len, &kp, NULL);
        switch (k) {
            case 0: case 1: case 8: case 9: break;
            case 2: sig[r8() % 64] ^= (unsigned char)(1 << (r8() % 8)); break;
            case 3: if (len) msg[r8() % len] ^= 1; break;
            case 4: rand_seckey(sk); xonly32(pk, sk); break;
            case 5: edge32(sig, (int)(i / 10)); break;
            case 6: edge32(sig + 32, (int)(i / 10)); break;
            default: fillr(sig, 64); break;
        }
    }
    memcpy(r, sig, 64);
    xstruct(r + 64, pk);
    r[128] = (unsigned char)(len & 0xFF);
    r[129] = (unsigned char)(len >> 8);
    memcpy(r + 130, msg, len);
}

static void gen_tweak(unsigned char *r, unsigned i) {
    unsigned char sk[32], ipk[32], tw[32], out32[32];
    int parity = 0, k = (int)(i % 12);
    int64_t par;
    secp256k1_xonly_pubkey xi, xo;
    secp256k1_pubkey outp;
    rand_seckey(sk);
    xonly32(ipk, sk);
    fillr(tw, 32);
    if (k == 5) edge32(tw, (int)(i / 12));
    if (k == 6) memset(tw, 0, 32);
    if (k == 7) {
        secp256k1_scalar t;
        secp256k1_pubkey tp;
        secp256k1_ge T;
        rand_seckey(tw);
        secp256k1_scalar_set_b32(&t, tw, NULL);
        if (!secp256k1_ec_pubkey_create(sctx, &tp, tw) || !secp256k1_pubkey_load(sctx, &T, &tp)) return;
        secp256k1_fe_normalize_var(&T.x);
        secp256k1_fe_normalize_var(&T.y);
        secp256k1_fe_get_b32(ipk, &T.x);
        if (!secp256k1_fe_is_odd(&T.y)) {
            secp256k1_scalar_negate(&t, &t);
            secp256k1_scalar_get_b32(tw, &t);
        }
    }
    secp256k1_xonly_pubkey_parse(secp256k1_context_static, &xi, ipk);
    if (secp256k1_xonly_pubkey_tweak_add(sctx, &outp, &xi, tw) &&
        secp256k1_xonly_pubkey_from_pubkey(sctx, &xo, &parity, &outp)) {
        secp256k1_xonly_pubkey_serialize(sctx, out32, &xo);
    } else {
        fillr(out32, 32);
    }
    par = parity;
    switch (k) {
        case 1: par = 1 - parity; break;
        case 2: par = (r8() & 1) ? 2 : -1; break;
        case 3: out32[r8() % 32] ^= (unsigned char)(1 << (r8() % 8)); break;
        case 4: fillr(out32, 32); break;
        case 8: memset(xi.data, 0, 64); break;
        case 9: par = (r8() & 1) ? (int64_t)rnd() : (int64_t)((uint64_t)r8() << 32) + parity; break;
        case 10: out32[31] ^= (unsigned char)(1 << (r8() % 8)); break;
        default: break;
    }
    memcpy(r, out32, 32);
    put64(r + 32, (uint64_t)par);
    memcpy(r + 40, xi.data, 64);
    memcpy(r + 104, tw, 32);
}

enum { T_PKPARSE, T_XPARSE, T_COMPACT, T_NORM, T_ECDSA, T_SCHNORR, T_TWEAK };

static const struct secp_sub top_subs[] = {
    {"pkparse", 81, 73}, {"xparse", 32, 73}, {"compact", 64, 73}, {"norm", 65, 74},
    {"ecdsa", 160, 9},   {"schnorr", 386, 9}, {"tweak", 136, 9}};

static int g_cal_top_flip_tweak_parity = 0;

static void top_init(void) {
    sctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    g_cal_top_flip_tweak_parity = secp_cal_eq("top_flip_tweak_parity");
}

static int top_gen(int sub, unsigned char *r) {
    unsigned i = sel();
    switch (sub) {
        case T_PKPARSE: gen_pkparse(r, i); break;
        case T_XPARSE: gen_xparse(r, i); break;
        case T_COMPACT: gen_compact64(r, i); break;
        case T_NORM: gen_norm(r, i); break;
        case T_ECDSA: gen_ecdsa(r, i); break;
        case T_SCHNORR: gen_schnorr(r, i); break;
        default: gen_tweak(r, i); break;
    }
    return 1;
}

static void top_run(int sub, const unsigned char *r, unsigned char *o) {
    int ret = 0;
    switch (sub) {
        case T_PKPARSE: {
            secp256k1_pubkey pk;
            ret = secp256k1_ec_pubkey_parse(secp256k1_context_static, &pk, r + 1, r[0]);
            memcpy(o + 9, pk.data, 64);
            break;
        }
        case T_XPARSE: {
            secp256k1_xonly_pubkey pk;
            ret = secp256k1_xonly_pubkey_parse(secp256k1_context_static, &pk, r);
            memcpy(o + 9, pk.data, 64);
            break;
        }
        case T_COMPACT: {
            secp256k1_ecdsa_signature sig;
            ret = secp256k1_ecdsa_signature_parse_compact(secp256k1_context_static, &sig, r);
            memcpy(o + 9, sig.data, 64);
            break;
        }
        case T_NORM: {
            secp256k1_ecdsa_signature in, out;
            memcpy(in.data, r + 1, 64);
            memset(out.data, 0, 64);
            ret = secp256k1_ecdsa_signature_normalize(secp256k1_context_static, r[0] ? &out : NULL, &in);
            o[9] = r[0] ? 1 : 0;
            memcpy(o + 10, out.data, 64);
            break;
        }
        case T_ECDSA: {
            secp256k1_ecdsa_signature sig;
            secp256k1_pubkey pk;
            memcpy(sig.data, r, 64);
            memcpy(pk.data, r + 96, 64);
            ret = secp256k1_ecdsa_verify(secp256k1_context_static, &sig, r + 64, &pk);
            break;
        }
        case T_SCHNORR: {
            secp256k1_xonly_pubkey pk;
            size_t len = (size_t)r[128] + 256 * (size_t)r[129];
            memcpy(pk.data, r + 64, 64);
            ret = secp256k1_schnorrsig_verify(secp256k1_context_static, r, r + 130, len, &pk);
            break;
        }
        default: {
            secp256k1_xonly_pubkey pk;
            memcpy(pk.data, r + 40, 64);
            int parity = (int)(int64_t)get64(r + 32);
            if (g_cal_top_flip_tweak_parity) parity ^= 1;
            ret = secp256k1_xonly_pubkey_tweak_add_check(secp256k1_context_static, r, parity, &pk,
                                                         r + 104);
            break;
        }
    }
    o[0] = 1;
    put64(o + 1, (uint64_t)(int64_t)ret);
}

SECP_AREA_DEFINE(top, top_subs, top_init, top_gen, top_run)
