#include "area.h"

#define SHA_MAXLEN 5000
#define SHA_MAXCH 1500
#define SHA_REC (24 + 2 * SHA_MAXCH + SHA_MAXLEN)

static const struct secp_sub sha256_secp_subs[] = {{"hash", SHA_REC, 64}};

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

static size_t pick(size_t m) { return (size_t)fin_u8(secp_f) % m; }

static size_t u16r(void) {
    size_t lo = fin_u8(secp_f);
    return lo | ((size_t)fin_u8(secp_f) << 8);
}

static void fill(unsigned char *msg, size_t n, int pat) {
    size_t i;
    for (i = 0; i < n; ++i) {
        if (pat == 0) msg[i] = 0;
        else if (pat == 1) msg[i] = 0xff;
        else if (pat == 2) msg[i] = (unsigned char)i;
        else msg[i] = fin_u8(secp_f);
    }
}

static size_t split(size_t *ch, size_t rest, int how) {
    size_t nch = 0;
    if (how == 0) {
        ch[nch++] = rest;
    } else if (how == 1) {
        while (rest) { ch[nch++] = 1; rest--; }
    } else if (how == 2) {
        while (rest) {
            size_t c = pick(70);
            if (c > rest) c = rest;
            ch[nch++] = c;
            rest -= c;
            if (nch + 2 >= SHA_MAXCH) { ch[nch++] = rest; rest = 0; }
        }
        ch[nch++] = 0;
    } else {
        while (rest) {
            size_t c = pick(200);
            if (pick(4) == 0) c = 64 - pick(3);
            if (c > rest) c = rest;
            ch[nch++] = c;
            rest -= c;
            if (pick(8) == 0 && nch + 2 < SHA_MAXCH) ch[nch++] = 0;
            if (nch + 2 >= SHA_MAXCH) { ch[nch++] = rest; rest = 0; }
        }
    }
    return nch;
}

static void sha256_secp_init(void) {}

static int sha256_secp_gen(int sub, unsigned char *r) {
    static const size_t lens[] = {0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 1000};
    static size_t ch[SHA_MAXCH];
    size_t msglen, kb, nch, i;
    int pat, how;
    (void)sub;
    if (fin_u8(secp_f) & 1) {
        msglen = lens[pick(11)];
        kb = pick(3);
        pat = (int)pick(4);
        how = (int)pick(4);
    } else {
        msglen = u16r() % 1100;
        if (pick(4) == 0) msglen = u16r() % 130;
        if (pick(64) == 0) msglen = u16r() % SHA_MAXLEN;
        kb = pick(3);
        pat = 3;
        how = 2 + (int)pick(2);
    }
    if (64 * kb > msglen) kb = 0;
    fill(r + 24 + 2 * SHA_MAXCH, msglen, pat);
    nch = split(ch, msglen - 64 * kb, how);
    put64(r, msglen);
    put64(r + 8, kb);
    put64(r + 16, nch);
    for (i = 0; i < nch; ++i) {
        r[24 + 2 * i] = (unsigned char)ch[i];
        r[25 + 2 * i] = (unsigned char)(ch[i] >> 8);
    }
    return 1;
}

static void sha256_secp_run(int sub, const unsigned char *r, unsigned char *o) {
    const unsigned char *msg = r + 24 + 2 * SHA_MAXCH;
    size_t kblocks = (size_t)get64(r + 8), nch = (size_t)get64(r + 16), i, off = 64 * kblocks;
    secp256k1_hash_ctx ctx;
    secp256k1_sha256 sha;
    (void)sub;
    secp256k1_hash_ctx_init(&ctx);
    if (kblocks) {
        secp256k1_sha256 pre;
        uint32_t state[8];
        secp256k1_sha256_initialize(&pre);
        secp256k1_sha256_write(&ctx, &pre, msg, 64 * kblocks);
        memcpy(state, pre.s, sizeof(state));
        secp256k1_sha256_initialize_midstate(&sha, 64 * kblocks, state);
    } else {
        secp256k1_sha256_initialize(&sha);
    }
    for (i = 0; i < nch; ++i) {
        size_t c = (size_t)r[24 + 2 * i] | ((size_t)r[25 + 2 * i] << 8);
        secp256k1_sha256_write(&ctx, &sha, msg + off, c);
        off += c;
    }
    secp256k1_sha256_finalize(&ctx, &sha, o);
    memcpy(o + 32, o, 32);
}

SECP_AREA_DEFINE(sha256_secp, sha256_secp_subs, sha256_secp_init, sha256_secp_gen, sha256_secp_run)
