#include <consensus/consensus.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <merkleblock.h>
#include <primitives/block.h>
#include <primitives/transaction_identifier.h>
#include <serialize.h>
#include <streams.h>
#include <uint256.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ios>
#include <span>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_merkleblock_MerkleBlock_Ffi(uint8_t builtin);
lean_object* lean_merkleblock_pmt_build_extract(lean_object* rec);
lean_object* lean_merkleblock_pmt_wire(lean_object* rec);
lean_object* lean_merkleblock_merkleblock_wire(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

static constexpr uint32_t kMaxPmtTxs = MAX_BLOCK_WEIGHT / MIN_TRANSACTION_WEIGHT;

int g_forced_mode = -1;
bool g_cal_pmt_invert_match = false;
bool g_cal_msb_bitpack = false;
bool g_cal_mb_drop_nonce = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_merkleblock_MerkleBlock_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"pmt_build_extract", "pmt_wire", "merkleblock_wire"});
        g_cal_pmt_invert_match = lean_fuzz::cal_eq("pmt_invert_match");
        g_cal_msb_bitpack = lean_fuzz::cal_eq("msb_bitpack");
        g_cal_mb_drop_nonce = lean_fuzz::cal_eq("mb_drop_nonce");
    });
}

struct Wr : lean_fuzz::Wr {
    void lenStream(const DataStream& ds)
    {
        lenBytes(reinterpret_cast<const uint8_t*>(ds.data()), ds.size());
    }
    void hashes(const std::vector<uint256>& hs)
    {
        u32(static_cast<uint32_t>(hs.size()));
        for (const auto& h : hs) raw(h.begin(), 32);
    }
    void txids(const std::vector<Txid>& ts)
    {
        u32(static_cast<uint32_t>(ts.size()));
        for (const auto& t : ts) raw(t.ToUint256().begin(), 32);
    }
    void bools(const std::vector<bool>& bs)
    {
        u32(static_cast<uint32_t>(bs.size()));
        for (bool x : bs) bl(x);
    }
    void u32s(const std::vector<unsigned int>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (unsigned int x : xs) u32(static_cast<uint32_t>(x));
    }
};

Bytes ds_to_bytes(const DataStream& ds)
{
    const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
    return Bytes(p, p + ds.size());
}

struct InspectPMT : public CPartialMerkleTree {
    using CPartialMerkleTree::CPartialMerkleTree;
    explicit InspectPMT(const CPartialMerkleTree& p) : CPartialMerkleTree(p) {}

    unsigned int raw_nTransactions() const { return nTransactions; }
    const std::vector<uint256>& raw_vHash() const { return vHash; }
    const std::vector<bool>& raw_vBits() const { return vBits; }
    bool raw_fBad() const { return fBad; }
};

uint256 make_hash(uint32_t tag)
{
    uint256 h;
    for (size_t i = 0; i < 32; ++i) {
        h.begin()[i] = static_cast<uint8_t>((tag * 37U + i * 13U + 1U) & 0xffU);
    }
    return h;
}

Txid make_txid(uint32_t tag)
{
    return Txid::FromUint256(make_hash(tag));
}

Bytes encode_pmt_wire(uint32_t nTx, const std::vector<uint256>& hashes, const Bytes& bitBytes)
{
    DataStream ds;
    ds << nTx << hashes << bitBytes;
    return ds_to_bytes(ds);
}

void write_core_extract(Wr& core, InspectPMT& pmt)
{
    std::vector<Txid> matched{Txid::FromUint256(uint256::ONE)};
    std::vector<unsigned int> indices;
    uint256 root = pmt.ExtractMatches(matched, indices);
    core.raw(root.begin(), 32);
    core.bl(pmt.raw_fBad());
    core.txids(matched);
    core.u32s(indices);
}

void check_pmt_build_extract(const std::vector<Txid>& txids, const std::vector<bool>& vMatch)
{
    if (txids.empty() || txids.size() != vMatch.size()) return;

    Wr rec;
    rec.u32(static_cast<uint32_t>(txids.size()));
    for (const auto& t : txids) rec.raw(t.ToUint256().begin(), 32);
    for (bool b : vMatch) rec.bl(b);

    std::vector<bool> coreMatch = vMatch;
    if (g_cal_pmt_invert_match && txids.size() > 1) coreMatch[0] = !coreMatch[0];
    CPartialMerkleTree built(txids, coreMatch);
    InspectPMT pmt(built);
    DataStream ds;
    ds << pmt;

    Wr core;
    core.u32(pmt.GetNumTransactions());
    core.hashes(pmt.raw_vHash());
    core.bools(pmt.raw_vBits());
    core.lenStream(ds);
    write_core_extract(core, pmt);

    check_eq("pmt_build_extract", core.b, call(lean_merkleblock_pmt_build_extract, rec));
}

void run_pmt_build_extract_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    check_pmt_build_extract({Txid::FromUint256(uint256::ZERO)}, {true});
    check_pmt_build_extract({Txid::FromUint256(uint256::ZERO)}, {false});

    static const size_t kCounts[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 32, 33};
    for (size_t cnt : kCounts) {
        std::vector<Txid> txids;
        txids.reserve(cnt);
        for (size_t i = 0; i < cnt; ++i) txids.push_back(make_txid(static_cast<uint32_t>(cnt * 100 + i + 1)));

        check_pmt_build_extract(txids, std::vector<bool>(cnt, false));
        check_pmt_build_extract(txids, std::vector<bool>(cnt, true));
        std::vector<bool> alt0(cnt, false), alt1(cnt, false);
        for (size_t i = 0; i < cnt; ++i) {
            alt0[i] = (i % 2 == 0);
            alt1[i] = (i % 2 == 1);
        }
        check_pmt_build_extract(txids, alt0);
        check_pmt_build_extract(txids, alt1);

        if (cnt <= 9) {
            for (size_t idx = 0; idx < cnt; ++idx) {
                std::vector<bool> m(cnt, false);
                m[idx] = true;
                check_pmt_build_extract(txids, m);
            }
        } else {
            for (size_t idx : {size_t{0}, cnt / 2, cnt - 1}) {
                std::vector<bool> m(cnt, false);
                m[idx] = true;
                check_pmt_build_extract(txids, m);
            }
        }
    }

    Txid a = make_txid(11), b = make_txid(22), c = make_txid(33), d = make_txid(44);
    check_pmt_build_extract({a, a}, {true, false});
    check_pmt_build_extract({a, a}, {false, true});
    check_pmt_build_extract({a, a}, {true, true});
    check_pmt_build_extract({a, a}, {false, false});
    check_pmt_build_extract({a, b, a, b}, {true, false, false, false});
    check_pmt_build_extract({a, b, a, b}, {true, true, true, true});
    check_pmt_build_extract({a, b, a, b}, {false, false, false, false});
    check_pmt_build_extract({a, b, c, d, c, d}, {true, false, false, false, false, false});
    check_pmt_build_extract({a, b, c, d, c, d}, {false, false, false, false, true, false});
    check_pmt_build_extract({a, b, c, d, d, d}, {false, false, false, false, true, true});
    check_pmt_build_extract({a, b, b}, {true, true, true});
    check_pmt_build_extract({a, a, b}, {true, false, false});
    check_pmt_build_extract({a, a, b}, {false, false, true});
}

void fuzz_pmt_build_extract(FuzzIn& in)
{
    if (!g_cal_pmt_invert_match) run_pmt_build_extract_boundaries_once();

    size_t cnt;
    uint8_t sz_kind = in.u8() % 4;
    if (sz_kind == 0) {
        cnt = 1 + (in.u8() % 8);
    } else if (sz_kind == 1) {
        cnt = 1 + (in.u8() % 32);
    } else if (sz_kind == 2) {
        cnt = 1 + (in.u8() % 64);
    } else {
        cnt = 1 + (in.u8() % 128);
    }

    bool allow_dup = (in.u8() % 5 == 0);
    std::vector<Txid> txids;
    txids.reserve(cnt);
    for (size_t i = 0; i < cnt; ++i) {
        if (allow_dup && !txids.empty() && (in.u8() % 3 == 0)) {
            txids.push_back(txids[in.u8() % txids.size()]);
        } else {
            uint256 h;
            for (size_t k = 0; k < 32; ++k) h.begin()[k] = in.u8();
            txids.push_back(Txid::FromUint256(h));
        }
    }

    std::vector<bool> vMatch(cnt);
    uint8_t match_mode = in.u8() % 5;
    if (match_mode == 0) {
        std::fill(vMatch.begin(), vMatch.end(), false);
    } else if (match_mode == 1) {
        std::fill(vMatch.begin(), vMatch.end(), true);
    } else if (match_mode == 2) {
        std::fill(vMatch.begin(), vMatch.end(), false);
        vMatch[in.u8() % cnt] = true;
    } else {
        for (size_t i = 0; i < cnt; ++i) vMatch[i] = in.bit();
    }

    check_pmt_build_extract(txids, vMatch);
}

void check_pmt_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(0);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        InspectPMT pmt;
        ds >> pmt;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.u32(pmt.GetNumTransactions());
        core.hashes(pmt.raw_vHash());
        core.bools(pmt.raw_vBits());
        DataStream out;
        out << pmt;
        core.lenStream(out);
        write_core_extract(core, pmt);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("pmt_wire", core.b, call(lean_merkleblock_pmt_wire, rec));
}

void check_bits_bytes(const std::vector<bool>& bits, const Bytes& rawBytes)
{
    Wr rec;
    rec.u8(1);
    rec.bools(bits);
    rec.lenBytes(rawBytes);

    std::vector<unsigned char> packed = BitsToBytes(bits);
    Bytes coreRaw = rawBytes;
    if (g_cal_msb_bitpack) {
        for (uint8_t& byte : coreRaw) {
            uint8_t rev = 0;
            for (int b = 0; b < 8; ++b) {
                if ((byte >> b) & 1U) rev |= static_cast<uint8_t>(1U << (7 - b));
            }
            byte = rev;
        }
    }
    std::vector<bool> unpacked = BytesToBits(coreRaw);

    Wr core;
    core.lenBytes(packed.data(), packed.size());
    core.bools(unpacked);

    check_eq("bits_bytes", core.b, call(lean_merkleblock_pmt_wire, rec));
}

void run_pmt_wire_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    static const size_t kBitLens[] = {0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 24, 25};
    for (size_t len : kBitLens) {
        check_bits_bytes(std::vector<bool>(len, false), {});
        check_bits_bytes(std::vector<bool>(len, true), {0x00});
        std::vector<bool> alt(len);
        for (size_t i = 0; i < len; ++i) alt[i] = (i % 2 == 1);
        check_bits_bytes(alt, {0xff});
        for (size_t pos = 0; pos < len; ++pos) {
            std::vector<bool> single(len, false);
            single[pos] = true;
            check_bits_bytes(single, {static_cast<uint8_t>(1U << (pos % 8))});
        }
    }
    for (uint32_t b = 0; b < 8; ++b) {
        check_bits_bytes({}, {static_cast<uint8_t>(1U << b)});
    }
    check_bits_bytes({}, {0x00, 0xaa, 0x55, 0xff, 0x01, 0x80});

    const uint256 h1 = make_hash(1);
    const uint256 h2 = make_hash(2);
    const uint256 h3 = make_hash(3);
    const uint256 h4 = make_hash(4);

    check_pmt_wire({});
    check_pmt_wire({0x01, 0x00, 0x00});
    check_pmt_wire({0x01, 0x00, 0x00, 0x00});
    check_pmt_wire({0x01, 0x00, 0x00, 0x00, 0xfd, 0x01, 0x00});
    check_pmt_wire({0x01, 0x00, 0x00, 0x00, 0xfe, 0x01, 0x00, 0x00, 0x02});
    check_pmt_wire({0x01, 0x00, 0x00, 0x00, 0x00, 0xfd, 0x01, 0x00});
    check_pmt_wire({0x01, 0x00, 0x00, 0x00, 0x00, 0xfe, 0x01, 0x00, 0x00, 0x02});

    check_pmt_wire(encode_pmt_wire(0, {}, {}));
    check_pmt_wire(encode_pmt_wire(0, {h1}, {0x01}));

    check_pmt_wire(encode_pmt_wire(1, {h1}, {0x01}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {0x00}));
    check_pmt_wire(encode_pmt_wire(1, {uint256::ZERO}, {0x01}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {0xfe}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {0xff}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {0x81}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {0x02}));
    check_pmt_wire(encode_pmt_wire(1, {h1, h2}, {0x01}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {0x01, 0x00}));
    check_pmt_wire(encode_pmt_wire(1, {h1}, {0x01, 0xff}));
    check_pmt_wire(encode_pmt_wire(1, {}, {0x01}));
    check_pmt_wire(encode_pmt_wire(1, {}, {0x00}));

    std::vector<uint256> eight_hashes, nine_hashes;
    for (uint32_t i = 0; i < 8; ++i) eight_hashes.push_back(make_hash(100 + i));
    nine_hashes = eight_hashes;
    nine_hashes.push_back(make_hash(108));
    check_pmt_wire(encode_pmt_wire(9, nine_hashes, {0xff}));
    check_pmt_wire(encode_pmt_wire(8, eight_hashes, {0xff}));

    check_pmt_wire(encode_pmt_wire(kMaxPmtTxs, {h1}, {0x00}));
    check_pmt_wire(encode_pmt_wire(kMaxPmtTxs + 1, {h1}, {0x00}));
    check_pmt_wire(encode_pmt_wire(0xffffffffU, {h1}, {0x00}));

    check_pmt_wire(encode_pmt_wire(2, {h1, h1}, {0x07}));
    check_pmt_wire(encode_pmt_wire(2, {h1, h1}, {0x01}));
    check_pmt_wire(encode_pmt_wire(2, {h1, h2}, {0x07}));
    check_pmt_wire(encode_pmt_wire(4, {h1, h1}, {0x01}));
    check_pmt_wire(encode_pmt_wire(4, {h1, h2}, {0x01}));
    check_pmt_wire(encode_pmt_wire(6, {h1, h2, h3, h4, h4, h4}, {0xff, 0x07}));
    check_pmt_wire(encode_pmt_wire(2, {h1, h2}, {0x00}));
    check_pmt_wire(encode_pmt_wire(8, eight_hashes, {0xff}));
    check_pmt_wire(encode_pmt_wire(2, {h1}, {0x07}));

    static const size_t kCounts[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17};
    for (size_t cnt : kCounts) {
        std::vector<Txid> txids;
        std::vector<bool> vMatch(cnt, false);
        for (size_t i = 0; i < cnt; ++i) {
            txids.push_back(make_txid(static_cast<uint32_t>(cnt * 50 + i + 1)));
            vMatch[i] = (i == 0 || i == cnt - 1 || i % 3 == 0);
        }
        CPartialMerkleTree pmt(txids, vMatch);
        DataStream ds;
        ds << pmt;
        Bytes w = ds_to_bytes(ds);
        check_pmt_wire(w);

        Bytes w_tail = w;
        w_tail.push_back(0xde);
        w_tail.push_back(0xad);
        check_pmt_wire(w_tail);

        Bytes w_trunc = w;
        w_trunc.pop_back();
        check_pmt_wire(w_trunc);

        InspectPMT ipmt(pmt);
        size_t rem = ipmt.raw_vBits().size() % 8;
        if (rem != 0 && !w.empty()) {
            Bytes w_pad = w;
            w_pad.back() |= static_cast<uint8_t>(0xffU << rem);
            check_pmt_wire(w_pad);
        }

        Bytes bitBytes = BitsToBytes(ipmt.raw_vBits());
        bitBytes.push_back(0x00);
        check_pmt_wire(encode_pmt_wire(static_cast<uint32_t>(cnt), ipmt.raw_vHash(), bitBytes));

        std::vector<uint256> extraHashes = ipmt.raw_vHash();
        extraHashes.push_back(make_hash(999));
        check_pmt_wire(encode_pmt_wire(static_cast<uint32_t>(cnt), extraHashes, BitsToBytes(ipmt.raw_vBits())));
    }
}

void fuzz_pmt_wire(FuzzIn& in)
{
    if (!g_cal_msb_bitpack) run_pmt_wire_boundaries_once();

    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        size_t cnt = 1 + (in.u8() % 24);
        std::vector<Txid> txids;
        std::vector<bool> vMatch(cnt);
        txids.reserve(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            uint256 h;
            for (size_t k = 0; k < 32; ++k) h.begin()[k] = in.u8();
            txids.push_back(Txid::FromUint256(h));
            vMatch[i] = in.bit();
        }
        CPartialMerkleTree pmt(txids, vMatch);
        DataStream ds;
        ds << pmt;
        Bytes w = ds_to_bytes(ds);

        uint8_t mut = in.u8() % 5;
        if (mut == 1 && !w.empty()) {
            w[in.u16() % w.size()] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
        } else if (mut == 2 && !w.empty()) {
            w.resize(in.u16() % w.size());
        } else if (mut == 3) {
            Bytes tail = in.exact(in.u8() % 8);
            w.insert(w.end(), tail.begin(), tail.end());
        } else if (mut == 4 && !w.empty()) {
            w.back() ^= in.u8();
        }
        check_pmt_wire(w);
    } else if (kind == 1) {
        uint32_t nTx;
        uint8_t ntx_kind = in.u8() % 5;
        if (ntx_kind == 0) nTx = 0;
        else if (ntx_kind == 1) nTx = kMaxPmtTxs + (in.u8() % 3) - 1;
        else if (ntx_kind == 2) nTx = in.u32();
        else nTx = 1 + (in.u8() % 16);

        size_t nHash = in.u8() % 12;
        std::vector<uint256> hashes;
        hashes.reserve(nHash);
        for (size_t i = 0; i < nHash; ++i) {
            if (!hashes.empty() && (in.u8() % 4 == 0)) {
                hashes.push_back(hashes[in.u8() % hashes.size()]);
            } else {
                uint256 h;
                for (size_t k = 0; k < 32; ++k) h.begin()[k] = in.u8();
                hashes.push_back(h);
            }
        }
        Bytes bitBytes = in.exact(in.u8() % 8);
        check_pmt_wire(encode_pmt_wire(nTx, hashes, bitBytes));
    } else if (kind == 2) {
        size_t nBits = in.u8() % 40;
        std::vector<bool> bits(nBits);
        for (size_t i = 0; i < nBits; ++i) bits[i] = in.bit();
        Bytes rawBytes = in.exact(in.u8() % 16);
        check_bits_bytes(bits, rawBytes);
    } else {
        check_pmt_wire(in.rest_capped(1024));
    }
}

void check_merkleblock_wire(const Bytes& wire)
{
    Wr rec;
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CMerkleBlock mb;
        ds >> mb;
        if (g_cal_mb_drop_nonce) mb.header.nNonce ^= 1U;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        DataStream out;
        out << mb;
        core.lenStream(out);
        core.u32(static_cast<uint32_t>(mb.header.nVersion));
        core.raw(mb.header.hashPrevBlock.begin(), 32);
        core.raw(mb.header.hashMerkleRoot.begin(), 32);
        core.u32(mb.header.nTime);
        core.u32(mb.header.nBits);
        core.u32(mb.header.nNonce);
        InspectPMT pmt(mb.txn);
        core.u32(pmt.GetNumTransactions());
        write_core_extract(core, pmt);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("merkleblock_wire", core.b, call(lean_merkleblock_merkleblock_wire, rec));
}

Bytes make_header_bytes(int32_t version, const uint256& prev, const uint256& root,
                        uint32_t nTime, uint32_t nBits, uint32_t nNonce)
{
    CBlockHeader hdr;
    hdr.nVersion = version;
    hdr.hashPrevBlock = prev;
    hdr.hashMerkleRoot = root;
    hdr.nTime = nTime;
    hdr.nBits = nBits;
    hdr.nNonce = nNonce;
    DataStream ds;
    ds << hdr;
    return ds_to_bytes(ds);
}

void run_merkleblock_wire_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    check_merkleblock_wire({});
    check_merkleblock_wire(Bytes(79, 0x11));
    check_merkleblock_wire(Bytes(80, 0x22));

    static const size_t kCounts[] = {1, 2, 3, 5, 8};
    static const int32_t kVersions[] = {1, 0x20000000, -1, 0, static_cast<int32_t>(0x80000000U)};
    for (size_t idx = 0; idx < 5; ++idx) {
        size_t cnt = kCounts[idx];
        std::vector<Txid> txids;
        std::vector<bool> vMatch(cnt, false);
        for (size_t i = 0; i < cnt; ++i) {
            txids.push_back(make_txid(static_cast<uint32_t>(300 + idx * 20 + i)));
            vMatch[i] = (i % 2 == 0);
        }
        CMerkleBlock mb;
        mb.txn = CPartialMerkleTree(txids, vMatch);
        std::vector<Txid> matched;
        std::vector<unsigned int> indices;
        uint256 root = mb.txn.ExtractMatches(matched, indices);
        mb.header.nVersion = kVersions[idx];
        mb.header.hashPrevBlock = make_hash(static_cast<uint32_t>(500 + idx));
        mb.header.hashMerkleRoot = root;
        mb.header.nTime = 1700000000U + static_cast<uint32_t>(idx);
        mb.header.nBits = 0x1d00ffffU;
        mb.header.nNonce = 42U + static_cast<uint32_t>(idx);

        DataStream ds;
        ds << mb;
        Bytes w = ds_to_bytes(ds);
        check_merkleblock_wire(w);

        Bytes w_tail = w;
        w_tail.push_back(0xaa);
        w_tail.push_back(0xbb);
        w_tail.push_back(0xcc);
        check_merkleblock_wire(w_tail);

        Bytes w_trunc = w;
        w_trunc.pop_back();
        check_merkleblock_wire(w_trunc);
    }

    Bytes hdr = make_header_bytes(0x20000000, make_hash(701), make_hash(702), 1700000100U, 0x1d00ffffU, 99U);
    auto with_pmt = [&](const Bytes& pmt_wire) {
        Bytes w = hdr;
        w.insert(w.end(), pmt_wire.begin(), pmt_wire.end());
        check_merkleblock_wire(w);
    };
    with_pmt(encode_pmt_wire(0, {}, {}));
    with_pmt(encode_pmt_wire(kMaxPmtTxs, {make_hash(702)}, {0x00}));
    with_pmt(encode_pmt_wire(kMaxPmtTxs + 1, {make_hash(702)}, {0x00}));
    with_pmt(encode_pmt_wire(2, {make_hash(703), make_hash(703)}, {0x07}));
    with_pmt(encode_pmt_wire(1, {make_hash(702)}, {0xff}));
    with_pmt({0x01, 0x00, 0x00, 0x00, 0xfd, 0x01, 0x00});
}

void fuzz_merkleblock_wire(FuzzIn& in)
{
    if (!g_cal_mb_drop_nonce) run_merkleblock_wire_boundaries_once();

    uint8_t kind = in.u8() % 3;
    if (kind == 0) {
        size_t cnt = 1 + (in.u8() % 16);
        std::vector<Txid> txids;
        std::vector<bool> vMatch(cnt);
        txids.reserve(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            uint256 h;
            for (size_t k = 0; k < 32; ++k) h.begin()[k] = in.u8();
            txids.push_back(Txid::FromUint256(h));
            vMatch[i] = in.bit();
        }
        CMerkleBlock mb;
        mb.txn = CPartialMerkleTree(txids, vMatch);
        mb.header.nVersion = static_cast<int32_t>(in.u32());
        for (size_t k = 0; k < 32; ++k) mb.header.hashPrevBlock.begin()[k] = in.u8();
        for (size_t k = 0; k < 32; ++k) mb.header.hashMerkleRoot.begin()[k] = in.u8();
        mb.header.nTime = in.u32();
        mb.header.nBits = in.u32();
        mb.header.nNonce = in.u32();

        DataStream ds;
        ds << mb;
        Bytes w = ds_to_bytes(ds);
        uint8_t mut = in.u8() % 4;
        if (mut == 1 && !w.empty()) {
            w[in.u16() % w.size()] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
        } else if (mut == 2 && !w.empty()) {
            w.resize(in.u16() % w.size());
        } else if (mut == 3) {
            Bytes tail = in.exact(in.u8() % 8);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_merkleblock_wire(w);
    } else if (kind == 1) {
        Bytes w = in.exact(80);
        Bytes pmt = in.rest_capped(512);
        w.insert(w.end(), pmt.begin(), pmt.end());
        check_merkleblock_wire(w);
    } else {
        check_merkleblock_wire(in.rest_capped(1024));
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 3);
    switch (mode) {
    case 0: fuzz_pmt_build_extract(in); break;
    case 1: fuzz_pmt_wire(in); break;
    case 2: fuzz_merkleblock_wire(in); break;
    }
    return 0;
}
