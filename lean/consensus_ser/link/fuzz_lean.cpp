#include <consensus/consensus.h>
#include <consensus/validation.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <uint256.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ios>
#include <limits>
#include <span>
#include <string>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_consensus__ser_ConsensusSer_Ffi(uint8_t builtin);
lean_object* lean_consensus_ser_compact_size(lean_object* rec);
lean_object* lean_consensus_ser_varint(lean_object* rec);
lean_object* lean_consensus_ser_tx_ser(lean_object* rec);
lean_object* lean_consensus_ser_block_ser(lean_object* rec);
lean_object* lean_consensus_ser_weight(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_no_range_check = false;
bool g_cal_varint_wrong_mode = false;
bool g_cal_tx_no_reject_empty = false;
bool g_cal_block_force_nowit = false;
bool g_cal_weight_no_scale = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_consensus__ser_ConsensusSer_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"compact_size", "varint", "tx_ser", "block_ser", "weight"});
        g_cal_no_range_check = lean_fuzz::cal_eq("no_range_check");
        g_cal_varint_wrong_mode = lean_fuzz::cal_eq("varint_wrong_mode");
        g_cal_tx_no_reject_empty = lean_fuzz::cal_eq("tx_no_reject_empty");
        g_cal_block_force_nowit = lean_fuzz::cal_eq("block_force_nowit");
        g_cal_weight_no_scale = lean_fuzz::cal_eq("weight_no_scale");
    });
}

struct Wr : lean_fuzz::Wr {
    void lenStream(const DataStream& ds)
    {
        lenBytes(reinterpret_cast<const uint8_t*>(ds.data()), ds.size());
    }
    void script(const CScript& s) { lenBytes(s.data(), s.size()); }
    void hash32(const uint256& h) { raw(h.begin(), 32); }
};

void write_tx(Wr& w, const CMutableTransaction& tx)
{
    w.u32(tx.version);
    w.u32(tx.nLockTime);
    w.u32(static_cast<uint32_t>(tx.vin.size()));
    for (const auto& inp : tx.vin) {
        w.hash32(inp.prevout.hash.ToUint256());
        w.u32(inp.prevout.n);
        w.script(inp.scriptSig);
        w.u32(inp.nSequence);
        auto stack = inp.scriptWitness.ToVectors();
        w.u32(static_cast<uint32_t>(stack.size()));
        for (const auto& item : stack) {
            w.lenBytes(item.data(), item.size());
        }
    }
    w.u32(static_cast<uint32_t>(tx.vout.size()));
    for (const auto& out : tx.vout) {
        w.i64(out.nValue);
        w.script(out.scriptPubKey);
    }
}

void write_block_header(Wr& w, const CBlockHeader& hdr)
{
    w.i32(hdr.nVersion);
    w.hash32(hdr.hashPrevBlock);
    w.hash32(hdr.hashMerkleRoot);
    w.u32(hdr.nTime);
    w.u32(hdr.nBits);
    w.u32(hdr.nNonce);
}

void write_block(Wr& w, const CBlock& blk)
{
    write_block_header(w, blk);
    w.u32(static_cast<uint32_t>(blk.vtx.size()));
    for (const auto& txref : blk.vtx) {
        CMutableTransaction mtx(*txref);
        write_tx(w, mtx);
    }
}

Bytes ds_to_bytes(const DataStream& ds)
{
    const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
    return Bytes(p, p + ds.size());
}

uint64_t fuzz_u64_interesting(FuzzIn& in)
{
    switch (in.u8() % 20) {
    case 0: return 0;
    case 1: return 1;
    case 2: return 127;
    case 3: return 128;
    case 4: return 252;
    case 5: return 253;
    case 6: return 254;
    case 7: return 255;
    case 8: return 16383;
    case 9: return 16384;
    case 10: return 16511;
    case 11: return 0xffffULL;
    case 12: return 0x10000ULL;
    case 13: return MAX_SIZE - 1;
    case 14: return MAX_SIZE;
    case 15: return MAX_SIZE + 1;
    case 16: return 0xffffffffULL;
    case 17: return 0x100000000ULL;
    case 18: return 0x7fffffffffffffffULL;
    default: return (in.u8() & 1) ? std::numeric_limits<uint64_t>::max() : in.u64();
    }
}

CMutableTransaction fuzz_tx(FuzzIn& in, size_t max_in = 5, size_t max_out = 5)
{
    CMutableTransaction mtx;
    mtx.version = in.u32();
    mtx.nLockTime = in.u32();
    uint8_t nVin = static_cast<uint8_t>(in.u8() % (max_in + 1));
    uint8_t nVout = static_cast<uint8_t>(in.u8() % (max_out + 1));
    bool allow_wit = in.bit();
    for (uint8_t i = 0; i < nVin; ++i) {
        CTxIn inp;
        uint256 h;
        for (size_t k = 0; k < 32; ++k) h.begin()[k] = in.u8();
        inp.prevout = COutPoint(Txid::FromUint256(h), in.u32());
        size_t slen = in.u8() % 40;
        Bytes sb = in.exact(slen);
        inp.scriptSig = CScript(sb.begin(), sb.end());
        inp.nSequence = in.u32();
        if (allow_wit && (in.u8() % 3 != 0)) {
            uint8_t nw = in.u8() % 4;
            std::vector<std::vector<unsigned char>> stack;
            stack.reserve(nw);
            for (uint8_t j = 0; j < nw; ++j) {
                size_t ilen = in.u8() % 36;
                stack.push_back(in.exact(ilen));
            }
            inp.scriptWitness = CScriptWitness(stack);
        }
        mtx.vin.push_back(std::move(inp));
    }
    for (uint8_t i = 0; i < nVout; ++i) {
        CTxOut out;
        out.nValue = in.i64();
        size_t slen = in.u8() % 40;
        Bytes sb = in.exact(slen);
        out.scriptPubKey = CScript(sb.begin(), sb.end());
        mtx.vout.push_back(std::move(out));
    }
    return mtx;
}

CBlockHeader fuzz_block_header(FuzzIn& in)
{
    CBlockHeader hdr;
    hdr.nVersion = in.i32();
    for (size_t k = 0; k < 32; ++k) hdr.hashPrevBlock.begin()[k] = in.u8();
    for (size_t k = 0; k < 32; ++k) hdr.hashMerkleRoot.begin()[k] = in.u8();
    hdr.nTime = in.u32();
    hdr.nBits = in.u32();
    hdr.nNonce = in.u32();
    return hdr;
}

CBlock fuzz_block(FuzzIn& in)
{
    CBlock blk(fuzz_block_header(in));
    uint8_t nTx = in.u8() % 4;
    for (uint8_t i = 0; i < nTx; ++i) {
        CMutableTransaction mtx = fuzz_tx(in, 3, 3);
        blk.vtx.push_back(MakeTransactionRef(std::move(mtx)));
    }
    return blk;
}

void check_compact_size_case(uint64_t val, bool range_check, const Bytes& stream)
{
    Wr rec;
    rec.u64(val);
    rec.bl(range_check);
    rec.lenBytes(stream);

    Wr core;
    DataStream enc_ds;
    WriteCompactSize(enc_ds, val);
    core.lenStream(enc_ds);

    DataStream dec_ds(std::span<const uint8_t>{stream});
    try {
        uint64_t decoded = ReadCompactSize(dec_ds, g_cal_no_range_check ? false : range_check);
        core.u8(1);
        core.u64(decoded);
        core.u32(static_cast<uint32_t>(dec_ds.size()));
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("compact_size", core.b, call(lean_consensus_ser_compact_size, rec));
}

void run_compact_size_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    static const uint64_t kBounds[] = {
        0ULL, 1ULL, 252ULL, 253ULL, 254ULL, 255ULL,
        0xfffeULL, 0xffffULL, 0x10000ULL,
        static_cast<uint64_t>(MAX_SIZE - 1),
        static_cast<uint64_t>(MAX_SIZE),
        static_cast<uint64_t>(MAX_SIZE + 1),
        0xfffffffeULL, 0xffffffffULL, 0x100000000ULL,
        std::numeric_limits<uint64_t>::max(),
    };
    for (uint64_t v : kBounds) {
        DataStream ds;
        WriteCompactSize(ds, v);
        Bytes canonical = ds_to_bytes(ds);
        check_compact_size_case(v, false, canonical);
        check_compact_size_case(v, true, canonical);
    }

    const Bytes boundary_streams[] = {
        {253, 252, 0},
        {253, 253, 0},
        {254, 0xff, 0xff, 0, 0},
        {254, 0x00, 0x00, 0x01, 0x00},
        {255, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0},
        {255, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00},
    };
    for (const Bytes& s : boundary_streams) {
        check_compact_size_case(0, false, s);
        check_compact_size_case(0, true, s);
    }
}

void fuzz_compact_size(FuzzIn& in)
{
    if (!g_cal_no_range_check) run_compact_size_boundaries_once();
    uint64_t val = fuzz_u64_interesting(in);
    bool range_check = in.bit();
    uint8_t stream_kind = in.u8() % 6;
    Bytes stream;
    if (stream_kind == 0) {
        DataStream ds;
        WriteCompactSize(ds, val);
        stream = ds_to_bytes(ds);
        Bytes tail = in.exact(in.u8() % 8);
        stream.insert(stream.end(), tail.begin(), tail.end());
    } else if (stream_kind == 1) {
        stream.push_back(253);
        uint16_t v = static_cast<uint16_t>(in.u8() % 253);
        stream.push_back(static_cast<uint8_t>(v & 0xff));
        stream.push_back(static_cast<uint8_t>((v >> 8) & 0xff));
        if (in.bit()) stream.push_back(in.u8());
    } else if (stream_kind == 2) {
        stream.push_back(254);
        uint32_t v = in.bit() ? static_cast<uint32_t>(in.u16())
                              : static_cast<uint32_t>(MAX_SIZE + (in.u8() % 3) - 1);
        for (int i = 0; i < 4; ++i) stream.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xff));
    } else if (stream_kind == 3) {
        stream.push_back(255);
        uint64_t v = in.u32();
        for (int i = 0; i < 8; ++i) stream.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xff));
    } else if (stream_kind == 4) {
        uint8_t tag = static_cast<uint8_t>(253 + (in.u8() % 3));
        stream.push_back(tag);
        size_t extra = in.u8() % 8;
        Bytes rest = in.exact(extra);
        stream.insert(stream.end(), rest.begin(), rest.end());
    } else {
        stream = in.rest_capped(32);
    }

    check_compact_size_case(val, range_check, stream);
}

void check_varint_case(uint64_t val_def, uint64_t val_nn, const Bytes& stream)
{
    Wr rec;
    rec.u64(val_def);
    rec.u64(val_nn);
    rec.lenBytes(stream);

    Wr core;
    {
        DataStream ds;
        WriteVarInt<DataStream, VarIntMode::DEFAULT, uint64_t>(ds, val_def);
        core.lenStream(ds);
    }
    {
        DataStream ds;
        WriteVarInt<DataStream, VarIntMode::NONNEGATIVE_SIGNED, int64_t>(ds, static_cast<int64_t>(val_nn));
        core.lenStream(ds);
    }
    {
        DataStream ds(std::span<const uint8_t>{stream});
        try {
            uint64_t decoded = ReadVarInt<DataStream, VarIntMode::DEFAULT, uint64_t>(ds);
            core.u8(1);
            core.u64(decoded);
            core.u32(static_cast<uint32_t>(ds.size()));
        } catch (const std::ios_base::failure&) {
            core.u8(0);
        }
    }
    {
        DataStream ds(std::span<const uint8_t>{stream});
        try {
            uint64_t decoded = g_cal_varint_wrong_mode
                ? ReadVarInt<DataStream, VarIntMode::DEFAULT, uint64_t>(ds)
                : static_cast<uint64_t>(ReadVarInt<DataStream, VarIntMode::NONNEGATIVE_SIGNED, int64_t>(ds));
            core.u8(1);
            core.u64(decoded);
            core.u32(static_cast<uint32_t>(ds.size()));
        } catch (const std::ios_base::failure&) {
            core.u8(0);
        }
    }

    check_eq("varint", core.b, call(lean_consensus_ser_varint, rec));
}

void run_varint_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    static const uint64_t kBounds[] = {
        0ULL, 1ULL, 127ULL, 128ULL, 255ULL, 256ULL,
        16383ULL, 16384ULL, 16511ULL, 16512ULL,
        0x7ffffffffffffffeULL, 0x7fffffffffffffffULL,
        0x8000000000000000ULL,
        0xfffffffffffffffeULL, 0xffffffffffffffffULL,
    };
    for (uint64_t v : kBounds) {
        DataStream ds;
        WriteVarInt<DataStream, VarIntMode::DEFAULT, uint64_t>(ds, v);
        Bytes s = ds_to_bytes(ds);
        check_varint_case(v, v & 0x7fffffffffffffffULL, s);
        Bytes overflow_s = s;
        overflow_s.back() |= 0x80;
        overflow_s.push_back(0x00);
        check_varint_case(v, v & 0x7fffffffffffffffULL, overflow_s);
    }
}

void fuzz_varint(FuzzIn& in)
{
    if (!g_cal_varint_wrong_mode) run_varint_boundaries_once();
    uint64_t val_def = fuzz_u64_interesting(in);
    uint64_t val_nn = fuzz_u64_interesting(in) & 0x7fffffffffffffffULL;
    uint8_t stream_kind = in.u8() % 6;
    Bytes stream;
    if (stream_kind == 0) {
        DataStream ds;
        WriteVarInt<DataStream, VarIntMode::DEFAULT, uint64_t>(ds, val_def);
        stream = ds_to_bytes(ds);
        Bytes tail = in.exact(in.u8() % 8);
        stream.insert(stream.end(), tail.begin(), tail.end());
    } else if (stream_kind == 1) {
        DataStream ds;
        WriteVarInt<DataStream, VarIntMode::NONNEGATIVE_SIGNED, int64_t>(ds, static_cast<int64_t>(val_nn));
        stream = ds_to_bytes(ds);
        Bytes tail = in.exact(in.u8() % 8);
        stream.insert(stream.end(), tail.begin(), tail.end());
    } else if (stream_kind == 2) {
        size_t len = 1 + (in.u8() % 12);
        stream.reserve(len);
        for (size_t i = 0; i + 1 < len; ++i) stream.push_back(static_cast<uint8_t>(0x80 | in.u8()));
        stream.push_back(in.u8());
    } else if (stream_kind == 3) {
        uint64_t bval = 0x7ffffffffffffffeULL + (in.u8() % 4);
        DataStream ds;
        WriteVarInt<DataStream, VarIntMode::DEFAULT, uint64_t>(ds, bval);
        stream = ds_to_bytes(ds);
    } else if (stream_kind == 4) {
        uint64_t bval = 0xfffffffffffffffdULL + (in.u8() % 3);
        DataStream ds;
        WriteVarInt<DataStream, VarIntMode::DEFAULT, uint64_t>(ds, bval);
        stream = ds_to_bytes(ds);
    } else {
        stream = in.rest_capped(32);
    }

    check_varint_case(val_def, val_nn, stream);
}

void check_tx_wire(const Bytes& wire, bool allow_witness, bool reject_empty)
{
    Wr rec;
    rec.u8(0);
    rec.bl(allow_witness);
    rec.bl(reject_empty);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CMutableTransaction mtx;
        const TransactionSerParams params{
            .allow_witness = allow_witness,
            .reject_empty = (g_cal_tx_no_reject_empty && wire.size() > 10) ? false : reject_empty,
        };
        ds >> params(mtx);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.bl(mtx.HasWitness());
        DataStream ds_no;
        ds_no << TX_NO_WITNESS(mtx);
        core.lenStream(ds_no);
        DataStream ds_yes;
        ds_yes << TX_WITH_WITNESS(mtx);
        core.lenStream(ds_yes);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("tx_ser(wire)", core.b, call(lean_consensus_ser_tx_ser, rec));
}

Bytes build_minimal_tx_wire(uint64_t n_in, uint64_t n_out)
{
    DataStream ds_in_cnt, ds_out_cnt;
    WriteCompactSize(ds_in_cnt, n_in);
    WriteCompactSize(ds_out_cnt, n_out);
    Bytes in_cnt = ds_to_bytes(ds_in_cnt);
    Bytes out_cnt = ds_to_bytes(ds_out_cnt);

    Bytes wire;
    wire.reserve(4 + in_cnt.size() + static_cast<size_t>(n_in) * 41 +
                 out_cnt.size() + static_cast<size_t>(n_out) * 9 + 4);
    wire.push_back(1); wire.push_back(0); wire.push_back(0); wire.push_back(0);
    wire.insert(wire.end(), in_cnt.begin(), in_cnt.end());
    wire.insert(wire.end(), static_cast<size_t>(n_in) * 41, 0);
    wire.insert(wire.end(), out_cnt.begin(), out_cnt.end());
    wire.insert(wire.end(), static_cast<size_t>(n_out) * 9, 0);
    wire.insert(wire.end(), 4, 0);
    return wire;
}

void run_tx_ser_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    const Bytes small_txs[] = {
        build_minimal_tx_wire(0, 0),
        build_minimal_tx_wire(0, 1),
        build_minimal_tx_wire(1, 0),
        build_minimal_tx_wire(1, 1),
    };
    for (const Bytes& w : small_txs) {
        for (bool aw : {false, true}) {
            for (bool re : {false, true}) {
                check_tx_wire(w, aw, re);
            }
        }
    }

    for (size_t n_out : {size_t{0}, size_t{1}}) {
        CMutableTransaction mtx;
        mtx.version = 2;
        CTxIn inp;
        inp.scriptWitness = CScriptWitness(std::vector<std::vector<unsigned char>>{{0x51}});
        mtx.vin.push_back(std::move(inp));
        for (size_t i = 0; i < n_out; ++i) mtx.vout.emplace_back(1000, CScript{});
        DataStream ds;
        ds << TX_WITH_WITNESS(mtx);
        Bytes w = ds_to_bytes(ds);
        for (bool aw : {false, true}) {
            for (bool re : {false, true}) {
                check_tx_wire(w, aw, re);
            }
        }
    }

    {
        Bytes w_max_in = build_minimal_tx_wire(MAX_INPUTS_PER_BLOCK, 1);
        check_tx_wire(w_max_in, true, true);
        Bytes w_over_in = build_minimal_tx_wire(MAX_INPUTS_PER_BLOCK + 1, 1);
        check_tx_wire(w_over_in, true, true);
        check_tx_wire(w_over_in, false, false);
    }

    {
        Bytes w_max_out = build_minimal_tx_wire(1, MAX_OUTPUTS_PER_BLOCK);
        check_tx_wire(w_max_out, true, true);
        Bytes w_over_out = build_minimal_tx_wire(1, MAX_OUTPUTS_PER_BLOCK + 1);
        check_tx_wire(w_over_out, true, true);
        check_tx_wire(w_over_out, false, false);
    }
}

void fuzz_tx_ser(FuzzIn& in)
{
    if (!g_cal_tx_no_reject_empty) run_tx_ser_boundaries_once();
    uint8_t kind = in.u8() % 5;
    if (kind == 0) {
        CMutableTransaction mtx = fuzz_tx(in);
        Wr rec;
        rec.u8(1);
        write_tx(rec, mtx);

        DataStream ds_no;
        ds_no << TX_NO_WITNESS(mtx);
        DataStream ds_yes;
        ds_yes << TX_WITH_WITNESS(mtx);

        Wr core;
        core.bl(mtx.HasWitness());
        core.lenStream(ds_no);
        core.lenStream(ds_yes);

        check_eq("tx_ser(struct)", core.b, call(lean_consensus_ser_tx_ser, rec));

        Bytes w_no = ds_to_bytes(ds_no);
        Bytes w_yes = ds_to_bytes(ds_yes);
        for (bool aw : {false, true}) {
            for (bool re : {false, true}) {
                check_tx_wire(w_no, aw, re);
                check_tx_wire(w_yes, aw, re);
            }
        }
    } else if (kind == 1) {
        CMutableTransaction mtx = fuzz_tx(in, 3, 3);
        bool ser_wit = in.bit();
        DataStream ds;
        if (ser_wit) ds << TX_WITH_WITNESS(mtx);
        else ds << TX_NO_WITNESS(mtx);
        Bytes wire = ds_to_bytes(ds);
        uint8_t mut = in.u8() % 4;
        if (mut == 0 && !wire.empty()) {
            size_t pos = in.u16() % wire.size();
            wire[pos] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
        } else if (mut == 1 && !wire.empty()) {
            wire.resize(in.u16() % wire.size());
        } else if (mut == 2) {
            Bytes extra = in.exact(1 + (in.u8() % 8));
            wire.insert(wire.end(), extra.begin(), extra.end());
        } else if (mut == 3 && wire.size() >= 6) {
            wire[4] = 0x00;
            wire[5] = in.u8();
        }
        bool aw = in.bit();
        check_tx_wire(wire, aw, false);
        check_tx_wire(wire, aw, true);
    } else if (kind == 2) {
        Bytes wire;
        uint32_t ver = in.u32();
        for (int i = 0; i < 4; ++i) wire.push_back(static_cast<uint8_t>((ver >> (8 * i)) & 0xff));
        wire.push_back(0x00);
        static const uint8_t kFlags[] = {0x00, 0x01, 0x02, 0x03, 0x04, 0x80, 0xff};
        uint8_t fl = (in.u8() & 1) ? kFlags[in.u8() % sizeof(kFlags)] : in.u8();
        wire.push_back(fl);
        Bytes body = in.rest_capped(256);
        wire.insert(wire.end(), body.begin(), body.end());
        check_tx_wire(wire, true, false);
        check_tx_wire(wire, true, true);
        check_tx_wire(wire, false, false);
        check_tx_wire(wire, false, true);
    } else {
        bool allow_wit = in.bit();
        bool reject_empty = in.bit();
        Bytes wire = in.rest_capped(512);
        check_tx_wire(wire, allow_wit, reject_empty);
    }
}

void check_header_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(0);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CBlockHeader hdr;
        ds >> hdr;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        DataStream out;
        out << hdr;
        core.lenStream(out);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("block_ser(header_wire)", core.b, call(lean_consensus_ser_block_ser, rec));
}

void check_block_wire(const Bytes& wire, bool allow_witness)
{
    Wr rec;
    rec.u8(2);
    rec.bl(allow_witness);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CBlock blk;
        if (allow_witness && !g_cal_block_force_nowit) {
            ds >> TX_WITH_WITNESS(blk);
        } else {
            ds >> TX_NO_WITNESS(blk);
        }
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        DataStream ds_no;
        ds_no << TX_NO_WITNESS(blk);
        core.lenStream(ds_no);
        DataStream ds_yes;
        ds_yes << TX_WITH_WITNESS(blk);
        core.lenStream(ds_yes);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("block_ser(block_wire)", core.b, call(lean_consensus_ser_block_ser, rec));
}

void fuzz_block_ser(FuzzIn& in)
{
    uint8_t kind = in.u8() % 5;
    if (kind == 0) {
        CBlockHeader hdr = fuzz_block_header(in);
        Wr rec;
        rec.u8(1);
        write_block_header(rec, hdr);

        DataStream ds;
        ds << hdr;
        Wr core;
        core.lenStream(ds);

        check_eq("block_ser(header_struct)", core.b, call(lean_consensus_ser_block_ser, rec));

        Bytes wire = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes extra = in.exact(in.u8() % 16);
            wire.insert(wire.end(), extra.begin(), extra.end());
        }
        check_header_wire(wire);
    } else if (kind == 1) {
        size_t len = (in.u8() % 4 == 0) ? (79 + (in.u8() % 3)) : (in.u8() % 96);
        Bytes wire = in.exact(len);
        check_header_wire(wire);
    } else if (kind == 2) {
        CBlock blk = fuzz_block(in);
        Wr rec;
        rec.u8(3);
        write_block(rec, blk);

        DataStream ds_no;
        ds_no << TX_NO_WITNESS(blk);
        DataStream ds_yes;
        ds_yes << TX_WITH_WITNESS(blk);

        Wr core;
        core.lenStream(ds_no);
        core.lenStream(ds_yes);

        check_eq("block_ser(block_struct)", core.b, call(lean_consensus_ser_block_ser, rec));

        Bytes w_no = ds_to_bytes(ds_no);
        Bytes w_yes = ds_to_bytes(ds_yes);
        check_block_wire(w_no, false);
        check_block_wire(w_no, true);
        check_block_wire(w_yes, false);
        check_block_wire(w_yes, true);
    } else if (kind == 3) {
        CBlock blk = fuzz_block(in);
        DataStream ds;
        if (in.bit()) ds << TX_WITH_WITNESS(blk);
        else ds << TX_NO_WITNESS(blk);
        Bytes wire = ds_to_bytes(ds);
        if (!wire.empty()) {
            uint8_t mut = in.u8() % 3;
            if (mut == 0) {
                size_t pos = in.u16() % wire.size();
                wire[pos] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
            } else if (mut == 1) {
                wire.resize(in.u16() % wire.size());
            } else {
                Bytes extra = in.exact(1 + (in.u8() % 8));
                wire.insert(wire.end(), extra.begin(), extra.end());
            }
        }
        check_block_wire(wire, in.bit());
    } else {
        bool allow_wit = in.bit();
        Bytes wire = in.rest_capped(1024);
        check_block_wire(wire, allow_wit);
    }
}

void fuzz_weight(FuzzIn& in)
{
    if (in.bit()) {
        CMutableTransaction mtx = fuzz_tx(in, 6, 6);
        CTransaction tx(mtx);

        Wr rec;
        rec.u8(0);
        write_tx(rec, mtx);

        int64_t w = static_cast<int64_t>(GetTransactionWeight(tx));
        size_t base_sz = ::GetSerializeSize(TX_NO_WITNESS(tx));
        size_t total_sz = ::GetSerializeSize(TX_WITH_WITNESS(tx));
        if (g_cal_weight_no_scale) w = static_cast<int64_t>(total_sz * WITNESS_SCALE_FACTOR);

        Wr core;
        core.u64(static_cast<uint64_t>(w));
        core.u64(static_cast<uint64_t>(base_sz));
        core.u64(static_cast<uint64_t>(total_sz));

        check_eq("weight(tx)", core.b, call(lean_consensus_ser_weight, rec));
    } else {
        CBlock blk = fuzz_block(in);

        Wr rec;
        rec.u8(1);
        write_block(rec, blk);

        int64_t w = GetBlockWeight(blk);
        size_t base_sz = ::GetSerializeSize(TX_NO_WITNESS(blk));
        size_t total_sz = ::GetSerializeSize(TX_WITH_WITNESS(blk));
        if (g_cal_weight_no_scale) w = static_cast<int64_t>(total_sz * WITNESS_SCALE_FACTOR);

        Wr core;
        core.u64(static_cast<uint64_t>(w));
        core.u64(static_cast<uint64_t>(base_sz));
        core.u64(static_cast<uint64_t>(total_sz));

        check_eq("weight(block)", core.b, call(lean_consensus_ser_weight, rec));
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 5);
    switch (mode) {
    case 0: fuzz_compact_size(in); break;
    case 1: fuzz_varint(in); break;
    case 2: fuzz_tx_ser(in); break;
    case 3: fuzz_block_ser(in); break;
    case 4: fuzz_weight(in); break;
    }
    return 0;
}
