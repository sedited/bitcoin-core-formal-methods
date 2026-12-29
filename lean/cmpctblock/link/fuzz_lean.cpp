#include <blockencodings.h>
#include <consensus/consensus.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <logging.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <streams.h>
#include <sync.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/translation.h>
#include <validation.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <unordered_map>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_cmpctblock_Ffi(uint8_t builtin);
lean_object* lean_cmpctblock_shortid(lean_object* rec);
lean_object* lean_cmpctblock_make(lean_object* rec);
lean_object* lean_cmpctblock_diff(lean_object* rec);
lean_object* lean_cmpctblock_init_fill(lean_object* rec);
lean_object* lean_cmpctblock_wire(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_shortid_zero_nonce = false;
bool g_cal_txid_shortid = false;
bool g_cal_diff_no_plus_one = false;
bool g_cal_init_fill_no_extra = false;
bool g_cal_wire_drop_prefilled = false;
std::unique_ptr<CTxMemPool> g_pool;

void ensure_init()
{
    lean_fuzz::ensure_init(initialize_cmpctblock_Ffi, [] {
        LogInstance().DisableLogging();
        bilingual_str error;
        g_pool = std::make_unique<CTxMemPool>(CTxMemPool::Options{}, error);
        g_forced_mode = lean_fuzz::forced_mode({"shortid", "make", "diff", "init_fill", "wire"});
        g_cal_shortid_zero_nonce = lean_fuzz::cal_eq("shortid_zero_nonce");
        g_cal_txid_shortid = lean_fuzz::cal_eq("txid_shortid");
        g_cal_diff_no_plus_one = lean_fuzz::cal_eq("diff_no_plus_one");
        g_cal_init_fill_no_extra = lean_fuzz::cal_eq("init_fill_no_extra");
        g_cal_wire_drop_prefilled = lean_fuzz::cal_eq("wire_drop_prefilled");
    });
}

struct FuzzIn : lean_fuzz::FuzzIn {
    using lean_fuzz::FuzzIn::FuzzIn;
    uint256 hash32()
    {
        uint256 h;
        for (size_t i = 0; i < 32; ++i) h.begin()[i] = u8();
        return h;
    }
};

struct Wr : lean_fuzz::Wr {
    void hash32(const uint256& h) { raw(h.begin(), 32); }
};

void write_header(Wr& w, const CBlockHeader& h)
{
    w.u32(static_cast<uint32_t>(h.nVersion));
    w.hash32(h.hashPrevBlock);
    w.hash32(h.hashMerkleRoot);
    w.u32(h.nTime);
    w.u32(h.nBits);
    w.u32(h.nNonce);
}

void write_tx_ref(Wr& w, uint32_t id, const CTransactionRef& tx)
{
    w.u32(id);
    w.hash32(g_cal_txid_shortid ? tx->GetHash().ToUint256() : tx->GetWitnessHash().ToUint256());
    w.bl(tx->IsNull());
}

uint8_t encode_status(ReadStatus s)
{
    switch (s) {
    case READ_STATUS_OK: return 0;
    case READ_STATUS_INVALID: return 1;
    case READ_STATUS_FAILED: return 2;
    }
    std::abort();
}

struct CmpctAccess : public CBlockHeaderAndShortTxIDs {
    CmpctAccess(const CBlock& b, uint64_t n) : CBlockHeaderAndShortTxIDs(b, n) {}
    void SetContents(std::vector<uint64_t> sids, std::vector<PrefilledTransaction> pre)
    {
        shorttxids = std::move(sids);
        prefilledtxn = std::move(pre);
    }
    const std::vector<uint64_t>& ShortTxIds() const { return shorttxids; }
    const std::vector<PrefilledTransaction>& PrefilledTxn() const { return prefilledtxn; }
};

struct PDBAccess : public PartiallyDownloadedBlock {
    using PartiallyDownloadedBlock::PartiallyDownloadedBlock;
    size_t AvailSize() const { return txn_available.size(); }
    const CTransactionRef& AvailAt(size_t i) const { return txn_available[i]; }
};

CBlockHeader fuzz_header(FuzzIn& in, bool allow_null)
{
    CBlockHeader h;
    h.nVersion = static_cast<int32_t>(in.u32());
    h.hashPrevBlock = in.hash32();
    h.hashMerkleRoot = in.hash32();
    h.nTime = in.u32();
    uint32_t bits = in.u32();
    if (allow_null && (in.u8() % 16 == 0)) {
        bits = 0;
    } else if (!allow_null && bits == 0) {
        bits = 0x207fffff;
    }
    h.nBits = bits;
    h.nNonce = in.u32();
    return h;
}

CTransactionRef make_tagged_tx(uint32_t id, uint8_t wit_byte, bool with_witness)
{
    CMutableTransaction mtx;
    mtx.version = 2;
    mtx.nLockTime = id;
    uint256 prev;
    std::memset(prev.begin(), 0, 32);
    prev.begin()[0] = static_cast<uint8_t>(id & 0xff);
    prev.begin()[1] = static_cast<uint8_t>((id >> 8) & 0xff);
    prev.begin()[2] = 0x5a;
    CTxIn inp(COutPoint(Txid::FromUint256(prev), id));
    if (with_witness) {
        inp.scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{{wit_byte, static_cast<unsigned char>(id & 0xff)}}};
    }
    mtx.vin.push_back(std::move(inp));
    CTxOut out(1000, CScript() << OP_TRUE);
    mtx.vout.push_back(std::move(out));
    return MakeTransactionRef(std::move(mtx));
}

CTransactionRef make_null_tx()
{
    CMutableTransaction mtx;
    return MakeTransactionRef(std::move(mtx));
}

CTransactionRef make_coll_tx(uint32_t id)
{
    CMutableTransaction mtx;
    mtx.version = 2;
    mtx.nLockTime = id;
    uint256 prev;
    std::memset(prev.begin(), 0, 32);
    prev.begin()[0] = static_cast<uint8_t>(id & 0xff);
    prev.begin()[1] = static_cast<uint8_t>((id >> 8) & 0xff);
    prev.begin()[2] = static_cast<uint8_t>((id >> 16) & 0xff);
    prev.begin()[3] = static_cast<uint8_t>((id >> 24) & 0xff);
    prev.begin()[4] = 0x5a;
    CTxIn inp(COutPoint(Txid::FromUint256(prev), id));
    mtx.vin.push_back(std::move(inp));
    CTxOut out(1000, CScript() << OP_TRUE);
    mtx.vout.push_back(std::move(out));
    return MakeTransactionRef(std::move(mtx));
}

CBlockHeader make_coll_header()
{
    CBlockHeader hdr;
    hdr.nVersion = 1;
    hdr.hashPrevBlock.SetNull();
    hdr.hashMerkleRoot.SetNull();
    hdr.nTime = 1700000000;
    hdr.nBits = 0x207fffff;
    hdr.nNonce = 0;
    return hdr;
}

constexpr uint32_t kCollTxIdA = 755655U;
constexpr uint32_t kCollTxIdB = 1921657U;
constexpr uint64_t kCollNonce = 0x123456789abcdef0ULL;

void fuzz_shortid(FuzzIn& in)
{
    CBlockHeader hdr = fuzz_header(in, true);
    uint64_t nonce = in.u64();
    size_t cnt = in.u8() % 17;
    std::vector<Wtxid> wtxids;
    wtxids.reserve(cnt);
    for (size_t i = 0; i < cnt; ++i) {
        wtxids.push_back(Wtxid::FromUint256(in.hash32()));
    }

    CBlock dummy(hdr);
    dummy.vtx.push_back(make_tagged_tx(1, 0, false));
    CmpctAccess cmpct(dummy, g_cal_shortid_zero_nonce ? 0ULL : nonce);

    Wr req;
    write_header(req, hdr);
    req.u64(nonce);
    req.u32(static_cast<uint32_t>(cnt));
    for (const auto& w : wtxids) req.hash32(w.ToUint256());

    Wr core;
    for (const auto& w : wtxids) {
        core.u64(cmpct.GetShortID(w));
    }

    check_eq("shortid", core.b, call(lean_cmpctblock_shortid, req));
}

void fuzz_make(FuzzIn& in)
{
    CBlockHeader hdr = fuzz_header(in, true);
    uint64_t nonce = in.u64();
    size_t cnt = 1 + (in.u8() % 16);
    std::vector<CTransactionRef> txs;
    std::unordered_map<const CTransaction*, uint32_t> id_of;
    txs.reserve(cnt);
    for (size_t i = 0; i < cnt; ++i) {
        uint32_t id = static_cast<uint32_t>(i + 1);
        uint8_t wb = in.u8();
        bool wit = (in.u8() & 1) != 0;
        CTransactionRef tx = make_tagged_tx(id, wb, wit);
        id_of[tx.get()] = id;
        txs.push_back(tx);
    }

    CBlock blk(hdr);
    blk.vtx = txs;
    CmpctAccess cmpct(blk, nonce);

    Wr req;
    write_header(req, hdr);
    req.u64(nonce);
    req.u32(static_cast<uint32_t>(cnt));
    for (size_t i = 0; i < cnt; ++i) {
        write_tx_ref(req, static_cast<uint32_t>(i + 1), txs[i]);
    }

    Wr core;
    core.u8(1);
    core.u32(static_cast<uint32_t>(cmpct.BlockTxCount()));
    core.u32(static_cast<uint32_t>(cmpct.ShortTxIds().size()));
    for (uint64_t sid : cmpct.ShortTxIds()) core.u64(sid);
    core.u32(static_cast<uint32_t>(cmpct.PrefilledTxn().size()));
    for (const auto& p : cmpct.PrefilledTxn()) {
        core.u16(p.index);
        core.u32(id_of.at(p.tx.get()));
    }

    check_eq("make", core.b, call(lean_cmpctblock_make, req));
}

void fuzz_diff(FuzzIn& in)
{
    uint8_t mode = in.u8() % 3;
    size_t cnt = (mode == 2) ? (1 + (in.u8() % 6)) : (in.u8() % 13);

    Wr req;
    req.u8(mode);
    req.u32(static_cast<uint32_t>(cnt));

    Wr core;
    if (mode == 0) {
        std::vector<uint16_t> vals;
        vals.reserve(cnt);
        uint32_t cur = 0;
        bool mono = (in.u8() & 1) != 0;
        for (size_t i = 0; i < cnt; ++i) {
            uint16_t v;
            if (mono) {
                cur += (in.u8() % 20);
                if (cur > 65535) cur = 65535;
                v = static_cast<uint16_t>(cur);
                cur += 1;
            } else {
                v = in.u16();
            }
            vals.push_back(v);
            req.u16(v);
        }
        DataStream ds;
        bool ok = true;
        try {
            DifferenceFormatter fmt;
            for (uint16_t v : vals) {
                if (g_cal_diff_no_plus_one) WriteCompactSize(ds, v);
                else fmt.Ser(ds, v);
            }
        } catch (const std::ios_base::failure&) {
            ok = false;
        }
        if (!ok) {
            core.u8(0);
        } else {
            core.u8(1);
            core.u32(static_cast<uint32_t>(cnt));
            for (size_t i = 0; i < cnt; ++i) {
                uint64_t d = ReadCompactSize(ds, false);
                core.u64(d);
            }
        }
    } else if (mode == 1) {
        std::vector<uint64_t> deltas;
        deltas.reserve(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            uint8_t kind = in.u8() % 6;
            uint64_t d;
            if (kind <= 3) d = in.u8() % 32;
            else if (kind == 4) d = in.u16();
            else d = in.u64();
            deltas.push_back(d);
            req.u64(d);
        }
        DataStream ds;
        for (uint64_t d : deltas) WriteCompactSize(ds, d);
        std::vector<uint16_t> out;
        bool ok = true;
        try {
            DifferenceFormatter fmt;
            for (size_t i = 0; i < cnt; ++i) {
                uint16_t v = 0;
                fmt.Unser(ds, v);
                out.push_back(v);
            }
        } catch (const std::ios_base::failure&) {
            ok = false;
        }
        if (!ok) {
            core.u8(0);
        } else {
            core.u8(1);
            core.u32(static_cast<uint32_t>(out.size()));
            for (uint16_t v : out) core.u16(v);
        }
    } else {
        std::vector<std::pair<uint8_t, uint64_t>> ops;
        ops.reserve(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            uint8_t op = in.u8() & 1;
            uint8_t kind = in.u8() % 6;
            uint64_t val = 0;
            if (op == 0) {
                if (kind == 0) val = std::numeric_limits<uint64_t>::max();
                else if (kind == 1) val = std::numeric_limits<uint64_t>::max() - 1;
                else if (kind == 2) val = std::numeric_limits<uint64_t>::max() - 1 - (in.u8() % 16);
                else if (kind == 3) val = in.u8() % 32;
                else if (kind == 4) val = in.u16();
                else val = in.u64();
            } else {
                if (kind == 0) val = 0;
                else if (kind == 1) val = 1 + (in.u8() % 16);
                else if (kind == 2) val = in.u8() % 32;
                else if (kind == 3) val = in.u16();
                else if (kind == 4) val = 0x02000000ULL + (in.u8() % 4);
                else val = in.u64();
            }
            ops.emplace_back(op, val);
            req.u8(op);
            req.u64(val);
        }
        std::vector<uint64_t> out;
        bool ok = true;
        try {
            DifferenceFormatter fmt;
            for (const auto& [op, val] : ops) {
                if (op == 0) {
                    DataStream ds;
                    fmt.Ser(ds, val);
                    out.push_back(ReadCompactSize(ds, false));
                } else {
                    DataStream ds;
                    WriteCompactSize(ds, val);
                    uint64_t v = 0;
                    fmt.Unser(ds, v);
                    out.push_back(v);
                }
            }
        } catch (const std::ios_base::failure&) {
            ok = false;
        }
        if (!ok) {
            core.u8(0);
        } else {
            core.u8(1);
            core.u32(static_cast<uint32_t>(out.size()));
            for (uint64_t v : out) core.u64(v);
        }
    }

    check_eq("diff", core.b, call(lean_cmpctblock_diff, req));
}

void fuzz_init_fill(FuzzIn& in)
{
    uint8_t log_mode = in.u8() % 4;
    if (log_mode <= 1) {
        LogInstance().DisableCategory(BCLog::CMPCTBLOCK);
    } else if (log_mode == 2) {
        LogInstance().EnableCategory(BCLog::CMPCTBLOCK);
        LogInstance().SetCategoryLogLevel({{BCLog::CMPCTBLOCK, BCLog::Level::Debug}});
    } else {
        LogInstance().EnableCategory(BCLog::CMPCTBLOCK);
        LogInstance().SetCategoryLogLevel({{BCLog::CMPCTBLOCK, BCLog::Level::Trace}});
    }

    uint8_t scenario = in.u8() % 10;
    bool large_bound = (scenario == 2) && ((in.u8() & 0x1f) == 0);
    CBlockHeader hdr = (scenario == 1) ? make_coll_header() : fuzz_header(in, scenario != 0 && !large_bound);
    uint64_t nonce = (scenario == 1) ? kCollNonce : in.u64();

    size_t pool_cnt = (scenario == 1) ? (3 + (in.u8() % 6)) : (1 + (in.u8() % 14));
    std::vector<CTransactionRef> txs;
    std::unordered_map<const CTransaction*, uint32_t> id_of;
    txs.reserve(pool_cnt);
    if (scenario == 1) {
        CTransactionRef tx_a = make_coll_tx(kCollTxIdA);
        CTransactionRef tx_b = make_coll_tx(kCollTxIdB);
        id_of[tx_a.get()] = 1;
        id_of[tx_b.get()] = 2;
        txs.push_back(tx_a);
        txs.push_back(tx_b);
        for (size_t i = 2; i < pool_cnt; ++i) {
            uint32_t id = static_cast<uint32_t>(i + 1);
            CTransactionRef tx = make_tagged_tx(id, in.u8(), (in.u8() & 1) != 0);
            id_of[tx.get()] = id;
            txs.push_back(tx);
        }
    } else {
        for (size_t i = 0; i < pool_cnt; ++i) {
            uint32_t id = static_cast<uint32_t>(i + 1);
            uint8_t wb = in.u8();
            bool wit = (in.u8() & 1) != 0;
            CTransactionRef tx = make_tagged_tx(id, wb, wit);
            id_of[tx.get()] = id;
            txs.push_back(tx);
        }
    }
    CTransactionRef null_tx = make_null_tx();
    id_of[null_tx.get()] = 0;

    CBlock dummy(hdr);
    dummy.vtx.push_back(txs[0]);
    CmpctAccess cmpct(dummy, nonce);

    std::vector<uint64_t> sids;
    std::vector<PrefilledTransaction> pres;
    uint32_t short_pad_cnt = 0;
    size_t explicit_short_cnt = 0;
    if (scenario == 0) {
        size_t short_cnt = 12 + (in.u8() % 6);
        size_t bkt = std::unordered_map<uint64_t, uint16_t>(short_cnt).bucket_count();
        uint64_t base = static_cast<uint64_t>(in.u32()) % bkt;
        size_t same_cnt = ((in.u8() & 1) != 0) ? short_cnt : 12;
        sids.reserve(short_cnt);
        for (size_t i = 0; i < short_cnt; ++i) {
            uint64_t offset = (i < same_cnt) ? 0ULL : ((base + 1ULL) % bkt == base ? 0ULL : 1ULL);
            uint64_t v = ((base + offset) % bkt) + static_cast<uint64_t>(i + 1) * bkt;
            sids.push_back(v & 0xffffffffffffULL);
        }
        explicit_short_cnt = sids.size();
        pres.push_back(PrefilledTransaction{0, txs[0]});
    } else if (scenario == 1) {
        size_t short_cnt = 2 + (in.u8() % 5);
        sids.reserve(short_cnt);
        uint64_t coll_sid = cmpct.GetShortID(txs[0]->GetWitnessHash());
        sids.push_back(coll_sid);
        for (size_t i = 1; i < short_cnt; ++i) {
            uint64_t cand = ((in.u8() & 1) != 0 && i + 1 < pool_cnt)
                ? cmpct.GetShortID(txs[i + 1]->GetWitnessHash())
                : ((coll_sid + static_cast<uint64_t>(i) * 7ULL + 1ULL) & 0xffffffffffffULL);
            sids.push_back(cand);
        }
        explicit_short_cnt = sids.size();
        pres.push_back(PrefilledTransaction{0, txs[2]});
    } else if (large_bound) {
        uint8_t sub = in.u8() % 3;
        size_t total_short = 100000;
        uint16_t pre_idx = 0;
        if (sub == 0) {
            total_short = 100000;
            pre_idx = 0;
        } else if (sub == 1) {
            total_short = 99999;
            pre_idx = 0;
        } else {
            total_short = 65535;
            pre_idx = 65535;
        }
        size_t bkt = std::unordered_map<uint64_t, uint16_t>(total_short).bucket_count();
        uint64_t base = static_cast<uint64_t>(in.u32()) % bkt;
        sids.assign(total_short, 0ULL);
        explicit_short_cnt = 13;
        for (size_t i = 0; i < explicit_short_cnt; ++i) {
            uint64_t v = base + static_cast<uint64_t>(i + 1) * bkt;
            sids[i] = v & 0xffffffffffffULL;
        }
        short_pad_cnt = static_cast<uint32_t>(total_short - explicit_short_cnt);
        pres.push_back(PrefilledTransaction{pre_idx, txs[0]});
    } else {
        size_t short_cnt = (in.u8() % 4 == 0) ? (in.u8() % 24) : (in.u8() % 13);
        size_t pre_cnt = in.u8() % 6;

        sids.reserve(short_cnt);
        for (size_t i = 0; i < short_cnt; ++i) {
            uint8_t kind = in.u8() % 8;
            if (kind <= 4) {
                size_t tidx = in.u8() % pool_cnt;
                sids.push_back(cmpct.GetShortID(txs[tidx]->GetWitnessHash()));
            } else if (kind == 5 && !sids.empty()) {
                sids.push_back(sids[in.u8() % sids.size()]);
            } else {
                sids.push_back(in.u64() & 0xffffffffffffULL);
            }
        }
        explicit_short_cnt = sids.size();

        pres.reserve(pre_cnt);
        for (size_t i = 0; i < pre_cnt; ++i) {
            uint8_t ikind = in.u8() % 8;
            uint16_t idx;
            if (ikind <= 5) idx = in.u8() % 4;
            else if (ikind == 6) idx = in.u8() % 16;
            else idx = in.u16();
            bool use_null = (in.u8() % 16 == 0);
            CTransactionRef tx = use_null ? null_tx : txs[in.u8() % pool_cnt];
            pres.push_back(PrefilledTransaction{idx, tx});
        }
    }

    cmpct.SetContents(sids, pres);
    uint32_t bucket_cnt = static_cast<uint32_t>(std::unordered_map<uint64_t, uint16_t>(sids.size()).bucket_count());

    std::vector<CTransactionRef> added_mp;
    {
        LOCK(g_pool->cs);
        auto cs = g_pool->GetChangeSet();
        uint64_t seq = 1;
        for (size_t i = 0; i < pool_cnt; ++i) {
            bool force_add = (scenario == 1 && i < 2);
            if (force_add || (in.u8() & 1) != 0) {
                cs->StageAddition(txs[i], 1000, 1700000000, 1, seq++, false, 1, LockPoints{});
                added_mp.push_back(txs[i]);
            }
        }
        cs->Apply();
    }

    std::vector<std::pair<Wtxid, CTransactionRef>> mp_snapshot;
    {
        LOCK(g_pool->cs);
        mp_snapshot.reserve(g_pool->txns_randomized.size());
        for (const auto& [wtxid, txit] : g_pool->txns_randomized) {
            mp_snapshot.emplace_back(wtxid, txit->GetSharedTx());
        }
    }

    size_t ex_cnt = large_bound ? 0 : (in.u8() % 7);
    std::vector<std::pair<Wtxid, CTransactionRef>> extra;
    extra.reserve(ex_cnt);
    for (size_t i = 0; i < ex_cnt; ++i) {
        CTransactionRef tx = txs[in.u8() % pool_cnt];
        Wtxid key_wtxid = tx->GetWitnessHash();
        uint8_t ekind = in.u8() % 6;
        if (ekind == 0) {
            key_wtxid = txs[in.u8() % pool_cnt]->GetWitnessHash();
        } else if (ekind == 1) {
            Wtxid cand = Wtxid::FromUint256(in.hash32());
            uint64_t csid = cmpct.GetShortID(cand);
            if (std::find(sids.begin(), sids.end(), csid) == sids.end()) {
                extra.emplace_back(cand, CTransactionRef{});
                continue;
            }
        }
        extra.emplace_back(key_wtxid, tx);
    }

    PDBAccess pdb(g_pool.get());
    std::vector<std::pair<Wtxid, CTransactionRef>> empty_extra;
    ReadStatus st1 = pdb.InitData(cmpct, g_cal_init_fill_no_extra ? empty_extra : extra);

    size_t missing_slots = 0;
    for (size_t i = 0; i < pdb.AvailSize(); ++i) {
        if (!pdb.AvailAt(i)) ++missing_slots;
    }

    uint8_t miss_mode = in.u8() % 5;
    size_t miss_cnt;
    if (miss_mode <= 2) {
        miss_cnt = missing_slots;
    } else if (miss_mode == 3) {
        miss_cnt = missing_slots > 0 ? missing_slots - 1 : 0;
    } else {
        miss_cnt = missing_slots + 1 + (in.u8() % 3);
    }
    if (miss_cnt > 32) miss_cnt = 32;

    std::vector<CTransactionRef> vtx_missing;
    vtx_missing.reserve(miss_cnt);
    for (size_t i = 0; i < miss_cnt; ++i) {
        vtx_missing.push_back(txs[in.u8() % pool_cnt]);
    }

    bool segwit_active = (in.u8() & 1) != 0;
    bool use_real_mutated = !large_bound && ((in.u8() % 4) == 0);
    bool mutated = (in.u8() % 4 == 0);
    uint8_t second_init_mode = large_bound ? 0 : (in.u8() % 4);
    bool call_second_fill = !large_bound && ((in.u8() % 4) == 0);

    if (use_real_mutated) {
        PDBAccess dry = pdb;
        bool recorded = false;
        dry.m_check_block_mutated_mock = [&recorded](const CBlock& b, bool check_witness_root) {
            recorded = IsBlockMutated(b, check_witness_root);
            return recorded;
        };
        CBlock dry_blk;
        dry.FillBlock(dry_blk, vtx_missing, segwit_active);
        mutated = recorded;
        pdb.m_check_block_mutated_mock = nullptr;
    } else {
        pdb.m_check_block_mutated_mock = [mutated](const CBlock&, bool) { return mutated; };
    }

    Wr req;
    write_header(req, hdr);
    req.u64(nonce);
    req.u32(static_cast<uint32_t>(explicit_short_cnt));
    for (size_t i = 0; i < explicit_short_cnt; ++i) req.u64(sids[i]);
    req.u32(short_pad_cnt);
    req.u32(static_cast<uint32_t>(pres.size()));
    for (const auto& p : pres) {
        req.u16(p.index);
        write_tx_ref(req, id_of.at(p.tx.get()), p.tx);
    }
    req.u32(static_cast<uint32_t>(mp_snapshot.size()));
    for (const auto& [kw, tx] : mp_snapshot) {
        req.hash32(kw.ToUint256());
        write_tx_ref(req, id_of.at(tx.get()), tx);
    }
    req.u32(static_cast<uint32_t>(extra.size()));
    for (const auto& [kw, tx] : extra) {
        req.hash32(kw.ToUint256());
        if (tx) {
            write_tx_ref(req, id_of.at(tx.get()), tx);
        } else {
            write_tx_ref(req, 0, null_tx);
        }
    }
    req.u32(static_cast<uint32_t>(vtx_missing.size()));
    for (const auto& tx : vtx_missing) {
        write_tx_ref(req, id_of.at(tx.get()), tx);
    }
    req.bl(segwit_active);
    req.bl(mutated);
    req.u8(second_init_mode);
    req.bl(call_second_fill);
    req.u32(bucket_cnt);

    Wr core;
    core.u8(encode_status(st1));
    core.u32(static_cast<uint32_t>(pdb.AvailSize()));
    for (size_t i = 0; i < pdb.AvailSize(); ++i) {
        bool av = pdb.IsTxAvailable(i);
        core.bl(av);
        if (av) {
            core.u32(id_of.at(pdb.AvailAt(i).get()));
        }
    }
    if (second_init_mode == 1) {
        ReadStatus st1b = pdb.InitData(cmpct, extra);
        core.u8(encode_status(st1b));
    } else if (second_init_mode == 2) {
        CBlockHeader saved_hdr = pdb.header;
        pdb.header.SetNull();
        ReadStatus st1b = pdb.InitData(cmpct, extra);
        if (st1b == READ_STATUS_INVALID) {
            pdb.header = saved_hdr;
        }
        core.u8(encode_status(st1b));
    } else if (second_init_mode == 3) {
        PDBAccess pdb_hdr_only(g_pool.get());
        pdb_hdr_only.header = hdr;
        ReadStatus st1b = pdb_hdr_only.InitData(cmpct, extra);
        core.u8(encode_status(st1b));
    }
    CBlock blk;
    ReadStatus st_fill = pdb.FillBlock(blk, vtx_missing, segwit_active);
    core.u8(encode_status(st_fill));
    if (st_fill == READ_STATUS_OK) {
        core.u32(static_cast<uint32_t>(blk.vtx.size()));
        for (const auto& tx : blk.vtx) {
            core.u32(id_of.at(tx.get()));
        }
    }
    core.bl(pdb.IsTxAvailable(0));
    if (call_second_fill) {
        CBlock blk2;
        ReadStatus st_fill2 = pdb.FillBlock(blk2, vtx_missing, segwit_active);
        core.u8(encode_status(st_fill2));
    }

    {
        LOCK(g_pool->cs);
        for (const auto& tx : added_mp) {
            g_pool->removeRecursive(*tx, MemPoolRemovalReason::BLOCK);
        }
    }

    check_eq("init_fill", core.b, call(lean_cmpctblock_init_fill, req));
}

void fuzz_wire(FuzzIn& in)
{
    uint8_t kind = in.u8() % 3;
    uint8_t src_mode = in.u8() % 4;
    Bytes raw;
    if (src_mode == 0) {
        size_t n = in.u8();
        raw.resize(n);
        for (size_t i = 0; i < n; ++i) raw[i] = in.u8();
    } else {
        DataStream ds{};
        if (kind == 0) {
            BlockTransactionsRequest req;
            req.blockhash = in.hash32();
            size_t cnt = in.u8() % 12;
            uint32_t cur = 0;
            for (size_t i = 0; i < cnt; ++i) {
                cur += static_cast<uint32_t>(in.u16() % 300);
                if (cur > 0xffffU) break;
                req.indexes.push_back(static_cast<uint16_t>(cur));
                ++cur;
            }
            ds << req;
        } else if (kind == 1) {
            BlockTransactions btx;
            btx.blockhash = in.hash32();
            size_t cnt = in.u8() % 6;
            for (size_t i = 0; i < cnt; ++i) {
                btx.txn.push_back(make_tagged_tx(in.u32(), in.u8(), (in.u8() & 1) != 0));
            }
            ds << btx;
        } else {
            CBlockHeader hdr = fuzz_header(in, true);
            uint64_t nonce = in.u64();
            CBlock blk(hdr);
            size_t ntx = 1 + (in.u8() % 6);
            for (size_t i = 0; i < ntx; ++i) {
                blk.vtx.push_back(make_tagged_tx(static_cast<uint32_t>(i + 1), in.u8(), (in.u8() & 1) != 0));
            }
            CBlockHeaderAndShortTxIDs cmpct(blk, nonce);
            ds << cmpct;
        }
        raw.resize(ds.size());
        if (!raw.empty()) std::memcpy(raw.data(), ds.data(), raw.size());
        if (src_mode == 2 && !raw.empty()) {
            size_t cut = in.u16() % raw.size();
            raw.resize(cut);
        } else if (src_mode == 3 && !raw.empty()) {
            if ((in.u8() & 1) != 0) {
                raw[in.u16() % raw.size()] ^= static_cast<uint8_t>(1U << (in.u8() & 7));
            } else {
                size_t extra = 1 + (in.u8() % 8);
                for (size_t i = 0; i < extra; ++i) raw.push_back(in.u8());
            }
        }
    }

    Wr req;
    req.u8(kind);
    req.u32(static_cast<uint32_t>(raw.size()));
    if (!raw.empty()) req.raw(raw.data(), raw.size());

    Wr core;
    DataStream ds{raw};
    if (kind == 0) {
        BlockTransactionsRequest obj;
        bool ok = true;
        try {
            ds >> obj;
        } catch (const std::ios_base::failure&) {
            ok = false;
        }
        if (!ok) {
            core.u8(0);
        } else {
            core.u8(1);
            core.u32(static_cast<uint32_t>(ds.size()));
            DataStream out{};
            bool ser_ok = true;
            try {
                out << obj;
            } catch (const std::ios_base::failure&) {
                ser_ok = false;
            }
            if (!ser_ok) {
                core.u8(0);
            } else {
                core.u8(1);
                core.u32(static_cast<uint32_t>(out.size()));
                if (!out.empty()) core.raw(reinterpret_cast<const uint8_t*>(out.data()), out.size());
            }
        }
    } else if (kind == 1) {
        BlockTransactions obj;
        bool ok = true;
        try {
            ds >> obj;
        } catch (const std::ios_base::failure&) {
            ok = false;
        }
        if (!ok) {
            core.u8(0);
        } else {
            core.u8(1);
            core.u32(static_cast<uint32_t>(ds.size()));
            DataStream out{};
            out << obj;
            core.u32(static_cast<uint32_t>(out.size()));
            if (!out.empty()) core.raw(reinterpret_cast<const uint8_t*>(out.data()), out.size());
        }
    } else {
        CBlockHeaderAndShortTxIDs obj;
        bool ok = true;
        try {
            ds >> obj;
        } catch (const std::ios_base::failure&) {
            ok = false;
        }
        if (!ok) {
            core.u8(0);
        } else {
            core.u8(1);
            core.u32(static_cast<uint32_t>(ds.size()));
            uint32_t btx_cnt = static_cast<uint32_t>(obj.BlockTxCount());
            if (g_cal_wire_drop_prefilled && btx_cnt > 0) --btx_cnt;
            core.u32(btx_cnt);
            DataStream out{};
            out << obj;
            core.u32(static_cast<uint32_t>(out.size()));
            if (!out.empty()) core.raw(reinterpret_cast<const uint8_t*>(out.data()), out.size());
        }
    }

    check_eq("wire", core.b, call(lean_cmpctblock_wire, req));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_init();
    FuzzIn in{data, size, 0};
    int mode = g_forced_mode;
    if (mode < 0) {
        uint8_t m = in.u8() % 10;
        if (m == 0) mode = 0;
        else if (m == 1) mode = 1;
        else if (m == 2) mode = 2;
        else if (m == 3 || m == 4) mode = 4;
        else mode = 3;
    }
    switch (mode) {
    case 0: fuzz_shortid(in); break;
    case 1: fuzz_make(in); break;
    case 2: fuzz_diff(in); break;
    case 4: fuzz_wire(in); break;
    default: fuzz_init_fill(in); break;
    }
    return 0;
}
