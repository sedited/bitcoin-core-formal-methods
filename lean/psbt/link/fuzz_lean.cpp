#include <consensus/amount.h>
#include <crypto/sha256.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <node/psbt.h>
#include <policy/feerate.h>
#include <primitives/transaction.h>
#include <psbt.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <uint256.h>
#include <util/translation.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <optional>
#include <span>
#include <string>
#include <vector>

extern "C" {
lean_object* initialize_psbt_Psbt_Ffi(uint8_t builtin);
lean_object* lean_psbt_codec(lean_object* rec);
lean_object* lean_psbt_merge(lean_object* rec);
lean_object* lean_psbt_finalize(lean_object* rec);
lean_object* lean_psbt_analyze(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

constexpr uint8_t COMPRESSED_GEN_PUBKEY[33] = {
    0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb,
    0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b,
    0x07, 0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28,
    0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17,
    0x98
};

int g_forced_mode = -1;
bool g_cal_skip_dup_key = false;
bool g_cal_merge_ignore_txid = false;
bool g_cal_analyze_skip_fee_check = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_psbt_Psbt_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"codec", "merge", "finalize", "analyze"});
        g_cal_skip_dup_key = lean_fuzz::cal_eq("skip_dup_key");
        g_cal_merge_ignore_txid = lean_fuzz::cal_eq("merge_ignore_txid");
        g_cal_analyze_skip_fee_check = lean_fuzz::cal_eq("analyze_skip_fee_check");
    });
}

struct Wr : lean_fuzz::Wr {
    void lenStream(const DataStream& ds)
    {
        lenBytes(reinterpret_cast<const uint8_t*>(ds.data()), ds.size());
    }
    void optU32(std::optional<uint32_t> v) { opt_u32(v); }
    void optI64(std::optional<int64_t> v) { opt_i64(v); }
    void optU64(std::optional<uint64_t> v) { opt_u64(v); }
};

uint8_t role_rank(PSBTRole r)
{
    switch (r) {
    case PSBTRole::CREATOR: return 0;
    case PSBTRole::UPDATER: return 1;
    case PSBTRole::SIGNER: return 2;
    case PSBTRole::FINALIZER: return 3;
    case PSBTRole::EXTRACTOR: return 4;
    }
    return 255;
}

Bytes serialize_psbt(const PartiallySignedTransaction& psbt)
{
    DataStream ds;
    ds << psbt;
    const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
    return Bytes(p, p + ds.size());
}

Bytes serialize_tx_witness(const CMutableTransaction& tx)
{
    DataStream ds;
    ds << TX_WITH_WITNESS(tx);
    const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
    return Bytes(p, p + ds.size());
}

std::array<uint8_t, 32> sha256_bytes(std::span<const uint8_t> data)
{
    std::array<uint8_t, 32> out{};
    CSHA256().Write(data.data(), data.size()).Finalize(out.data());
    return out;
}

CScript make_p2a_script()
{
    return CScript() << OP_1 << std::vector<unsigned char>{0x4e, 0x73};
}

CScript make_sha256_miniscript(const std::array<uint8_t, 32>& h)
{
    CScript s;
    s << OP_SIZE << std::vector<unsigned char>{0x20} << OP_EQUALVERIFY
      << OP_SHA256 << std::vector<unsigned char>(h.begin(), h.end()) << OP_EQUAL;
    return s;
}

CScript make_p2wsh_script(const CScript& ws)
{
    auto h = sha256_bytes(std::span<const uint8_t>(ws.data(), ws.size()));
    return CScript() << OP_0 << std::vector<unsigned char>(h.begin(), h.end());
}

CScript make_p2pk_script()
{
    return CScript() << std::vector<unsigned char>(COMPRESSED_GEN_PUBKEY, COMPRESSED_GEN_PUBKEY + 33) << OP_CHECKSIG;
}

CScript make_p2pkh_script(FuzzIn& in)
{
    Bytes h20 = in.exact(20);
    return CScript() << OP_DUP << OP_HASH160 << h20 << OP_EQUALVERIFY << OP_CHECKSIG;
}

CScript make_p2wpkh_script(FuzzIn& in)
{
    Bytes h20 = in.exact(20);
    return CScript() << OP_0 << h20;
}

CScript make_p2sh_script(FuzzIn& in)
{
    Bytes h20 = (in.pick(8) == 0) ? Bytes(20, 0) : in.exact(20);
    return CScript() << OP_HASH160 << h20 << OP_EQUAL;
}

CScript make_op_return_script(FuzzIn& in)
{
    size_t len = in.pick(8);
    Bytes payload = in.exact(len);
    CScript s;
    s << OP_RETURN;
    if (!payload.empty()) s << payload;
    return s;
}

CAmount fuzz_amount(FuzzIn& in, bool allow_invalid)
{
    switch (in.pick(allow_invalid ? 8 : 5)) {
    case 0: return 0;
    case 1: return 1000;
    case 2: return 50000 + static_cast<CAmount>(in.u16());
    case 3: return MAX_MONEY / 4;
    case 4: return MAX_MONEY;
    case 5: return -1;
    case 6: return -1000;
    default: return MAX_MONEY + 1;
    }
}

uint256 fuzz_uint256(FuzzIn& in)
{
    uint256 h;
    uint8_t tag = in.u8();
    std::memset(h.begin(), 0, 32);
    h.begin()[0] = tag;
    h.begin()[1] = in.u8();
    h.begin()[31] = in.u8();
    return h;
}

CTransactionRef make_prev_tx(FuzzIn& in, uint32_t vout_idx, const CTxOut& target_out)
{
    CMutableTransaction prev;
    prev.version = 2;
    prev.nLockTime = 0;
    CTxIn pin;
    pin.prevout.hash = Txid::FromUint256(fuzz_uint256(in));
    pin.prevout.n = 0;
    pin.nSequence = CTxIn::SEQUENCE_FINAL;
    prev.vin.push_back(pin);
    for (uint32_t j = 0; j <= vout_idx; ++j) {
        if (j == vout_idx) {
            prev.vout.push_back(target_out);
        } else {
            prev.vout.push_back(CTxOut(1000, make_p2a_script()));
        }
    }
    return MakeTransactionRef(std::move(prev));
}

void write_kv(DataStream& ds, const Bytes& k, const Bytes& v)
{
    ds << k;
    ds << v;
}

Bytes make_unknown_key(FuzzIn& in)
{
    uint8_t kt = static_cast<uint8_t>(0x30 + (in.u8() % 0x80));
    Bytes k{kt};
    size_t extra = in.pick(4);
    for (size_t i = 0; i < extra; ++i) k.push_back(in.u8());
    return k;
}

Bytes make_proprietary_key(FuzzIn& in)
{
    DataStream ks;
    WriteCompactSize(ks, PSBT_GLOBAL_PROPRIETARY);
    Bytes ident = in.exact(1 + in.pick(3));
    ks << ident;
    WriteCompactSize(ks, in.u8() % 16);
    if (in.bit()) {
        uint8_t extra = in.u8();
        ks << extra;
    }
    const auto* p = reinterpret_cast<const uint8_t*>(ks.data());
    return Bytes(p, p + ks.size());
}

PartiallySignedTransaction build_valid_psbt(FuzzIn& in, bool allow_invalid_amounts, bool allow_unspendable, bool allow_conflict_locktime)
{
    uint32_t psbt_ver = in.bit() ? 2 : 0;
    size_t n_in = (psbt_ver == 0) ? (1 + in.pick(3)) : in.pick(4);
    size_t n_out = in.pick(4);

    CMutableTransaction base;
    base.version = 1 + (in.u8() % 3);
    base.nLockTime = in.bit() ? 0 : in.u32();
    for (size_t i = 0; i < n_in; ++i) {
        CTxIn tin;
        tin.prevout.hash = Txid::FromUint256(fuzz_uint256(in));
        tin.prevout.n = static_cast<uint32_t>(in.pick(2));
        tin.nSequence = in.bit() ? CTxIn::SEQUENCE_FINAL : in.u32();
        base.vin.push_back(tin);
    }
    for (size_t i = 0; i < n_out; ++i) {
        CAmount amt = fuzz_amount(in, allow_invalid_amounts);
        CScript spk = in.bit() ? make_p2a_script() : make_p2wpkh_script(in);
        base.vout.push_back(CTxOut(amt, spk));
    }

    PartiallySignedTransaction psbt(base, psbt_ver);
    if (psbt_ver == 2) {
        if (in.bit()) psbt.fallback_locktime = std::nullopt;
        if (in.bit()) psbt.m_tx_modifiable = std::bitset<8>(in.u8());
    }

    if (in.bit()) {
        Bytes uk = make_unknown_key(in);
        psbt.unknown.emplace(uk, in.exact(in.pick(6)));
    }
    if (in.bit()) {
        PSBTProprietary prop;
        prop.key = make_proprietary_key(in);
        SpanReader sk{prop.key};
        (void)ReadCompactSize(sk);
        sk >> prop.identifier;
        prop.subtype = ReadCompactSize(sk);
        prop.value = in.exact(in.pick(5));
        psbt.m_proprietary.insert(prop);
    }

    for (size_t i = 0; i < psbt.inputs.size(); ++i) {
        PSBTInput& inp = psbt.inputs[i];
        uint8_t tmpl = in.u8() % 8;
        CScript spk;
        Bytes preimage;
        CScript wscript;
        std::array<uint8_t, 32> h_pre{};

        if (tmpl == 0) {
            spk = make_p2a_script();
        } else if (tmpl == 1 || tmpl == 2) {
            if (tmpl == 2 && in.pick(8) == 0) {
                spk = CScript() << OP_0 << Bytes(32, 0);
            } else {
                preimage = in.exact(32);
                h_pre = sha256_bytes(preimage);
                wscript = make_sha256_miniscript(h_pre);
                spk = make_p2wsh_script(wscript);
            }
        } else if (tmpl == 3) {
            spk = make_p2pk_script();
        } else if (tmpl == 4) {
            spk = make_p2pkh_script(in);
        } else if (tmpl == 5) {
            spk = make_p2wpkh_script(in);
        } else if (tmpl == 6) {
            spk = make_p2sh_script(in);
        } else {
            spk = allow_unspendable ? make_op_return_script(in) : make_p2a_script();
        }

        CAmount utxo_amt = fuzz_amount(in, allow_invalid_amounts);
        CTxOut utxo(utxo_amt, spk);

        uint8_t utxo_mode = in.u8() % 4;
        if (utxo_mode == 1) {
            auto prev_tx = make_prev_tx(in, inp.prev_out, utxo);
            inp.prev_txid = prev_tx->GetHash();
            inp.non_witness_utxo = prev_tx;
        } else if (utxo_mode == 2) {
            if (!utxo.IsNull()) {
                inp.witness_utxo = utxo;
            }
        } else if (utxo_mode == 3) {
            auto prev_tx = make_prev_tx(in, inp.prev_out, utxo);
            inp.prev_txid = prev_tx->GetHash();
            inp.non_witness_utxo = prev_tx;
            if (!utxo.IsNull()) {
                inp.witness_utxo = utxo;
            }
        }

        if ((tmpl == 1 || tmpl == 2) && !wscript.empty()) {
            uint8_t stage = in.u8() % 4;
            if (stage == 1) {
                inp.witness_script = wscript;
            } else if (stage == 2) {
                inp.witness_script = wscript;
                uint256 h256{std::span<const uint8_t>{h_pre}};
                inp.sha256_preimages.emplace(h256, preimage);
            } else if (stage == 3) {
                inp.final_script_witness = CScriptWitness({preimage, std::vector<unsigned char>(wscript.begin(), wscript.end())});
            }
        } else if (tmpl == 0 && in.pick(5) == 0) {
            inp.final_script_sig = CScript() << OP_0;
        }

        if (inp.final_script_sig.empty() && inp.final_script_witness.empty()) {
            if (in.pick(4) == 0) {
                inp.sighash_type = in.bit() ? SIGHASH_ALL : SIGHASH_NONE;
            }
            if (in.pick(5) == 0 && inp.redeem_script.empty()) {
                Bytes rs = in.exact(1 + in.pick(6));
                inp.redeem_script = CScript(rs.begin(), rs.end());
            }
            if (in.pick(5) == 0) {
                uint256 h256 = fuzz_uint256(in);
                inp.hash256_preimages.emplace(h256, in.exact(in.pick(5)));
            }
            if (in.pick(6) == 0) {
                inp.m_tap_key_sig = in.exact(in.bit() ? 64 : 65);
            }
            if (in.pick(4) == 0) {
                inp.m_tap_internal_key = XOnlyPubKey{in.exact(32)};
            }
            if (in.pick(4) == 0) {
                inp.m_tap_merkle_root = fuzz_uint256(in);
            }
        }

        if (psbt_ver == 2) {
            if (in.bit()) inp.sequence = std::nullopt;
            if (allow_conflict_locktime) {
                uint8_t lm = in.u8() % 4;
                if (lm == 1) inp.time_locktime = LOCKTIME_THRESHOLD + in.u16();
                else if (lm == 2) inp.height_locktime = 1 + in.u16();
                else if (lm == 3) {
                    inp.time_locktime = LOCKTIME_THRESHOLD + in.u16();
                    inp.height_locktime = 1 + in.u16();
                }
            } else {
                if (in.pick(3) == 0) inp.height_locktime = 1 + in.u16();
            }
        }

        if (in.pick(4) == 0) {
            inp.unknown.emplace(make_unknown_key(in), in.exact(in.pick(5)));
        }
    }

    for (size_t i = 0; i < psbt.outputs.size(); ++i) {
        PSBTOutput& out = psbt.outputs[i];
        if (in.pick(4) == 0) {
            Bytes rs = in.exact(1 + in.pick(5));
            out.redeem_script = CScript(rs.begin(), rs.end());
        }
        if (in.pick(4) == 0) {
            Bytes ws = in.exact(1 + in.pick(5));
            out.witness_script = CScript(ws.begin(), ws.end());
        }
        if (in.pick(4) == 0) {
            out.m_tap_internal_key = XOnlyPubKey{in.exact(32)};
        }
        if (in.pick(4) == 0) {
            out.unknown.emplace(make_unknown_key(in), in.exact(in.pick(5)));
        }
    }

    return psbt;
}

Bytes build_corrupted_wire(FuzzIn& in)
{
    uint8_t kind = in.u8() % 11;
    if (kind == 0) {
        PartiallySignedTransaction psbt = build_valid_psbt(in, true, true, true);
        return serialize_psbt(psbt);
    }
    if (kind == 1) {
        PartiallySignedTransaction psbt = build_valid_psbt(in, false, false, false);
        Bytes b = serialize_psbt(psbt);
        if (!b.empty()) b[in.pick(std::min<size_t>(5, b.size()))] ^= 0x01;
        return b;
    }
    if (kind == 2) {
        DataStream ds;
        ds << PSBT_MAGIC_BYTES;
        Bytes k = make_unknown_key(in);
        write_kv(ds, k, in.exact(2));
        write_kv(ds, k, in.exact(3));
        ds << PSBT_SEPARATOR;
        const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
        return Bytes(p, p + ds.size());
    }
    if (kind == 3) {
        PartiallySignedTransaction psbt = build_valid_psbt(in, false, false, false);
        Bytes b = serialize_psbt(psbt);
        b.push_back(in.u8());
        return b;
    }
    if (kind == 4) {
        DataStream ds;
        ds << PSBT_MAGIC_BYTES;
        uint32_t bad_ver = in.bit() ? 1 : (3 + in.u8());
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_VERSION));
        SerializeToVector(ds, bad_ver);
        ds << PSBT_SEPARATOR;
        const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
        return Bytes(p, p + ds.size());
    }
    if (kind == 5) {
        DataStream ds;
        ds << PSBT_MAGIC_BYTES;
        ds << PSBT_SEPARATOR;
        const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
        return Bytes(p, p + ds.size());
    }
    if (kind == 6) {
        CMutableTransaction tx;
        tx.version = 2;
        CTxIn tin;
        tin.prevout.hash = Txid::FromUint256(fuzz_uint256(in));
        tin.prevout.n = 0;
        tin.scriptSig = CScript() << OP_1;
        tx.vin.push_back(tin);
        tx.vout.push_back(CTxOut(1000, make_p2a_script()));
        DataStream ds;
        ds << PSBT_MAGIC_BYTES;
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_UNSIGNED_TX));
        SerializeToVector(ds, TX_NO_WITNESS(tx));
        ds << PSBT_SEPARATOR;
        ds << PSBT_SEPARATOR;
        ds << PSBT_SEPARATOR;
        const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
        return Bytes(p, p + ds.size());
    }
    if (kind == 7) {
        DataStream ds;
        ds << PSBT_MAGIC_BYTES;
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_TX_VERSION));
        SerializeToVector(ds, static_cast<uint32_t>(2));
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_INPUT_COUNT));
        SerializeToVector(ds, CompactSizeWriter(1));
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_OUTPUT_COUNT));
        SerializeToVector(ds, CompactSizeWriter(0));
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_VERSION));
        SerializeToVector(ds, static_cast<uint32_t>(2));
        ds << PSBT_SEPARATOR;
        Bytes dk = make_unknown_key(in);
        write_kv(ds, dk, Bytes{1});
        write_kv(ds, dk, Bytes{2});
        ds << PSBT_SEPARATOR;
        const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
        return Bytes(p, p + ds.size());
    }
    if (kind == 8) {
        DataStream ds;
        ds << PSBT_MAGIC_BYTES;
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_TX_VERSION));
        SerializeToVector(ds, static_cast<uint32_t>(2));
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_INPUT_COUNT));
        SerializeToVector(ds, CompactSizeWriter(1));
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_OUTPUT_COUNT));
        SerializeToVector(ds, CompactSizeWriter(0));
        SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_VERSION));
        SerializeToVector(ds, static_cast<uint32_t>(2));
        ds << PSBT_SEPARATOR;
        SerializeToVector(ds, CompactSizeWriter(PSBT_IN_PREVIOUS_TXID));
        SerializeToVector(ds, fuzz_uint256(in));
        SerializeToVector(ds, CompactSizeWriter(PSBT_IN_OUTPUT_INDEX));
        SerializeToVector(ds, static_cast<uint32_t>(0));
        if (in.bit()) {
            SerializeToVector(ds, CompactSizeWriter(PSBT_IN_REQUIRED_TIME_LOCKTIME));
            SerializeToVector(ds, static_cast<uint32_t>(LOCKTIME_THRESHOLD - 1));
        } else {
            SerializeToVector(ds, CompactSizeWriter(PSBT_IN_REQUIRED_HEIGHT_LOCKTIME));
            SerializeToVector(ds, static_cast<uint32_t>(in.bit() ? 0 : LOCKTIME_THRESHOLD));
        }
        ds << PSBT_SEPARATOR;
        const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
        return Bytes(p, p + ds.size());
    }
    if (kind == 9) {
        PartiallySignedTransaction psbt = build_valid_psbt(in, false, false, false);
        Bytes b = serialize_psbt(psbt);
        if (b.size() > 1) {
            b.resize(in.pick(b.size()));
        }
        return b;
    }
    DataStream ds;
    ds << PSBT_MAGIC_BYTES;
    SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_TX_VERSION));
    SerializeToVector(ds, static_cast<uint32_t>(2));
    SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_INPUT_COUNT));
    SerializeToVector(ds, CompactSizeWriter(0));
    SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_OUTPUT_COUNT));
    SerializeToVector(ds, CompactSizeWriter(1));
    SerializeToVector(ds, CompactSizeWriter(PSBT_GLOBAL_VERSION));
    SerializeToVector(ds, static_cast<uint32_t>(2));
    ds << PSBT_SEPARATOR;
    Bytes dk = make_unknown_key(in);
    write_kv(ds, dk, Bytes{1});
    write_kv(ds, dk, Bytes{2});
    ds << PSBT_SEPARATOR;
    const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
    return Bytes(p, p + ds.size());
}

void fuzz_codec(FuzzIn& in)
{
    Bytes wire = build_corrupted_wire(in);
    Wr rec;
    rec.lenBytes(wire);

    Wr core;
    auto res = DecodeRawPSBT(std::as_bytes(std::span{wire}));
    if (!res) {
        if (g_cal_skip_dup_key && util::ErrorString(res).original.find("Duplicate Key") != std::string::npos) {
            core.u8(1);
        } else {
            core.u8(0);
        }
    } else {
        const PartiallySignedTransaction& psbt = *res;
        core.u8(1);
        core.u32(psbt.GetVersion());
        core.u32(static_cast<uint32_t>(psbt.inputs.size()));
        core.u32(static_cast<uint32_t>(psbt.outputs.size()));
        core.u32(static_cast<uint32_t>(CountPSBTUnsignedInputs(psbt)));
        core.optU32(psbt.ComputeTimeLock());
        auto uid = psbt.GetUniqueID();
        if (!uid) {
            core.u8(0);
        } else {
            core.u8(1);
            core.raw(uid->ToUint256().begin(), 32);
        }
        core.lenBytes(serialize_psbt(psbt));
    }

    check_eq("codec", core.b, call(lean_psbt_codec, rec));
}

PartiallySignedTransaction mutate_sibling_psbt(FuzzIn& in, const PartiallySignedTransaction& base)
{
    PartiallySignedTransaction sibling = base;
    if (sibling.GetVersion() == 2 && in.bit()) {
        sibling.m_tx_modifiable = std::bitset<8>(in.u8());
    }
    if (in.bit()) {
        sibling.unknown.emplace(make_unknown_key(in), in.exact(in.pick(5)));
    }
    if (in.bit()) {
        PSBTProprietary prop;
        prop.key = make_proprietary_key(in);
        SpanReader sk{prop.key};
        (void)ReadCompactSize(sk);
        sk >> prop.identifier;
        prop.subtype = ReadCompactSize(sk);
        prop.value = in.exact(in.pick(4));
        sibling.m_proprietary.insert(prop);
    }
    for (auto& inp : sibling.inputs) {
        if (in.bit()) {
            inp.unknown.emplace(make_unknown_key(in), in.exact(in.pick(4)));
        }
        if (inp.final_script_sig.empty() && inp.final_script_witness.empty()) {
            if (in.pick(3) == 0 && inp.redeem_script.empty()) {
                Bytes rs = in.exact(1 + in.pick(4));
                inp.redeem_script = CScript(rs.begin(), rs.end());
            }
            if (in.pick(3) == 0 && inp.sighash_type == std::nullopt) {
                inp.sighash_type = SIGHASH_ALL;
            }
            if (in.pick(4) == 0 && inp.m_tap_internal_key.IsNull()) {
                inp.m_tap_internal_key = XOnlyPubKey{in.exact(32)};
            }
            if (in.pick(4) == 0 && inp.m_tap_merkle_root.IsNull()) {
                inp.m_tap_merkle_root = fuzz_uint256(in);
            }
        }
        if (sibling.GetVersion() == 2 && in.bit()) {
            inp.sequence = in.u32();
        }
    }
    for (auto& out : sibling.outputs) {
        if (in.bit()) {
            out.unknown.emplace(make_unknown_key(in), in.exact(in.pick(4)));
        }
        if (in.pick(3) == 0 && out.redeem_script.empty()) {
            Bytes rs = in.exact(1 + in.pick(4));
            out.redeem_script = CScript(rs.begin(), rs.end());
        }
        if (in.pick(4) == 0 && out.m_tap_internal_key.IsNull()) {
            out.m_tap_internal_key = XOnlyPubKey{in.exact(32)};
        }
    }
    return sibling;
}

void fuzz_merge(FuzzIn& in)
{
    uint8_t op = in.bit() ? 1 : 0;
    size_t count = (op == 0) ? 2 : (1 + in.pick(3));
    PartiallySignedTransaction first = build_valid_psbt(in, false, false, true);
    std::vector<PartiallySignedTransaction> psbts;
    psbts.push_back(first);
    for (size_t i = 1; i < count; ++i) {
        if (in.pick(3) == 0) {
            psbts.push_back(build_valid_psbt(in, false, false, true));
        } else {
            psbts.push_back(mutate_sibling_psbt(in, first));
        }
    }

    Wr rec;
    rec.u8(op);
    rec.u32(static_cast<uint32_t>(psbts.size()));
    for (const auto& p : psbts) {
        rec.lenBytes(serialize_psbt(p));
    }

    Wr core;
    if (op == 0) {
        PartiallySignedTransaction merged = psbts[0];
        bool ok = merged.Merge(psbts[1]);
        if (!ok && g_cal_merge_ignore_txid &&
            psbts[0].GetVersion() == psbts[1].GetVersion() &&
            psbts[0].GetUniqueID() != psbts[1].GetUniqueID()) {
            core.u8(1);
            core.lenBytes(serialize_psbt(merged));
        } else if (!ok) {
            core.u8(0);
        } else {
            core.u8(1);
            core.lenBytes(serialize_psbt(merged));
        }
    } else {
        auto combined = CombinePSBTs(psbts);
        if (!combined) {
            core.u8(0);
        } else {
            core.u8(1);
            core.lenBytes(serialize_psbt(*combined));
        }
    }

    check_eq("merge", core.b, call(lean_psbt_merge, rec));
}

void fuzz_finalize(FuzzIn& in)
{
    PartiallySignedTransaction psbt = build_valid_psbt(in, false, false, true);
    Bytes wire = serialize_psbt(psbt);

    Wr rec;
    rec.lenBytes(wire);

    Wr core;
    core.u8(1);
    core.u32(static_cast<uint32_t>(psbt.inputs.size()));
    auto txdata_opt = PrecomputePSBTData(psbt);
    for (unsigned int i = 0; i < psbt.inputs.size(); ++i) {
        const PSBTInput& inp = psbt.inputs[i];
        core.bl(PSBTInputSigned(inp));
        core.bl(PSBTInputSignedAndVerified(psbt, i, txdata_opt ? &*txdata_opt : nullptr));
        core.bl(inp.HasSignatures());
        CTxOut dummy_utxo;
        core.bl(inp.GetUTXO(dummy_utxo));
    }
    core.u32(static_cast<uint32_t>(CountPSBTUnsignedInputs(psbt)));

    PartiallySignedTransaction psbt_fin = psbt;
    bool fin_ok = FinalizePSBT(psbt_fin);
    core.bl(fin_ok);
    core.lenBytes(serialize_psbt(psbt_fin));

    PartiallySignedTransaction psbt_ext = psbt;
    CMutableTransaction extracted;
    bool ext_ok = FinalizeAndExtractPSBT(psbt_ext, extracted);
    if (!ext_ok) {
        core.u8(0);
    } else {
        core.u8(1);
        core.lenBytes(serialize_tx_witness(extracted));
    }

    check_eq("finalize", core.b, call(lean_psbt_finalize, rec));
}

void fuzz_analyze(FuzzIn& in)
{
    PartiallySignedTransaction psbt = build_valid_psbt(in, true, true, true);
    Bytes wire = serialize_psbt(psbt);

    Wr rec;
    rec.lenBytes(wire);

    node::PSBTAnalysis res = node::AnalyzePSBT(psbt);
    Wr core;
    core.u8(1);
    if (g_cal_analyze_skip_fee_check && res.error == "PSBT is not valid. Output amount invalid") {
        core.bl(true);
        core.u8(role_rank(PSBTRole::EXTRACTOR));
        core.optI64(0);
        core.optU64(std::nullopt);
        core.optI64(std::nullopt);
        core.u32(0);
    } else {
        core.bl(res.error.empty());
        core.u8(role_rank(res.next));
        core.optI64(res.fee);
        core.optU64(res.estimated_vsize ? std::optional<uint64_t>(*res.estimated_vsize) : std::nullopt);
        core.optI64(res.estimated_feerate ? std::optional<int64_t>(res.estimated_feerate->GetFeePerK()) : std::nullopt);
        core.u32(static_cast<uint32_t>(res.inputs.size()));
        for (const auto& ia : res.inputs) {
            core.bl(ia.has_utxo);
            core.bl(ia.is_final);
            core.u8(role_rank(ia.next));
            core.bl(!ia.missing_pubkeys.empty());
            core.bl(!ia.missing_sigs.empty());
            if (ia.missing_redeem_script.IsNull()) {
                core.u32(0);
            } else {
                core.lenBytes(ia.missing_redeem_script.begin(), 20);
            }
            if (ia.missing_witness_script.IsNull()) {
                core.u32(0);
            } else {
                core.lenBytes(ia.missing_witness_script.begin(), 32);
            }
        }
    }

    check_eq("analyze", core.b, call(lean_psbt_analyze, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 2) return 0;
    FuzzIn in(data, size);
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 4);
    switch (mode) {
    case 0: fuzz_codec(in); break;
    case 1: fuzz_merge(in); break;
    case 2: fuzz_finalize(in); break;
    default: fuzz_analyze(in); break;
    }
    return 0;
}
