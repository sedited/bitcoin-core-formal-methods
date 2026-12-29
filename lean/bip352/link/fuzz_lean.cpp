#include <addresstype.h>
#include <bech32.h>
#include <chainparams.h>
#include <coins.h>
#include <common/args.h>
#include <common/bip352.h>
#include <hash.h>
#include <key.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <script/script.h>
#include <script/solver.h>
#include <streams.h>
#include <uint256.h>
#include <util/chaintype.h>
#include <util/strencodings.h>
#include <util/translation.h>

#include <lean/lean.h>
#include <lean_fuzz_common.h>

const TranslateFn G_TRANSLATION_FUN{nullptr};

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <variant>
#include <vector>

extern "C" {
lean_object* initialize_bip352_Bip352_Ffi(uint8_t builtin);
lean_object* lean_bip352_decode_addr(lean_object* rec);
lean_object* lean_bip352_outpoint_cmp(lean_object* rec);
lean_object* lean_bip352_input_pubkey(lean_object* rec);
lean_object* lean_bip352_prevouts_summary(lean_object* rec);
lean_object* lean_bip352_send_receive(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_wrong_hrp = false;
bool g_cal_no_bswap = false;
bool g_cal_skip_nums_h = false;
bool g_cal_swap_scan_spend = false;

std::unique_ptr<ECC_Context> g_ecc;
std::unique_ptr<const CChainParams> g_main_params;
std::unique_ptr<const CChainParams> g_test_params;
std::unique_ptr<const CChainParams> g_regtest_params;

void ensure_init()
{
    lean_fuzz::ensure_init(initialize_bip352_Bip352_Ffi, [] {
        g_ecc = std::make_unique<ECC_Context>();
        ArgsManager args;
        g_main_params = CreateChainParams(args, ChainType::MAIN);
        g_test_params = CreateChainParams(args, ChainType::TESTNET);
        g_regtest_params = CreateChainParams(args, ChainType::REGTEST);
        g_forced_mode = lean_fuzz::forced_mode({
            "decode_addr",
            "outpoint_cmp",
            "input_pubkey",
            "prevouts_summary",
            "send_receive",
        });
        g_cal_wrong_hrp = lean_fuzz::cal_eq("wrong_hrp");
        g_cal_no_bswap = lean_fuzz::cal_eq("no_bswap");
        g_cal_skip_nums_h = lean_fuzz::cal_eq("skip_nums_h");
        g_cal_swap_scan_spend = lean_fuzz::cal_eq("swap_scan_spend");
    });
}

struct Wr : lean_fuzz::Wr {
    void outpoint(const COutPoint& op)
    {
        raw(UCharCast(op.hash.data()), 32);
        u32(op.n);
    }
    void txin(const CTxIn& inp)
    {
        outpoint(inp.prevout);
        bytes(inp.scriptSig.data(), inp.scriptSig.size());
        u32(static_cast<uint32_t>(inp.scriptWitness.size()));
        for (const auto& item : inp.scriptWitness) {
            bytes(item.data(), item.size());
        }
    }
    void dest(const bip352::SilentPaymentsDestination& d)
    {
        u8(d.GetVersion());
        bytes(d.GetScanPubKey().data(), d.GetScanPubKey().size());
        bytes(d.GetSpendPubKey().data(), d.GetSpendPubKey().size());
        auto ext = d.GetExtensionData();
        bytes(ext.data(), ext.size());
    }
};

CKey make_valid_key(FuzzIn& in)
{
    Bytes raw = in.exact(32);
    CKey key;
    key.Set(raw.begin(), raw.end(), true);
    if (!key.IsValid()) {
        raw[31] = static_cast<uint8_t>((raw[31] & 0x7f) | 1);
        raw[0] &= 0x7f;
        key.Set(raw.begin(), raw.end(), true);
    }
    return key;
}

CKey make_maybe_invalid_key(FuzzIn& in)
{
    uint8_t kind = in.u8() % 8;
    if (kind == 0) {
        Bytes z(32, 0);
        CKey k;
        k.Set(z.begin(), z.end(), true);
        return k;
    }
    if (kind == 1) {
        Bytes f(32, 0xff);
        CKey k;
        k.Set(f.begin(), f.end(), true);
        return k;
    }
    return make_valid_key(in);
}

CPubKey make_valid_pubkey(FuzzIn& in)
{
    return make_valid_key(in).GetPubKey();
}

XOnlyPubKey make_valid_xonly(FuzzIn& in)
{
    return XOnlyPubKey{make_valid_pubkey(in)};
}

COutPoint make_outpoint(FuzzIn& in, bool non_null)
{
    Bytes h = in.exact(32);
    if (in.u8() % 3 == 0) {
        uint8_t fill = in.u8() % 4;
        std::fill(h.begin(), h.begin() + 30, fill);
    }
    uint32_t vout = in.u32();
    COutPoint op{Txid::FromUint256(uint256{h}), vout};
    if (non_null && op.IsNull()) {
        op.n = 0;
    }
    return op;
}

const CChainParams& pick_params(uint8_t idx)
{
    switch (idx % 3) {
    case 0: return *g_main_params;
    case 1: return *g_test_params;
    default: return *g_regtest_params;
    }
}

std::string encode_sp_addr_core(const std::string& hrp, uint8_t ver, const Bytes& payload, bech32::Encoding enc)
{
    std::vector<uint8_t> data5;
    data5.push_back(ver);
    ConvertBits<8, 5, true>([&](uint8_t c) { data5.push_back(c); }, payload.begin(), payload.end());
    return bech32::Encode(enc, hrp, data5);
}

void fuzz_decode_addr(FuzzIn& in)
{
    uint8_t net_idx = in.u8() % 3;
    const CChainParams& params = pick_params(net_idx);
    const CChainParams& core_params = g_cal_wrong_hrp ? pick_params(static_cast<uint8_t>((net_idx + 1) % 3)) : params;

    uint8_t kind = in.u8() % 10;
    std::string addr;
    if (kind == 0) {
        Bytes raw = in.rest_capped(1050);
        addr.assign(reinterpret_cast<const char*>(raw.data()), raw.size());
    } else {
        uint8_t ver = (kind == 1 || kind == 2 || kind == 3 || kind == 4) ? 0
                    : (kind == 5) ? static_cast<uint8_t>(1 + (in.u8() % 30))
                    : (kind == 6) ? 31
                    : static_cast<uint8_t>(in.u8() & 31);
        Bytes payload;
        if (kind == 7) {
            payload = in.take_upto(65);
        } else {
            CPubKey scan = (kind == 8) ? CPubKey(in.exact(33)) : make_valid_pubkey(in);
            CPubKey spend = (kind == 9) ? CPubKey(in.exact(33)) : make_valid_pubkey(in);
            payload.insert(payload.end(), scan.begin(), scan.end());
            payload.insert(payload.end(), spend.begin(), spend.end());
            if (ver > 0 || kind == 3) {
                Bytes ext = in.take_upto(32);
                payload.insert(payload.end(), ext.begin(), ext.end());
            }
        }
        bech32::Encoding enc = (kind == 2) ? bech32::Encoding::BECH32 : bech32::Encoding::BECH32M;
        std::string hrp = (kind == 4) ? pick_params(static_cast<uint8_t>((net_idx + 1) % 3)).SilentPaymentsHRP() : params.SilentPaymentsHRP();
        addr = encode_sp_addr_core(hrp, ver, payload, enc);
        if (in.u8() % 5 == 0 && !addr.empty()) {
            for (char& c : addr) {
                if (c >= 'a' && c <= 'z') c = static_cast<char>(c - 'a' + 'A');
            }
        } else if (in.u8() % 7 == 0 && !addr.empty()) {
            size_t pos = in.u16() % addr.size();
            addr[pos] = static_cast<char>(in.u8());
        }
    }

    Wr rec;
    rec.str(params.SilentPaymentsHRP());
    rec.str(addr);

    auto res = bip352::DecodeSilentPaymentsAddress(addr, core_params);
    Wr core;
    if (!res.has_value()) {
        core.u8(0);
    } else {
        core.u8(1);
        core.dest(*res);
        Bytes raw_payload;
        raw_payload.insert(raw_payload.end(), res->GetScanPubKey().begin(), res->GetScanPubKey().end());
        raw_payload.insert(raw_payload.end(), res->GetSpendPubKey().begin(), res->GetSpendPubKey().end());
        auto ext = res->GetExtensionData();
        raw_payload.insert(raw_payload.end(), ext.begin(), ext.end());
        std::string reenc = encode_sp_addr_core(params.SilentPaymentsHRP(), res->GetVersion(), raw_payload, bech32::Encoding::BECH32M);
        if (reenc.size() > bech32::CharLimit::SILENT_PAYMENTS) {
            core.u8(0);
        } else {
            core.u8(1);
            core.str(reenc);
        }
    }

    check_eq("decode_addr", core.b, call(lean_bip352_decode_addr, rec));
}

void fuzz_outpoint_cmp(FuzzIn& in)
{
    COutPoint a = make_outpoint(in, false);
    COutPoint b = make_outpoint(in, false);
    if (in.bit()) b.hash = a.hash;
    size_t cnt = in.u8() % 9;
    std::vector<COutPoint> ops;
    ops.reserve(cnt);
    for (size_t i = 0; i < cnt; ++i) {
        COutPoint op = make_outpoint(in, false);
        if (i > 0 && in.bit()) op.hash = ops[0].hash;
        ops.push_back(op);
    }

    Wr rec;
    rec.outpoint(a);
    rec.outpoint(b);
    rec.u32(static_cast<uint32_t>(ops.size()));
    for (const auto& op : ops) rec.outpoint(op);

    auto cmp = [&](const COutPoint& x, const COutPoint& y) -> bool {
        if (g_cal_no_bswap) {
            if (x.hash != y.hash) return x.hash < y.hash;
            return x.n < y.n;
        }
        return bip352::BIP352Comparator{}(x, y);
    };

    Wr core;
    core.bl(cmp(a, b));
    core.bl(cmp(b, a));
    if (ops.empty()) {
        core.u8(0);
    } else {
        auto it = std::min_element(ops.begin(), ops.end(), cmp);
        core.u8(1);
        core.outpoint(*it);
    }

    check_eq("outpoint_cmp", core.b, call(lean_bip352_outpoint_cmp, rec));
}

std::pair<CTxIn, CScript> make_input_and_spk(FuzzIn& in, uint8_t kind)
{
    CTxIn txin;
    txin.prevout = make_outpoint(in, true);
    CScript spk;
    std::vector<std::vector<unsigned char>> wit;

    switch (kind % 12) {
    case 0: {
        XOnlyPubKey xpk = in.u8() % 6 == 0 ? XOnlyPubKey{in.exact(32)} : make_valid_xonly(in);
        spk = GetScriptForDestination(WitnessV1Taproot{xpk});
        wit.push_back(in.exact(64));
        if (in.bit()) {
            Bytes annex{0x50};
            Bytes rest = in.take_upto(8);
            annex.insert(annex.end(), rest.begin(), rest.end());
            wit.push_back(annex);
        }
        break;
    }
    case 1: {
        XOnlyPubKey xpk = make_valid_xonly(in);
        spk = GetScriptForDestination(WitnessV1Taproot{xpk});
        wit.push_back(in.take_upto(16));
        wit.push_back(in.take_upto(16));
        Bytes ctrl;
        ctrl.push_back(in.bit() ? 0xc0 : 0xc1);
        if (in.bit()) {
            ctrl.insert(ctrl.end(), WitnessV1Taproot::NUMS_H.begin(), WitnessV1Taproot::NUMS_H.end());
        } else {
            XOnlyPubKey ik = make_valid_xonly(in);
            ctrl.insert(ctrl.end(), ik.begin(), ik.end());
        }
        size_t nodes = in.u8() % 3;
        for (size_t i = 0; i < nodes; ++i) {
            Bytes node = in.exact(32);
            ctrl.insert(ctrl.end(), node.begin(), node.end());
        }
        if (in.u8() % 5 == 0) ctrl.push_back(0x42);
        wit.push_back(ctrl);
        if (in.bit()) {
            wit.push_back({0x50, 0x01});
        }
        break;
    }
    case 2: {
        XOnlyPubKey xpk = make_valid_xonly(in);
        spk = GetScriptForDestination(WitnessV1Taproot{xpk});
        if (in.bit()) {
            wit.push_back({0x50});
        }
        break;
    }
    case 3: {
        CPubKey pk = make_valid_pubkey(in);
        spk = GetScriptForDestination(WitnessV0KeyHash{pk});
        if (in.u8() % 6 != 0) {
            wit.push_back(in.take_upto(72));
            if (in.u8() % 5 == 0) {
                wit.push_back(in.take_upto(65));
            } else {
                wit.push_back(Bytes(pk.begin(), pk.end()));
            }
        }
        break;
    }
    case 4: {
        CPubKey pk = make_valid_pubkey(in);
        spk = GetScriptForDestination(PKHash{pk});
        if (in.bit()) {
            txin.scriptSig << in.take_upto(16) << OP_DROP;
        }
        if (in.bit()) {
            txin.scriptSig << in.exact(33);
        }
        txin.scriptSig << in.take_upto(72);
        if (in.u8() % 5 != 0) {
            txin.scriptSig << ToByteVector(pk);
        }
        if (in.bit()) {
            txin.scriptSig << in.take_upto(8);
        }
        break;
    }
    case 5: {
        CPubKey pk = make_valid_pubkey(in);
        CScript redeem = GetScriptForDestination(WitnessV0KeyHash{pk});
        spk = GetScriptForDestination(ScriptHash{redeem});
        if (in.u8() % 6 == 0) {
            Bytes raw_sig = in.take_upto(32);
            txin.scriptSig = CScript(raw_sig.begin(), raw_sig.end());
        } else {
            txin.scriptSig << std::vector<unsigned char>(redeem.begin(), redeem.end());
        }
        if (in.u8() % 6 != 0) {
            wit.push_back(in.take_upto(72));
            wit.push_back(Bytes(pk.begin(), pk.end()));
        }
        break;
    }
    case 6: {
        CPubKey pk = make_valid_pubkey(in);
        CScript non_wpkh = GetScriptForDestination(PKHash{pk});
        spk = GetScriptForDestination(ScriptHash{non_wpkh});
        txin.scriptSig << std::vector<unsigned char>(non_wpkh.begin(), non_wpkh.end());
        wit.push_back(Bytes(pk.begin(), pk.end()));
        break;
    }
    case 7: {
        spk = GetScriptForDestination(WitnessUnknown{static_cast<unsigned int>(2 + (in.u8() % 15)), in.exact(32)});
        wit.push_back(in.take_upto(33));
        break;
    }
    case 8: {
        spk = CScript() << OP_RETURN << in.take_upto(20);
        break;
    }
    case 9: {
        CPubKey pk = make_valid_pubkey(in);
        spk = GetScriptForDestination(WitnessV0ScriptHash{CScript() << ToByteVector(pk) << OP_CHECKSIG});
        wit.push_back(Bytes(pk.begin(), pk.end()));
        break;
    }
    case 10: {
        CPubKey pk = make_valid_pubkey(in);
        spk = GetScriptForDestination(PKHash{pk});
        Bytes raw_sig = in.take_upto(40);
        txin.scriptSig = CScript(raw_sig.begin(), raw_sig.end());
        break;
    }
    default: {
        Bytes raw_spk = in.take_upto(40);
        Bytes raw_sig = in.take_upto(40);
        spk = CScript(raw_spk.begin(), raw_spk.end());
        txin.scriptSig = CScript(raw_sig.begin(), raw_sig.end());
        size_t nw = in.u8() % 4;
        for (size_t i = 0; i < nw; ++i) {
            wit.push_back(in.take_upto(40));
        }
        break;
    }
    }
    if (!wit.empty()) txin.scriptWitness = CScriptWitness{wit};
    return {txin, spk};
}

void fuzz_input_pubkey(FuzzIn& in)
{
    uint8_t kind = in.u8();
    auto [txin, spk] = make_input_and_spk(in, kind);

    Wr rec;
    rec.txin(txin);
    rec.bytes(spk.data(), spk.size());

    CTxIn core_txin = txin;
    if (g_cal_skip_nums_h && !core_txin.scriptWitness.empty()) {
        auto vecs = core_txin.scriptWitness.ToVectors();
        for (auto& item : vecs) {
            if (item.size() >= 33 && std::equal(WitnessV1Taproot::NUMS_H.begin(), WitnessV1Taproot::NUMS_H.end(), item.begin() + 1)) {
                item[1] ^= 1;
            }
        }
        core_txin.scriptWitness = CScriptWitness{vecs};
    }

    auto res = bip352::GetPubKeyFromInput(core_txin, spk);
    Wr core;
    if (!res.has_value()) {
        core.u8(0);
    } else if (std::holds_alternative<CPubKey>(*res)) {
        const auto& pk = std::get<CPubKey>(*res);
        core.u8(1);
        core.bytes(pk.data(), pk.size());
    } else {
        const auto& xpk = std::get<XOnlyPubKey>(*res);
        core.u8(2);
        core.bytes(xpk.data(), xpk.size());
    }

    check_eq("input_pubkey", core.b, call(lean_bip352_input_pubkey, rec));
}

void fuzz_prevouts_summary(FuzzIn& in)
{
    size_t n_vin = in.u8() % 4;
    std::vector<CTxIn> vin;
    std::map<COutPoint, Coin> coins;
    std::vector<std::pair<COutPoint, CScript>> coin_vec;

    for (size_t i = 0; i < n_vin; ++i) {
        uint8_t kind = in.u8() % 10;
        auto [txin, spk] = make_input_and_spk(in, kind);
        bool drop_coin = (in.u8() % 8 == 0);
        vin.push_back(txin);
        if (!drop_coin && coins.find(txin.prevout) == coins.end()) {
            coins.emplace(txin.prevout, Coin{CTxOut{0, spk}, 1, false});
            coin_vec.emplace_back(txin.prevout, spk);
        }
    }

    CKey scan_key = make_valid_key(in);
    CPubKey spend_pub = make_valid_pubkey(in);
    size_t n_outs = in.u8() % 3;
    std::vector<XOnlyPubKey> tx_outs;
    for (size_t i = 0; i < n_outs; ++i) {
        if (in.u8() % 4 == 0) {
            tx_outs.emplace_back(in.exact(32));
        } else {
            tx_outs.push_back(make_valid_xonly(in));
        }
    }

    Wr rec;
    rec.u32(static_cast<uint32_t>(vin.size()));
    for (const auto& inp : vin) rec.txin(inp);
    rec.u32(static_cast<uint32_t>(coin_vec.size()));
    for (const auto& [op, spk] : coin_vec) {
        rec.outpoint(op);
        rec.bytes(spk.data(), spk.size());
    }
    rec.bytes(UCharCast(scan_key.data()), scan_key.size());
    rec.bytes(spend_pub.data(), spend_pub.size());
    rec.u32(static_cast<uint32_t>(tx_outs.size()));
    for (const auto& o : tx_outs) rec.bytes(o.data(), o.size());

    auto sum_res = bip352::GetSilentPaymentsPrevoutsSummary(vin, coins);
    Wr core;
    if (!sum_res.has_value()) {
        core.u8(sum_res.error() == bip352::PrevoutsSummaryError::MISSING_COIN ? 1 : 2);
    } else {
        core.u8(0);
        bip352::SilentPaymentsReceiver receiver{scan_key, spend_pub};
        auto scan_res = receiver.Scan(*sum_res, tx_outs);
        if (!scan_res.has_value()) {
            core.u8(1);
        } else {
            core.u8(2);
            core.u32(static_cast<uint32_t>(scan_res->size()));
            for (const auto& fo : *scan_res) {
                core.bytes(fo.output.data(), fo.output.size());
                core.bytes(fo.tweak.data(), fo.tweak.size());
                if (!fo.label.has_value()) {
                    core.u8(0);
                } else {
                    core.u8(1);
                    DataStream ds{};
                    fo.label->Serialize(ds);
                    core.bytes(UCharCast(ds.data()), ds.size());
                }
            }
        }
    }

    check_eq("prevouts_summary", core.b, call(lean_bip352_prevouts_summary, rec));
}

void fuzz_send_receive(FuzzIn& in)
{
    size_t n_plain = in.u8() % 3;
    size_t n_tap = in.u8() % 3;
    if (n_plain == 0 && n_tap == 0) n_plain = 1;
    size_t n_inelig = in.u8() % 3;

    std::vector<CKey> plain_keys;
    std::vector<Bytes> plain_raw;
    for (size_t i = 0; i < n_plain; ++i) {
        CKey k = (in.u8() % 10 == 0) ? make_maybe_invalid_key(in) : make_valid_key(in);
        if (k.IsValid()) {
            plain_raw.emplace_back(UCharCast(k.begin()), UCharCast(k.end()));
        } else {
            plain_raw.emplace_back(32, 0);
        }
        plain_keys.push_back(k);
    }

    std::vector<KeyPair> tap_keypairs;
    std::vector<Bytes> tap_raw;
    for (size_t i = 0; i < n_tap; ++i) {
        CKey k = make_valid_key(in);
        tap_raw.emplace_back(UCharCast(k.begin()), UCharCast(k.end()));
        tap_keypairs.push_back(k.ComputeKeyPair(nullptr));
    }

    bool all_keys_ok = true;
    for (const auto& k : plain_keys) {
        if (!k.IsValid()) all_keys_ok = false;
    }

    std::vector<CTxIn> vin;
    std::map<COutPoint, Coin> coins;
    auto next_unique_op = [&]() -> COutPoint {
        COutPoint op = make_outpoint(in, true);
        while (coins.find(op) != coins.end()) {
            op.n += 1U;
            if (op.IsNull()) op.n = 0;
        }
        return op;
    };

    if (all_keys_ok) {
        for (size_t i = 0; i < plain_keys.size(); ++i) {
            COutPoint op = next_unique_op();
            CTxIn txin{op};
            CPubKey pk = plain_keys[i].GetPubKey();
            CScript spk;
            uint8_t ptype = in.u8() % 3;
            if (ptype == 0) {
                spk = GetScriptForDestination(WitnessV0KeyHash{pk});
                txin.scriptWitness = CScriptWitness{{Bytes(64, 0), Bytes(pk.begin(), pk.end())}};
            } else if (ptype == 1) {
                spk = GetScriptForDestination(PKHash{pk});
                txin.scriptSig << Bytes(71, 0x30) << ToByteVector(pk);
            } else {
                CScript redeem = GetScriptForDestination(WitnessV0KeyHash{pk});
                spk = GetScriptForDestination(ScriptHash{redeem});
                txin.scriptSig << std::vector<unsigned char>(redeem.begin(), redeem.end());
                txin.scriptWitness = CScriptWitness{{Bytes(71, 0x30), Bytes(pk.begin(), pk.end())}};
            }
            vin.push_back(txin);
            coins.emplace(op, Coin{CTxOut{0, spk}, 1, false});
        }
        for (size_t i = 0; i < tap_keypairs.size(); ++i) {
            COutPoint op = next_unique_op();
            CTxIn txin{op};
            CKey tk;
            tk.Set(tap_raw[i].begin(), tap_raw[i].end(), true);
            XOnlyPubKey xpk{tk.GetPubKey()};
            CScript spk = GetScriptForDestination(WitnessV1Taproot{xpk});
            txin.scriptWitness = CScriptWitness{{Bytes(64, 0)}};
            vin.push_back(txin);
            coins.emplace(op, Coin{CTxOut{0, spk}, 1, false});
        }
        for (size_t i = 0; i < n_inelig; ++i) {
            COutPoint op = next_unique_op();
            CTxIn txin{op};
            CScript spk;
            uint8_t itype = in.u8() % 4;
            if (itype == 0) {
                spk = CScript() << OP_RETURN << in.take_upto(16);
            } else if (itype == 1) {
                CPubKey pk = make_valid_pubkey(in);
                spk = GetScriptForDestination(WitnessV0ScriptHash{CScript() << ToByteVector(pk) << OP_CHECKSIG});
                txin.scriptWitness = CScriptWitness{{Bytes(pk.begin(), pk.end())}};
            } else if (itype == 2) {
                CPubKey pk = make_valid_pubkey(in);
                CScript non_wpkh = GetScriptForDestination(PKHash{pk});
                spk = GetScriptForDestination(ScriptHash{non_wpkh});
                txin.scriptSig << std::vector<unsigned char>(non_wpkh.begin(), non_wpkh.end());
            } else {
                XOnlyPubKey xpk = make_valid_xonly(in);
                spk = GetScriptForDestination(WitnessV1Taproot{xpk});
                Bytes ctrl;
                ctrl.push_back(0xc0);
                ctrl.insert(ctrl.end(), WitnessV1Taproot::NUMS_H.begin(), WitnessV1Taproot::NUMS_H.end());
                txin.scriptWitness = CScriptWitness{{Bytes(8, 1), Bytes(8, 2), ctrl}};
            }
            vin.push_back(txin);
            coins.emplace(op, Coin{CTxOut{0, spk}, 1, false});
        }
    }

    COutPoint smallest_op = make_outpoint(in, true);
    if (!vin.empty()) {
        auto sm = std::min_element(vin.begin(), vin.end(), [](const CTxIn& a, const CTxIn& b) {
            return bip352::BIP352Comparator{}(a.prevout, b.prevout);
        });
        smallest_op = sm->prevout;
    }

    CKey recv_scan = make_valid_key(in);
    CKey recv_spend = make_valid_key(in);
    CPubKey recv_scan_pub = recv_scan.GetPubKey();
    CPubKey recv_spend_pub = recv_spend.GetPubKey();

    bip352::SilentPaymentsReceiver receiver{recv_scan, recv_spend_pub};
    bip352::SilentPaymentsDestination base_dest = bip352::SilentPaymentsDestination::From(recv_scan_pub, recv_spend_pub).value();
    bip352::SilentPaymentsDestination chg_dest = receiver.GetChangeDestination();

    size_t n_labels = in.u8() % 3;
    std::vector<uint32_t> label_ms;
    std::vector<bip352::SilentPaymentsDestination> labeled_dests;
    for (size_t i = 0; i < n_labels; ++i) {
        uint32_t m = 1 + (in.u32() % 1000);
        label_ms.push_back(m);
        labeled_dests.push_back(receiver.GenerateLabeledAddress(m));
    }

    size_t n_dests = in.u8() % 4;
    std::map<size_t, bip352::SilentPaymentsDestination> sp_dests;
    std::map<size_t, bip352::SilentPaymentsDestination> core_sp_dests;
    size_t next_idx = 0;
    for (size_t i = 0; i < n_dests; ++i) {
        next_idx += 1 + (in.u8() % 4);
        uint8_t choice = in.u8() % 4;
        bip352::SilentPaymentsDestination d = base_dest;
        if (choice == 1) {
            d = chg_dest;
        } else if (choice == 2 && !labeled_dests.empty()) {
            d = labeled_dests[in.u8() % labeled_dests.size()];
        } else if (choice == 3) {
            d = bip352::SilentPaymentsDestination::From(make_valid_pubkey(in), make_valid_pubkey(in)).value();
        }
        sp_dests.emplace(next_idx, d);
        if (g_cal_swap_scan_spend) {
            auto swapped = bip352::SilentPaymentsDestination::From(d.GetSpendPubKey(), d.GetScanPubKey()).value();
            core_sp_dests.emplace(next_idx, swapped);
        } else {
            core_sp_dests.emplace(next_idx, d);
        }
    }

    size_t n_extra = in.u8() % 3;
    std::vector<XOnlyPubKey> extra_outs;
    for (size_t i = 0; i < n_extra; ++i) {
        if (in.u8() % 4 == 0) {
            extra_outs.emplace_back(in.exact(32));
        } else {
            extra_outs.push_back(make_valid_xonly(in));
        }
    }

    Wr rec;
    rec.u32(static_cast<uint32_t>(plain_raw.size()));
    for (const auto& k : plain_raw) rec.bytes(k);
    rec.u32(static_cast<uint32_t>(tap_raw.size()));
    for (const auto& k : tap_raw) rec.bytes(k);
    rec.outpoint(smallest_op);
    rec.u32(static_cast<uint32_t>(sp_dests.size()));
    for (const auto& [idx, d] : sp_dests) {
        rec.u32(static_cast<uint32_t>(idx));
        rec.dest(d);
    }
    rec.bytes(UCharCast(recv_scan.data()), recv_scan.size());
    rec.bytes(recv_spend_pub.data(), recv_spend_pub.size());
    rec.u32(static_cast<uint32_t>(label_ms.size()));
    for (uint32_t m : label_ms) rec.u32(m);
    rec.u32(static_cast<uint32_t>(extra_outs.size()));
    for (const auto& o : extra_outs) rec.bytes(o.data(), o.size());

    auto gen_res = bip352::GenerateSilentPaymentsTaprootDestinations(core_sp_dests, plain_keys, tap_keypairs, smallest_op);
    Wr core;
    if (!gen_res.has_value()) {
        core.u8(0);
    } else {
        core.u8(1);
        core.u32(static_cast<uint32_t>(gen_res->size()));
        for (const auto& [idx, tr] : *gen_res) {
            core.u32(static_cast<uint32_t>(idx));
            core.bytes(tr.data(), tr.size());
        }
    }

    core.u8(1);
    core.u8(1);
    core.dest(chg_dest);
    core.u32(static_cast<uint32_t>(labeled_dests.size()));
    for (const auto& d : labeled_dests) {
        core.u8(1);
        core.dest(d);
    }
    const auto& labels = receiver.GetLabels();
    core.u32(static_cast<uint32_t>(labels.size()));
    for (const auto& [lbl, twk] : labels) {
        DataStream ds{};
        lbl.Serialize(ds);
        core.bytes(UCharCast(ds.data()), ds.size());
        core.bytes(twk.data(), twk.size());
        auto parsed = bip352::SilentPaymentsLabel::Unserialize(ds);
        core.bl(parsed.has_value() && *parsed == lbl);
    }

    if (!all_keys_ok) {
        core.u8(0);
    } else {
        auto sum_res = bip352::GetSilentPaymentsPrevoutsSummary(vin, coins);
        if (!sum_res.has_value()) {
            core.u8(0);
        } else {
            std::vector<XOnlyPubKey> scan_outs;
            if (gen_res.has_value()) {
                for (const auto& [_, tr] : *gen_res) scan_outs.emplace_back(tr);
            }
            for (const auto& o : extra_outs) scan_outs.push_back(o);
            auto scan_res = receiver.Scan(*sum_res, scan_outs);
            if (!scan_res.has_value()) {
                core.u8(1);
            } else {
                core.u8(2);
                core.u32(static_cast<uint32_t>(scan_res->size()));
                for (const auto& fo : *scan_res) {
                    core.bytes(fo.output.data(), fo.output.size());
                    core.bytes(fo.tweak.data(), fo.tweak.size());
                    if (!fo.label.has_value()) {
                        core.u8(0);
                    } else {
                        core.u8(1);
                        DataStream ds{};
                        fo.label->Serialize(ds);
                        core.bytes(UCharCast(ds.data()), ds.size());
                    }
                }
            }
        }
    }

    check_eq("send_receive", core.b, call(lean_bip352_send_receive, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_init();
    if (size < 4) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 5);
    switch (mode) {
    case 0: fuzz_decode_addr(in); break;
    case 1: fuzz_outpoint_cmp(in); break;
    case 2: fuzz_input_pubkey(in); break;
    case 3: fuzz_prevouts_summary(in); break;
    case 4: fuzz_send_receive(in); break;
    }
    return 0;
}
