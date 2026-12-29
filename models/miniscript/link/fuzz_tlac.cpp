#include "../../../tools/fuzz_tlac_common.h"

#include <crypto/ripemd160.h>
#include <crypto/sha256.h>
#include <hash.h>
#include <pubkey.h>
#include <script/interpreter.h>
#include <script/miniscript.h>
#include <script/script.h>
#include <script/sign.h>
#include <script/signingprovider.h>
#include <util/strencodings.h>
#include <util/translation.h>

#include <algorithm>
#include <cctype>
#include <optional>

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

using miniscript::Availability;
using miniscript::Fragment;
using miniscript::MiniscriptContext;
using miniscript::Type;
using miniscript::operator""_mst;
using Node = miniscript::Node<CPubKey>;

constexpr size_t MAX_STEPS = 20;
constexpr int64_t U32_WRAP_BASE = 1073741824LL;
constexpr int64_t U32_WRAP_MIN = 1000000000LL;

int64_t to_u32(int64_t v)
{
    if (v >= U32_WRAP_MIN) return 4294967296LL + (v - U32_WRAP_BASE);
    return v;
}

struct KeyData {
    std::vector<CPubKey> pubkeys;
    std::map<CPubKey, int> key_id;
    std::map<CPubKey, CKeyID> pkhashes;
    std::map<XOnlyPubKey, CKeyID> xonly_pkhashes;
    std::map<CKeyID, CPubKey> pkmap;
    std::map<CPubKey, std::vector<unsigned char>> ecdsa_sigs;
    std::map<XOnlyPubKey, std::vector<unsigned char>> schnorr_sigs;

    std::vector<std::vector<unsigned char>> sha256;
    std::vector<std::vector<unsigned char>> hash256;
    std::vector<std::vector<unsigned char>> ripemd160;
    std::vector<std::vector<unsigned char>> hash160;
    std::map<std::vector<unsigned char>, std::vector<unsigned char>> sha256_pre;
    std::map<std::vector<unsigned char>, std::vector<unsigned char>> hash256_pre;
    std::map<std::vector<unsigned char>, std::vector<unsigned char>> ripemd160_pre;
    std::map<std::vector<unsigned char>, std::vector<unsigned char>> hash160_pre;

    KeyData()
    {
        pubkeys.resize(1201);
        for (int id = 1; id <= 1200; ++id) {
            std::vector<unsigned char> raw(33, 0);
            raw[0] = 0x02;
            raw[31] = static_cast<unsigned char>((id >> 8) & 0xff);
            raw[32] = static_cast<unsigned char>(id & 0xff);
            CPubKey pk(raw);
            pubkeys[id] = pk;
            key_id[pk] = id;
            CKeyID kid = pk.GetID();
            pkhashes[pk] = kid;
            pkmap[kid] = pk;
            XOnlyPubKey xpk{pk};
            CKeyID xid{Hash160(xpk)};
            xonly_pkhashes[xpk] = xid;
            pkmap[xid] = pk;

            std::vector<unsigned char> sig;
            sig.reserve(72);
            sig.push_back(0x30);
            sig.push_back(0x45);
            sig.push_back(0x02);
            sig.push_back(0x21);
            sig.push_back(0x00);
            sig.push_back(0x80);
            sig.insert(sig.end(), 29, 0x00);
            sig.push_back(static_cast<unsigned char>((id >> 8) & 0xff));
            sig.push_back(static_cast<unsigned char>(id & 0xff));
            sig.push_back(0x02);
            sig.push_back(0x20);
            sig.push_back(0x01);
            sig.insert(sig.end(), 29, 0x00);
            sig.push_back(static_cast<unsigned char>((id >> 8) & 0xff));
            sig.push_back(static_cast<unsigned char>(id & 0xff));
            sig.push_back(0x01);
            ecdsa_sigs[pk] = std::move(sig);

            std::vector<unsigned char> ssig(65, 0);
            ssig[0] = 0x01;
            ssig[62] = static_cast<unsigned char>((id >> 8) & 0xff);
            ssig[63] = static_cast<unsigned char>(id & 0xff);
            ssig[64] = 0x01;
            schnorr_sigs[xpk] = std::move(ssig);
        }

        sha256.resize(3);
        hash256.resize(3);
        ripemd160.resize(3);
        hash160.resize(3);
        for (int h = 1; h <= 2; ++h) {
            std::vector<unsigned char> pre(32, 0);
            pre[31] = static_cast<unsigned char>(h);
            std::vector<unsigned char> d32(32);
            CSHA256().Write(pre.data(), 32).Finalize(d32.data());
            sha256[h] = d32;
            sha256_pre[d32] = pre;
            CHash256().Write(pre).Finalize(d32);
            hash256[h] = d32;
            hash256_pre[d32] = pre;
            std::vector<unsigned char> d20(20);
            CRIPEMD160().Write(pre.data(), 32).Finalize(d20.data());
            ripemd160[h] = d20;
            ripemd160_pre[d20] = pre;
            CHash160().Write(pre).Finalize(d20);
            hash160[h] = d20;
            hash160_pre[d20] = pre;
        }
    }
};

const KeyData& G()
{
    static const KeyData data;
    return data;
}

struct KeyCtx {
    using Key = CPubKey;
    MiniscriptContext m_ctx;

    explicit KeyCtx(MiniscriptContext c) : m_ctx(c) {}

    bool KeyCompare(const Key& a, const Key& b) const { return a < b; }

    std::vector<unsigned char> ToPKBytes(const Key& key) const
    {
        if (!miniscript::IsTapscript(m_ctx)) return {key.begin(), key.end()};
        const XOnlyPubKey xpk{key};
        return {xpk.begin(), xpk.end()};
    }

    std::vector<unsigned char> ToPKHBytes(const Key& key) const
    {
        if (!miniscript::IsTapscript(m_ctx)) {
            auto h = G().pkhashes.at(key);
            return {h.begin(), h.end()};
        }
        const XOnlyPubKey xpk{key};
        auto h = G().xonly_pkhashes.at(xpk);
        return {h.begin(), h.end()};
    }

    std::optional<Key> FromString(std::span<const char>& in) const
    {
        std::string s(in.begin(), in.end());
        if (!IsHex(s)) return {};
        auto bytes = ParseHex(s);
        if (!miniscript::IsTapscript(m_ctx)) {
            if (bytes.size() != 33) return {};
            Key key(bytes.begin(), bytes.end());
            if (key.IsValid()) return key;
            return {};
        }
        if (bytes.size() != 32) return {};
        XOnlyPubKey xpk;
        std::copy(bytes.begin(), bytes.end(), xpk.begin());
        return xpk.GetEvenCorrespondingCPubKey();
    }

    template <typename I>
    std::optional<Key> FromPKBytes(I first, I last) const
    {
        if (!miniscript::IsTapscript(m_ctx)) {
            if (last - first != 33) return {};
            Key key(first, last);
            if (key.IsValid()) return key;
            return {};
        }
        if (last - first != 32) return {};
        XOnlyPubKey xpk;
        std::copy(first, last, xpk.begin());
        return xpk.GetEvenCorrespondingCPubKey();
    }

    template <typename I>
    std::optional<Key> FromPKHBytes(I first, I last) const
    {
        if (last - first != 20) return {};
        CKeyID kid;
        std::copy(first, last, kid.begin());
        auto it = G().pkmap.find(kid);
        if (it == G().pkmap.end()) return {};
        return it->second;
    }

    std::optional<std::string> ToString(const Key& key, bool&) const
    {
        return HexStr(ToPKBytes(key));
    }

    MiniscriptContext MsContext() const { return m_ctx; }
};

struct SatCtx : KeyCtx {
    std::set<int64_t> avail_keys;
    std::set<int64_t> avail_hashes;
    std::set<std::string> avail_locks;

    explicit SatCtx(MiniscriptContext c) : KeyCtx(c) {}

    bool KeyAvail(const CPubKey& key) const
    {
        auto it = G().key_id.find(key);
        if (it == G().key_id.end()) return false;
        int id = it->second;
        if (id == 10 || (id >= 101 && id <= 1199)) return true;
        return avail_keys.contains(id);
    }

    bool CheckOlder(uint32_t value) const
    {
        if (value == 1) return avail_locks.contains("rel_h");
        if (value == 4194305) return avail_locks.contains("rel_t");
        return false;
    }

    bool CheckAfter(uint32_t value) const
    {
        if (value == 100) return avail_locks.contains("abs_h");
        if (value == 500000000) return avail_locks.contains("abs_t");
        return false;
    }

    Availability Sign(const CPubKey& key, std::vector<unsigned char>& sig) const
    {
        if (!KeyAvail(key)) return Availability::NO;
        if (!miniscript::IsTapscript(m_ctx)) {
            sig = G().ecdsa_sigs.at(key);
        } else {
            sig = G().schnorr_sigs.at(XOnlyPubKey{key});
        }
        return Availability::YES;
    }

    Availability SatHash(const std::vector<unsigned char>& hash, std::vector<unsigned char>& pre,
                         const std::map<std::vector<unsigned char>, std::vector<unsigned char>>& m) const
    {
        auto it = m.find(hash);
        if (it == m.end()) return Availability::NO;
        int h = it->second[31];
        if (!avail_hashes.contains(h)) return Availability::NO;
        pre = it->second;
        return Availability::YES;
    }

    Availability SatSHA256(const std::vector<unsigned char>& h, std::vector<unsigned char>& p) const { return SatHash(h, p, G().sha256_pre); }
    Availability SatHASH256(const std::vector<unsigned char>& h, std::vector<unsigned char>& p) const { return SatHash(h, p, G().hash256_pre); }
    Availability SatRIPEMD160(const std::vector<unsigned char>& h, std::vector<unsigned char>& p) const { return SatHash(h, p, G().ripemd160_pre); }
    Availability SatHASH160(const std::vector<unsigned char>& h, std::vector<unsigned char>& p) const { return SatHash(h, p, G().hash160_pre); }
};

class NoSignCreator final : public BaseSignatureCreator {
    BaseSignatureChecker m_checker;
public:
    const BaseSignatureChecker& Checker() const override { return m_checker; }
    bool CreateSig(const SigningProvider&, std::vector<unsigned char>&, const CKeyID&, const CScript&, SigVersion) const override { return false; }
    bool CreateSchnorrSig(const SigningProvider&, std::vector<unsigned char>&, const XOnlyPubKey&, const uint256*, const uint256*, SigVersion) const override { return false; }
    std::vector<uint8_t> CreateMuSig2Nonce(const SigningProvider&, const CPubKey&, const CPubKey&, const CPubKey&, const uint256*, SigVersion, const SignatureData&) const override { return {}; }
    bool CreateMuSig2PartialSig(const SigningProvider&, uint256&, const CPubKey&, const CPubKey&, const CPubKey&, const uint256*, const std::vector<std::pair<uint256, bool>>&, SigVersion, const SignatureData&) const override { return false; }
    bool CreateMuSig2AggregateSig(const std::vector<CPubKey>&, std::vector<uint8_t>&, const CPubKey&, const CPubKey&, const uint256*, const std::vector<std::pair<uint256, bool>>&, SigVersion, const SignatureData&) const override { return false; }
};

bool EvalPolicySat(const Node& nd, const SatCtx& sctx)
{
    return nd.IsSatisfiable([&](const Node& leaf) -> bool {
        switch (leaf.Fragment()) {
            case Fragment::PK_K:
            case Fragment::PK_H:
                return sctx.KeyAvail(leaf.Keys()[0]);
            case Fragment::MULTI:
            case Fragment::MULTI_A: {
                uint32_t cnt = 0;
                for (const auto& k : leaf.Keys()) {
                    if (sctx.KeyAvail(k)) ++cnt;
                }
                return cnt >= leaf.K();
            }
            case Fragment::OLDER:
                return sctx.CheckOlder(leaf.K());
            case Fragment::AFTER:
                return sctx.CheckAfter(leaf.K());
            case Fragment::SHA256: {
                std::vector<unsigned char> pre;
                return sctx.SatSHA256(leaf.Data(), pre) == Availability::YES;
            }
            case Fragment::HASH256: {
                std::vector<unsigned char> pre;
                return sctx.SatHASH256(leaf.Data(), pre) == Availability::YES;
            }
            case Fragment::RIPEMD160: {
                std::vector<unsigned char> pre;
                return sctx.SatRIPEMD160(leaf.Data(), pre) == Availability::YES;
            }
            case Fragment::HASH160: {
                std::vector<unsigned char> pre;
                return sctx.SatHASH160(leaf.Data(), pre) == Availability::YES;
            }
            default:
                return false;
        }
    });
}

struct AstDesc {
    std::string frag;
    int k{0};
    int h{0};
    std::vector<int> keys;
    std::vector<int> subs;
};

bool IsWrapperSyntax(const AstDesc& d)
{
    return d.frag == "WRAP_A" || d.frag == "WRAP_S" || d.frag == "WRAP_C" ||
           d.frag == "WRAP_D" || d.frag == "WRAP_V" || d.frag == "WRAP_J" ||
           d.frag == "WRAP_N" || d.frag == "NDV_TL" || d.frag == "PAD_OPS";
}

std::string KeyHex(int id, const KeyCtx& ctx)
{
    return HexStr(ctx.ToPKBytes(G().pubkeys[id]));
}

std::string BuildPadStack(const KeyCtx& ctx)
{
    std::string s = "pk(" + KeyHex(200, ctx) + ")";
    for (int id = 199; id >= 101; --id) {
        s = "and_v(v:pk(" + KeyHex(id, ctx) + ")," + s + ")";
    }
    return s;
}

std::string BuildPadExec(const KeyCtx& ctx)
{
    std::string s = "pk(" + KeyHex(1199, ctx) + ")";
    for (int id = 1198; id >= 201; --id) {
        s = "and_v(v:pk(" + KeyHex(id, ctx) + ")," + s + ")";
    }
    return s;
}

std::string Serialize(const std::vector<AstDesc>& asts, int idx, const KeyCtx& ctx)
{
    const AstDesc& d = asts[idx];
    if (d.frag == "JUST_0") return "0";
    if (d.frag == "JUST_1") return "1";
    if (d.frag == "PK_K") return "pk_k(" + KeyHex(d.keys[0], ctx) + ")";
    if (d.frag == "PK_H") return "pk_h(" + KeyHex(d.keys[0], ctx) + ")";
    if (d.frag == "PK") return "pk(" + KeyHex(d.keys[0], ctx) + ")";
    if (d.frag == "OLDER") return "older(" + std::to_string(d.k == 2 ? 4194305 : 1) + ")";
    if (d.frag == "AFTER") return "after(" + std::to_string(d.k == 4 ? 500000000 : 100) + ")";
    if (d.frag == "NDV_TL") {
        if (d.k == 1) return "ndv:older(1)";
        if (d.k == 2) return "ndv:older(4194305)";
        if (d.k == 3) return "ndv:after(100)";
        return "ndv:after(500000000)";
    }
    if (d.frag == "SHA256") return "sha256(" + HexStr(G().sha256[d.h]) + ")";
    if (d.frag == "HASH256") return "hash256(" + HexStr(G().hash256[d.h]) + ")";
    if (d.frag == "RIPEMD160") return "ripemd160(" + HexStr(G().ripemd160[d.h]) + ")";
    if (d.frag == "HASH160") return "hash160(" + HexStr(G().hash160[d.h]) + ")";
    if (d.frag == "MULTI" || d.frag == "MULTI_A") {
        std::string s = (d.frag == "MULTI" ? "multi(" : "multi_a(") + std::to_string(d.k);
        for (int kid : d.keys) s += "," + KeyHex(kid, ctx);
        return s + ")";
    }
    if (d.frag == "PAD_OPS") return std::string(199, 'n') + ":pk(" + KeyHex(10, ctx) + ")";
    if (d.frag == "PAD_STACK") return BuildPadStack(ctx);
    if (d.frag == "PAD_EXEC") return BuildPadExec(ctx);
    if (d.frag == "WRAP_A" || d.frag == "WRAP_S" || d.frag == "WRAP_C" ||
        d.frag == "WRAP_D" || d.frag == "WRAP_V" || d.frag == "WRAP_J" || d.frag == "WRAP_N") {
        char w = static_cast<char>(std::tolower(static_cast<unsigned char>(d.frag[5])));
        int si = d.subs[0] - 1;
        std::string sub = Serialize(asts, si, ctx);
        return std::string(1, w) + (IsWrapperSyntax(asts[si]) ? "" : ":") + sub;
    }
    if (d.frag == "AND_V") return "and_v(" + Serialize(asts, d.subs[0] - 1, ctx) + "," + Serialize(asts, d.subs[1] - 1, ctx) + ")";
    if (d.frag == "AND_B") return "and_b(" + Serialize(asts, d.subs[0] - 1, ctx) + "," + Serialize(asts, d.subs[1] - 1, ctx) + ")";
    if (d.frag == "OR_B") return "or_b(" + Serialize(asts, d.subs[0] - 1, ctx) + "," + Serialize(asts, d.subs[1] - 1, ctx) + ")";
    if (d.frag == "OR_C") return "or_c(" + Serialize(asts, d.subs[0] - 1, ctx) + "," + Serialize(asts, d.subs[1] - 1, ctx) + ")";
    if (d.frag == "OR_D") return "or_d(" + Serialize(asts, d.subs[0] - 1, ctx) + "," + Serialize(asts, d.subs[1] - 1, ctx) + ")";
    if (d.frag == "OR_I") return "or_i(" + Serialize(asts, d.subs[0] - 1, ctx) + "," + Serialize(asts, d.subs[1] - 1, ctx) + ")";
    if (d.frag == "ANDOR") {
        return "andor(" + Serialize(asts, d.subs[0] - 1, ctx) + "," +
               Serialize(asts, d.subs[1] - 1, ctx) + "," + Serialize(asts, d.subs[2] - 1, ctx) + ")";
    }
    if (d.frag == "THRESH") {
        std::string s = "thresh(" + std::to_string(d.k);
        for (int si : d.subs) s += "," + Serialize(asts, si - 1, ctx);
        return s + ")";
    }
    return "";
}

int StackWitBytes(const std::vector<std::vector<unsigned char>>& st)
{
    int total = 0;
    for (const auto& item : st) total += static_cast<int>(item.size()) + 1;
    return total;
}

std::string BaseStr(Type t)
{
    if (t << "B"_mst) return "B";
    if (t << "V"_mst) return "V";
    if (t << "K"_mst) return "K";
    if (t << "W"_mst) return "W";
    return "-";
}

std::string PropsStr(Type t)
{
    std::string p;
    if (t << "d"_mst) p += 'd';
    if (t << "e"_mst) p += 'e';
    if (t << "f"_mst) p += 'f';
    if (t << "g"_mst) p += 'g';
    if (t << "h"_mst) p += 'h';
    if (t << "i"_mst) p += 'i';
    if (t << "j"_mst) p += 'j';
    if (t << "k"_mst) p += 'k';
    if (t << "m"_mst) p += 'm';
    if (t << "n"_mst) p += 'n';
    if (t << "o"_mst) p += 'o';
    if (t << "s"_mst) p += 's';
    if (t << "u"_mst) p += 'u';
    if (t << "x"_mst) p += 'x';
    if (t << "z"_mst) p += 'z';
    return p.empty() ? "-" : p;
}

struct ObsState {
    bool parse_ok{true};
    bool checked{false};
    std::string base{"-"};
    std::string props{"-"};
    bool is_valid{false};
    bool is_valid_top{false};
    bool is_non_mal{false};
    bool needs_sig{false};
    bool tl_mix_ok{false};
    bool no_dup_key{false};
    bool ops_ok{false};
    bool stack_ok{false};
    bool is_sane_sub{false};
    bool is_sane{false};
    bool is_not_sat{false};
    int64_t static_ops{-1};
    int64_t total_ops{-1};
    int64_t stack_size{-1};
    int64_t exec_stack_size{-1};
    int64_t wit_size{-1};
    int64_t script_len{-1};
    int64_t to_script_len{-1};
    bool from_script_ok{false};
    bool has_insane_sub{false};
    std::string insane_sub_base{"-"};
    int64_t insane_sub_len{-1};
    bool sat_done{false};
    bool policy_sat{false};
    bool non_mal_avail{false};
    bool mal_avail{false};
    int nm_stack_len{-1};
    int m_stack_len{-1};
    int nm_wit_size{-1};
    int m_wit_size{-1};
    bool tap_sign_ok{false};
    int tap_sign_stack_len{-1};
    int tap_sign_wit_size{-1};

    void ResetCheck()
    {
        checked = false;
        base = "-";
        props = "-";
        is_valid = is_valid_top = is_non_mal = needs_sig = tl_mix_ok = no_dup_key = false;
        ops_ok = stack_ok = is_sane_sub = is_sane = is_not_sat = false;
        static_ops = total_ops = stack_size = exec_stack_size = wit_size = script_len = to_script_len = -1;
        from_script_ok = has_insane_sub = false;
        insane_sub_base = "-";
        insane_sub_len = -1;
        sat_done = policy_sat = non_mal_avail = mal_avail = false;
        nm_stack_len = m_stack_len = nm_wit_size = m_wit_size = -1;
        tap_sign_ok = false;
        tap_sign_stack_len = tap_sign_wit_size = -1;
    }

    bool operator==(const ObsState& o) const = default;

    bool CheckEq(const ObsState& o) const
    {
        return checked == o.checked && base == o.base && props == o.props && is_valid == o.is_valid &&
               is_valid_top == o.is_valid_top && is_non_mal == o.is_non_mal && needs_sig == o.needs_sig &&
               tl_mix_ok == o.tl_mix_ok && no_dup_key == o.no_dup_key && ops_ok == o.ops_ok &&
               stack_ok == o.stack_ok && is_sane_sub == o.is_sane_sub && is_sane == o.is_sane &&
               is_not_sat == o.is_not_sat && static_ops == o.static_ops && total_ops == o.total_ops &&
               stack_size == o.stack_size && exec_stack_size == o.exec_stack_size && wit_size == o.wit_size &&
               script_len == o.script_len && to_script_len == o.to_script_len &&
               has_insane_sub == o.has_insane_sub && insane_sub_base == o.insane_sub_base &&
               insane_sub_len == o.insane_sub_len;
    }
};

struct VarIdx {
    int ctx{-1};
    int nodes{-1};
    int parseOk{-1};
    int checked{-1};
    int obs{-1};
    int satDone{-1};
    int availKeys{-1};
    int availHashes{-1};
    int availLocks{-1};
    int satObs{-1};
};

VarIdx g_v;

bool read_last_node(AstDesc& d)
{
    tlac_v vn = tlac_common::cur_var(g_v.nodes);
    size_t len = tlac_v_len(vn);
    tlac_v elem = 0;
    if (len == 0 || !tlac_common::fcn_try_get_int(vn, static_cast<int64_t>(len), &elem)) return false;
    tlac_v ff = 0, fk = 0, fh = 0, fkeys = 0, fsubs = 0;
    if (!tlac_common::rec_try_get(elem, "frag", &ff) || !tlac_common::rec_try_get(elem, "k", &fk) ||
        !tlac_common::rec_try_get(elem, "h", &fh) || !tlac_common::rec_try_get(elem, "keys", &fkeys) ||
        !tlac_common::rec_try_get(elem, "subs", &fsubs)) {
        return false;
    }
    d.frag = tlac_common::as_str(ff);
    d.k = tlac_common::as_i32(fk);
    d.h = tlac_common::as_i32(fh);
    d.keys.clear();
    for (int64_t kv : tlac_common::to_int_vec(fkeys)) d.keys.push_back(static_cast<int>(kv));
    d.subs.clear();
    for (int64_t sv : tlac_common::to_int_vec(fsubs)) d.subs.push_back(static_cast<int>(sv));
    return true;
}

ObsState extract_model_obs()
{
    ObsState m;
    m.parse_ok = tlac_common::as_bool(tlac_common::cur_var(g_v.parseOk));
    m.checked = tlac_common::as_bool(tlac_common::cur_var(g_v.checked));
    m.sat_done = tlac_common::as_bool(tlac_common::cur_var(g_v.satDone));
    tlac_v vo = tlac_common::cur_var(g_v.obs);
    tlac_v f = 0;
    if (tlac_common::rec_try_get(vo, "base", &f)) {
        const char* bs = tlac_common::as_cstr(f);
        m.base = (bs && *bs) ? std::string(bs) : "-";
    }
    if (tlac_common::rec_try_get(vo, "props", &f)) {
        std::string joined;
        for (const auto& s : tlac_common::to_str_set(f)) joined += s;
        m.props = joined.empty() ? "-" : joined;
    }
    if (tlac_common::rec_try_get(vo, "isValid", &f)) m.is_valid = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "isValidTop", &f)) m.is_valid_top = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "isNonMal", &f)) m.is_non_mal = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "needsSig", &f)) m.needs_sig = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "tlMixOk", &f)) m.tl_mix_ok = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "noDupKey", &f)) m.no_dup_key = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "opsOk", &f)) m.ops_ok = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "stackOk", &f)) m.stack_ok = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "isSaneSub", &f)) m.is_sane_sub = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "isSane", &f)) m.is_sane = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "isNotSat", &f)) m.is_not_sat = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "staticOps", &f)) m.static_ops = tlac_common::as_int(f);
    if (tlac_common::rec_try_get(vo, "totalOps", &f)) m.total_ops = tlac_common::as_int(f);
    if (tlac_common::rec_try_get(vo, "stackSize", &f)) m.stack_size = to_u32(tlac_common::as_int(f));
    if (tlac_common::rec_try_get(vo, "execStackSize", &f)) m.exec_stack_size = to_u32(tlac_common::as_int(f));
    if (tlac_common::rec_try_get(vo, "witSize", &f)) m.wit_size = tlac_common::as_int(f);
    if (tlac_common::rec_try_get(vo, "scriptLen", &f)) m.script_len = tlac_common::as_int(f);
    m.to_script_len = m.script_len;
    if (tlac_common::rec_try_get(vo, "fromScriptOk", &f)) m.from_script_ok = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "hasInsaneSub", &f)) m.has_insane_sub = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vo, "insaneSubBase", &f)) {
        const char* bs = tlac_common::as_cstr(f);
        m.insane_sub_base = (bs && *bs) ? std::string(bs) : "-";
    }
    if (tlac_common::rec_try_get(vo, "insaneSubLen", &f)) m.insane_sub_len = tlac_common::as_int(f);

    tlac_v vs = tlac_common::cur_var(g_v.satObs);
    if (tlac_common::rec_try_get(vs, "policySat", &f)) m.policy_sat = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vs, "nonMalAvail", &f)) m.non_mal_avail = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vs, "malAvail", &f)) m.mal_avail = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vs, "nmStackLen", &f)) m.nm_stack_len = tlac_common::as_i32(f);
    if (tlac_common::rec_try_get(vs, "mStackLen", &f)) m.m_stack_len = tlac_common::as_i32(f);
    if (tlac_common::rec_try_get(vs, "nmWitSize", &f)) m.nm_wit_size = tlac_common::as_i32(f);
    if (tlac_common::rec_try_get(vs, "mWitSize", &f)) m.m_wit_size = tlac_common::as_i32(f);
    if (tlac_common::rec_try_get(vs, "tapSignOk", &f)) m.tap_sign_ok = tlac_common::as_bool(f);
    if (tlac_common::rec_try_get(vs, "tapSignStackLen", &f)) m.tap_sign_stack_len = tlac_common::as_i32(f);
    if (tlac_common::rec_try_get(vs, "tapSignWitSize", &f)) m.tap_sign_wit_size = tlac_common::as_i32(f);
    return m;
}

void FillCheck(const Node& nd, const KeyCtx& kctx, ObsState& st)
{
    st.checked = true;
    Type t = nd.GetType();
    st.base = BaseStr(t);
    st.props = PropsStr(t);
    st.is_valid = nd.IsValid();
    st.is_valid_top = nd.IsValidTopLevel();
    st.is_non_mal = nd.IsNonMalleable();
    st.needs_sig = nd.NeedsSignature();
    st.tl_mix_ok = nd.CheckTimeLocksMix();
    st.no_dup_key = nd.CheckDuplicateKey();
    st.ops_ok = nd.CheckOpsLimit();
    st.stack_ok = nd.CheckStackSize();
    st.is_sane_sub = nd.IsSaneSubexpression();
    st.is_sane = nd.IsSane();
    st.is_not_sat = nd.IsNotSatisfiable();
    st.static_ops = static_cast<int64_t>(nd.GetStaticOps());
    st.total_ops = nd.GetOps() ? static_cast<int64_t>(*nd.GetOps()) : -1;
    st.stack_size = nd.GetStackSize() ? static_cast<int64_t>(*nd.GetStackSize()) : -1;
    st.exec_stack_size = nd.GetExecStackSize() ? static_cast<int64_t>(*nd.GetExecStackSize()) : -1;
    st.wit_size = nd.GetWitnessSize() ? static_cast<int64_t>(*nd.GetWitnessSize()) : -1;
    st.script_len = static_cast<int64_t>(nd.ScriptSize());
    st.to_script_len = static_cast<int64_t>(nd.ToScript(kctx).size());
    const Node* insane = nd.FindInsaneSub();
    st.has_insane_sub = insane != nullptr;
    st.insane_sub_base = insane ? BaseStr(insane->GetType()) : "-";
    st.insane_sub_len = insane ? static_cast<int64_t>(insane->ScriptSize()) : -1;
}

struct Harness {
    MiniscriptContext cur_ctx{MiniscriptContext::P2WSH};
    std::vector<AstDesc> asts;
    std::optional<Node> parsed;
    ObsState st;
    ObsState st_str;
    ObsState st_clone;
    ObsState st_dec;

    void Reset(const char* ctx_str)
    {
        cur_ctx = (std::strcmp(ctx_str, "TAPSCRIPT") == 0) ? MiniscriptContext::TAPSCRIPT : MiniscriptContext::P2WSH;
        asts.clear();
        parsed.reset();
        st = ObsState{};
        st_str = st_clone = st_dec = ObsState{};
    }

    void Reparse()
    {
        KeyCtx kctx(cur_ctx);
        std::string s = Serialize(asts, static_cast<int>(asts.size()) - 1, kctx);
        parsed = miniscript::FromString(s, kctx);
        st.parse_ok = parsed.has_value();
        st.ResetCheck();
        st_str.ResetCheck();
        st_clone.ResetCheck();
        st_dec.ResetCheck();
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "AddLeaf") == 0 || std::strcmp(act, "AddWrap") == 0 ||
            std::strcmp(act, "AddBin") == 0 || std::strcmp(act, "AddAndOr") == 0 ||
            std::strcmp(act, "AddThresh") == 0) {
            AstDesc d;
            if (!read_last_node(d)) return false;
            asts.push_back(std::move(d));
            Reparse();
        } else if (std::strcmp(act, "RunCheck") == 0) {
            st.checked = st_str.checked = st_clone.checked = st_dec.checked = true;
            if (parsed.has_value()) {
                const Node& nd = *parsed;
                KeyCtx kctx(cur_ctx);
                FillCheck(nd, kctx, st);
                if (auto str = nd.ToString(kctx)) {
                    if (auto re = miniscript::FromString(*str, kctx)) FillCheck(*re, kctx, st_str);
                }
                Node cl = nd.Clone();
                cl.DuplicateKeyCheck(kctx);
                FillCheck(cl, kctx, st_clone);
                CScript script = nd.ToScript(kctx);
                if (auto dec = miniscript::FromScript(script, kctx)) {
                    st.from_script_ok = true;
                    FillCheck(*dec, kctx, st_dec);
                }
            }
        } else if (std::strcmp(act, "RunSat") == 0) {
            SatCtx sctx(cur_ctx);
            sctx.avail_keys = tlac_common::to_int_set(tlac_common::cur_var(g_v.availKeys));
            sctx.avail_hashes = tlac_common::to_int_set(tlac_common::cur_var(g_v.availHashes));
            sctx.avail_locks = tlac_common::to_str_set(tlac_common::cur_var(g_v.availLocks));

            st.sat_done = true;
            if (parsed.has_value()) {
                const Node& nd = *parsed;
                st.policy_sat = EvalPolicySat(nd, sctx);

                std::vector<std::vector<unsigned char>> stack_nm, stack_m;
                st.non_mal_avail = (nd.Satisfy(sctx, stack_nm, true) == Availability::YES);
                st.mal_avail = (nd.Satisfy(sctx, stack_m, false) == Availability::YES);
                st.nm_stack_len = st.non_mal_avail ? static_cast<int>(stack_nm.size()) : -1;
                st.m_stack_len = st.mal_avail ? static_cast<int>(stack_m.size()) : -1;
                st.nm_wit_size = st.non_mal_avail ? StackWitBytes(stack_nm) : -1;
                st.m_wit_size = st.mal_avail ? StackWitBytes(stack_m) : -1;
            }
        } else if (std::strcmp(act, "RunTapSign") == 0) {
            SatCtx sctx(cur_ctx);
            sctx.avail_keys = tlac_common::to_int_set(tlac_common::cur_var(g_v.availKeys));

            st.sat_done = true;
            if (parsed.has_value()) {
                const Node& nd = *parsed;
                KeyCtx kctx(cur_ctx);
                st.policy_sat = EvalPolicySat(nd, sctx);

                CScript script = nd.ToScript(kctx);
                std::vector<unsigned char> script_bytes(script.begin(), script.end());
                uint256 leaf_hash = ComputeTapleafHash(TAPROOT_LEAF_TAPSCRIPT, script_bytes);
                SignatureData sigdata;
                sigdata.tr_spenddata.scripts[{script_bytes, TAPROOT_LEAF_TAPSCRIPT}].insert(std::vector<unsigned char>(33, 0xc0));
                for (int64_t kid : sctx.avail_keys) {
                    XOnlyPubKey xpk{G().pubkeys[static_cast<size_t>(kid)]};
                    sigdata.taproot_script_sigs[{xpk, leaf_hash}] = G().schnorr_sigs.at(xpk);
                }
                CScript tap_spk;
                tap_spk << OP_1 << std::vector<unsigned char>(32, 0x01);
                NoSignCreator creator;
                ProduceSignature(DUMMY_SIGNING_PROVIDER, creator, tap_spk, sigdata);
                auto full_wit = sigdata.scriptWitness.ToVectors();
                bool tap_ok = full_wit.size() >= 2;
                st.tap_sign_ok = tap_ok;
                st.non_mal_avail = tap_ok;
                if (tap_ok) {
                    std::vector<std::vector<unsigned char>> wit(full_wit.begin(), full_wit.end() - 2);
                    st.tap_sign_stack_len = static_cast<int>(wit.size());
                    st.tap_sign_wit_size = StackWitBytes(wit);
                    st.nm_stack_len = st.tap_sign_stack_len;
                    st.nm_wit_size = st.tap_sign_wit_size;
                }
                std::vector<std::vector<unsigned char>> stack_m;
                st.mal_avail = (nd.Satisfy(sctx, stack_m, false) == Availability::YES);
                st.m_stack_len = st.mal_avail ? static_cast<int>(stack_m.size()) : -1;
                st.m_wit_size = st.mal_avail ? StackWitBytes(stack_m) : -1;
            }
        } else {
            return false;
        }
        return true;
    }
};

Harness* g_core = nullptr;

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
}

void ensure_core()
{
    if (!g_core) {
        (void)G();
        g_core = new Harness();
    }
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.ctx = tlac_common::var_index("ctx");
    g_v.nodes = tlac_common::var_index("nodes");
    g_v.parseOk = tlac_common::var_index("parseOk");
    g_v.checked = tlac_common::var_index("checked");
    g_v.obs = tlac_common::var_index("obs");
    g_v.satDone = tlac_common::var_index("satDone");
    g_v.availKeys = tlac_common::var_index("availKeys");
    g_v.availHashes = tlac_common::var_index("availHashes");
    g_v.availLocks = tlac_common::var_index("availLocks");
    g_v.satObs = tlac_common::var_index("satObs");
}

bool check_obs(const Harness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    ObsState m = extract_model_obs();
    const char* which = nullptr;
    if (!h.st_str.CheckEq(m)) which = "ToString/FromString roundtrip";
    if (!h.st_clone.CheckEq(m)) which = "Clone";
    if (m.from_script_ok && !h.st_dec.CheckEq(m)) which = "ToScript/FromScript roundtrip";
    if (which) {
        return tlac_common::mismatch(abort_on_mismatch, "miniscript mismatch step %zu (%s): %s node differs from model (base=%s props=%s sl=%lld)",
                                     step, act, which, m.base.c_str(), m.props.c_str(), (long long)m.script_len);
    }
    if (h.st.to_script_len != m.to_script_len || h.st.from_script_ok != m.from_script_ok ||
        h.st.has_insane_sub != m.has_insane_sub || h.st.insane_sub_base != m.insane_sub_base ||
        h.st.insane_sub_len != m.insane_sub_len) {
        return tlac_common::mismatch(abort_on_mismatch, "miniscript mismatch step %zu (%s): got=(tsl=%lld,fs=%d,ins=%d,%s,%lld) exp=(tsl=%lld,fs=%d,ins=%d,%s,%lld)",
                                     step, act, (long long)h.st.to_script_len, (int)h.st.from_script_ok, (int)h.st.has_insane_sub,
                                     h.st.insane_sub_base.c_str(), (long long)h.st.insane_sub_len, (long long)m.to_script_len,
                                     (int)m.from_script_ok, (int)m.has_insane_sub, m.insane_sub_base.c_str(), (long long)m.insane_sub_len);
    }
    if (!(h.st == m)) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "miniscript mismatch step %zu (%s): got=(%d,%d,%s,%s,v=%d,vt=%d,nm=%d,ns=%d,tl=%d,dk=%d,op=%d,st=%d,ss=%d,sn=%d,uns=%d,so=%lld,to=%lld,ssz=%lld,esz=%lld,wsz=%lld,sl=%lld,sd=%d,ps=%d,nma=%d,ma=%d,%d,%d,%d,%d) exp=(%d,%d,%s,%s,v=%d,vt=%d,nm=%d,ns=%d,tl=%d,dk=%d,op=%d,st=%d,ss=%d,sn=%d,uns=%d,so=%lld,to=%lld,ssz=%lld,esz=%lld,wsz=%lld,sl=%lld,sd=%d,ps=%d,nma=%d,ma=%d,%d,%d,%d,%d)",
            step, act,
            (int)h.st.parse_ok, (int)h.st.checked, h.st.base.c_str(), h.st.props.c_str(),
            (int)h.st.is_valid, (int)h.st.is_valid_top, (int)h.st.is_non_mal, (int)h.st.needs_sig,
            (int)h.st.tl_mix_ok, (int)h.st.no_dup_key, (int)h.st.ops_ok, (int)h.st.stack_ok,
            (int)h.st.is_sane_sub, (int)h.st.is_sane, (int)h.st.is_not_sat,
            (long long)h.st.static_ops, (long long)h.st.total_ops, (long long)h.st.stack_size,
            (long long)h.st.exec_stack_size, (long long)h.st.wit_size, (long long)h.st.script_len,
            (int)h.st.sat_done, (int)h.st.policy_sat, (int)h.st.non_mal_avail, (int)h.st.mal_avail,
            h.st.nm_stack_len, h.st.m_stack_len, h.st.nm_wit_size, h.st.m_wit_size,
            (int)m.parse_ok, (int)m.checked, m.base.c_str(), m.props.c_str(),
            (int)m.is_valid, (int)m.is_valid_top, (int)m.is_non_mal, (int)m.needs_sig,
            (int)m.tl_mix_ok, (int)m.no_dup_key, (int)m.ops_ok, (int)m.stack_ok,
            (int)m.is_sane_sub, (int)m.is_sane, (int)m.is_not_sat,
            (long long)m.static_ops, (long long)m.total_ops, (long long)m.stack_size,
            (long long)m.exec_stack_size, (long long)m.wit_size, (long long)m.script_len,
            (int)m.sat_done, (int)m.policy_sat, (int)m.non_mal_avail, (int)m.mal_avail,
            m.nm_stack_len, m.m_stack_len, m.nm_wit_size, m.m_wit_size);
    }
    return true;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            ensure_core();
            g_core->Reset(tlac_common::as_cstr(tlac_common::cur_var(g_v.ctx)));
            return check_obs(*g_core, 0, "Init", false);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) return tlac_common::mismatch(false, "miniscript unknown action: %s", act);
            return check_obs(*g_core, step_idx, act, false);
        },
        cleanup_all);
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    ensure_core();
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [](size_t) {
            g_core->Reset(tlac_common::as_cstr(tlac_common::cur_var(g_v.ctx)));
            check_obs(*g_core, 0, "Init", true);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) std::abort();
            check_obs(*g_core, step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
