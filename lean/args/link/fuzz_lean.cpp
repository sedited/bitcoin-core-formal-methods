#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unistd.h>
#include <utility>
#include <vector>

#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <common/settings.h>
#include <univalue.h>
#include <util/chaintype.h>
#include <util/fs.h>
#include <util/translation.h>

#define private public
#define protected public
#include <common/args.h>
#undef protected
#undef private

const TranslateFn G_TRANSLATION_FUN{nullptr};

extern "C" {
lean_object* initialize_args_Ffi(uint8_t builtin);
lean_object* lean_args_config_parse(lean_object* rec);
lean_object* lean_args_settings_merge(lean_object* rec);
lean_object* lean_args_cli_parse(lean_object* rec);
lean_object* lean_args_precedence(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

struct Wr : lean_fuzz::Wr {
    void bytes_list(const std::vector<std::string>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (const auto& s : xs) bytes(s);
    }
    void opt_bytes(const std::optional<std::string>& ov)
    {
        if (!ov) {
            u8(0);
        } else {
            u8(1);
            bytes(*ov);
        }
    }
    void opt_bool(const std::optional<bool>& ov)
    {
        if (!ov) u8(0);
        else u8(*ov ? 2 : 1);
    }
    void settings_val(const common::SettingsValue& v)
    {
        if (v.isNull()) {
            u8(0);
        } else if (v.isBool()) {
            u8(v.get_bool() ? 2 : 1);
        } else if (v.isStr()) {
            u8(3);
            bytes(v.get_str());
        } else if (v.isNum()) {
            u8(4);
            bytes(v.getValStr());
        } else if (v.isArray()) {
            u8(5);
            const auto& vals = v.getValues();
            u32(static_cast<uint32_t>(vals.size()));
            for (const auto& e : vals) settings_val(e);
        } else if (v.isObject()) {
            u8(6);
            const auto& ks = v.getKeys();
            const auto& vs = v.getValues();
            u32(static_cast<uint32_t>(ks.size()));
            for (size_t i = 0; i < ks.size(); ++i) {
                bytes(ks[i]);
                settings_val(vs[i]);
            }
        } else {
            u8(0);
        }
    }
    void section_infos(const std::list<SectionInfo>& secs)
    {
        u32(static_cast<uint32_t>(secs.size()));
        for (const auto& si : secs) {
            bytes(si.m_name);
            bytes(si.m_file);
            u32(static_cast<uint32_t>(si.m_line));
        }
    }
};

int g_mode = -1;
uint8_t g_cal = 0;
std::string g_tmp_in;
std::string g_tmp_out;

void ensure_init()
{
    lean_fuzz::ensure_init(initialize_args_Ffi, [] {
        g_mode = lean_fuzz::forced_mode({"config_parse", "settings_merge", "cli_parse", "precedence"});
        g_cal = static_cast<uint8_t>(lean_fuzz::cal_index({
            "config_ignore_network", "settings_flip_chain", "cli_soft_as_force", "prec_ignore_rw",
        }));
        std::string pid = std::to_string(static_cast<long>(getpid()));
        std::string base = std::filesystem::temp_directory_path().string();
        g_tmp_in = base + "/bcfm_args_in_" + pid + ".json";
        g_tmp_out = base + "/bcfm_args_out_" + pid + ".json";
    });
}

static constexpr const char* kKeys[] = {
    "foo", "bar", "baz", "rpcpassword", "conf", "includeconf", "reindex",
    "regtest", "testnet", "testnet4", "signet", "chain", "port", "addnode",
    "debug", "txindex", "maxmempool", "proxy", "uacomment", "netonly"
};

static constexpr const char* kSections[] = {
    "", "main", "test", "testnet4", "signet", "regtest", "custom", "mysec"
};

std::string pick_key(FuzzIn& in)
{
    uint8_t k = in.u8();
    if ((k & 3) != 0) {
        return kKeys[k % (sizeof(kKeys) / sizeof(kKeys[0]))];
    }
    size_t len = 1 + (in.u8() % 8);
    std::string s;
    s.reserve(len);
    for (size_t i = 0; i < len; ++i) {
        static constexpr const char kAlpha[] = "abcdefghijklmnopqrstuvwxyz0123456789_-";
        s.push_back(kAlpha[in.u8() % (sizeof(kAlpha) - 1)]);
    }
    return s;
}

std::string pick_section(FuzzIn& in)
{
    return kSections[in.u8() % (sizeof(kSections) / sizeof(kSections[0]))];
}

std::string pick_str_val(FuzzIn& in)
{
    uint8_t k = in.u8() % 12;
    switch (k) {
    case 0: return "";
    case 1: return "0";
    case 2: return "1";
    case 3: return "-1";
    case 4: return "42";
    case 5: return "true";
    case 6: return "false";
    case 7: return "main";
    case 8: return "regtest";
    case 9: return "9223372036854775807";
    case 10: return "-9223372036854775808";
    default: {
        size_t len = in.u8() % 16;
        std::string s;
        s.reserve(len);
        for (size_t i = 0; i < len; ++i) {
            uint8_t c = 0x20 + (in.u8() % 0x5e);
            s.push_back(static_cast<char>(c));
        }
        return s;
    }
    }
}

std::string pick_num_str(FuzzIn& in)
{
    static constexpr const char* kNums[] = {
        "0", "1", "-1", "42", "-42", "2147483647", "-2147483648",
        "9223372036854775807", "-9223372036854775808",
        "9223372036854775808", "-9223372036854775809", "1.5", "1e5"
    };
    return kNums[in.u8() % (sizeof(kNums) / sizeof(kNums[0]))];
}

common::SettingsValue gen_settings_val(FuzzIn& in, int depth)
{
    uint8_t tag = in.u8() % (depth > 0 ? 7 : 5);
    switch (tag) {
    case 0: return common::SettingsValue{};
    case 1: return common::SettingsValue{false};
    case 2: return common::SettingsValue{true};
    case 3: return common::SettingsValue{pick_str_val(in)};
    case 4: {
        common::SettingsValue v;
        std::string ns = pick_num_str(in);
        v.setNumStr(ns);
        return v;
    }
    case 5: {
        common::SettingsValue arr(UniValue::VARR);
        size_t n = in.u8() % 4;
        for (size_t i = 0; i < n; ++i) arr.push_back(gen_settings_val(in, depth - 1));
        return arr;
    }
    default: {
        common::SettingsValue obj(UniValue::VOBJ);
        size_t n = in.u8() % 3;
        for (size_t i = 0; i < n; ++i) obj.pushKVEnd(pick_key(in), gen_settings_val(in, depth - 1));
        return obj;
    }
    }
}

uint32_t gen_flags(FuzzIn& in)
{
    uint32_t f = ArgsManager::ALLOW_ANY;
    uint8_t bits = in.u8();
    if (bits & 1) f |= ArgsManager::DISALLOW_NEGATION;
    if (bits & 2) f |= ArgsManager::DISALLOW_ELISION;
    if (bits & 4) f |= ArgsManager::NETWORK_ONLY;
    if (bits & 8) f |= ArgsManager::SENSITIVE;
    if (bits & 16) f |= ArgsManager::DEBUG_ONLY;
    return f;
}

struct AvailSpec {
    bool has_default;
    uint32_t default_flags;
    std::vector<std::pair<std::string, uint32_t>> entries;
};

AvailSpec gen_available_args(FuzzIn& in)
{
    AvailSpec sp;
    sp.has_default = in.bit();
    sp.default_flags = gen_flags(in);
    std::set<std::string> seen;
    size_t cnt = in.u8() % 12;
    for (size_t i = 0; i < cnt; ++i) {
        std::string nm = "-" + pick_key(in);
        if (seen.insert(nm).second) {
            std::string reg = nm;
            if (in.bit()) reg += "=<val>";
            sp.entries.emplace_back(std::move(reg), gen_flags(in));
        }
    }
    for (const char* netk : {"-regtest", "-testnet", "-testnet4", "-signet", "-chain"}) {
        if (in.bit() && seen.insert(netk).second) {
            sp.entries.emplace_back(netk, ArgsManager::ALLOW_ANY);
        }
    }
    return sp;
}

void write_avail(Wr& w, const AvailSpec& sp)
{
    w.bl(sp.has_default);
    w.u32(sp.default_flags);
    w.u32(static_cast<uint32_t>(sp.entries.size()));
    for (const auto& [name, flags] : sp.entries) {
        w.bytes(name);
        w.u32(flags);
    }
}

void apply_avail(ArgsManager& mgr, const AvailSpec& sp)
{
    if (sp.has_default) mgr.SetDefaultFlags(sp.default_flags);
    else mgr.SetDefaultFlags(std::nullopt);
    for (const auto& [name, flags] : sp.entries) {
        mgr.AddArg(name, "", flags, OptionsCategory::OPTIONS);
    }
}

std::vector<std::string> gen_queries(FuzzIn& in)
{
    std::vector<std::string> qs;
    size_t cnt = 1 + (in.u8() % 8);
    qs.reserve(cnt);
    for (size_t i = 0; i < cnt; ++i) {
        std::string k = pick_key(in);
        qs.push_back(in.bit() ? ("-" + k) : k);
    }
    return qs;
}

void write_core_queries(Wr& out, const ArgsManager& mgr, const std::vector<std::string>& queries)
{
    for (const auto& q : queries) {
        out.settings_val(mgr.GetSetting(q));
        try {
            out.opt_bytes(mgr.GetArg(q));
        } catch (const std::runtime_error&) {
            out.opt_bytes(std::nullopt);
        }
        try {
            out.opt_bool(mgr.GetBoolArg(q));
        } catch (const std::runtime_error&) {
            out.opt_bool(std::nullopt);
        }
        try {
            out.opt_i64(mgr.GetIntArg(q));
        } catch (const std::runtime_error&) {
            out.opt_i64(std::nullopt);
        }
        auto slist = mgr.GetSettingsList(q);
        bool all_str_or_bool = true;
        for (const auto& item : slist) {
            if (!item.isBool() && !item.isStr()) {
                all_str_or_bool = false;
                break;
            }
        }
        if (all_str_or_bool) {
            out.u8(1);
            out.bytes_list(mgr.GetArgs(q));
        } else {
            out.u8(0);
        }
        out.bl(mgr.IsArgSet(q));
        out.bl(mgr.IsArgNegated(q));
        std::string sname = (!q.empty() && q[0] == '-') ? q.substr(1) : q;
        out.settings_val(mgr.GetPersistentSetting(sname));
    }
    try {
        std::string cs = mgr.GetChainTypeString();
        out.opt_bytes(cs);
    } catch (const std::runtime_error&) {
        out.opt_bytes(std::nullopt);
    }
    try {
        ChainType ct = mgr.GetChainType();
        switch (ct) {
        case ChainType::MAIN: out.u8(1); break;
        case ChainType::TESTNET: out.u8(2); break;
        case ChainType::SIGNET: out.u8(3); break;
        case ChainType::REGTEST: out.u8(4); break;
        case ChainType::TESTNET4: out.u8(5); break;
        }
    } catch (const std::runtime_error&) {
        out.u8(0);
    }
    out.section_infos(mgr.GetUnrecognizedSections());
    auto unsuit_set = mgr.GetUnsuitableSectionOnlyArgs();
    std::vector<std::string> unsuit(unsuit_set.begin(), unsuit_set.end());
    out.bytes_list(unsuit);
}

std::string gen_config_text(FuzzIn& in)
{
    if ((in.u8() % 5) == 0) {
        size_t n = in.u8() % 80;
        std::string s;
        s.reserve(n);
        for (size_t i = 0; i < n; ++i) {
            uint8_t b = in.u8();
            if (b == 0) b = '\n';
            s.push_back(static_cast<char>(b));
        }
        return s;
    }
    std::string out;
    size_t lines = in.u8() % 12;
    for (size_t i = 0; i < lines; ++i) {
        uint8_t kind = in.u8() % 9;
        if (kind == 0) {
            out += "   \t ";
        } else if (kind == 1) {
            out += "# comment " + pick_str_val(in);
        } else if (kind == 2) {
            out += "[" + pick_section(in) + "]";
        } else if (kind == 3) {
            out += "-" + pick_key(in) + "=1";
        } else if (kind == 4) {
            out += "no" + pick_key(in);
        } else if (kind == 5) {
            std::string k = pick_key(in);
            if (in.bit()) k = "no" + k;
            out += k + "=" + pick_str_val(in);
            if ((in.u8() % 4) == 0) out += " # trailing";
        } else if (kind == 6) {
            std::string sec = pick_section(in);
            std::string k = pick_key(in);
            if (in.bit()) k = "no" + k;
            out += sec + "." + k + " = " + pick_str_val(in);
        } else if (kind == 7) {
            out += "rpcpassword=secret";
            if (in.bit()) out += "#comment";
        } else {
            out += "conf=other.conf";
        }
        out += (in.bit() ? "\n" : "\r\n");
    }
    return out;
}

std::string gen_json_text(FuzzIn& in)
{
    uint8_t kind = in.u8() % 8;
    if (kind == 0) return "null";
    if (kind == 1) return "[1, 2, true]";
    if (kind == 2) return "\"not an object\"";
    if (kind == 3) return "{\"a\": 1, \"a\": 2}";
    if (kind == 4) {
        size_t n = in.u8() % 64;
        std::string s;
        s.reserve(n);
        for (size_t i = 0; i < n; ++i) {
            uint8_t c = in.u8();
            if (c >= 0x80 || c == 0) c = ' ';
            s.push_back(static_cast<char>(c));
        }
        return s;
    }
    if (kind == 5) {
        return "{\"_warning_\": \"auto\", \"" + pick_key(in) + "\": \"" + pick_str_val(in) + "\"}";
    }
    common::SettingsValue obj(UniValue::VOBJ);
    if (in.bit()) obj.pushKVEnd("_warning_", "msg");
    size_t cnt = in.u8() % 5;
    std::set<std::string> used;
    bool inject_dup = (kind == 6);
    for (size_t i = 0; i < cnt; ++i) {
        std::string k = pick_key(in);
        if (!inject_dup && !used.insert(k).second) continue;
        obj.pushKVEnd(k, gen_settings_val(in, 2));
    }
    return obj.write(in.bit() ? 4 : 0, 1);
}

std::vector<std::string> gen_argv(FuzzIn& in)
{
    std::vector<std::string> argv;
    size_t cnt = in.u8() % 10;
    for (size_t i = 0; i < cnt; ++i) {
        uint8_t kind = in.u8() % 9;
        std::string a;
        if (kind == 0) {
            a = "-";
        } else if (kind == 1) {
            a = "--" + pick_key(in);
            if (in.bit()) a += "=" + pick_str_val(in);
        } else if (kind == 2) {
            a = "-" + pick_key(in) + "=" + pick_str_val(in);
        } else if (kind == 3) {
            a = "-no" + pick_key(in);
            if (in.bit()) a += "=" + pick_str_val(in);
        } else if (kind == 4) {
            a = "-" + pick_section(in) + "." + pick_key(in) + "=1";
        } else if (kind == 5) {
            a = "-includeconf=x.conf";
        } else if (kind == 6) {
            a = "-noincludeconf";
        } else if (kind == 7) {
            a = pick_key(in);
        } else {
            a = "-" + pick_key(in);
        }
        a.erase(std::remove(a.begin(), a.end(), '\0'), a.end());
        argv.push_back(std::move(a));
    }
    return argv;
}

void write_kv_val_map(Wr& w, const std::map<std::string, common::SettingsValue>& m)
{
    w.u32(static_cast<uint32_t>(m.size()));
    for (const auto& [k, v] : m) {
        w.bytes(k);
        w.settings_val(v);
    }
}

void write_kv_list_map(Wr& w, const std::map<std::string, std::vector<common::SettingsValue>>& m)
{
    w.u32(static_cast<uint32_t>(m.size()));
    for (const auto& [k, vs] : m) {
        w.bytes(k);
        w.u32(static_cast<uint32_t>(vs.size()));
        for (const auto& v : vs) w.settings_val(v);
    }
}

void write_settings_struct(Wr& w, const common::Settings& s)
{
    write_kv_val_map(w, s.forced_settings);
    write_kv_list_map(w, s.command_line_options);
    write_kv_val_map(w, s.rw_settings);
    w.u32(static_cast<uint32_t>(s.ro_config.size()));
    for (const auto& [sec, sub] : s.ro_config) {
        w.bytes(sec);
        write_kv_list_map(w, sub);
    }
}

void run_config_parse(FuzzIn& in)
{
    AvailSpec avail = gen_available_args(in);
    std::string conf_text = gen_config_text(in);
    std::string filepath = in.bit() ? "bitcoin.conf" : "extra.conf";
    bool ignore_invalid = in.bit();
    std::string network = pick_section(in);
    std::vector<std::string> queries = gen_queries(in);

    Wr req;
    req.u8(g_cal);
    write_avail(req, avail);
    req.bytes(conf_text);
    req.bytes(filepath);
    req.bl(ignore_invalid);
    req.bytes(network);
    req.bytes_list(queries);

    ArgsManager mgr;
    apply_avail(mgr, avail);
    mgr.SelectConfigNetwork(network);
    std::istringstream stream(conf_text);
    std::string err;
    bool ok = mgr.ReadConfigStream(stream, filepath, err, ignore_invalid);

    Wr core;
    core.bl(ok);
    core.section_infos(mgr.m_config_sections);
    write_core_queries(core, mgr, queries);

    check_eq("config_parse", core.b, call(lean_args_config_parse, req));
}

void run_settings_merge(FuzzIn& in)
{
    common::Settings s;
    std::string target = pick_key(in);
    std::string sec = pick_section(in);

    size_t nf = in.u8() % 3;
    for (size_t i = 0; i < nf; ++i) {
        std::string k = in.bit() ? target : pick_key(in);
        s.forced_settings[k] = gen_settings_val(in, 2);
    }
    size_t nc = in.u8() % 3;
    for (size_t i = 0; i < nc; ++i) {
        std::string k = in.bit() ? target : pick_key(in);
        size_t m = in.u8() % 4;
        auto& vec = s.command_line_options[k];
        for (size_t j = 0; j < m; ++j) vec.push_back(gen_settings_val(in, 2));
    }
    size_t nrw = in.u8() % 3;
    for (size_t i = 0; i < nrw; ++i) {
        std::string k = in.bit() ? target : pick_key(in);
        s.rw_settings[k] = gen_settings_val(in, 2);
    }
    size_t nro = in.u8() % 4;
    for (size_t i = 0; i < nro; ++i) {
        std::string rsec = (in.u8() % 3 == 0) ? "" : (in.bit() ? sec : pick_section(in));
        std::string k = in.bit() ? target : pick_key(in);
        size_t m = in.u8() % 4;
        auto& vec = s.ro_config[rsec][k];
        for (size_t j = 0; j < m; ++j) vec.push_back(gen_settings_val(in, 2));
    }

    bool ign_def = in.bit();
    bool ign_nonp = in.bit();
    bool get_chain = in.bit();
    std::string json_in = gen_json_text(in);

    std::map<std::string, common::SettingsValue> write_map;
    size_t nw = in.u8() % 4;
    for (size_t i = 0; i < nw; ++i) {
        std::string k = pick_key(in);
        write_map[k] = gen_settings_val(in, 2);
    }

    Wr req;
    req.u8(g_cal);
    write_settings_struct(req, s);
    req.bytes(sec);
    req.bytes(target);
    req.bl(ign_def);
    req.bl(ign_nonp);
    req.bl(get_chain);
    req.bytes(json_in);
    write_kv_val_map(req, write_map);

    common::SettingsValue v = common::GetSetting(s, sec, target, ign_def, ign_nonp, get_chain);
    std::vector<common::SettingsValue> lst = common::GetSettingsList(s, sec, target, ign_def);
    bool only_def = common::OnlyHasDefaultSectionSetting(s, sec, target);

    {
        std::ofstream ofs(g_tmp_in, std::ios::binary | std::ios::trunc);
        ofs.write(json_in.data(), static_cast<std::streamsize>(json_in.size()));
    }
    std::map<std::string, common::SettingsValue> read_out;
    std::vector<std::string> read_errs;
    bool read_ok = common::ReadSettings(fs::PathFromString(g_tmp_in), read_out, read_errs);

    std::vector<std::string> write_errs;
    bool write_ok = common::WriteSettings(fs::PathFromString(g_tmp_out), write_map, write_errs);
    std::string written_str;
    if (write_ok) {
        std::ifstream ifs(g_tmp_out, std::ios::binary);
        written_str.assign(std::istreambuf_iterator<char>(ifs), std::istreambuf_iterator<char>());
    }

    Wr core;
    core.settings_val(v);
    core.u32(static_cast<uint32_t>(lst.size()));
    for (const auto& item : lst) core.settings_val(item);
    core.bl(only_def);
    if (!read_ok) {
        core.u8(0);
    } else {
        core.u8(1);
        write_kv_val_map(core, read_out);
    }
    core.bytes(written_str);

    check_eq("settings_merge", core.b, call(lean_args_settings_merge, req));
}

void run_cli_parse(FuzzIn& in)
{
    AvailSpec avail = gen_available_args(in);
    std::vector<std::string> argv_strs = gen_argv(in);
    std::string network = pick_section(in);
    std::string soft_key = in.bit() ? ("-" + pick_key(in)) : "";
    std::string soft_val = pick_str_val(in);
    std::string force_key = in.bit() ? ("-" + pick_key(in)) : "";
    std::string force_val = pick_str_val(in);
    std::vector<std::string> queries = gen_queries(in);

    Wr req;
    req.u8(g_cal);
    write_avail(req, avail);
    req.bytes_list(argv_strs);
    req.bytes(network);
    req.bytes(soft_key);
    req.bytes(soft_val);
    req.bytes(force_key);
    req.bytes(force_val);
    req.bytes_list(queries);

    ArgsManager mgr;
    apply_avail(mgr, avail);
    mgr.SelectConfigNetwork(network);
    std::vector<const char*> c_argv;
    c_argv.reserve(argv_strs.size() + 1);
    c_argv.push_back("bitcoind");
    for (const auto& s : argv_strs) c_argv.push_back(s.c_str());
    std::string err;
    bool ok = mgr.ParseParameters(static_cast<int>(c_argv.size()), c_argv.data(), err);
    bool soft_ok = false;
    if (ok && !soft_key.empty()) {
        soft_ok = mgr.SoftSetArg(soft_key, soft_val);
    }
    if (ok && !force_key.empty()) {
        mgr.ForceSetArg(force_key, force_val);
    }

    Wr core;
    core.bl(ok);
    core.bl(soft_ok);
    write_core_queries(core, mgr, queries);

    check_eq("cli_parse", core.b, call(lean_args_cli_parse, req));
}

void run_precedence(FuzzIn& in)
{
    AvailSpec avail = gen_available_args(in);
    std::string conf_text = gen_config_text(in);
    std::string rw_json = gen_json_text(in);
    std::vector<std::string> argv_strs = gen_argv(in);
    std::map<std::string, common::SettingsValue> forced_map;
    size_t nf = in.u8() % 4;
    for (size_t i = 0; i < nf; ++i) {
        forced_map[pick_key(in)] = gen_settings_val(in, 2);
    }
    std::string network = pick_section(in);
    std::vector<std::string> queries = gen_queries(in);

    Wr req;
    req.u8(g_cal);
    write_avail(req, avail);
    req.bytes(conf_text);
    req.bytes(rw_json);
    req.bytes_list(argv_strs);
    write_kv_val_map(req, forced_map);
    req.bytes(network);
    req.bytes_list(queries);

    ArgsManager mgr;
    apply_avail(mgr, avail);
    mgr.SelectConfigNetwork(network);
    std::istringstream stream(conf_text);
    std::string err;
    bool conf_ok = mgr.ReadConfigStream(stream, "bitcoin.conf", err, false);

    {
        std::ofstream ofs(g_tmp_in, std::ios::binary | std::ios::trunc);
        ofs.write(rw_json.data(), static_cast<std::streamsize>(rw_json.size()));
    }
    std::map<std::string, common::SettingsValue> rw_map;
    std::vector<std::string> rw_errs;
    bool rw_ok = common::ReadSettings(fs::PathFromString(g_tmp_in), rw_map, rw_errs);
    if (rw_ok) {
        mgr.m_settings.rw_settings = std::move(rw_map);
    }

    std::vector<const char*> c_argv;
    c_argv.reserve(argv_strs.size() + 1);
    c_argv.push_back("bitcoind");
    for (const auto& s : argv_strs) c_argv.push_back(s.c_str());
    std::string cli_err;
    bool cli_ok = mgr.ParseParameters(static_cast<int>(c_argv.size()), c_argv.data(), cli_err);
    mgr.m_settings.forced_settings = forced_map;

    Wr core;
    core.bl(conf_ok);
    core.bl(rw_ok);
    core.bl(cli_ok);
    write_core_queries(core, mgr, queries);

    check_eq("precedence", core.b, call(lean_args_precedence, req));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_init();
    if (size < 2) return 0;
    FuzzIn in(data, size);
    int mode = g_mode >= 0 ? g_mode : static_cast<int>(in.u8() % 4);
    switch (mode) {
    case 0: run_config_parse(in); break;
    case 1: run_settings_merge(in); break;
    case 2: run_cli_parse(in); break;
    default: run_precedence(in); break;
    }
    return 0;
}
