#include "../../../tools/fuzz_tlac_common.h"
#include "v2_cfg.h"

#include <bip324.h>
#include <chainparams.h>
#include <key.h>
#include <net.h>
#include <protocol.h>
#include <random.h>
#include <util/chaintype.h>
#include <util/translation.h>

#include <cstring>
#include <memory>

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

constexpr size_t UNIT{8};
constexpr size_t VERSION_PAYLOAD{104};
constexpr size_t MAX_STEPS{128};

bool g_model_init = false;
ECC_Context* g_ecc = nullptr;

void cleanup_core()
{
    delete g_ecc;
    g_ecc = nullptr;
}

void ensure_core_once()
{
    if (g_ecc) return;
    g_ecc = new ECC_Context();
    SelectParams(ChainType::MAIN);
    std::atexit(cleanup_core);
}

struct FrameSpec {
    std::string type;
    std::vector<uint8_t> payload;
    size_t expected_wire_len{0};
    bool expect_reject{false};
};

FrameSpec make_frame_spec(const std::string& kind)
{
    if (kind == "short") {
        std::vector<uint8_t> payload{0xA1, 0xA2, 0xA3, 0xA4, 0xA5, 0xA6, 0xA7, 0xA8};
        return {NetMsgType::PING, payload, 1 + payload.size() + BIP324Cipher::EXPANSION, false};
    }
    if (kind == "long") {
        std::vector<uint8_t> payload{0xB1, 0xB2, 0xB3, 0xB4, 0xB5, 0xB6, 0xB7, 0xB8};
        return {"custommsg", payload, 1 + CMessageHeader::MESSAGE_TYPE_SIZE + payload.size() + BIP324Cipher::EXPANSION, false};
    }
    std::vector<uint8_t> payload{0xC1, 0xC2, 0xC3, 0xC4};
    return {std::string(1, '\x01'), payload, 1 + CMessageHeader::MESSAGE_TYPE_SIZE + payload.size() + BIP324Cipher::EXPANSION, true};
}

std::unique_ptr<Transport> make_v2_transport_det(const CKey& key, const uint256& ent, bool initiating, std::vector<uint8_t> garbage)
{
    return std::make_unique<V2Transport>(initiating ? 0 : 1, initiating, key, MakeByteSpan(ent), std::move(garbage));
}

std::unique_ptr<Transport> make_v2_transport(FastRandomContext& rng, bool initiating, size_t garbage_bytes)
{
    CKey key;
    key.MakeNewKey(true);
    uint256 ent = rng.rand256();
    std::vector<uint8_t> garbage = rng.randbytes<uint8_t>(garbage_bytes);
    return make_v2_transport_det(key, ent, initiating, std::move(garbage));
}

size_t transport_pending(const Transport& t)
{
    const auto& [to_send, more, type] = t.GetBytesToSend(false);
    return to_send.size();
}

bool check_send_rejected(Transport& t, bool expect_more_true)
{
    const auto& [to_send_t, more_t, type_t] = t.GetBytesToSend(true);
    const auto& [to_send_f, more_f, type_f] = t.GetBytesToSend(false);
    if (more_t != expect_more_true || more_f) return false;
    size_t before = to_send_f.size();
    if (to_send_t.size() != before) return false;
    CSerializedNetMsg probe;
    probe.m_type = NetMsgType::PING;
    probe.data = {0x51, 0x52, 0x53, 0x54};
    if (t.SetMessageToSend(probe)) return false;
    if (probe.data.size() != 4) return false;
    return transport_pending(t) == before;
}

bool queue_v2_frame(Transport& t, const std::string& kind)
{
    FrameSpec fs = make_frame_spec(kind);
    CSerializedNetMsg msg;
    msg.m_type = fs.type;
    msg.data = fs.payload;
    if (!t.SetMessageToSend(msg)) return false;
    if (!msg.data.empty()) return false;
    const auto& [to_send_t, more_t, type_t] = t.GetBytesToSend(true);
    const auto& [to_send_f, more_f, type_f] = t.GetBytesToSend(false);
    if (!more_t || more_f) return false;
    if (type_t != fs.type || type_f != fs.type) return false;
    return to_send_t.size() == fs.expected_wire_len && to_send_f.size() == fs.expected_wire_len;
}

bool drain_transport(Transport& t, std::vector<uint8_t>& out, size_t max_bytes)
{
    size_t drained = 0;
    while (max_bytes == 0 || drained < max_bytes) {
        const auto& [to_send, more, type] = t.GetBytesToSend(false);
        if (to_send.empty()) break;
        size_t want = to_send.size();
        if (max_bytes > 0) {
            want = std::min(want, max_bytes - drained);
        } else if (drained == 0 && want > 5) {
            want = 5;
        }
        out.insert(out.end(), to_send.begin(), to_send.begin() + want);
        t.MarkBytesSent(want);
        drained += want;
    }
    return max_bytes == 0 ? (drained > 0) : (drained == max_bytes);
}

bool feed_all(Transport& t, std::span<const uint8_t> sp)
{
    while (!sp.empty()) {
        size_t before = sp.size();
        if (!t.ReceivedBytes(sp)) return false;
        if (sp.size() == before) return false;
    }
    return true;
}

bool deliver_and_verify(Transport& t, const std::string& kind)
{
    if (!t.ReceivedMessageComplete()) return false;
    FrameSpec fs = make_frame_spec(kind);
    bool reject_message{false};
    CNetMessage msg = t.GetReceivedMessage(NodeClock::now(), reject_message);
    if (t.ReceivedMessageComplete()) return false;
    if (fs.expect_reject) return reject_message;
    if (reject_message) return false;
    if (msg.m_type != fs.type) return false;
    if (msg.m_message_size != fs.payload.size() || msg.m_recv.size() != fs.payload.size()) return false;
    return std::memcmp(msg.m_recv.data(), fs.payload.data(), fs.payload.size()) == 0;
}

bool verify_v2_roundtrip(Transport& from, Transport& to, const std::string& kind, bool check_busy)
{
    if (!queue_v2_frame(from, kind)) return false;
    if (check_busy && !check_send_rejected(from, true)) return false;
    std::vector<uint8_t> wire;
    if (!drain_transport(from, wire, 0)) return false;
    if (transport_pending(from) != 0) return false;
    std::span<const uint8_t> sp{wire};
    if (!feed_all(to, sp)) return false;
    return deliver_and_verify(to, kind);
}

bool verify_v1_fallback_send(Transport& v2_in_v1, Transport& v1_peer)
{
    std::vector<uint8_t> payload{0xD1, 0xD2, 0xD3, 0xD4};
    CSerializedNetMsg msg;
    msg.m_type = NetMsgType::PONG;
    msg.data = payload;
    if (!v2_in_v1.SetMessageToSend(msg) || !msg.data.empty()) return false;
    std::vector<uint8_t> wire;
    if (!drain_transport(v2_in_v1, wire, 0)) return false;
    if (transport_pending(v2_in_v1) != 0) return false;
    std::span<const uint8_t> sp{wire};
    if (!feed_all(v1_peer, sp)) return false;
    if (!v1_peer.ReceivedMessageComplete()) return false;
    bool reject_message{false};
    CNetMessage rec = v1_peer.GetReceivedMessage(NodeClock::now(), reject_message);
    if (reject_message || rec.m_type != NetMsgType::PONG) return false;
    if (rec.m_message_size != payload.size() || rec.m_recv.size() != payload.size()) return false;
    return std::memcmp(rec.m_recv.data(), payload.data(), payload.size()) == 0;
}

#if V2_MODE_FRAMING

constexpr uint32_t FACT_NOT_READY = 1u << 0;
constexpr uint32_t FACT_HS_BUSY = 1u << 1;
constexpr uint32_t FACT_V1_FB = 1u << 2;
constexpr uint32_t FACT_Q_SHORT = 1u << 3;
constexpr uint32_t FACT_Q_LONG = 1u << 4;
constexpr uint32_t FACT_Q_BAD = 1u << 5;
constexpr uint32_t FACT_APP_BUSY = 1u << 6;
constexpr uint32_t FACT_FLUSH = 1u << 7;
constexpr uint32_t FACT_RECV = 1u << 8;
constexpr uint32_t FACT_DELIVER = 1u << 9;
constexpr uint32_t FACT_DECOY = 1u << 10;
constexpr uint32_t FACT_REKEY = 1u << 11;
constexpr uint32_t FACT_TAMPER_LEN = 1u << 12;
constexpr uint32_t FACT_TAMPER_MAC = 1u << 13;
constexpr uint32_t FACT_OVER_GARB = 1u << 14;

struct FramingVarIdx {
    int phase{-1};
    int sendSlot{-1};
    int w1{-1};
    int w2{-1};
    int recvSlot{-1};
    int sent{-1};
    int authSent{-1};
    int deliv{-1};
    int decoys{-1};
    int rekeyed{-1};
    int err{-1};
    int lastRes{-1};
};

struct FramingObs {
    std::string phase;
    std::string sendSlot;
    std::string w1;
    std::string w2;
    std::string recvSlot;
    int sent{0};
    int authSent{0};
    int deliv{0};
    int decoys{0};
    bool rekeyed{false};
    bool err{false};
    std::string lastRes;
    uint32_t enabled{0};
};

FramingVarIdx g_fv;

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    tlac_common::init_model();
    g_fv.phase = tlac_common::var_index("phase");
    g_fv.sendSlot = tlac_common::var_index("sendSlot");
    g_fv.w1 = tlac_common::var_index("w1");
    g_fv.w2 = tlac_common::var_index("w2");
    g_fv.recvSlot = tlac_common::var_index("recvSlot");
    g_fv.sent = tlac_common::var_index("sent");
    g_fv.authSent = tlac_common::var_index("authSent");
    g_fv.deliv = tlac_common::var_index("deliv");
    g_fv.decoys = tlac_common::var_index("decoys");
    g_fv.rekeyed = tlac_common::var_index("rekeyed");
    g_fv.err = tlac_common::var_index("err");
    g_fv.lastRes = tlac_common::var_index("lastRes");
}

uint32_t framing_act_bit(const char* name)
{
    if (std::strcmp(name, "TrySendNotReady") == 0) return FACT_NOT_READY;
    if (std::strcmp(name, "TrySendHsBusy") == 0) return FACT_HS_BUSY;
    if (std::strcmp(name, "EnterV1Fallback") == 0) return FACT_V1_FB;
    if (std::strcmp(name, "QueueShort") == 0) return FACT_Q_SHORT;
    if (std::strcmp(name, "QueueLong") == 0) return FACT_Q_LONG;
    if (std::strcmp(name, "QueueBad") == 0) return FACT_Q_BAD;
    if (std::strcmp(name, "TrySendAppBusy") == 0) return FACT_APP_BUSY;
    if (std::strcmp(name, "FlushSend") == 0) return FACT_FLUSH;
    if (std::strcmp(name, "RecvFromWire") == 0) return FACT_RECV;
    if (std::strcmp(name, "DeliverMsg") == 0) return FACT_DELIVER;
    if (std::strcmp(name, "InjectDecoy") == 0) return FACT_DECOY;
    if (std::strcmp(name, "CrossRekey") == 0) return FACT_REKEY;
    if (std::strcmp(name, "TamperLen") == 0) return FACT_TAMPER_LEN;
    if (std::strcmp(name, "TamperMac") == 0) return FACT_TAMPER_MAC;
    if (std::strcmp(name, "OversizedGarbage") == 0) return FACT_OVER_GARB;
    return 0;
}

FramingObs read_framing_obs()
{
    FramingObs m;
    m.phase = tlac_common::as_str(tlac_common::cur_var(g_fv.phase));
    m.sendSlot = tlac_common::as_str(tlac_common::cur_var(g_fv.sendSlot));
    m.w1 = tlac_common::as_str(tlac_common::cur_var(g_fv.w1));
    m.w2 = tlac_common::as_str(tlac_common::cur_var(g_fv.w2));
    m.recvSlot = tlac_common::as_str(tlac_common::cur_var(g_fv.recvSlot));
    m.sent = tlac_common::as_i32(tlac_common::cur_var(g_fv.sent));
    m.authSent = tlac_common::as_i32(tlac_common::cur_var(g_fv.authSent));
    m.deliv = tlac_common::as_i32(tlac_common::cur_var(g_fv.deliv));
    m.decoys = tlac_common::as_i32(tlac_common::cur_var(g_fv.decoys));
    m.rekeyed = tlac_common::as_bool(tlac_common::cur_var(g_fv.rekeyed));
    m.err = tlac_common::as_bool(tlac_common::cur_var(g_fv.err));
    m.lastRes = tlac_common::as_str(tlac_common::cur_var(g_fv.lastRes));
    if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
    size_t n = tlac_fuzz_next_count();
    for (size_t i = 0; i < n; ++i) {
        m.enabled |= framing_act_bit(tlac_fuzz_succ_act_name(i));
    }
    return m;
}

std::string kind_of_type(const std::string& type)
{
    if (type == NetMsgType::PING) return "short";
    if (type == "custommsg") return "long";
    if (type == std::string(1, '\x01')) return "bad";
    if (type.empty()) return "none";
    return "?" + type;
}

std::vector<uint8_t> encode_frame_contents(const std::string& type, const std::vector<uint8_t>& payload)
{
    std::vector<uint8_t> contents;
    if (type == NetMsgType::PING) {
        contents.resize(1 + payload.size());
        contents[0] = 18;
        std::copy(payload.begin(), payload.end(), contents.begin() + 1);
    } else {
        contents.resize(1 + CMessageHeader::MESSAGE_TYPE_SIZE + payload.size(), 0);
        std::copy(type.begin(), type.end(), contents.data() + 1);
        std::copy(payload.begin(), payload.end(), contents.begin() + 1 + CMessageHeader::MESSAGE_TYPE_SIZE);
    }
    return contents;
}

std::vector<uint8_t> encrypt_packet(BIP324Cipher& cipher, const std::vector<uint8_t>& contents, const std::vector<uint8_t>& aad, bool ignore)
{
    std::vector<uint8_t> out(contents.size() + BIP324Cipher::EXPANSION);
    cipher.Encrypt(MakeByteSpan(contents), MakeByteSpan(aad), ignore, MakeWritableByteSpan(out));
    return out;
}

bool feed_chunked(Transport& t, std::span<const uint8_t> sp, bool expect_complete_at_end)
{
    size_t off = 0;
    while (off < sp.size()) {
        size_t step = (off < BIP324Cipher::LENGTH_LEN) ? 1 : std::min<size_t>(5, sp.size() - off);
        std::span<const uint8_t> chunk = sp.subspan(off, step);
        if (!t.ReceivedBytes(chunk)) return false;
        if (!chunk.empty()) {
            if (!expect_complete_at_end) return false;
            return t.ReceivedMessageComplete();
        }
        off += step;
        if (expect_complete_at_end && off < sp.size() && t.ReceivedMessageComplete()) return false;
    }
    return t.ReceivedMessageComplete() == expect_complete_at_end;
}

struct FramingSession {
    std::unique_ptr<Transport> ini;
    std::unique_ptr<Transport> rsp;
    FastRandomContext rng;
    CKey ini_key;
    uint256 ini_ent;
    std::vector<uint8_t> ini_garbage;
    std::optional<BIP324Cipher> sidecar;
    bool use_sidecar{V2_ALLOW_DECOY || V2_ALLOW_FAULTS || V2_REKEY_STEP};
    std::string w1{"none"};
    std::string w2{"none"};
    std::string recvSlot{"none"};
    int sent{0};
    int authSent{0};
    int deliv{0};
    int decoys{0};
    bool rekeyed{false};
    bool err{false};
    std::string err_phase;
    std::string lastRes{"init"};
    std::vector<uint8_t> wire_bytes;
    std::vector<size_t> wire_lens;

    void Reset()
    {
        ensure_core_once();
        ini_key.MakeNewKey(true);
        ini_ent = rng.rand256();
        ini_garbage = rng.randbytes<uint8_t>(UNIT);
        ini = make_v2_transport_det(ini_key, ini_ent, true, ini_garbage);
        rsp = make_v2_transport(rng, false, UNIT);
        sidecar.reset();
        w1 = "none";
        w2 = "none";
        recvSlot = "none";
        sent = 0;
        authSent = 0;
        deliv = 0;
        decoys = 0;
        rekeyed = false;
        err = false;
        err_phase.clear();
        lastRes = "init";
        wire_bytes.clear();
        wire_lens.clear();
    }

    std::string Phase() const
    {
        if (err && !err_phase.empty()) return err_phase;
        if (rsp->GetInfo().transport_type == TransportProtocolType::V1) return "v1_fb";
        if (ini->GetInfo().transport_type == TransportProtocolType::V2 &&
            rsp->GetInfo().transport_type == TransportProtocolType::V2) return "v2_app";
        if (ini->GetInfo().transport_type == TransportProtocolType::DETECTING &&
            rsp->GetInfo().transport_type == TransportProtocolType::DETECTING) {
            return transport_pending(*rsp) > 0 ? "hs_ready" : "pre_hs";
        }
        return "?";
    }

    std::string SendSlot() const
    {
        const auto& [to_send, more, type] = ini->GetBytesToSend(false);
        return to_send.empty() ? "none" : kind_of_type(type);
    }

    bool StepNotReady()
    {
        if (err) return false;
        if (!check_send_rejected(*ini, false)) return false;
        if (!check_send_rejected(*rsp, false)) return false;
        std::vector<uint8_t> ini_hs;
        if (!drain_transport(*ini, ini_hs, 0)) return false;
        std::span<const uint8_t> sp_i{ini_hs};
        if (!rsp->ReceivedBytes(sp_i) || !sp_i.empty()) return false;
        std::vector<uint8_t> rsp_key;
        if (!drain_transport(*rsp, rsp_key, EllSwiftPubKey::size())) return false;
        if (use_sidecar) {
            sidecar.emplace(ini_key, MakeByteSpan(ini_ent));
            sidecar->Initialize(EllSwiftPubKey(MakeByteSpan(rsp_key)), true);
        }
        std::span<const uint8_t> sp_r{rsp_key};
        if (!ini->ReceivedBytes(sp_r) || !sp_r.empty()) return false;
        lastRes = "rej_not_ready";
        return true;
    }

    bool StepHsBusy()
    {
        if (err) return false;
        if (!check_send_rejected(*ini, true)) return false;
        std::vector<uint8_t> ini_tail;
        if (!drain_transport(*ini, ini_tail, 0)) return false;
        if (use_sidecar) {
            std::vector<uint8_t> ver_contents(1, 0);
            (void)encrypt_packet(*sidecar, ver_contents, ini_garbage, false);
        }
        std::span<const uint8_t> sp_i{ini_tail};
        if (!rsp->ReceivedBytes(sp_i) || !sp_i.empty()) return false;
        std::vector<uint8_t> rsp_tail;
        if (!drain_transport(*rsp, rsp_tail, 0)) return false;
        std::span<const uint8_t> sp_r{rsp_tail};
        if (!ini->ReceivedBytes(sp_r) || !sp_r.empty()) return false;
        lastRes = "rej_busy";
        return true;
    }

    bool StepV1Fallback()
    {
        if (err) return false;
        auto check_mismatch = [&](size_t pos) {
            auto probe = make_v2_transport(rng, false, UNIT);
            CSerializedNetMsg ver;
            ver.m_type = NetMsgType::VERSION;
            ver.data = rng.randbytes<uint8_t>(VERSION_PAYLOAD);
            V1Transport v1(0);
            if (!v1.SetMessageToSend(ver)) return false;
            std::vector<uint8_t> v1_wire;
            if (!drain_transport(v1, v1_wire, 0)) return false;
            v1_wire[pos] ^= 0x01;
            std::span<const uint8_t> sp{v1_wire.data(), 16};
            if (!probe->ReceivedBytes(sp)) return false;
            return probe->GetInfo().transport_type == TransportProtocolType::DETECTING && transport_pending(*probe) > 0;
        };
        if (!check_mismatch(0) || !check_mismatch(15)) return false;
        ini = std::make_unique<V1Transport>(0);
        rsp = make_v2_transport(rng, false, UNIT);
        CSerializedNetMsg ver;
        ver.m_type = NetMsgType::VERSION;
        ver.data = rng.randbytes<uint8_t>(VERSION_PAYLOAD);
        if (!ini->SetMessageToSend(ver)) return false;
        std::vector<uint8_t> v1_wire;
        if (!drain_transport(*ini, v1_wire, 0)) return false;
        std::span<const uint8_t> sp{v1_wire};
        for (size_t i = 0; i < 15; ++i) {
            std::span<const uint8_t> one = sp.subspan(i, 1);
            if (!rsp->ReceivedBytes(one) || !one.empty()) return false;
            if (rsp->GetInfo().transport_type != TransportProtocolType::DETECTING) return false;
        }
        std::span<const uint8_t> rest = sp.subspan(15);
        if (!feed_all(*rsp, rest)) return false;
        if (rsp->GetInfo().transport_type != TransportProtocolType::V1) return false;
        if (!rsp->ReceivedMessageComplete()) return false;
        bool reject_ver{false};
        CNetMessage got_ver = rsp->GetReceivedMessage(NodeClock::now(), reject_ver);
        if (reject_ver || got_ver.m_type != NetMsgType::VERSION) return false;
        if (!verify_v1_fallback_send(*rsp, *ini)) return false;
        lastRes = "v1_ok";
        return true;
    }

    bool StepQueue(const std::string& kind)
    {
        if (err || sent >= V2_MAX_MSGS) return false;
        if (!queue_v2_frame(*ini, kind)) return false;
        ++sent;
        if (kind == "short" || kind == "long") ++authSent;
        lastRes = "ok";
        return true;
    }

    bool StepAppBusy()
    {
        if (err || lastRes == "rej_busy") return false;
        if (!check_send_rejected(*ini, true)) return false;
        lastRes = "rej_busy";
        return true;
    }

    bool StepFlush()
    {
        if (err || w2 != "none") return false;
        std::string kind = SendSlot();
        std::vector<uint8_t> discarded;
        if (!drain_transport(*ini, discarded, 0)) return false;
        if (use_sidecar) {
            FrameSpec fs = make_frame_spec(kind);
            std::vector<uint8_t> contents = encode_frame_contents(fs.type, fs.payload);
            std::vector<uint8_t> pkt = encrypt_packet(*sidecar, contents, {}, false);
            wire_bytes.insert(wire_bytes.end(), pkt.begin(), pkt.end());
            wire_lens.push_back(pkt.size());
        } else {
            wire_bytes.insert(wire_bytes.end(), discarded.begin(), discarded.end());
            wire_lens.push_back(discarded.size());
        }
        if (w1 == "none") {
            w1 = kind;
        } else {
            w2 = kind;
        }
        lastRes = "ok";
        return true;
    }

    bool StepRecv()
    {
        if (err || recvSlot != "none" || w1 == "none") return false;
        bool had_second = (w2 != "none");
        if (V2_CHUNK_BYTES > 0) {
            if (wire_lens.empty()) return false;
            size_t flen = wire_lens.front();
            std::span<const uint8_t> frame{wire_bytes.data(), flen};
            if (!feed_chunked(*rsp, frame, true)) return false;
            wire_bytes.erase(wire_bytes.begin(), wire_bytes.begin() + flen);
            wire_lens.erase(wire_lens.begin());
        } else {
            std::span<const uint8_t> sp{wire_bytes};
            if (!rsp->ReceivedBytes(sp)) return false;
            size_t consumed = wire_bytes.size() - sp.size();
            wire_bytes.erase(wire_bytes.begin(), wire_bytes.begin() + consumed);
            if (!wire_lens.empty()) wire_lens.erase(wire_lens.begin());
        }
        if (!rsp->ReceivedMessageComplete()) return false;
        if (had_second ? wire_bytes.empty() : !wire_bytes.empty()) return false;
        recvSlot = w1;
        w1 = w2;
        w2 = "none";
        lastRes = "ok";
        return true;
    }

    bool StepDeliver()
    {
        if (err || recvSlot == "none") return false;
        if (!deliver_and_verify(*rsp, recvSlot)) return false;
        if (recvSlot == "short" || recvSlot == "long") {
            ++deliv;
            lastRes = "delivered";
        } else {
            lastRes = "rejected_msg";
        }
        recvSlot = "none";
        return true;
    }

    bool StepInjectDecoy()
    {
        if (!V2_ALLOW_DECOY || err || recvSlot != "none" || w1 != "none" || decoys != 0 || !sidecar) return false;
        std::vector<uint8_t> decoy_body{0xDE, 0xC0, 0x99, 0x01, 0x02};
        std::vector<uint8_t> pkt = encrypt_packet(*sidecar, decoy_body, {}, true);
        if (!feed_chunked(*rsp, MakeUCharSpan(pkt), false)) return false;
        decoys = 1;
        lastRes = "decoy_ok";
        return true;
    }

    bool StepCrossRekey()
    {
        if (!V2_REKEY_STEP || err || recvSlot != "none" || w1 != "none" || rekeyed || !sidecar) return false;
        const size_t total = BIP324Cipher::REKEY_INTERVAL + 4;
        for (size_t i = 0; i < total; ++i) {
            bool is_decoy = (i % 7 == 3);
            if (is_decoy) {
                std::vector<uint8_t> body(i % 5, static_cast<uint8_t>(i));
                std::vector<uint8_t> pkt = encrypt_packet(*sidecar, body, {}, true);
                if (!feed_chunked(*rsp, MakeUCharSpan(pkt), false)) return false;
            } else {
                bool is_short = (i % 2 == 0);
                std::string mtype = is_short ? std::string(NetMsgType::PING) : std::string("custommsg");
                std::vector<uint8_t> payload(8);
                for (size_t j = 0; j < payload.size(); ++j) {
                    payload[j] = static_cast<uint8_t>((i + j * 17) & 0xFF);
                }
                std::vector<uint8_t> contents = encode_frame_contents(mtype, payload);
                std::vector<uint8_t> pkt = encrypt_packet(*sidecar, contents, {}, false);
                if (!feed_chunked(*rsp, MakeUCharSpan(pkt), true)) return false;
                bool reject_msg{false};
                CNetMessage msg = rsp->GetReceivedMessage(NodeClock::now(), reject_msg);
                if (reject_msg || msg.m_type != mtype || msg.m_recv.size() != payload.size()) return false;
                if (std::memcmp(msg.m_recv.data(), payload.data(), payload.size()) != 0) return false;
                if (rsp->ReceivedMessageComplete()) return false;
            }
        }
        rekeyed = true;
        lastRes = "rekey_ok";
        return true;
    }

    bool StepTamperLen()
    {
        if (!V2_ALLOW_FAULTS || err || recvSlot != "none" || w1 != "none" || !sidecar) return false;
        FrameSpec fs = make_frame_spec("short");
        std::vector<uint8_t> contents = encode_frame_contents(fs.type, fs.payload);
        std::vector<uint8_t> pkt = encrypt_packet(*sidecar, contents, {}, false);
        pkt[2] ^= 0x80;
        bool rejected = false;
        for (size_t i = 0; i < BIP324Cipher::LENGTH_LEN; ++i) {
            std::span<const uint8_t> one{pkt.data() + i, 1};
            if (!rsp->ReceivedBytes(one)) {
                rejected = (i == BIP324Cipher::LENGTH_LEN - 1);
                break;
            }
        }
        if (!rejected || rsp->ReceivedMessageComplete()) return false;
        err_phase = "v2_app";
        err = true;
        lastRes = "err_term";
        return true;
    }

    bool StepTamperMac()
    {
        if (!V2_ALLOW_FAULTS || err || recvSlot != "none" || w1 != "none" || !sidecar) return false;
        FrameSpec fs = make_frame_spec("short");
        std::vector<uint8_t> contents = encode_frame_contents(fs.type, fs.payload);
        std::vector<uint8_t> pkt = encrypt_packet(*sidecar, contents, {}, false);
        pkt.back() ^= 0x01;
        bool rejected = false;
        for (size_t i = 0; i < pkt.size(); ++i) {
            std::span<const uint8_t> one{pkt.data() + i, 1};
            if (!rsp->ReceivedBytes(one)) {
                rejected = (i + 1 == pkt.size());
                break;
            }
        }
        if (!rejected || rsp->ReceivedMessageComplete()) return false;
        err_phase = "v2_app";
        err = true;
        lastRes = "err_term";
        return true;
    }

    bool StepOversizedGarbage()
    {
        if (!V2_ALLOW_FAULTS || err || Phase() != "pre_hs") return false;
        std::vector<uint8_t> ini_hs;
        if (!drain_transport(*ini, ini_hs, EllSwiftPubKey::size())) return false;
        std::span<const uint8_t> sp_k{ini_hs};
        if (!rsp->ReceivedBytes(sp_k) || !sp_k.empty()) return false;
        std::vector<uint8_t> bad_garb(V2Transport::MAX_GARBAGE_LEN + BIP324Cipher::GARBAGE_TERMINATOR_LEN, 0x42);
        bool rejected = false;
        for (size_t i = 0; i < bad_garb.size(); ++i) {
            std::span<const uint8_t> one{bad_garb.data() + i, 1};
            if (!rsp->ReceivedBytes(one)) {
                rejected = (i + 1 == bad_garb.size());
                break;
            }
        }
        if (!rejected || rsp->ReceivedMessageComplete()) return false;
        err_phase = "pre_hs";
        err = true;
        lastRes = "err_term";
        return true;
    }

    bool Step(const char* a)
    {
        if (std::strcmp(a, "TrySendNotReady") == 0) return StepNotReady();
        if (std::strcmp(a, "TrySendHsBusy") == 0) return StepHsBusy();
        if (std::strcmp(a, "EnterV1Fallback") == 0) return StepV1Fallback();
        if (std::strcmp(a, "QueueShort") == 0) return StepQueue("short");
        if (std::strcmp(a, "QueueLong") == 0) return StepQueue("long");
        if (std::strcmp(a, "QueueBad") == 0) return StepQueue("bad");
        if (std::strcmp(a, "TrySendAppBusy") == 0) return StepAppBusy();
        if (std::strcmp(a, "FlushSend") == 0) return StepFlush();
        if (std::strcmp(a, "RecvFromWire") == 0) return StepRecv();
        if (std::strcmp(a, "DeliverMsg") == 0) return StepDeliver();
        if (std::strcmp(a, "InjectDecoy") == 0) return StepInjectDecoy();
        if (std::strcmp(a, "CrossRekey") == 0) return StepCrossRekey();
        if (std::strcmp(a, "TamperLen") == 0) return StepTamperLen();
        if (std::strcmp(a, "TamperMac") == 0) return StepTamperMac();
        if (std::strcmp(a, "OversizedGarbage") == 0) return StepOversizedGarbage();
        return false;
    }

    uint32_t EnabledMask() const
    {
        uint32_t mask = 0;
        if (err) return mask;
        const std::string phase = Phase();
        if (phase == "pre_hs") {
            mask |= FACT_NOT_READY | FACT_V1_FB;
            if (V2_ALLOW_FAULTS) mask |= FACT_OVER_GARB;
        } else if (phase == "hs_ready") {
            mask |= FACT_HS_BUSY;
        } else if (phase == "v2_app") {
            bool has_send = transport_pending(*ini) > 0;
            bool has_recv = rsp->ReceivedMessageComplete();
            if (!has_send && sent < V2_MAX_MSGS) {
                mask |= FACT_Q_SHORT | FACT_Q_LONG | FACT_Q_BAD;
            }
            if (has_send && lastRes != "rej_busy") {
                mask |= FACT_APP_BUSY;
            }
            if (has_send && w2 == "none") {
                mask |= FACT_FLUSH;
            }
            if (!has_recv && !wire_bytes.empty()) {
                mask |= FACT_RECV;
            }
            if (has_recv) {
                mask |= FACT_DELIVER;
            }
            if (!has_recv && wire_bytes.empty()) {
                if (V2_ALLOW_DECOY && decoys == 0) mask |= FACT_DECOY;
                if (V2_REKEY_STEP && !rekeyed) mask |= FACT_REKEY;
                if (V2_ALLOW_FAULTS) mask |= FACT_TAMPER_LEN | FACT_TAMPER_MAC;
            }
        }
        return mask;
    }

    bool CheckState(const FramingObs& m, bool abort_on_fail) const
    {
        uint32_t c_en = EnabledMask();
        const std::string phase = Phase();
        const std::string sendSlot = SendSlot();
        bool recv_ok = (recvSlot != "none") == rsp->ReceivedMessageComplete();
        bool wire_ok = (phase != "v2_app") || ((w1 != "none") == !wire_bytes.empty());
        if (phase != m.phase || sendSlot != m.sendSlot || w1 != m.w1 || w2 != m.w2 ||
            recvSlot != m.recvSlot || sent != m.sent || authSent != m.authSent ||
            deliv != m.deliv || decoys != m.decoys || rekeyed != m.rekeyed ||
            err != m.err || lastRes != m.lastRes ||
            c_en != m.enabled || !recv_ok || !wire_ok) {
            if (abort_on_fail) {
                std::fprintf(stderr, "v2 framing mismatch: ph=%s/%s s=%s/%s w=%s,%s/%s,%s r=%s/%s cnt=%d/%d auth=%d/%d del=%d/%d dec=%d/%d rek=%d/%d err=%d/%d res=%s/%s en=%u/%u\n",
                             m.phase.c_str(), phase.c_str(), m.sendSlot.c_str(), sendSlot.c_str(),
                             m.w1.c_str(), m.w2.c_str(), w1.c_str(), w2.c_str(),
                             m.recvSlot.c_str(), recvSlot.c_str(), m.sent, sent,
                             m.authSent, authSent, m.deliv, deliv, m.decoys, decoys,
                             (int)m.rekeyed, (int)rekeyed, (int)m.err, (int)err,
                             m.lastRes.c_str(), lastRes.c_str(), m.enabled, c_en);
                std::abort();
            }
            return false;
        }
        return true;
    }
};

int run_bfs_mode()
{
    FramingSession sess;
    return tlac_common::run_bfs(
        [&](size_t) {
            FramingObs init_obs = read_framing_obs();
            sess.Reset();
            return sess.CheckState(init_obs, false);
        },
        [&](const char* act, size_t) {
            if (!sess.Step(act)) return false;
            FramingObs cur = read_framing_obs();
            return sess.CheckState(cur, false);
        },
        [&]() {
            sess.ini.reset();
            sess.rsp.reset();
            if (tlac_common::is_bfs_shard()) cleanup_core();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    FramingSession s;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [&](size_t) {
            FramingObs init_obs = read_framing_obs();
            s.Reset();
            s.CheckState(init_obs, true);
        },
        [&](const char* act, size_t) {
            if (!s.Step(act)) {
                tlac_common::mismatch(true, "disabled action: %s", act);
            }
            FramingObs cur = read_framing_obs();
            s.CheckState(cur, true);
            return true;
        });
}

#else

constexpr uint32_t ACT_SEND_I = 1u << 0;
constexpr uint32_t ACT_SEND_R = 1u << 1;
constexpr uint32_t ACT_RECV_R = 1u << 2;
constexpr uint32_t ACT_RECV_I = 1u << 3;
constexpr uint32_t ACT_REJECT = 1u << 4;
constexpr uint32_t ACT_FINISH = 1u << 5;

struct VarIdx {
    int att{-1};
    int gI{-1};
    int gR{-1};
    int sI{-1};
    int rR{-1};
    int rI{-1};
    int ob{-1};
};

struct ModelObs {
    std::string att;
    int gI{0};
    int gR{0};
    int sI{0};
    int rR{0};
    int rI{0};
    bool rc{false};
    bool di{false};
    bool dr{false};
    uint32_t enabled{0};
};

VarIdx g_v;

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    tlac_common::init_model();
    g_v.att = tlac_common::var_index("att");
    g_v.gI = tlac_common::var_index("gI");
    g_v.gR = tlac_common::var_index("gR");
    g_v.sI = tlac_common::var_index("sI");
    g_v.rR = tlac_common::var_index("rR");
    g_v.rI = tlac_common::var_index("rI");
    g_v.ob = tlac_common::var_index("ob");
}

uint32_t act_bit(const char* name)
{
    if (std::strcmp(name, "SendI") == 0) return ACT_SEND_I;
    if (std::strcmp(name, "SendR") == 0) return ACT_SEND_R;
    if (std::strcmp(name, "RecvR") == 0) return ACT_RECV_R;
    if (std::strcmp(name, "RecvI") == 0) return ACT_RECV_I;
    if (std::strcmp(name, "Reject") == 0) return ACT_REJECT;
    if (std::strcmp(name, "Finish") == 0) return ACT_FINISH;
    return 0;
}

ModelObs read_model_obs()
{
    ModelObs m;
    m.att = tlac_common::as_str(tlac_common::cur_var(g_v.att));
    m.gI = tlac_common::as_i32(tlac_common::cur_var(g_v.gI));
    m.gR = tlac_common::as_i32(tlac_common::cur_var(g_v.gR));
    m.sI = tlac_common::as_i32(tlac_common::cur_var(g_v.sI));
    m.rR = tlac_common::as_i32(tlac_common::cur_var(g_v.rR));
    m.rI = tlac_common::as_i32(tlac_common::cur_var(g_v.rI));
    tlac_v ob = tlac_common::cur_var(g_v.ob);
    m.rc = tlac_common::rec_bool(ob, "rc");
    m.di = tlac_common::rec_bool(ob, "di");
    m.dr = tlac_common::rec_bool(ob, "dr");
    if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
    size_t n = tlac_fuzz_next_count();
    for (size_t i = 0; i < n; ++i) {
        m.enabled |= act_bit(tlac_fuzz_succ_act_name(i));
    }
    return m;
}

struct Side {
    std::unique_ptr<Transport> t;
    std::vector<uint8_t> out;
    size_t peer_read{0};
    bool rejected{false};
    bool got_msg{false};
    bool stalled{false};
};

struct Session {
    std::string rt{V2_RT};
    bool retry{V2_RETRY != 0};
    int max_rst{V2_MAX_RST};
    int gi{0};
    int gr{0};
    std::string att{"v2"};
    int rst{0};
    bool framing_err{false};
    Side ini;
    Side rsp;
    FastRandomContext rng;

    std::unique_ptr<Transport> MakeV2(bool initiating, int g)
    {
        return make_v2_transport(rng, initiating, g * UNIT);
    }

    void QueueVersion(Transport& t)
    {
        CSerializedNetMsg msg;
        msg.m_type = NetMsgType::VERSION;
        msg.data = rng.randbytes<uint8_t>(VERSION_PAYLOAD);
        if (!t.SetMessageToSend(msg)) std::abort();
    }

    void StartV2()
    {
        ini = Side{};
        rsp = Side{};
        framing_err = false;
        ini.t = MakeV2(true, gi);
        if (!check_send_rejected(*ini.t, false)) framing_err = true;
        if (rt == "v2") {
            rsp.t = MakeV2(false, gr);
            if (!check_send_rejected(*rsp.t, false)) framing_err = true;
        } else {
            rsp.t = std::make_unique<V1Transport>(1);
            if (rt == "v1first") QueueVersion(*rsp.t);
        }
    }

    void StartV1()
    {
        ini = Side{};
        rsp = Side{};
        ini.t = std::make_unique<V1Transport>(0);
        QueueVersion(*ini.t);
        if (rt == "v2") {
            rsp.t = MakeV2(false, gr);
        } else {
            rsp.t = std::make_unique<V1Transport>(1);
            if (rt == "v1first") QueueVersion(*rsp.t);
        }
    }

    void Reset(int g_i, int g_r)
    {
        ensure_core_once();
        gi = g_i;
        gr = g_r;
        att = "v2";
        rst = 0;
        StartV2();
    }

    bool Live() const { return att == "v2" || att == "v1"; }

    static size_t Pending(const Side& s)
    {
        return transport_pending(*s.t);
    }

    static bool Send(Side& s)
    {
        const auto& [to_send, more, type] = s.t->GetBytesToSend(false);
        size_t n = std::min(UNIT, to_send.size());
        if (n == 0) return false;
        s.out.insert(s.out.end(), to_send.begin(), to_send.begin() + n);
        s.t->MarkBytesSent(n);
        return true;
    }

    static bool Recv(Side& from, Side& to)
    {
        size_t n = std::min(UNIT, from.out.size() - from.peer_read);
        if (n == 0 || to.rejected) return false;
        std::span<const uint8_t> bytes{from.out.data() + from.peer_read, n};
        from.peer_read += n;
        while (!bytes.empty()) {
            if (!to.t->ReceivedBytes(bytes)) {
                to.rejected = true;
                return true;
            }
            if (to.t->ReceivedMessageComplete()) {
                bool reject_message{false};
                CNetMessage msg = to.t->GetReceivedMessage(NodeClock::now(), reject_message);
                if (!reject_message && msg.m_type == NetMsgType::VERSION) to.got_msg = true;
            } else if (!bytes.empty()) {
                to.stalled = true;
                return true;
            }
        }
        return true;
    }

    bool DoneI() const { return ini.t->GetInfo().transport_type == TransportProtocolType::V2; }
    bool DoneR() const { return rsp.t->GetInfo().transport_type == TransportProtocolType::V2; }

    bool Close()
    {
        if (att != "v2") return false;
        if (retry && ini.t->ShouldReconnectV1()) {
            att = "v1";
            StartV1();
        } else {
            att = "failed";
        }
        return true;
    }

    uint32_t EnabledMask() const
    {
        uint32_t mask = 0;
        if (Live()) {
            if (Pending(ini) > 0) mask |= ACT_SEND_I;
            if (Pending(rsp) > 0) mask |= ACT_SEND_R;
            if (ini.out.size() > ini.peer_read && !rsp.rejected) mask |= ACT_RECV_R;
            if (rsp.out.size() > rsp.peer_read && !ini.rejected) mask |= ACT_RECV_I;
        }
        if (att == "v2" && rsp.rejected) mask |= ACT_REJECT;
        if (att == "v2" && rt == "v2" && DoneI() && DoneR()) mask |= ACT_FINISH;
        if (att == "v1" && rsp.got_msg) mask |= ACT_FINISH;
        return mask;
    }

    bool Step(const char* a)
    {
        if (std::strcmp(a, "SendI") == 0) return Live() && Send(ini);
        if (std::strcmp(a, "SendR") == 0) return Live() && Send(rsp);
        if (std::strcmp(a, "RecvR") == 0) return Live() && Recv(ini, rsp);
        if (std::strcmp(a, "RecvI") == 0) return Live() && Recv(rsp, ini);
        if (std::strcmp(a, "Reject") == 0) return att == "v2" && rsp.rejected && Close();
        if (std::strcmp(a, "Reset") == 0) {
            if (!Live() || rst >= max_rst) return false;
            ++rst;
            if (att == "v2") return Close();
            att = "failed";
            return true;
        }
        if (std::strcmp(a, "Finish") == 0) {
            if (att == "v2" && rt == "v2" && DoneI() && DoneR()) {
                if (!verify_v2_roundtrip(*ini.t, *rsp.t, "short", true)) return false;
                if (!verify_v2_roundtrip(*rsp.t, *ini.t, "long", false)) return false;
                if (!verify_v2_roundtrip(*ini.t, *rsp.t, "bad", false)) return false;
                att = "ok2";
                return true;
            }
            if (att == "v1" && rsp.got_msg) {
                if (rt == "v2" && !verify_v1_fallback_send(*rsp.t, *ini.t)) return false;
                att = "ok1";
                return true;
            }
            return false;
        }
        return false;
    }

    bool CheckState(const ModelObs& m, bool abort_on_fail) const
    {
        bool c_rec = (att == "v2") ? ini.t->ShouldReconnectV1() : false;
        bool c_di = (att == "v2" && rt == "v2") ? DoneI() : false;
        bool c_dr = (att == "v2" && rt == "v2") ? DoneR() : false;
        uint32_t c_en = EnabledMask();

        bool m_rec = m.rc;
        bool m_di = m.di;
        bool m_dr = m.dr;

        if (att != m.att || c_en != m.enabled || c_rec != m_rec ||
            c_di != m_di || c_dr != m_dr || ini.rejected || ini.stalled || rsp.stalled || framing_err) {
            if (abort_on_fail) {
                std::fprintf(stderr, "v2 mismatch: att=%s/%s en=%u/%u rec=%d/%d di=%d/%d dr=%d/%d irej=%d stall=%d/%d ferr=%d\n",
                             m.att.c_str(), att.c_str(), m.enabled, c_en,
                             (int)m_rec, (int)c_rec, (int)m_di, (int)c_di, (int)m_dr, (int)c_dr,
                             (int)ini.rejected, (int)ini.stalled, (int)rsp.stalled, (int)framing_err);
                std::abort();
            }
            return false;
        }
        return true;
    }
};

int run_bfs_mode()
{
    Session sess;
    return tlac_common::run_bfs(
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            sess.Reset(init_obs.gI, init_obs.gR);
            return sess.CheckState(init_obs, false);
        },
        [&](const char* act, size_t) {
            if (!sess.Step(act)) return false;
            ModelObs cur = read_model_obs();
            return sess.CheckState(cur, false);
        },
        [&]() {
            sess.ini = Side{};
            sess.rsp = Side{};
            if (tlac_common::is_bfs_shard()) cleanup_core();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    Session s;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            s.Reset(init_obs.gI, init_obs.gR);
            s.CheckState(init_obs, true);
        },
        [&](const char* act, size_t) {
            if (!s.Step(act)) {
                tlac_common::mismatch(true, "disabled action: %s", act);
            }
            ModelObs cur = read_model_obs();
            s.CheckState(cur, true);
            return true;
        });
}

#endif

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_mode)
