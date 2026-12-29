#include "../../../tools/fuzz_tlac_common.h"

#include <chainparams.h>
#include <hash.h>
#include <net.h>
#include <protocol.h>
#include <serialize.h>
#include <streams.h>
#include <util/chaintype.h>
#include <util/time.h>
#include <util/translation.h>

#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <memory>
#include <span>
#include <string>
#include <vector>

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

constexpr size_t MAX_STEPS{128};
constexpr size_t PART_HDR{10};
constexpr size_t PART_DATA{3};
constexpr size_t PROBE_DATA{4};

bool g_model_init = false;
bool g_core_init = false;

void ensure_core_once()
{
    if (g_core_init) return;
    g_core_init = true;
    SelectParams(ChainType::REGTEST);
}

struct VarIdx {
    int in_data{-1};
    int hdr_pos{-1};
    int data_pos{-1};
    int cur_kind{-1};
    int next_kind{-1};
    int rx_ok{-1};
    int last_consumed{-1};
    int last_reject{-1};
    int delivered{-1};
    int rejected{-1};
    int hdr_errs{-1};
    int tx_kind{-1};
    int tx_sending_hdr{-1};
    int tx_sent{-1};
    int tx_more_f{-1};
    int tx_wire_kind{-1};
    int tx_busy_rej{-1};
    int tx_ops{-1};
    int last_res{-1};
};

struct ModelObs {
    bool in_data{false};
    int64_t hdr_pos{0};
    int64_t data_pos{0};
    std::string cur_kind;
    std::string next_kind;
    bool rx_ok{true};
    int64_t last_consumed{0};
    bool last_reject{false};
    int64_t delivered{0};
    int64_t rejected{0};
    int64_t hdr_errs{0};
    std::string tx_kind;
    bool tx_sending_hdr{false};
    int64_t tx_sent{0};
    bool tx_more_f{false};
    std::string tx_wire_kind;
    bool tx_busy_rej{false};
    int64_t tx_ops{0};
    std::string last_res;
};

VarIdx g_v;

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    tlac_common::init_model();
    g_v.in_data = tlac_common::var_index("in_data");
    g_v.hdr_pos = tlac_common::var_index("hdr_pos");
    g_v.data_pos = tlac_common::var_index("data_pos");
    g_v.cur_kind = tlac_common::var_index("cur_kind");
    g_v.next_kind = tlac_common::var_index("next_kind");
    g_v.rx_ok = tlac_common::var_index("rx_ok");
    g_v.last_consumed = tlac_common::var_index("last_consumed");
    g_v.last_reject = tlac_common::var_index("last_reject");
    g_v.delivered = tlac_common::var_index("delivered");
    g_v.rejected = tlac_common::var_index("rejected");
    g_v.hdr_errs = tlac_common::var_index("hdr_errs");
    g_v.tx_kind = tlac_common::var_index("tx_kind");
    g_v.tx_sending_hdr = tlac_common::var_index("tx_sending_hdr");
    g_v.tx_sent = tlac_common::var_index("tx_sent");
    g_v.tx_more_f = tlac_common::var_index("tx_more_f");
    g_v.tx_wire_kind = tlac_common::var_index("tx_wire_kind");
    g_v.tx_busy_rej = tlac_common::var_index("tx_busy_rej");
    g_v.tx_ops = tlac_common::var_index("tx_ops");
    g_v.last_res = tlac_common::var_index("last_res");
}

ModelObs read_model()
{
    ModelObs m;
    m.in_data = tlac_common::as_bool(tlac_common::cur_var(g_v.in_data));
    m.hdr_pos = tlac_common::as_int(tlac_common::cur_var(g_v.hdr_pos));
    m.data_pos = tlac_common::as_int(tlac_common::cur_var(g_v.data_pos));
    m.cur_kind = tlac_common::as_str(tlac_common::cur_var(g_v.cur_kind));
    m.next_kind = tlac_common::as_str(tlac_common::cur_var(g_v.next_kind));
    m.rx_ok = tlac_common::as_bool(tlac_common::cur_var(g_v.rx_ok));
    m.last_consumed = tlac_common::as_int(tlac_common::cur_var(g_v.last_consumed));
    m.last_reject = tlac_common::as_bool(tlac_common::cur_var(g_v.last_reject));
    m.delivered = tlac_common::as_int(tlac_common::cur_var(g_v.delivered));
    m.rejected = tlac_common::as_int(tlac_common::cur_var(g_v.rejected));
    m.hdr_errs = tlac_common::as_int(tlac_common::cur_var(g_v.hdr_errs));
    m.tx_kind = tlac_common::as_str(tlac_common::cur_var(g_v.tx_kind));
    m.tx_sending_hdr = tlac_common::as_bool(tlac_common::cur_var(g_v.tx_sending_hdr));
    m.tx_sent = tlac_common::as_int(tlac_common::cur_var(g_v.tx_sent));
    m.tx_more_f = tlac_common::as_bool(tlac_common::cur_var(g_v.tx_more_f));
    m.tx_wire_kind = tlac_common::as_str(tlac_common::cur_var(g_v.tx_wire_kind));
    m.tx_busy_rej = tlac_common::as_bool(tlac_common::cur_var(g_v.tx_busy_rej));
    m.tx_ops = tlac_common::as_int(tlac_common::cur_var(g_v.tx_ops));
    m.last_res = tlac_common::as_str(tlac_common::cur_var(g_v.last_res));
    return m;
}

struct FrameSpec {
    std::array<char, CMessageHeader::MESSAGE_TYPE_SIZE> raw_cmd{};
    std::string expected_type;
    std::vector<uint8_t> payload;
    uint32_t declared_size{0};
    bool bad_magic{false};
    bool bad_cksum{false};
};

FrameSpec make_frame_spec(const std::string& kind)
{
    FrameSpec fs;
    auto set_cmd = [&](const char* s, size_t n) {
        fs.raw_cmd.fill('\0');
        std::memcpy(fs.raw_cmd.data(), s, n);
        fs.expected_type.assign(fs.raw_cmd.data(), ::strnlen(fs.raw_cmd.data(), CMessageHeader::MESSAGE_TYPE_SIZE));
    };

    if (kind == "valid_empty") {
        set_cmd("verack", 6);
        fs.payload = {};
        fs.declared_size = 0;
    } else if (kind == "valid_small") {
        set_cmd("ping", 4);
        fs.payload = {0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88};
        fs.declared_size = 8;
    } else if (kind == "valid_full12") {
        set_cmd(" ~abcdefghij", 12);
        fs.payload = {0xA1, 0xB2, 0xC3, 0xD4, 0xE5, 0xF6, 0x07, 0x18};
        fs.declared_size = 8;
    } else if (kind == "bad_magic") {
        set_cmd("ping", 4);
        fs.payload = {0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28};
        fs.declared_size = 8;
        fs.bad_magic = true;
    } else if (kind == "oversize_proto") {
        set_cmd("block", 5);
        fs.payload = {0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28};
        fs.declared_size = MAX_PROTOCOL_MESSAGE_LENGTH + 1;
    } else if (kind == "oversize_max") {
        set_cmd("block", 5);
        fs.payload = {0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28};
        fs.declared_size = static_cast<uint32_t>(MAX_SIZE + 1);
    } else if (kind == "max_len_probe") {
        set_cmd("block", 5);
        fs.payload = {0x41, 0x42, 0x43, 0x44};
        fs.declared_size = MAX_PROTOCOL_MESSAGE_LENGTH;
    } else if (kind == "bad_cksum") {
        set_cmd("ping", 4);
        fs.payload = {0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38};
        fs.declared_size = 8;
        fs.bad_cksum = true;
    } else if (kind == "bad_cmd_lo") {
        const char raw[12] = {'\x1f', 'p', 'i', 'n', 'g', 0, 0, 0, 0, 0, 0, 0};
        set_cmd(raw, 12);
        fs.payload = {0x51, 0x52, 0x53, 0x54};
        fs.declared_size = 4;
    } else if (kind == "bad_cmd_hi") {
        const char raw[12] = {'\x7f', 'p', 'i', 'n', 'g', 0, 0, 0, 0, 0, 0, 0};
        set_cmd(raw, 12);
        fs.payload = {0x61, 0x62, 0x63, 0x64};
        fs.declared_size = 4;
    } else if (kind == "bad_cmd_nul") {
        const char raw[12] = {'p', 'i', 'n', 'g', 0, 0, 0, 0, 0, 0, 0, 'x'};
        set_cmd(raw, 12);
        fs.payload = {0x71, 0x72, 0x73, 0x74};
        fs.declared_size = 4;
    } else {
        std::abort();
    }
    return fs;
}

std::vector<uint8_t> build_wire_frame(const std::string& kind)
{
    FrameSpec fs = make_frame_spec(kind);
    CMessageHeader hdr;
    hdr.pchMessageStart = Params().MessageStart();
    if (fs.bad_magic) hdr.pchMessageStart[3] ^= 0xFF;
    std::memcpy(hdr.m_msg_type, fs.raw_cmd.data(), CMessageHeader::MESSAGE_TYPE_SIZE);
    hdr.nMessageSize = fs.declared_size;
    uint256 h = Hash(fs.payload);
    std::memcpy(hdr.pchChecksum, h.begin(), CMessageHeader::CHECKSUM_SIZE);
    if (fs.bad_cksum) hdr.pchChecksum[3] ^= 0xFF;

    std::vector<uint8_t> out;
    VectorWriter{out, 0, hdr};
    out.insert(out.end(), fs.payload.begin(), fs.payload.end());
    return out;
}

size_t kind_payload_len(const std::string& kind)
{
    if (kind == "valid_empty") return 0;
    if (kind == "valid_small" || kind == "valid_full12" || kind == "bad_cksum") return 8;
    if (kind == "bad_cmd_lo" || kind == "bad_cmd_hi" || kind == "bad_cmd_nul") return 4;
    if (kind == "max_len_probe") return MAX_PROTOCOL_MESSAGE_LENGTH;
    return 0;
}

struct CoreState {
    std::unique_ptr<V1Transport> tr;
    std::vector<uint8_t> rx_buf;
    size_t rx_off{0};
    std::string rx_buf_kind;
    std::vector<uint8_t> tx_wire;
    NodeClock::time_point msg_time{std::chrono::seconds{1700000000}};
    bool last_rx_ok{true};
    size_t last_consumed{0};
    bool last_reject{false};
    size_t delivered{0};
    size_t rejected{0};
    size_t hdr_errs{0};
    bool last_send_busy_rej{false};
    size_t tx_ops{0};
    size_t prev_tx_sent{0};
    bool prev_tx_sending_hdr{false};
    std::string prev_tx_kind{"none"};
    std::string prev_cur_kind{"none"};
};

void reset_core(CoreState& c)
{
    ensure_core_once();
    c.tr = std::make_unique<V1Transport>(NodeId{1});
    c.rx_buf.clear();
    c.rx_off = 0;
    c.rx_buf_kind.clear();
    c.tx_wire.clear();
    c.msg_time = NodeClock::time_point{std::chrono::seconds{1700000000}};
    c.last_rx_ok = true;
    c.last_consumed = 0;
    c.last_reject = false;
    c.delivered = 0;
    c.rejected = 0;
    c.hdr_errs = 0;
    c.last_send_busy_rej = false;
    c.tx_ops = 0;
    c.prev_tx_sent = 0;
    c.prev_tx_sending_hdr = false;
    c.prev_tx_kind = "none";
    c.prev_cur_kind = "none";
}

bool check_state(const ModelObs& m, const CoreState& c, const char* act, size_t step, bool abort_on_mismatch)
{
    auto info = c.tr->GetInfo();
    if (info.transport_type != TransportProtocolType::V1 || info.session_id.has_value()) {
        return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s GetInfo mismatch", step, act);
    }
    if (c.tr->ShouldReconnectV1()) {
        return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s ShouldReconnectV1 returned true", step, act);
    }

    size_t msg_len = m.in_data ? kind_payload_len(m.cur_kind) : 0;
    bool model_complete = m.in_data && (static_cast<size_t>(m.data_pos) == msg_len);
    bool core_complete = c.tr->ReceivedMessageComplete();
    if (core_complete != model_complete) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s complete core=%d model=%d (in_data=%d data_pos=%lld msg_len=%zu)",
            step, act, int(core_complete), int(model_complete), int(m.in_data),
            (long long)m.data_pos, msg_len);
    }
    if (c.last_rx_ok != m.rx_ok) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s rx_ok core=%d model=%d res=%s",
            step, act, int(c.last_rx_ok), int(m.rx_ok), m.last_res.c_str());
    }
    if (c.last_consumed != static_cast<size_t>(m.last_consumed)) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s consumed core=%zu model=%lld res=%s",
            step, act, c.last_consumed, (long long)m.last_consumed, m.last_res.c_str());
    }
    if (c.last_reject != m.last_reject) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s reject core=%d model=%d res=%s",
            step, act, int(c.last_reject), int(m.last_reject), m.last_res.c_str());
    }
    if (c.delivered != static_cast<size_t>(m.delivered) ||
        c.rejected != static_cast<size_t>(m.rejected) ||
        c.hdr_errs != static_cast<size_t>(m.hdr_errs)) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s counts core=(%zu,%zu,%zu) model=(%lld,%lld,%lld)",
            step, act, c.delivered, c.rejected, c.hdr_errs,
            (long long)m.delivered, (long long)m.rejected, (long long)m.hdr_errs);
    }

    const auto& [to_send_f, more_f, type_f] = c.tr->GetBytesToSend(false);
    const auto& [to_send_t, more_t, type_t] = c.tr->GetBytesToSend(true);
    size_t expected_tx_rem = 0;
    if (m.tx_sending_hdr) {
        expected_tx_rem = CMessageHeader::HEADER_SIZE - static_cast<size_t>(m.tx_sent);
    } else if (m.tx_kind != "none") {
        expected_tx_rem = kind_payload_len(m.tx_kind) - static_cast<size_t>(m.tx_sent);
    }
    if (to_send_f.size() != expected_tx_rem || to_send_t.size() != expected_tx_rem) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s tx_rem core=(%zu,%zu) model=%zu",
            step, act, to_send_f.size(), to_send_t.size(), expected_tx_rem);
    }
    if (more_f != m.tx_more_f || !more_t) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s tx_more core=(%d,%d) model=(%d,1)",
            step, act, int(more_f), int(more_t), int(m.tx_more_f));
    }
    if (m.tx_kind != "none") {
        std::string want_type = make_frame_spec(m.tx_kind).expected_type;
        if (type_f != want_type || type_t != want_type) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s tx_type core=(%s,%s) model=%s",
                step, act, type_f.c_str(), type_t.c_str(), want_type.c_str());
        }
    }
    size_t send_mem = c.tr->GetSendMemoryUsage();
    bool expect_heap = (m.tx_kind != "none" && kind_payload_len(m.tx_kind) > 0);
    if (expect_heap) {
        if (send_mem <= sizeof(CSerializedNetMsg)) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s send_mem=%zu expected > %zu",
                step, act, send_mem, sizeof(CSerializedNetMsg));
        }
    } else {
        if (send_mem != sizeof(CSerializedNetMsg)) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s send_mem=%zu expected == %zu",
                step, act, send_mem, sizeof(CSerializedNetMsg));
        }
    }
    if (c.last_send_busy_rej != m.tx_busy_rej) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s tx_busy_rej core=%d model=%d",
            step, act, int(c.last_send_busy_rej), int(m.tx_busy_rej));
    }
    if (c.tx_ops != static_cast<size_t>(m.tx_ops)) {
        return tlac_common::mismatch(abort_on_mismatch,
            "step=%zu act=%s tx_ops core=%zu model=%lld",
            step, act, c.tx_ops, (long long)m.tx_ops);
    }
    return true;
}

std::string kind_from_err_res(const std::string& res)
{
    if (res == "err_bad_magic") return "bad_magic";
    if (res == "err_oversize_proto") return "oversize_proto";
    if (res == "err_oversize_max") return "oversize_max";
    std::abort();
}

std::string expected_get_res(const std::string& kind)
{
    if (kind == "valid_empty" || kind == "valid_small" || kind == "valid_full12") return "get_valid";
    if (kind == "bad_cksum") return "get_bad_cksum";
    return "get_bad_cmd";
}

void feed_span(CoreState& c, std::span<const uint8_t> sp, bool advance_rx_off)
{
    size_t before = sp.size();
    bool ok = c.tr->ReceivedBytes(sp);
    size_t consumed = before - sp.size();
    c.last_rx_ok = ok;
    c.last_consumed = consumed;
    c.last_reject = false;
    if (!ok) {
        ++c.hdr_errs;
    } else if (advance_rx_off) {
        c.rx_off += consumed;
    }
}

bool apply_step(CoreState& c, const char* act, size_t step, bool abort_on_mismatch)
{
    ModelObs m = read_model();

    if (std::strcmp(act, "RecvHdrPartial") == 0) {
        c.rx_buf = build_wire_frame(m.cur_kind);
        c.rx_off = 0;
        c.rx_buf_kind = m.cur_kind;
        std::span<const uint8_t> sp{c.rx_buf.data(), PART_HDR};
        feed_span(c, sp, true);
    } else if (std::strcmp(act, "RecvHdrComplete") == 0) {
        if (c.rx_buf_kind != c.prev_cur_kind) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s hdr complete kind core=%s model=%s",
                step, act, c.rx_buf_kind.c_str(), c.prev_cur_kind.c_str());
        }
        std::span<const uint8_t> sp{c.rx_buf.data() + c.rx_off, c.rx_buf.size() - c.rx_off};
        feed_span(c, sp, true);
    } else if (std::strcmp(act, "RecvHdrFull") == 0) {
        std::string kind = m.rx_ok ? m.cur_kind : kind_from_err_res(m.last_res);
        c.rx_buf = build_wire_frame(kind);
        c.rx_off = 0;
        c.rx_buf_kind = kind;
        std::span<const uint8_t> sp{c.rx_buf};
        feed_span(c, sp, true);
    } else if (std::strcmp(act, "RecvHdrMulti") == 0) {
        c.rx_buf = build_wire_frame("valid_small");
        std::vector<uint8_t> second = build_wire_frame(m.next_kind);
        c.rx_buf.insert(c.rx_buf.end(), second.begin(), second.end());
        c.rx_off = 0;
        c.rx_buf_kind = "valid_small";
        std::span<const uint8_t> sp{c.rx_buf};
        feed_span(c, sp, true);
    } else if (std::strcmp(act, "RecvDataPartial") == 0) {
        size_t chunk_len = (m.cur_kind == "max_len_probe") ? PROBE_DATA : PART_DATA;
        std::span<const uint8_t> sp{c.rx_buf.data() + c.rx_off, chunk_len};
        feed_span(c, sp, true);
    } else if (std::strcmp(act, "RecvDataComplete") == 0) {
        std::span<const uint8_t> sp{c.rx_buf.data() + c.rx_off, c.rx_buf.size() - c.rx_off};
        feed_span(c, sp, true);
    } else if (std::strcmp(act, "RecvZeroChunk") == 0) {
        static constexpr uint8_t kZeroByte{0};
        std::span<const uint8_t> sp{&kZeroByte, 0};
        feed_span(c, sp, false);
    } else if (std::strcmp(act, "RecvWhenComplete") == 0) {
        static constexpr std::array<uint8_t, 4> kDummy{0xDE, 0xAD, 0xBE, 0xEF};
        std::span<const uint8_t> sp = (c.rx_off < c.rx_buf.size())
            ? std::span<const uint8_t>{c.rx_buf.data() + c.rx_off, c.rx_buf.size() - c.rx_off}
            : std::span<const uint8_t>{kDummy};
        feed_span(c, sp, false);
    } else if (std::strcmp(act, "GetMsg") == 0) {
        if (!c.tr->ReceivedMessageComplete()) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s GetMsg called when incomplete", step, act);
        }
        bool rej = true;
        NodeClock::time_point t = c.msg_time;
        c.msg_time += std::chrono::seconds{1};
        CNetMessage msg = c.tr->GetReceivedMessage(t, rej);
        c.last_consumed = 0;
        c.last_reject = rej;
        if (rej) {
            ++c.rejected;
        } else {
            ++c.delivered;
        }
        if (c.prev_cur_kind == "none" || c.prev_cur_kind != c.rx_buf_kind ||
            m.last_res != expected_get_res(c.prev_cur_kind)) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s GetMsg kind mismatch prev=%s buf=%s res=%s",
                step, act, c.prev_cur_kind.c_str(), c.rx_buf_kind.c_str(), m.last_res.c_str());
        }
        FrameSpec fs = make_frame_spec(c.prev_cur_kind);
        if (msg.m_time != t) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s m_time mismatch", step, act);
        }
        if (msg.m_type != fs.expected_type) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s m_type core=%s expected=%s",
                step, act, msg.m_type.c_str(), fs.expected_type.c_str());
        }
        if (msg.m_message_size != fs.payload.size() ||
            msg.m_raw_message_size != fs.payload.size() + CMessageHeader::HEADER_SIZE ||
            msg.m_recv.size() != fs.payload.size()) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s msg sizes core=(%u,%u,%zu) expected=%zu",
                step, act, msg.m_message_size, msg.m_raw_message_size, msg.m_recv.size(), fs.payload.size());
        }
        if (!fs.payload.empty() && std::memcmp(msg.m_recv.data(), fs.payload.data(), fs.payload.size()) != 0) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s payload bytes mismatch", step, act);
        }
    } else if (std::strcmp(act, "RecvFromNext") == 0) {
        std::span<const uint8_t> sp{c.rx_buf.data() + c.rx_off, c.rx_buf.size() - c.rx_off};
        c.rx_buf_kind = m.cur_kind;
        feed_span(c, sp, true);
    } else if (std::strcmp(act, "SetSendMsg") == 0) {
        FrameSpec fs = make_frame_spec(m.tx_kind);
        CSerializedNetMsg msg;
        msg.m_type = fs.expected_type;
        msg.data = fs.payload;
        bool ok = c.tr->SetMessageToSend(msg);
        if (!ok || !msg.data.empty()) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s SetMessageToSend failed ok=%d rem=%zu",
                step, act, int(ok), msg.data.size());
        }
        ++c.tx_ops;
        c.last_send_busy_rej = false;
        c.last_consumed = 0;
        c.last_reject = false;
        c.tx_wire.clear();
    } else if (std::strcmp(act, "TrySendBusy") == 0) {
        CSerializedNetMsg probe;
        probe.m_type = "pong";
        probe.data = {0x91, 0x92, 0x93, 0x94};
        bool ok = c.tr->SetMessageToSend(probe);
        c.last_send_busy_rej = !ok;
        c.last_consumed = 0;
        c.last_reject = false;
        if (!ok && probe.data.size() != 4) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s busy probe modified", step, act);
        }
    } else if (std::strcmp(act, "SendHdrPartial") == 0) {
        const auto& [to_send, more, type] = c.tr->GetBytesToSend(false);
        if (to_send.size() < PART_HDR) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s short hdr send", step, act);
        }
        c.tx_wire.insert(c.tx_wire.end(), to_send.begin(), to_send.begin() + PART_HDR);
        c.tr->MarkBytesSent(PART_HDR);
        c.last_send_busy_rej = false;
        c.last_consumed = 0;
        c.last_reject = false;
    } else if (std::strcmp(act, "SendHdrComplete") == 0) {
        size_t n = CMessageHeader::HEADER_SIZE - c.prev_tx_sent;
        const auto& [to_send, more, type] = c.tr->GetBytesToSend(false);
        if (to_send.size() != n) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s hdr rem=%zu expected=%zu", step, act, to_send.size(), n);
        }
        c.tx_wire.insert(c.tx_wire.end(), to_send.begin(), to_send.end());
        c.tr->MarkBytesSent(n);
        c.last_send_busy_rej = false;
        c.last_consumed = 0;
        c.last_reject = false;
    } else if (std::strcmp(act, "SendDataPartial") == 0) {
        const auto& [to_send, more, type] = c.tr->GetBytesToSend(false);
        if (to_send.size() < PART_DATA) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s short data send", step, act);
        }
        c.tx_wire.insert(c.tx_wire.end(), to_send.begin(), to_send.begin() + PART_DATA);
        c.tr->MarkBytesSent(PART_DATA);
        c.last_send_busy_rej = false;
        c.last_consumed = 0;
        c.last_reject = false;
    } else if (std::strcmp(act, "SendDataComplete") == 0) {
        size_t n = kind_payload_len(c.prev_tx_kind) - c.prev_tx_sent;
        const auto& [to_send, more, type] = c.tr->GetBytesToSend(false);
        if (to_send.size() != n) {
            return tlac_common::mismatch(abort_on_mismatch, "step=%zu act=%s data rem=%zu expected=%zu", step, act, to_send.size(), n);
        }
        c.tx_wire.insert(c.tx_wire.end(), to_send.begin(), to_send.end());
        c.tr->MarkBytesSent(n);
        c.last_send_busy_rej = false;
        c.last_consumed = 0;
        c.last_reject = false;
    } else if (std::strcmp(act, "SendZero") == 0) {
        c.tr->MarkBytesSent(0);
        c.last_consumed = 0;
        c.last_reject = false;
    } else if (std::strcmp(act, "RecvTxHdr") == 0) {
        size_t want_len = CMessageHeader::HEADER_SIZE + kind_payload_len(m.cur_kind);
        if (c.tx_wire.size() != want_len) {
            return tlac_common::mismatch(abort_on_mismatch,
                "step=%zu act=%s tx_wire size=%zu expected=%zu",
                step, act, c.tx_wire.size(), want_len);
        }
        c.rx_buf = std::move(c.tx_wire);
        c.tx_wire.clear();
        c.rx_off = 0;
        c.rx_buf_kind = m.cur_kind;
        std::span<const uint8_t> sp{c.rx_buf};
        feed_span(c, sp, true);
    } else {
        return tlac_common::mismatch(abort_on_mismatch, "step=%zu unknown act=%s", step, act);
    }

    c.prev_tx_sent = static_cast<size_t>(m.tx_sent);
    c.prev_tx_sending_hdr = m.tx_sending_hdr;
    c.prev_tx_kind = m.tx_kind;
    c.prev_cur_kind = m.cur_kind;

    return check_state(m, c, act, step, abort_on_mismatch);
}

int run_bfs()
{
    CoreState core;
    return tlac_common::run_bfs(
        [&](size_t) -> bool {
            reset_core(core);
            return check_state(read_model(), core, "Init", 0, false);
        },
        [&](const char* act, size_t step) -> bool {
            return apply_step(core, act, step, false);
        });
}

int run_fuzz(const uint8_t* data, size_t size)
{
    CoreState core;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            reset_core(core);
            check_state(read_model(), core, "Init", 0, true);
        },
        [&](const char* act, size_t step) -> bool {
            return apply_step(core, act, step, true);
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs, run_fuzz)
