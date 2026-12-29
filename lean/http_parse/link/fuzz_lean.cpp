#include <algorithm>
#include <cerrno>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <netaddress.h>
#include <rpc/protocol.h>
#include <util/sock.h>
#include <util/time.h>
#include <util/translation.h>

#define private public
#include <httpserver.h>
#undef private

const TranslateFn G_TRANSLATION_FUN{nullptr};

extern "C" {
lean_object* initialize_http__parse_Ffi(uint8_t builtin);
lean_object* lean_httpserver_run(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::Wr;
using lean_fuzz::call;
using lean_fuzz::check_eq;

uint8_t g_mode = 0;
bool g_cal_flip_keep_alive = false;

void ensure_init()
{
    lean_fuzz::ensure_init(initialize_http__parse_Ffi, [] {
        SetMockTime(std::chrono::seconds{1});
        MockableSteadyClock::SetMockTime(std::chrono::seconds{1});
        g_cal_flip_keep_alive = lean_fuzz::cal_eq("flip_keep_alive");
    });
}

struct MockSockState {
    std::string in_buf;
    std::string sent;
    bool partial_send{false};
    bool did_ewouldblock{false};
};

class MockClientSock final : public Sock {
public:
    std::shared_ptr<MockSockState> state;

    explicit MockClientSock(std::shared_ptr<MockSockState> st)
        : Sock(static_cast<SOCKET>(19001)), state(std::move(st)) {}
    ~MockClientSock() override { m_socket = INVALID_SOCKET; }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        if (state->partial_send && len > 0) {
            if (!state->did_ewouldblock) {
                state->did_ewouldblock = true;
                errno = EWOULDBLOCK;
                return -1;
            }
            if (len > 1) {
                size_t half = len / 2;
                state->sent.append(static_cast<const char*>(data), half);
                return static_cast<ssize_t>(half);
            }
        }
        state->sent.append(static_cast<const char*>(data), len);
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void* buf, size_t len, int) const override
    {
        if (state->in_buf.empty()) {
            errno = EWOULDBLOCK;
            return -1;
        }
        size_t n = std::min(len, state->in_buf.size());
        std::memcpy(buf, state->in_buf.data(), n);
        state->in_buf.erase(0, n);
        return static_cast<ssize_t>(n);
    }

    int SetSockOpt(int, int, const void*, socklen_t) const override { return 0; }
    bool IsSelectable() const override { return true; }
};

uint8_t method_to_u8(HTTPRequestMethod m)
{
    switch (m) {
    case HTTPRequestMethod::UNKNOWN: return 0;
    case HTTPRequestMethod::GET: return 1;
    case HTTPRequestMethod::POST: return 2;
    case HTTPRequestMethod::HEAD: return 3;
    case HTTPRequestMethod::PUT: return 4;
    }
    return 0;
}

uint8_t state_to_u8(HTTPRequest::State s)
{
    switch (s) {
    case HTTPRequest::State::Init: return 0;
    case HTTPRequest::State::NeedsHeaders: return 1;
    case HTTPRequest::State::NeedsBody: return 2;
    case HTTPRequest::State::Complete: return 3;
    case HTTPRequest::State::Error: return 4;
    }
    return 0;
}

struct CompletedCore {
    uint8_t method;
    uint8_t ver_major;
    uint8_t ver_minor;
    std::string target;
    std::string body;
    uint32_t reply_status;
    bool reply_keep_alive;
    std::vector<std::pair<std::string, std::string>> headers;
};

uint32_t extract_error_status(const std::string& sent, size_t prev_len)
{
    if (sent.size() >= prev_len + 12) {
        std::string_view slice(sent.data() + prev_len, sent.size() - prev_len);
        if (slice.find(" 413 ") != std::string_view::npos) return 413;
        if (slice.find(" 400 ") != std::string_view::npos) return 400;
    }
    return 400;
}

struct SynthIn : lean_fuzz::FuzzIn {
    using lean_fuzz::FuzzIn::FuzzIn;
    std::string token(size_t max_len)
    {
        size_t len = 1 + (u8() % max_len);
        std::string s;
        s.reserve(len);
        for (size_t i = 0; i < len; ++i) {
            uint8_t b = u8();
            char c = static_cast<char>('a' + (b % 26));
            s.push_back(c);
        }
        return s;
    }
    std::string raw_bytes(size_t len)
    {
        std::string s;
        s.reserve(len);
        for (size_t i = 0; i < len; ++i) s.push_back(static_cast<char>(u8()));
        return s;
    }
};

std::string hex_str(size_t v, bool upper)
{
    static constexpr char lo[] = "0123456789abcdef";
    static constexpr char hi[] = "0123456789ABCDEF";
    const char* tab = upper ? hi : lo;
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(tab[v & 0xf]);
        v >>= 4;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

void append_req_line(std::string& out, SynthIn& in, bool force_extra_parts)
{
    static constexpr const char* METHODS[] = {"GET", "POST", "HEAD", "PUT", "DELETE", "OPTIONS"};
    static constexpr const char* TARGETS[] = {"/", "/204", "/100", "/ct", "/rpc", "/a/b"};
    static constexpr const char* VERSIONS[] = {"HTTP/1.1", "HTTP/1.0", "HTTP/1.9", "HTTP/2.0", "HTTP/1.10", "HTTX/1.1"};
    uint8_t ms = in.u8();
    uint8_t ts = in.u8();
    uint8_t vs = in.u8();
    const char* eol = (in.u8() & 1) ? "\r\n" : "\n";

    out += METHODS[ms % 6];
    out += ' ';
    if (force_extra_parts) {
        uint8_t kind = in.u8() % 4;
        if (kind == 0) {
            out += TARGETS[ts % 6];
            out += ' ';
            out += VERSIONS[vs % 3];
            out += ' ';
            out += in.token(6);
        } else if (kind == 1) {
            out += TARGETS[ts % 6];
            out += ' ';
            out += VERSIONS[vs % 3];
            out += ' ';
            out += in.token(4);
            out += ' ';
            out += in.token(4);
        } else if (kind == 2) {
            out += TARGETS[ts % 6];
            out += ' ';
            out += VERSIONS[vs % 3];
            out += ' ';
        } else {
            out += VERSIONS[vs % 6];
        }
    } else {
        out += TARGETS[ts % 6];
        out += ' ';
        out += VERSIONS[vs % 3];
    }
    out += eol;
}

void append_structured_request(std::string& out, SynthIn& in, uint8_t kind)
{
    const char* eol = (in.u8() & 1) ? "\r\n" : "\n";
    if (kind == 0) {
        append_req_line(out, in, true);
        if ((in.u8() & 1) != 0) {
            out += "Host: localhost";
            out += eol;
        }
        out += eol;
        return;
    }
    if (kind == 1) {
        append_req_line(out, in, false);
        static constexpr const char* TE_KEYS[] = {"Transfer-Encoding", "transfer-encoding", "TRANSFER-ENCODING"};
        out += TE_KEYS[in.u8() % 3];
        out += ": chunked";
        out += eol;
        if ((in.u8() % 5) == 0) {
            out += "Content-Length: ";
            out += std::to_string(in.u8() % 16);
            out += eol;
        }
        if ((in.u8() & 1) != 0) {
            out += ((in.u8() & 1) != 0) ? "Connection: close" : "Connection: keep-alive";
            out += eol;
        }
        out += eol;
        size_t n_chunks = 1 + (in.u8() % 3);
        for (size_t i = 0; i < n_chunks; ++i) {
            size_t clen = 1 + (in.u8() % 16);
            out += hex_str(clen, (in.u8() & 1) != 0);
            if ((in.u8() & 3) == 0) {
                out += ";ext=";
                out += in.token(4);
            }
            out += eol;
            out += in.raw_bytes(clen);
            uint8_t term_kind = in.u8() % 4;
            if (term_kind == 0) {
                out += in.token(4);
            } else if (term_kind == 1) {
                out += " ";
            } else if (term_kind == 2) {
                out.push_back(static_cast<char>('!' + (in.u8() % 60)));
            }
            out += eol;
        }
        out += "0";
        out += eol;
        if ((in.u8() & 3) == 0) {
            out += "X-Trailer: ";
            out += in.token(5);
            out += eol;
        }
        out += eol;
        return;
    }
    if (kind == 2) {
        append_req_line(out, in, false);
        static constexpr const char* CL_KEYS[] = {"Content-Length", "content-length", "CONTENT-LENGTH"};
        size_t n_cl = 2 + (in.u8() % 3);
        uint8_t v0 = in.u8() % 20;
        bool make_diff = (in.u8() % 4) != 0;
        for (size_t i = 0; i < n_cl; ++i) {
            out += CL_KEYS[in.u8() % 3];
            out += ": ";
            if (i == 0) {
                out += std::to_string(v0);
            } else if (make_diff) {
                uint8_t sel = in.u8() % 3;
                if (sel == 0) {
                    out += std::to_string(v0 + 1 + (in.u8() % 8));
                } else if (sel == 1) {
                    out += "0";
                    out += std::to_string(v0);
                } else {
                    out += std::to_string((v0 == 0) ? 1 : (v0 - 1));
                }
            } else {
                out += std::to_string(v0);
            }
            out += eol;
        }
        if ((in.u8() & 3) == 0) {
            out += "Connection: close";
            out += eol;
        }
        out += eol;
        out += in.raw_bytes(v0 + (in.u8() % 8));
        return;
    }
    append_req_line(out, in, false);
    uint8_t hdr_case = in.u8() % 6;
    if (hdr_case == 0) {
        out += "X-Bad\rVal: 1";
        out += eol;
    } else if (hdr_case == 1) {
        out += "MissingColon";
        out += eol;
    } else if (hdr_case == 2) {
        out += "Bad Key: 1";
        out += eol;
    } else if (hdr_case == 3) {
        out += ": emptykey";
        out += eol;
    } else if (hdr_case == 4) {
        out += "Transfer-Encoding: identity";
        out += eol;
        out += "Content-Length: 3";
        out += eol;
    } else {
        out += "Content-Length: 3";
        out += eol;
        out += ((in.u8() & 1) != 0) ? "Connection: keep-alive" : "Connection: close";
        out += eol;
    }
    out += eol;
    out += in.raw_bytes(in.u8() % 6);
}

Bytes synthesize_http_stream(uint8_t ctl, const uint8_t* p, size_t rem)
{
    SynthIn in{p, rem, 0};
    std::string out;
    uint8_t base_kind = (ctl >> 4) & 3;
    size_t n_reqs = ((ctl & 0x40) != 0) ? (1 + (in.u8() % 3)) : 1;
    for (size_t i = 0; i < n_reqs; ++i) {
        uint8_t k = (i == 0) ? base_kind : (in.u8() & 3);
        append_structured_request(out, in, k);
    }
    return Bytes(out.begin(), out.end());
}

std::vector<Bytes> split_bytes_into_chunks(uint8_t sm, const uint8_t* p, size_t rem)
{
    std::vector<Bytes> chunks;
    if (sm == 0 || rem == 0) {
        chunks.emplace_back(p, p + rem);
        return chunks;
    }
    if (sm == 1) {
        size_t o = 0;
        size_t step_limit = std::min<size_t>(rem, 128);
        while (o < step_limit) {
            chunks.emplace_back(p + o, p + o + 1);
            ++o;
        }
        while (o < rem) {
            size_t step = std::min<size_t>(64, rem - o);
            chunks.emplace_back(p + o, p + o + step);
            o += step;
        }
        return chunks;
    }
    if (sm == 2) {
        if (rem < 2) {
            chunks.emplace_back(p, p + rem);
            return chunks;
        }
        size_t n_splits = 1 + (p[0] % 16);
        ++p;
        --rem;
        if (rem <= n_splits) {
            chunks.emplace_back(p, p + rem);
            return chunks;
        }
        const uint8_t* lens = p;
        p += n_splits;
        rem -= n_splits;
        size_t o = 0;
        for (size_t i = 0; i < n_splits && o < rem; ++i) {
            size_t take = std::min<size_t>(lens[i], rem - o);
            chunks.emplace_back(p + o, p + o + take);
            o += take;
        }
        if (o < rem) {
            chunks.emplace_back(p + o, p + rem);
        }
        return chunks;
    }
    if (rem < 3) {
        chunks.emplace_back(p, p + rem);
        return chunks;
    }
    uint16_t raw_off = static_cast<uint16_t>(p[0]) | (static_cast<uint16_t>(p[1]) << 8);
    p += 2;
    rem -= 2;
    size_t split_at = raw_off % (rem + 1);
    chunks.emplace_back(p, p + split_at);
    chunks.emplace_back(p + split_at, p + rem);
    return chunks;
}

std::vector<Bytes> decode_chunks(const uint8_t* data, size_t size, bool& partial_send)
{
    uint8_t ctl = data[0];
    const uint8_t* p = data + 1;
    size_t rem = size - 1;
    partial_send = (ctl & 4) != 0;
    uint8_t sm = ctl & 3;
    if ((ctl & 8) != 0) {
        Bytes synth = synthesize_http_stream(ctl, p, rem);
        if (sm == 2 || sm == 3) {
            std::vector<Bytes> chunks;
            if (synth.empty()) {
                chunks.push_back(std::move(synth));
                return chunks;
            }
            size_t split_at = (rem > 0 ? static_cast<size_t>(p[0]) : 1U) % (synth.size() + 1);
            chunks.emplace_back(synth.begin(), synth.begin() + split_at);
            chunks.emplace_back(synth.begin() + split_at, synth.end());
            return chunks;
        }
        return split_bytes_into_chunks(sm, synth.data(), synth.size());
    }
    return split_bytes_into_chunks(sm, p, rem);
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_init();
    if (size < 1) return 0;

    bool partial_send = false;
    std::vector<Bytes> chunks = decode_chunks(data, size, partial_send);

    Wr rec;
    rec.u8(g_mode);
    rec.u32(static_cast<uint32_t>(chunks.size()));
    for (const auto& c : chunks) {
        rec.bytes(c);
    }

    auto sock_state = std::make_shared<MockSockState>();
    sock_state->partial_send = partial_send;
    auto cli = std::make_shared<HTTPRemoteClient>(1, CService{}, std::make_unique<MockClientSock>(sock_state));

    std::vector<CompletedCore> completed;
    bool has_error = false;
    uint32_t err_status = 0;
    uint8_t err_major = 1;
    uint8_t err_minor = 1;
    bool err_keep_alive = false;

    for (const auto& c : chunks) {
        if (cli->m_disconnect.load()) break;
        if (!c.empty()) {
            sock_state->in_buf.assign(reinterpret_cast<const char*>(c.data()), c.size());
            while (!sock_state->in_buf.empty() && !cli->m_disconnect.load()) {
                cli->Receive();
            }
        }
        while (!cli->m_disconnect.load() && !cli->ReceiveBufferEmpty()) {
            size_t sent_before = sock_state->sent.size();
            std::unique_ptr<HTTPRequest> req = HTTPRemoteClient::TryReadRequest(cli);
            while (cli->ReadyToSend()) {
                cli->MaybeSendBytesFromBuffer();
            }
            if (!req) {
                if (cli->m_disconnect.load()) {
                    has_error = true;
                    err_status = extract_error_status(sock_state->sent, sent_before);
                    if (const HTTPRequest* er = cli->GetRequest()) {
                        err_major = er->GetVersion().major;
                        err_minor = er->GetVersion().minor;
                    }
                    err_keep_alive = cli->m_keep_alive.load();
                }
                break;
            }
            HTTPRequestMethod m = req->GetRequestMethod();
            std::string uri = req->GetURI();
            HTTPVersion ver = req->GetVersion();
            std::string body = req->ReadBody();
            auto hdrs = req->m_headers.m_headers;

            HTTPStatusCode status = HTTP_OK;
            std::string_view reply_body = "ok";
            if (m == HTTPRequestMethod::UNKNOWN) {
                req->WriteHeader("Cache-Control", "no-store");
                status = HTTP_BAD_METHOD;
                reply_body = "";
            } else if (uri.starts_with("/204")) {
                status = HTTP_NO_CONTENT;
                reply_body = "";
            } else if (uri.starts_with("/100")) {
                status = static_cast<HTTPStatusCode>(100);
                reply_body = "";
            } else if (uri.starts_with("/ct")) {
                req->WriteHeader("Content-Type", "application/json");
                status = HTTP_OK;
                reply_body = "ok";
            } else if (m == HTTPRequestMethod::HEAD) {
                status = HTTP_OK;
                reply_body = "";
            }
            req->WriteReply(status, reply_body);
            while (cli->ReadyToSend()) {
                cli->MaybeSendBytesFromBuffer();
            }

            completed.push_back(CompletedCore{
                method_to_u8(m),
                ver.major,
                ver.minor,
                std::move(uri),
                std::move(body),
                static_cast<uint32_t>(status),
                cli->m_keep_alive.load(),
                std::move(hdrs),
            });
        }
    }

    bool disc = cli->m_disconnect.load();
    auto now = MockableSteadyClock::now();
    bool sd_now = cli->ShouldDisconnect(now, std::chrono::seconds{30}, false);
    bool sd_edge = cli->ShouldDisconnect(now + std::chrono::seconds{30}, std::chrono::seconds{30}, false);
    bool sd_timeout = cli->ShouldDisconnect(now + std::chrono::seconds{31}, std::chrono::seconds{30}, false);
    bool sd_notimeout = cli->ShouldDisconnect(now + std::chrono::seconds{31}, std::chrono::seconds{0}, false);
    bool sd_shutdown = cli->ShouldDisconnect(now, std::chrono::seconds{30}, true);
    bool expected_timeout = disc || !cli->m_req_busy;
    bool expected_shutdown = disc || !cli->m_connection_busy;
    if (sd_now != disc || sd_edge != disc || sd_timeout != expected_timeout ||
        sd_notimeout != disc || sd_shutdown != expected_shutdown) {
        std::fprintf(stderr,
                     "MISMATCH in http_parse ShouldDisconnect: disc=%d now=%d edge=%d timeout=%d(exp %d) notimeout=%d shutdown=%d(exp %d)\n",
                     disc ? 1 : 0, sd_now ? 1 : 0, sd_edge ? 1 : 0, sd_timeout ? 1 : 0, expected_timeout ? 1 : 0,
                     sd_notimeout ? 1 : 0, sd_shutdown ? 1 : 0, expected_shutdown ? 1 : 0);
        std::abort();
    }
    if (cli->m_request_since.has_value()) {
        auto req_t = *cli->m_request_since + std::chrono::seconds{31};
        auto orig_idle = cli->m_idle_since.load();
        cli->m_idle_since.store(req_t);
        bool sd_req_deadline = cli->ShouldDisconnect(req_t, std::chrono::seconds{30}, false);
        cli->m_idle_since.store(orig_idle);
        if (!sd_req_deadline) {
            std::fprintf(stderr, "MISMATCH in http_parse ShouldDisconnect request deadline: expected 1 got 0\n");
            std::abort();
        }
    }

    uint8_t cur_state = 0;
    if (const HTTPRequest* cur = cli->GetRequest()) {
        cur_state = state_to_u8(cur->GetState());
    }

    bool core_keep_alive = cli->m_keep_alive.load();
    if (g_cal_flip_keep_alive && !completed.empty()) core_keep_alive = !core_keep_alive;

    Wr core;
    core.bl(disc);
    core.bl(core_keep_alive);
    core.u8(cur_state);
    core.bl(has_error);
    if (has_error) {
        core.u32(err_status);
        core.u8(err_major);
        core.u8(err_minor);
        core.bl(err_keep_alive);
    }
    core.bytes(disc ? std::string_view{} : std::string_view{cli->GetRecvBuffer()});
    core.u32(static_cast<uint32_t>(completed.size()));
    for (const auto& cr : completed) {
        core.u8(cr.method);
        core.u8(cr.ver_major);
        core.u8(cr.ver_minor);
        core.bytes(cr.target);
        core.bytes(cr.body);
        core.u32(cr.reply_status);
        core.bl(cr.reply_keep_alive);
        core.u32(static_cast<uint32_t>(cr.headers.size()));
        for (const auto& [k, v] : cr.headers) {
            core.bytes(k);
            core.bytes(v);
        }
    }
    core.bytes(sock_state->sent);

    check_eq("http_parse", core.b, call(lean_httpserver_run, rec));
    return 0;
}
