#ifndef TOOLS_PROBE_H
#define TOOLS_PROBE_H

#ifdef __cplusplus

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <utility>

#define LINK_PROBE_STR_IMPL(x) #x
#define LINK_PROBE_STR(x) LINK_PROBE_STR_IMPL(x)

#if defined(__clang__)
#define LINK_PROBE_COMPILER_ID "clang-" LINK_PROBE_STR(__clang_major__)
#elif defined(__GNUC__)
#define LINK_PROBE_COMPILER_ID "gcc-" LINK_PROBE_STR(__GNUC__)
#elif defined(_MSC_VER)
#define LINK_PROBE_COMPILER_ID "msvc-" LINK_PROBE_STR(_MSC_VER)
#else
#define LINK_PROBE_COMPILER_ID "unknown-cc"
#endif

#if defined(_LIBCPP_VERSION)
#define LINK_PROBE_STDLIB_ID "libc++-" LINK_PROBE_STR(_LIBCPP_VERSION)
#elif defined(__GLIBCXX__)
#define LINK_PROBE_STDLIB_ID "libstdc++-" LINK_PROBE_STR(__GLIBCXX__)
#elif defined(_MSVC_STL_VERSION)
#define LINK_PROBE_STDLIB_ID "msvc-stl-" LINK_PROBE_STR(_MSVC_STL_VERSION)
#else
#define LINK_PROBE_STDLIB_ID "unknown-stdlib"
#endif

namespace link_probe {

inline constexpr const char* toolchain_id() noexcept
{
    return LINK_PROBE_COMPILER_ID "/" LINK_PROBE_STDLIB_ID;
}

struct StepCounters {
    uint64_t outbound_bytes{0};
    uint64_t outbound_msgs{0};
    uint64_t disk_read_blocks{0};
    uint64_t disk_read_raw_blocks{0};
    uint64_t custom_work{0};
    uint64_t distinct_items{0};
    uint64_t off_thread_events{0};

    uint64_t total_disk_reads() const noexcept
    {
        return disk_read_blocks + disk_read_raw_blocks;
    }

    void reset() noexcept
    {
        *this = StepCounters{};
    }
};

inline StepCounters delta(const StepCounters& before, const StepCounters& after) noexcept
{
    auto sub = [](uint64_t hi, uint64_t lo) noexcept -> uint64_t {
        return hi >= lo ? (hi - lo) : 0;
    };
    StepCounters d;
    d.outbound_bytes = sub(after.outbound_bytes, before.outbound_bytes);
    d.outbound_msgs = sub(after.outbound_msgs, before.outbound_msgs);
    d.disk_read_blocks = sub(after.disk_read_blocks, before.disk_read_blocks);
    d.disk_read_raw_blocks = sub(after.disk_read_raw_blocks, before.disk_read_raw_blocks);
    d.custom_work = sub(after.custom_work, before.custom_work);
    d.distinct_items = sub(after.distinct_items, before.distinct_items);
    d.off_thread_events = sub(after.off_thread_events, before.off_thread_events);
    return d;
}

namespace detail {

struct ProbeState {
    StepCounters counters{};
    std::atomic<uint64_t> off_thread_events{0};
    std::atomic<bool> active{true};
    std::atomic<uint64_t> single_thread_owner_tag{0};
};

inline ProbeState& state() noexcept
{
    static ProbeState s;
    return s;
}

inline thread_local uint64_t tl_thread_tag{0};
inline thread_local int tl_disk_read_depth{0};

inline uint64_t current_thread_tag() noexcept
{
    uint64_t t = tl_thread_tag;
    if (t == 0) {
        static std::atomic<uint64_t> next_tag{1};
        t = next_tag.fetch_add(1, std::memory_order_relaxed);
        tl_thread_tag = t;
    }
    return t;
}

inline int& disk_read_depth() noexcept
{
    return tl_disk_read_depth;
}

inline bool check_active_and_thread() noexcept
{
    ProbeState& s = state();
    if (!s.active.load(std::memory_order_acquire)) {
        return false;
    }
    const uint64_t owner = s.single_thread_owner_tag.load(std::memory_order_acquire);
    if (owner != 0 && owner != current_thread_tag()) {
        s.off_thread_events.fetch_add(1, std::memory_order_relaxed);
        return false;
    }
    return true;
}

struct DepthGuard {
    int& depth;
    explicit DepthGuard(int& d) noexcept : depth(d) { ++depth; }
    ~DepthGuard() noexcept { --depth; }
};

template <typename LockT>
struct SimpleLockGuard {
    LockT& lock;
    explicit SimpleLockGuard(LockT& l) : lock(l) { lock.lock(); }
    ~SimpleLockGuard() { lock.unlock(); }
    SimpleLockGuard(const SimpleLockGuard&) = delete;
    SimpleLockGuard& operator=(const SimpleLockGuard&) = delete;
};

}

inline void set_active(bool on) noexcept
{
    detail::state().active.store(on, std::memory_order_release);
}

inline bool active() noexcept
{
    return detail::state().active.load(std::memory_order_acquire);
}

class SingleThreadStepGuard {
public:
    SingleThreadStepGuard() noexcept
        : m_prev_active(detail::state().active.load(std::memory_order_acquire)),
          m_prev_owner(detail::state().single_thread_owner_tag.load(std::memory_order_acquire))
    {
        detail::state().single_thread_owner_tag.store(detail::current_thread_tag(), std::memory_order_release);
        detail::state().active.store(true, std::memory_order_release);
    }

    ~SingleThreadStepGuard() noexcept
    {
        if (!m_prev_active) {
            detail::state().active.store(false, std::memory_order_release);
            detail::state().single_thread_owner_tag.store(m_prev_owner, std::memory_order_release);
        } else {
            detail::state().single_thread_owner_tag.store(m_prev_owner, std::memory_order_release);
            detail::state().active.store(true, std::memory_order_release);
        }
    }

    SingleThreadStepGuard(const SingleThreadStepGuard&) = delete;
    SingleThreadStepGuard& operator=(const SingleThreadStepGuard&) = delete;

private:
    bool m_prev_active;
    uint64_t m_prev_owner;
};

inline void reset_counters() noexcept
{
    detail::ProbeState& s = detail::state();
    s.counters.reset();
    s.off_thread_events.store(0, std::memory_order_relaxed);
}

inline StepCounters snapshot() noexcept
{
    const detail::ProbeState& s = detail::state();
    StepCounters out = s.counters;
    out.off_thread_events = s.off_thread_events.load(std::memory_order_relaxed);
    return out;
}

inline void record_outbound_msg(uint64_t bytes = 0) noexcept
{
    if (detail::check_active_and_thread()) {
        detail::ProbeState& s = detail::state();
        s.counters.outbound_msgs += 1;
        s.counters.outbound_bytes += bytes;
    }
}

inline void record_disk_read_block(uint64_t n = 1) noexcept
{
    if (n == 0) return;
    if (detail::check_active_and_thread()) {
        detail::state().counters.disk_read_blocks += n;
    }
}

inline void record_disk_read_raw_block(uint64_t n = 1) noexcept
{
    if (n == 0) return;
    if (detail::check_active_and_thread()) {
        detail::state().counters.disk_read_raw_blocks += n;
    }
}

struct NodeOutboundSnapshot {
    uint64_t sent_bytes{0};
};

template <typename NodeT>
inline NodeOutboundSnapshot sample_node_outbound(NodeT& node)
{
    detail::SimpleLockGuard<decltype(node.cs_vSend)> guard{node.cs_vSend};
    return NodeOutboundSnapshot{static_cast<uint64_t>(node.nSendBytes)};
}

inline NodeOutboundSnapshot node_outbound_delta(const NodeOutboundSnapshot& before, const NodeOutboundSnapshot& after) noexcept
{
    return NodeOutboundSnapshot{after.sent_bytes >= before.sent_bytes ? (after.sent_bytes - before.sent_bytes) : 0};
}

struct StepDelta {
    StepCounters before{};

    static StepDelta begin() noexcept
    {
        return StepDelta{snapshot()};
    }

    StepCounters end() noexcept
    {
        return delta(before, snapshot());
    }
};

struct CounterBound {
    bool enabled{false};
    uint64_t value{0};

    static constexpr CounterBound exact(uint64_t v) noexcept
    {
        return CounterBound{true, v};
    }
};

struct StepBindingCheck {
    CounterBound outbound_bytes{};
    CounterBound outbound_msgs{};
    CounterBound disk_read_blocks{};
    CounterBound disk_read_raw_blocks{};
    CounterBound total_disk_reads{};
    CounterBound custom_work{};
    CounterBound distinct_items{};
    CounterBound off_thread_events{CounterBound::exact(0)};
};

struct StepBindingResult {
    bool ok{true};
    uint64_t mismatches{0};
};

inline StepBindingResult CheckStepBinding(
    uint64_t step_index,
    const char* action_name,
    const StepCounters& observed,
    const StepBindingCheck& expected,
    FILE* err_stream = stderr) noexcept
{
    StepBindingResult res{};
    const char* act = action_name ? action_name : "<unknown>";
    auto check_field = [&](const char* field, uint64_t obs, const CounterBound& bound) {
        if (!bound.enabled || obs == bound.value) return;
        res.ok = false;
        ++res.mismatches;
        if (!err_stream) return;
        const char sign = (obs >= bound.value) ? '+' : '-';
        const uint64_t mag = (obs >= bound.value) ? (obs - bound.value) : (bound.value - obs);
        std::fprintf(
            err_stream,
            "MISMATCH step=%llu action=%s field=%s mode=exact model=%llu core=%llu delta=%c%llu\n",
            static_cast<unsigned long long>(step_index),
            act,
            field,
            static_cast<unsigned long long>(bound.value),
            static_cast<unsigned long long>(obs),
            sign,
            static_cast<unsigned long long>(mag));
    };

    check_field("outbound_bytes", observed.outbound_bytes, expected.outbound_bytes);
    check_field("outbound_msgs", observed.outbound_msgs, expected.outbound_msgs);
    check_field("disk_read_blocks", observed.disk_read_blocks, expected.disk_read_blocks);
    check_field("disk_read_raw_blocks", observed.disk_read_raw_blocks, expected.disk_read_raw_blocks);
    check_field("total_disk_reads", observed.total_disk_reads(), expected.total_disk_reads);
    check_field("custom_work", observed.custom_work, expected.custom_work);
    check_field("distinct_items", observed.distinct_items, expected.distinct_items);
    if (observed.off_thread_events > 0) {
        check_field("off_thread_events", observed.off_thread_events, CounterBound::exact(0));
    } else {
        check_field("off_thread_events", observed.off_thread_events, expected.off_thread_events);
    }
    return res;
}

}

#define LINK_PROBE_DEFINE_PUSH_MESSAGE_WRAPPER() \
    void LinkProbeRealPushMessage(CConnman*, CNode*, CSerializedNetMsg&&) \
        asm("__real__ZN8CConnman11PushMessageEP5CNodeO17CSerializedNetMsg"); \
    void LinkProbeWrapPushMessage(CConnman* self, CNode* pnode, CSerializedNetMsg&& msg) \
        asm("__wrap__ZN8CConnman11PushMessageEP5CNodeO17CSerializedNetMsg"); \
    void LinkProbeWrapPushMessage(CConnman* self, CNode* pnode, CSerializedNetMsg&& msg) \
    { \
        const uint64_t msg_bytes = static_cast<uint64_t>(msg.data.size()); \
        link_probe::record_outbound_msg(msg_bytes); \
        LinkProbeRealPushMessage(self, pnode, std::move(msg)); \
    }

#define LINK_PROBE_DEFINE_DISK_READ_WRAPPERS() \
    bool LinkProbeRealReadBlockPos(const node::BlockManager*, CBlock&, const FlatFilePos&, const std::optional<uint256>&) \
        asm("__real__ZNK4node12BlockManager9ReadBlockER6CBlockRK11FlatFilePosRKSt8optionalI7uint256E"); \
    bool LinkProbeWrapReadBlockPos(const node::BlockManager* self, CBlock& block, const FlatFilePos& pos, const std::optional<uint256>& expected) \
        asm("__wrap__ZNK4node12BlockManager9ReadBlockER6CBlockRK11FlatFilePosRKSt8optionalI7uint256E"); \
    bool LinkProbeWrapReadBlockPos(const node::BlockManager* self, CBlock& block, const FlatFilePos& pos, const std::optional<uint256>& expected) \
    { \
        if (link_probe::detail::disk_read_depth() == 0) { \
            link_probe::record_disk_read_block(); \
        } \
        link_probe::detail::DepthGuard guard{link_probe::detail::disk_read_depth()}; \
        return LinkProbeRealReadBlockPos(self, block, pos, expected); \
    } \
    bool LinkProbeRealReadBlockIdx(const node::BlockManager*, CBlock&, const CBlockIndex&) \
        asm("__real__ZNK4node12BlockManager9ReadBlockER6CBlockRK11CBlockIndex"); \
    bool LinkProbeWrapReadBlockIdx(const node::BlockManager* self, CBlock& block, const CBlockIndex& idx) \
        asm("__wrap__ZNK4node12BlockManager9ReadBlockER6CBlockRK11CBlockIndex"); \
    bool LinkProbeWrapReadBlockIdx(const node::BlockManager* self, CBlock& block, const CBlockIndex& idx) \
    { \
        if (link_probe::detail::disk_read_depth() == 0) { \
            link_probe::record_disk_read_block(); \
        } \
        link_probe::detail::DepthGuard guard{link_probe::detail::disk_read_depth()}; \
        return LinkProbeRealReadBlockIdx(self, block, idx); \
    } \
    node::BlockManager::ReadRawBlockResult LinkProbeRealReadRawBlock(const node::BlockManager*, const FlatFilePos&, std::optional<std::pair<size_t, size_t>>) \
        asm("__real__ZNK4node12BlockManager12ReadRawBlockERK11FlatFilePosSt8optionalISt4pairImmEE"); \
    node::BlockManager::ReadRawBlockResult LinkProbeWrapReadRawBlock(const node::BlockManager* self, const FlatFilePos& pos, std::optional<std::pair<size_t, size_t>> part) \
        asm("__wrap__ZNK4node12BlockManager12ReadRawBlockERK11FlatFilePosSt8optionalISt4pairImmEE"); \
    node::BlockManager::ReadRawBlockResult LinkProbeWrapReadRawBlock(const node::BlockManager* self, const FlatFilePos& pos, std::optional<std::pair<size_t, size_t>> part) \
    { \
        if (link_probe::detail::disk_read_depth() == 0) { \
            link_probe::record_disk_read_raw_block(); \
        } \
        link_probe::detail::DepthGuard guard{link_probe::detail::disk_read_depth()}; \
        return LinkProbeRealReadRawBlock(self, pos, part); \
    }

#endif

#endif
