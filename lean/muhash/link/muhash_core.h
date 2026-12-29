#ifndef MUHASH_LINK_CORE_H
#define MUHASH_LINK_CORE_H

#include <crypto/muhash.h>
#include <muhash_io.h>
#include <span.h>
#include <streams.h>
#include <uint256.h>

#include <cstring>

namespace muhash_link {

namespace MUHASH_CORE_NS {

template <auto M, typename Tag>
struct PrivateMember {
    friend constexpr auto get_member(Tag) { return M; }
};

struct IsOverflowTag {
    friend constexpr auto get_member(IsOverflowTag);
};
struct FullReduceTag {
    friend constexpr auto get_member(FullReduceTag);
};

template struct PrivateMember<&Num3072::IsOverflow, IsOverflowTag>;
template struct PrivateMember<&Num3072::FullReduce, FullReduceTag>;

static_assert(Num3072::BYTE_SIZE == NUM_BYTES);

inline void put_num(Wr& w, Num3072 n)
{
    unsigned char buf[Num3072::BYTE_SIZE];
    n.ToBytes(buf);
    w.raw(buf, Num3072::BYTE_SIZE);
}

inline Num3072 make_num(const Bytes384& raw)
{
    unsigned char buf[Num3072::BYTE_SIZE];
    std::memcpy(buf, raw.data(), Num3072::BYTE_SIZE);
    return Num3072{buf};
}

inline void put_stream(Wr& w, const DataStream& s)
{
    w.raw(reinterpret_cast<const unsigned char*>(s.data()), s.size());
}

Bytes num_mul(const Bytes384& ab, const Bytes384& bb)
{
    Num3072 a = make_num(ab);
    Num3072 b = make_num(bb);
    Num3072 prod = a;
    prod.Multiply(b);
    Num3072 sq = a;
    sq.Multiply(a);
    Wr core;
    put_num(core, prod);
    put_num(core, sq);
    return core.b;
}

Bytes num_div(const Bytes384& ab, const Bytes384& bb)
{
    Num3072 a = make_num(ab);
    Num3072 b = make_num(bb);
    Num3072 q = a;
    q.Divide(b);
    Wr core;
    put_num(core, q);
    return core.b;
}

Bytes num_bytes(const Bytes384& ab)
{
    Num3072 n = make_num(ab);
    bool ov = (n.*get_member(IsOverflowTag{}))();
    Num3072 fr = n;
    (fr.*get_member(FullReduceTag{}))();
    Num3072 red = n;
    Num3072 one{};
    red.Divide(one);
    Wr core;
    put_num(core, n);
    core.bl(ov);
    put_num(core, fr);
    put_num(core, red);
    return core.b;
}

Bytes to_num3072(const Bytes& data)
{
    MuHash3072 mh{std::span<const unsigned char>(data.data(), data.size())};
    DataStream ss{};
    ss << mh;
    uint256 h;
    mh.Finalize(h);
    Wr core;
    core.raw(reinterpret_cast<const unsigned char*>(ss.data()), Num3072::BYTE_SIZE);
    core.raw(h.begin(), 32);
    return core.b;
}

Bytes ops(const std::vector<Op>& ops)
{
    MuHash3072 regs[4];
    Wr core;
    for (const Op& o : ops) {
        std::span<const unsigned char> d(o.data.data(), o.data.size());
        if (o.op == 0) {
            regs[o.dst].Insert(d);
        } else if (o.op == 1) {
            regs[o.dst].Remove(d);
        } else if (o.op == 2) {
            regs[o.dst] *= regs[o.src];
        } else if (o.op == 3) {
            regs[o.dst] /= regs[o.src];
        } else if (o.op == 4) {
            regs[o.dst] = MuHash3072{d};
        } else if (o.op == 5) {
            regs[o.dst] = MuHash3072{};
        } else {
            uint256 h;
            regs[o.dst].Finalize(h);
            core.raw(h.begin(), 32);
        }
    }
    for (auto& r : regs) {
        uint256 h;
        r.Finalize(h);
        core.raw(h.begin(), 32);
    }
    return core.b;
}

Bytes ser_load(const Bytes384& nb, const Bytes384& db)
{
    DataStream ss{};
    ss.write(MakeByteSpan(nb));
    ss.write(MakeByteSpan(db));
    MuHash3072 mh{};
    bool ok = true;
    try {
        ss >> mh;
    } catch (...) {
        ok = false;
    }
    Wr core;
    core.bl(ok);
    if (ok) {
        DataStream s_before{};
        s_before << mh;
        put_stream(core, s_before);
        uint256 h1;
        mh.Finalize(h1);
        DataStream s_after{};
        s_after << mh;
        put_stream(core, s_after);
        uint256 h2;
        mh.Finalize(h2);
        core.raw(h1.begin(), 32);
        core.raw(h2.begin(), 32);
    }
    return core.b;
}

Bytes ser_roundtrip(const Bytes& e1, const Bytes& e2)
{
    MuHash3072 mh{};
    mh.Insert(std::span<const unsigned char>(e1.data(), e1.size()));
    mh.Remove(std::span<const unsigned char>(e2.data(), e2.size()));
    Wr core;
    DataStream s_before{};
    s_before << mh;
    put_stream(core, s_before);
    DataStream s_rt{};
    s_rt << mh;
    MuHash3072 mh_rt{};
    s_rt >> mh_rt;
    uint256 h1;
    mh.Finalize(h1);
    DataStream s_after{};
    s_after << mh;
    put_stream(core, s_after);
    uint256 h_rt;
    mh_rt.Finalize(h_rt);
    core.raw(h1.begin(), 32);
    core.raw(h_rt.begin(), 32);
    return core.b;
}

}

}

#endif
