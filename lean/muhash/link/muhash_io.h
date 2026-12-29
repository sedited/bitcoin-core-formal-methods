#ifndef MUHASH_LINK_IO_H
#define MUHASH_LINK_IO_H

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace muhash_link {

constexpr size_t NUM_BYTES = 384;
using Bytes = std::vector<uint8_t>;
using Bytes384 = std::array<unsigned char, NUM_BYTES>;

struct Op {
    uint8_t op;
    uint8_t dst;
    uint8_t src;
    Bytes data;
};

struct Wr {
    Bytes b;
    void u8(uint8_t x) { b.push_back(x); }
    void bl(bool x) { u8(x ? 1 : 0); }
    void u32(uint32_t x)
    {
        for (int i = 0; i < 4; ++i) b.push_back(static_cast<uint8_t>((x >> (8 * i)) & 0xff));
    }
    void u64(uint64_t x)
    {
        for (int i = 0; i < 8; ++i) b.push_back(static_cast<uint8_t>((x >> (8 * i)) & 0xff));
    }
    void raw(const unsigned char* p, size_t n) { b.insert(b.end(), p, p + n); }
    void bytes(const Bytes& v)
    {
        u64(v.size());
        raw(v.data(), v.size());
    }
};

#define MUHASH_CORE_API(NS) \
    namespace NS { \
    Bytes num_mul(const Bytes384& ab, const Bytes384& bb); \
    Bytes num_div(const Bytes384& ab, const Bytes384& bb); \
    Bytes num_bytes(const Bytes384& ab); \
    Bytes to_num3072(const Bytes& data); \
    Bytes ops(const std::vector<Op>& ops); \
    Bytes ser_load(const Bytes384& nb, const Bytes384& db); \
    Bytes ser_roundtrip(const Bytes& e1, const Bytes& e2); \
    }

MUHASH_CORE_API(c64)
MUHASH_CORE_API(c32)

}

#endif
