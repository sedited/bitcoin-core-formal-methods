#pragma once

#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <span>
#include <string>
#include <unistd.h>
#include <vector>

#include <serialize.h>
#include <streams.h>
#include <util/fs.h>
#include <util/serfloat.h>

namespace fee_tlac {

struct MallocGuard {
    char* ptr{nullptr};
    ~MallocGuard()
    {
        if (ptr) std::free(ptr);
    }
};

struct EncDoubleFmt {
    template <typename Stream>
    void Ser(Stream& s, double v)
    {
        s << EncodeDouble(v);
    }
    template <typename Stream>
    void Unser(Stream& s, double& v)
    {
        uint64_t enc;
        s >> enc;
        v = DecodeDouble(enc);
    }
};

struct StatsSpec {
    double decay{0.5};
    unsigned int scale{1};
    std::vector<double> feerate_avg;
    std::vector<double> tx_ct_avg;
    std::vector<std::vector<double>> conf_avg;
    std::vector<std::vector<double>> fail_avg;
};

struct FileSpec {
    int version{309900};
    unsigned int best_seen{0};
    unsigned int hist_first{0};
    unsigned int hist_best{0};
    std::vector<double> buckets;
    StatsSpec med;
    StatsSpec shrt;
    StatsSpec lng;
};

inline StatsSpec make_zero_stats(size_t nb, size_t max_periods, unsigned int scale, double decay = 0.5)
{
    StatsSpec s;
    s.decay = decay;
    s.scale = scale;
    s.feerate_avg.assign(nb, 0.0);
    s.tx_ct_avg.assign(nb, 0.0);
    s.conf_avg.assign(max_periods, std::vector<double>(nb, 0.0));
    s.fail_avg.assign(max_periods, std::vector<double>(nb, 0.0));
    return s;
}

inline void write_stats_spec(AutoFile& f, const StatsSpec& s)
{
    f << Using<EncDoubleFmt>(s.decay);
    f << s.scale;
    f << Using<VectorFormatter<EncDoubleFmt>>(s.feerate_avg);
    f << Using<VectorFormatter<EncDoubleFmt>>(s.tx_ct_avg);
    f << Using<VectorFormatter<VectorFormatter<EncDoubleFmt>>>(s.conf_avg);
    f << Using<VectorFormatter<VectorFormatter<EncDoubleFmt>>>(s.fail_avg);
}

inline void read_stats_spec(SpanReader& sr, StatsSpec& s)
{
    sr >> Using<EncDoubleFmt>(s.decay);
    sr >> s.scale;
    sr >> Using<VectorFormatter<EncDoubleFmt>>(s.feerate_avg);
    sr >> Using<VectorFormatter<EncDoubleFmt>>(s.tx_ct_avg);
    sr >> Using<VectorFormatter<VectorFormatter<EncDoubleFmt>>>(s.conf_avg);
    sr >> Using<VectorFormatter<VectorFormatter<EncDoubleFmt>>>(s.fail_avg);
}

inline bool write_file_spec(const fs::path& p, const FileSpec& spec)
{
    AutoFile f{fsbridge::fopen(p, "wb")};
    if (f.IsNull()) return false;
    f << spec.version;
    f << spec.best_seen;
    f << spec.hist_first;
    f << spec.hist_best;
    f << Using<VectorFormatter<EncDoubleFmt>>(spec.buckets);
    write_stats_spec(f, spec.med);
    write_stats_spec(f, spec.shrt);
    write_stats_spec(f, spec.lng);
    return f.fclose() == 0;
}

inline std::string& worker_tmp_str()
{
    static std::string s;
    return s;
}

inline void cleanup_worker_tmp()
{
    std::string& s = worker_tmp_str();
    if (!s.empty()) {
        std::error_code ec;
        std::filesystem::remove_all(s, ec);
        s.clear();
    }
}

inline fs::path ensure_worker_tmp(const char* prefix)
{
    std::string& s = worker_tmp_str();
    if (s.empty()) {
        const char* base = std::getenv("TMPDIR");
        if (!base || !*base) base = "/tmp";
        std::filesystem::path dir = std::filesystem::path(base) / (std::string(prefix) + "_" + std::to_string(static_cast<long>(getpid())));
        std::error_code ec;
        std::filesystem::create_directories(dir, ec);
        s = dir.string();
        std::atexit(cleanup_worker_tmp);
    }
    return fs::PathFromString(s);
}

inline size_t env_size(const char* name, size_t def)
{
    const char* v = std::getenv(name);
    if (!v || !*v) return def;
    return static_cast<size_t>(std::strtoull(v, nullptr, 10));
}

}
