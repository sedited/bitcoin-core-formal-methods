#include "../../../tools/fuzz_tlac_common.h"

#include <leveldb/cache.h>
#include <leveldb/db.h>
#include <leveldb/env.h>
#include <leveldb/filter_policy.h>
#include <leveldb/iterator.h>
#include <leveldb/options.h>
#include <leveldb/write_batch.h>

#include <algorithm>
#include <cerrno>
#include <atomic>
#include <condition_variable>
#include <deque>
#include <fcntl.h>
#include <fstream>
#include <functional>
#include <memory>
#include <mutex>
#include <sstream>
#include <thread>

#ifndef LDB_DATA
#define LDB_DATA "perfile"
#endif
#ifndef LDB_DIR
#define LDB_DIR "journal"
#endif
#ifndef LDB_GARBAGE
#define LDB_GARBAGE 0
#endif
#ifndef LDB_DEPTH
#define LDB_DEPTH 1
#endif
#ifndef LDB_MEMCAP
#define LDB_MEMCAP 1
#endif
#ifndef LDB_SYNC
#define LDB_SYNC "2"
#endif
#ifndef LDB_BIG
#define LDB_BIG ""
#endif
#ifndef LDB_MANFAULT
#define LDB_MANFAULT 0
#endif
#ifndef LDB_SCRIPT
#define LDB_SCRIPT "w1 w2"
#endif

extern "C" {
int __real_open(const char* path, int flags, ...);
int __real___open_2(const char* path, int flags);
ssize_t __real_write(int fd, const void* buf, size_t n);
int __real_fdatasync(int fd);
int __real_rename(const char* a, const char* b);
int __real_unlink(const char* p);
int __real_close(int fd);
}

namespace {

struct Op {
    char t;
    std::string a, b;
    int ino;
    std::string data;
};

struct Inode {
    std::vector<std::string> chunks;
    size_t dur = 0;
};

struct FdInfo {
    bool dir;
    int ino;
    std::string name;
};

std::mutex g_mu;
bool g_rec = false;
std::string g_root;
std::vector<Op> g_ops;
std::map<std::string, int> g_ns;
int g_next_ino = 0;
std::map<int, FdInfo> g_fds;
std::vector<Inode> g_base_inodes;
std::map<std::string, int> g_base_ns;

std::mutex g_gate_mu;
std::condition_variable g_gate_cv;
bool g_gate_armed = false;
bool g_gate_open = true;
std::atomic<bool> g_gate_blocked{false};
std::atomic<long> g_nogroup_tid{0};
std::atomic<bool> g_nogroup{false};

long tid_now()
{
    return static_cast<long>(std::hash<std::thread::id>{}(std::this_thread::get_id()));
}

bool under_root(const char* path, std::string* name, bool* isdir)
{
    if (!g_rec) return false;
    std::string p(path);
    if (p == g_root) {
        *isdir = true;
        name->clear();
        return true;
    }
    if (p.size() > g_root.size() + 1 && p.compare(0, g_root.size(), g_root) == 0 && p[g_root.size()] == '/') {
        *name = p.substr(g_root.size() + 1);
        *isdir = false;
        return *name != "LOCK";
    }
    return false;
}

std::atomic<bool> g_fault_armed{false};
std::atomic<bool> g_fault_fired{false};
std::atomic<int> g_fault_fd{-1};

void fault_open(int fd, const char* path, int flags)
{
    if (fd < 0 || !g_fault_armed || !(flags & (O_WRONLY | O_RDWR))) return;
    const char* b = std::strrchr(path, '/');
    b = b ? b + 1 : path;
    if (std::strncmp(b, "MANIFEST-", 9) == 0) g_fault_fd = fd;
}

void track_open(int fd, const char* path, int flags)
{
    fault_open(fd, path, flags);
    if (fd < 0) return;
    std::lock_guard<std::mutex> l(g_mu);
    std::string name;
    bool isdir = false;
    if (!under_root(path, &name, &isdir)) return;
    if (isdir) {
        g_fds[fd] = FdInfo{true, -1, ""};
        return;
    }
    auto it = g_ns.find(name);
    int ino;
    if (it == g_ns.end()) {
        if (!(flags & O_CREAT)) return;
        ino = g_next_ino++;
        g_ns[name] = ino;
        g_ops.push_back(Op{'C', name, "", ino, ""});
    } else {
        ino = it->second;
        if (flags & O_TRUNC) g_ops.push_back(Op{'T', name, "", ino, ""});
    }
    if (flags & (O_WRONLY | O_RDWR)) g_fds[fd] = FdInfo{false, ino, name};
}

}

extern "C" {

int __wrap_open(const char* path, int flags, ...)
{
    int mode = 0;
    if (flags & O_CREAT) {
        va_list ap;
        va_start(ap, flags);
        mode = va_arg(ap, int);
        va_end(ap);
    }
    int fd = __real_open(path, flags, mode);
    track_open(fd, path, flags);
    return fd;
}

int __wrap___open_2(const char* path, int flags)
{
    int fd = __real___open_2(path, flags);
    track_open(fd, path, flags);
    return fd;
}

ssize_t __wrap_write(int fd, const void* buf, size_t n)
{
    if (g_fault_armed && fd == g_fault_fd) {
        g_fault_armed = false;
        g_fault_fired = true;
        errno = EIO;
        return -1;
    }
    bool tracked = false;
    std::string name;
    if (g_rec) {
        std::lock_guard<std::mutex> l(g_mu);
        auto it = g_fds.find(fd);
        tracked = it != g_fds.end() && !it->second.dir;
        if (tracked) name = it->second.name;
    }
    bool islog = tracked && name.size() > 4 && name.compare(name.size() - 4, 4, ".log") == 0;
    if (islog) {
        std::unique_lock<std::mutex> gl(g_gate_mu);
        if (g_gate_armed) {
            g_gate_armed = false;
            g_gate_blocked = true;
            g_gate_cv.wait(gl, [] { return g_gate_open; });
        }
        if (g_nogroup_tid != 0 && tid_now() == g_nogroup_tid) g_nogroup = true;
    }
    ssize_t r = __real_write(fd, buf, n);
    if (tracked && r > 0) {
        std::lock_guard<std::mutex> l(g_mu);
        auto it = g_fds.find(fd);
        if (it != g_fds.end() && g_rec) {
            g_ops.push_back(Op{'W', it->second.name, "", it->second.ino, std::string(static_cast<const char*>(buf), r)});
        }
    }
    return r;
}

int __wrap_fdatasync(int fd)
{
    if (g_rec) {
        std::lock_guard<std::mutex> l(g_mu);
        auto it = g_fds.find(fd);
        if (it != g_fds.end() && g_rec) {
            if (it->second.dir) g_ops.push_back(Op{'D', "", "", -1, ""});
            else g_ops.push_back(Op{'S', it->second.name, "", it->second.ino, ""});
            return 0;
        }
    }
    return __real_fdatasync(fd);
}

int __wrap_rename(const char* a, const char* b)
{
    int r = __real_rename(a, b);
    if (r == 0 && g_rec) {
        std::lock_guard<std::mutex> l(g_mu);
        std::string na, nb;
        bool da = false, db = false;
        if (under_root(a, &na, &da) && under_root(b, &nb, &db) && !da && !db) {
            auto it = g_ns.find(na);
            if (it != g_ns.end()) {
                int ino = it->second;
                g_ns.erase(it);
                g_ns[nb] = ino;
                g_ops.push_back(Op{'R', na, nb, ino, ""});
            }
        }
    }
    return r;
}

int __wrap_unlink(const char* p)
{
    int r = __real_unlink(p);
    if (r == 0 && g_rec) {
        std::lock_guard<std::mutex> l(g_mu);
        std::string n;
        bool d = false;
        if (under_root(p, &n, &d) && !d) {
            auto it = g_ns.find(n);
            if (it != g_ns.end()) {
                g_ns.erase(it);
                g_ops.push_back(Op{'U', n, "", -1, ""});
            }
        }
    }
    return r;
}

int __wrap_close(int fd)
{
    if (fd == g_fault_fd) g_fault_fd = -1;
    if (g_rec) {
        std::lock_guard<std::mutex> l(g_mu);
        g_fds.erase(fd);
    }
    return __real_close(fd);
}

}

namespace {

struct Cfg {
    std::string data = LDB_DATA;
    std::string dir = LDB_DIR;
    bool garbage = (LDB_GARBAGE != 0);
    std::string cal = "none";
    int depth = LDB_DEPTH;
    int memcap = LDB_MEMCAP;
    std::set<int> sync, big;
    std::vector<std::string> script;
    std::string work;
    double budget = 260;
    long stop = 10;
};

Cfg g_cfg;
std::map<int, char> g_kind;
std::set<int> g_flush;

struct POp {
    char t;
    std::string name;
    int ino;
};

struct Fs {
    std::vector<Inode> in;
    std::map<std::string, int> vdir, ddir;
    std::vector<POp> pend;

    void apply_p(const POp& o)
    {
        if (o.t == 'L') ddir[o.name] = o.ino;
        else if (o.t == 'U') ddir.erase(o.name);
        else in[o.ino].dur++;
    }
    void commit_meta()
    {
        std::vector<POp> keep;
        for (const POp& o : pend) {
            if (o.t == 'A') keep.push_back(o);
            else apply_p(o);
        }
        pend = keep;
    }
    void commit_all()
    {
        for (const POp& o : pend) apply_p(o);
        pend.clear();
    }
    void apply(const Op& op)
    {
        bool ord = g_cfg.data == "ordered";
        switch (op.t) {
        case 'C':
            if (op.ino >= static_cast<int>(in.size())) in.resize(op.ino + 1);
            in[op.ino] = Inode{};
            vdir[op.a] = op.ino;
            pend.push_back(POp{'L', op.a, op.ino});
            break;
        case 'T': {
            in[op.ino] = Inode{};
            std::vector<POp> keep;
            for (const POp& o : pend) {
                if (!(o.t == 'A' && o.ino == op.ino)) keep.push_back(o);
            }
            pend = keep;
            break;
        }
        case 'W':
            in[op.ino].chunks.push_back(op.data);
            if (ord) pend.push_back(POp{'A', "", op.ino});
            break;
        case 'S': {
            bool drop = g_cfg.cal == "dropsync" && op.a.size() > 4 && op.a.compare(op.a.size() - 4, 4, ".log") == 0;
            if (drop) break;
            if (ord) {
                commit_all();
            } else {
                in[op.ino].dur = in[op.ino].chunks.size();
                if (g_cfg.dir == "journal") commit_meta();
            }
            break;
        }
        case 'D':
            if (ord) commit_all();
            else commit_meta();
            break;
        case 'R':
            vdir.erase(op.a);
            vdir[op.b] = op.ino;
            pend.push_back(POp{'L', op.b, op.ino});
            pend.push_back(POp{'U', op.a, -1});
            break;
        case 'U':
            vdir.erase(op.a);
            pend.push_back(POp{'U', op.a, -1});
            break;
        default:
            break;
        }
    }
};

using Image = std::map<std::string, std::string>;

std::string join_chunks(const std::vector<std::string>& c, size_t k)
{
    std::string s;
    for (size_t i = 0; i < k && i < c.size(); i++) s += c[i];
    return s;
}

std::string garble(std::string s)
{
    for (size_t i = s.size() > 7 ? 7 : 0; i < s.size(); i++) s[i] = static_cast<char>(s[i] ^ 0x5a);
    return s;
}

bool is_table(const std::string& n)
{
    return n.size() > 4 && n.compare(n.size() - 4, 4, ".ldb") == 0;
}

std::vector<std::string> variants(const std::string& name, const Inode& x)
{
    std::vector<std::string> v;
    size_t n = x.chunks.size();
    if (is_table(name)) {
        std::set<size_t> ks{x.dur, n, (x.dur + n) / 2};
        for (size_t k : ks) v.push_back(join_chunks(x.chunks, k));
        return v;
    }
    for (size_t k = x.dur; k <= n; k++) {
        std::string base = join_chunks(x.chunks, k);
        v.push_back(base);
        if (k < n) {
            const std::string& nx = x.chunks[k];
            if (nx.size() > 1) v.push_back(base + nx.substr(0, nx.size() / 2));
            if (g_cfg.garbage) v.push_back(base + garble(nx));
        }
    }
    return v;
}

void product(const std::vector<std::pair<std::string, std::vector<std::string>>>& opts, size_t i, Image& cur,
             const std::function<void(const Image&)>& f)
{
    if (i == opts.size()) {
        f(cur);
        return;
    }
    for (const std::string& c : opts[i].second) {
        cur[opts[i].first] = c;
        product(opts, i + 1, cur, f);
    }
}

void images_of_durable(const Fs& s, const std::function<void(const Image&)>& f)
{
    std::map<int, std::vector<std::string>> byino;
    for (const auto& [name, ino] : s.ddir) byino[ino].push_back(name);
    std::vector<std::pair<std::string, std::vector<std::string>>> opts;
    std::map<std::string, int> alias;
    for (const auto& [ino, names] : byino) {
        opts.push_back({names[0], variants(names[0], s.in[ino])});
        for (size_t i = 1; i < names.size(); i++) alias[names[i]] = ino;
    }
    Image cur;
    product(opts, 0, cur, [&](const Image& im) {
        Image full = im;
        for (const auto& [n, ino] : alias) full[n] = full[byino[ino][0]];
        f(full);
    });
}

void images_for(const Fs& s, const std::function<void(const Image&)>& f)
{
    if (g_cfg.data == "ordered") {
        for (size_t j = 0; j <= s.pend.size(); j++) {
            Fs t = s;
            for (size_t i = 0; i < j; i++) t.apply_p(s.pend[i]);
            Image im;
            for (const auto& [name, ino] : t.ddir) im[name] = join_chunks(t.in[ino].chunks, t.in[ino].dur);
            f(im);
            if (j < s.pend.size() && s.pend[j].t == 'A') {
                int ino = s.pend[j].ino;
                const std::string& nx = t.in[ino].chunks[t.in[ino].dur];
                for (const auto& [name, i2] : t.ddir) {
                    if (i2 != ino || is_table(name)) continue;
                    Image a = im;
                    if (nx.size() > 1) {
                        a[name] = im[name] + nx.substr(0, nx.size() / 2);
                        f(a);
                    }
                    if (g_cfg.garbage) {
                        a[name] = im[name] + garble(nx);
                        f(a);
                    }
                }
            }
        }
        return;
    }
    if (g_cfg.dir == "journal") {
        for (size_t j = 0; j <= s.pend.size(); j++) {
            Fs t = s;
            for (size_t i = 0; i < j; i++) t.apply_p(s.pend[i]);
            images_of_durable(t, f);
        }
        return;
    }
    std::map<std::string, std::vector<POp>> byname;
    for (const POp& o : s.pend) byname[o.name].push_back(o);
    std::vector<std::pair<std::string, size_t>> names;
    for (const auto& [n, ops] : byname) names.push_back({n, ops.size()});
    std::vector<size_t> c(names.size(), 0);
    while (true) {
        Fs t = s;
        for (size_t i = 0; i < names.size(); i++) {
            for (size_t k = 0; k < c[i]; k++) t.apply_p(byname[names[i].first][k]);
        }
        images_of_durable(t, f);
        size_t i = 0;
        while (i < names.size() && ++c[i] > names[i].second) c[i++] = 0;
        if (i == names.size()) break;
    }
}

std::string batch_key(int b, int p)
{
    return "b" + std::to_string(b) + "." + std::to_string(p);
}

size_t batch_bytes()
{
    return g_cfg.memcap == 1 ? 70 * 1024 : 40 * 1024;
}

void fill_batch(int b, leveldb::WriteBatch* wb)
{
    size_t total = batch_bytes();
    auto kind = g_kind.find(b);
    if (kind != g_kind.end()) {
        if (kind->second == 'P') wb->Put("B", "old");
        if (kind->second == 'M') {
            wb->Delete("B");
            wb->Put("H", "new,old");
        }
        wb->Put(batch_key(b, 1), std::string(total, static_cast<char>('a' + b)));
        if (kind->second == 'F') {
            wb->Delete("H");
            wb->Put("B", "new");
        }
        return;
    }
    if (g_cfg.big.count(b)) {
        wb->Put(batch_key(b, 1), std::string(total / 2, static_cast<char>('a' + b)));
        wb->Put(batch_key(b, 2), std::string(total / 2, static_cast<char>('A' + b)));
    } else {
        wb->Put(batch_key(b, 1), std::string(total, static_cast<char>('a' + b)));
    }
    wb->Put("z", std::to_string(b));
}

class NullLogger : public leveldb::Logger {
public:
    void Logv(const char*, va_list) override {}
};

struct CoreOpts {
    leveldb::Options o;
    NullLogger log;
    explicit CoreOpts(leveldb::Env* env)
    {
        size_t cache = 256 * 1024;
        o.block_cache = leveldb::NewLRUCache(cache / 2);
        o.write_buffer_size = cache / 4;
        o.filter_policy = leveldb::NewBloomFilterPolicy(10);
        o.compression = leveldb::kNoCompression;
        o.info_log = &log;
        o.paranoid_checks = true;
        o.create_if_missing = true;
        o.max_file_size = 32 << 20;
        o.env = env;
    }
    ~CoreOpts()
    {
        delete o.block_cache;
        delete o.filter_policy;
    }
};

class QueueEnv : public leveldb::EnvWrapper {
public:
    QueueEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
    void Schedule(void (*f)(void*), void* a) override
    {
        std::lock_guard<std::mutex> l(mu);
        q.push_back({f, a});
    }
    bool run_one()
    {
        std::pair<void (*)(void*), void*> w;
        {
            std::lock_guard<std::mutex> l(mu);
            if (q.empty()) return false;
            w = q.front();
            q.pop_front();
        }
        w.first(w.second);
        return true;
    }
    void drain()
    {
        while (run_one()) {
        }
    }
    std::mutex mu;
    std::deque<std::pair<void (*)(void*), void*>> q;
};

QueueEnv* g_qenv = nullptr;

[[noreturn]] void die_msg(const std::string& m)
{
    std::fprintf(stderr, "harness: %s\n", m.c_str());
    std::fflush(stderr);
    std::_Exit(3);
}

template <class F>
void with_deadline(const char* what, F f)
{
    std::atomic<bool> done{false};
    std::thread w([&] {
        auto t0 = std::chrono::steady_clock::now();
        while (!done) {
            std::this_thread::sleep_for(std::chrono::milliseconds(10));
            if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(20)) die_msg(std::string("hang in ") + what);
        }
    });
    f();
    done = true;
    w.join();
}

void mark_op()
{
    std::lock_guard<std::mutex> l(g_mu);
    g_ops.push_back(Op{'M', "", "", -1, ""});
}

void start_recording(const std::string& root, const std::vector<Inode>& inodes, const std::map<std::string, int>& ns)
{
    std::lock_guard<std::mutex> l(g_mu);
    g_root = root;
    g_ops.clear();
    g_fds.clear();
    g_base_inodes = inodes;
    g_base_ns = ns;
    g_ns = ns;
    g_next_ino = static_cast<int>(inodes.size());
    g_rec = true;
}

void stop_recording()
{
    std::lock_guard<std::mutex> l(g_mu);
    g_rec = false;
    g_fds.clear();
}

leveldb::Status write_b(leveldb::DB* db, int b)
{
    leveldb::WriteBatch wb;
    fill_batch(b, &wb);
    leveldb::WriteOptions wo;
    wo.sync = g_cfg.sync.count(b) > 0;
    return db->Write(wo, &wb);
}

std::vector<int> parse_nums(const std::string& s)
{
    std::vector<int> r;
    if (s.empty()) return r;
    std::stringstream ss(s);
    std::string t;
    while (std::getline(ss, t, ',')) {
        if (!t.empty()) r.push_back(std::stoi(t));
    }
    return r;
}

void run_item(leveldb::DB* db, const std::string& it)
{
    if (it[0] == 'w' || std::strchr("PMEF", it[0])) {
        int b = std::stoi(it.substr(1));
        with_deadline("write", [&] {
            if (!write_b(db, b).ok()) die_msg("write failed");
        });
    } else if (it[0] == 'g') {
        std::vector<int> bs = parse_nums(it.substr(1));
        if (bs.size() != 3) die_msg("g needs three batches");
        with_deadline("group", [&] {
            {
                std::lock_guard<std::mutex> gl(g_gate_mu);
                g_gate_armed = true;
                g_gate_open = false;
                g_gate_blocked = false;
            }
            std::thread t0([&] { write_b(db, bs[0]); });
            while (!g_gate_blocked) std::this_thread::sleep_for(std::chrono::milliseconds(1));
            std::thread t1([&] { write_b(db, bs[1]); });
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
            std::thread t2([&] {
                g_nogroup_tid = tid_now();
                write_b(db, bs[2]);
            });
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
            {
                std::lock_guard<std::mutex> gl(g_gate_mu);
                g_gate_open = true;
            }
            g_gate_cv.notify_all();
            t0.join();
            t1.join();
            t2.join();
            g_nogroup_tid = 0;
        });
        if (g_nogroup) die_msg("group commit did not form");
    } else if (it == "bg") {
        with_deadline("bg", [&] { g_qenv->drain(); });
    } else if (it == "c") {
        with_deadline("compact", [&] {
            std::atomic<bool> fin{false};
            std::thread t([&] {
                db->CompactRange(nullptr, nullptr);
                fin = true;
            });
            while (!fin) {
                if (!g_qenv->run_one()) std::this_thread::sleep_for(std::chrono::milliseconds(1));
            }
            t.join();
            g_qenv->drain();
        });
    } else {
        die_msg("unknown item " + it);
    }
    mark_op();
}

void materialise(const std::string& dir, const Image& im)
{
    std::filesystem::remove_all(dir);
    std::filesystem::create_directories(dir);
    for (const auto& [n, c] : im) {
        std::ofstream f(dir + "/" + n, std::ios::binary);
        f.write(c.data(), static_cast<std::streamsize>(c.size()));
    }
}

std::vector<std::string> split_bar(const std::string& t)
{
    std::vector<std::string> f;
    size_t p = 0;
    while (true) {
        size_t q = t.find('|', p);
        f.push_back(t.substr(p, q == std::string::npos ? std::string::npos : q - p));
        if (q == std::string::npos) break;
        p = q + 1;
    }
    return f;
}

std::string fail_class(const std::string& st)
{
    auto has = [&](const char* x) { return st.find(x) != std::string::npos; };
    if (has("CURRENT points to a non-existent file")) return "current points to a non-existent file";
    if (has("missing files")) return "missing files";
    if (has(".log")) return "log corrupt (paranoid_checks)";
    if (has("MANIFEST-") || has("no meta-") || has("no last-sequence-number") || has("VersionEdit")) {
        return "manifest corrupt or incomplete";
    }
    if (has(".ldb") || has("sstable") || has("bad block")) return "table unreadable";
    return "other " + st;
}

std::string norm_outcome(const std::string& t)
{
    std::vector<std::string> f = split_bar(t);
    if (f.size() < 3) return t;
    std::string head = f[0] + "|" + f[1] + "|" + f[2];
    if (f[2] == "F") {
        size_t cut = t.rfind('|');
        std::string st = cut > head.size() ? t.substr(head.size() + 1, cut - head.size() - 1) : "";
        return head + "|" + fail_class(st) + "|" + t.substr(cut + 1);
    }
    if (f[2] != "T") return head;
    std::vector<std::string> items;
    if (f.size() > 3) {
        std::stringstream ss(f[3]);
        std::string tok;
        while (ss >> tok) items.push_back(tok);
    }
    std::sort(items.begin(), items.end());
    std::string res = head + "|";
    for (size_t i = 0; i < items.size(); ++i) {
        if (i) res += " ";
        res += items[i];
    }
    return res + "|" + (f.size() > 4 ? f[4] : "") + "|" + (f.size() > 5 ? f[5] : "") + "|" + (f.size() > 6 ? f[6] : "") + "|" +
           (f.size() > 7 ? f[7] : "");
}

std::string heads_kind(bool has_b, const std::string& b, bool has_h, const std::string& h)
{
    if (!has_b && !has_h) return "";
    if (has_b && !has_h && b == "old") return "P";
    if (!has_b && has_h && h == "new,old") return "M";
    if (has_b && !has_h && b == "new") return "F";
    return "X" + std::string(has_b ? "B=" + b : "") + std::string(has_h ? "H=" + h : "");
}

std::string join_nums(const std::set<uint64_t>& xs)
{
    std::string r;
    for (uint64_t x : xs) r += (r.empty() ? "" : " ") + std::to_string(x);
    return r;
}

std::string live_files(const std::string& dir)
{
    std::set<uint64_t> logs, mans;
    for (const auto& e : std::filesystem::directory_iterator(dir)) {
        std::string n = e.path().filename().string();
        if (n.size() > 4 && n.compare(n.size() - 4, 4, ".log") == 0 &&
            n.find_first_not_of("0123456789") == n.size() - 4) {
            logs.insert(std::stoull(n.substr(0, n.size() - 4)));
        } else if (n.size() > 9 && n.compare(0, 9, "MANIFEST-") == 0 &&
                   n.find_first_not_of("0123456789", 9) == std::string::npos) {
            mans.insert(std::stoull(n.substr(9)));
        }
    }
    return join_nums(logs) + "|" + join_nums(mans);
}

std::string db_outcome(const std::string& dir, leveldb::DB* db);

std::string outcome_for_dir(const std::string& dir)
{
    CoreOpts co(leveldb::Env::Default());
    leveldb::DB* db = nullptr;
    g_fault_fired = false;
    g_fault_fd = -1;
    g_fault_armed = LDB_MANFAULT != 0 && g_cfg.cal != "nofault";
    leveldb::Status s = leveldb::DB::Open(co.o, dir, &db);
    g_fault_armed = false;
    std::string ioe = "0";
    if (!s.ok() && s.IsIOError() && g_fault_fired) {
        ioe = "1";
        s = leveldb::DB::Open(co.o, dir, &db);
    }
    if (!s.ok()) return "F|" + s.ToString() + "|" + ioe;
    return db_outcome(dir, db) + "|" + ioe;
}

std::string db_outcome(const std::string& dir, leveldb::DB* db)
{
    std::string files = live_files(dir);
    std::set<std::string> items;
    std::string res, z, best, heads;
    bool has_best = false, has_heads = false;
    int top = 0;
    {
        leveldb::ReadOptions ro;
        ro.verify_checksums = true;
        ro.fill_cache = false;
        std::unique_ptr<leveldb::Iterator> it(db->NewIterator(ro));
        for (it->SeekToFirst(); it->Valid(); it->Next()) {
            std::string k = it->key().ToString();
            if (k == "z") {
                z = it->value().ToString();
                continue;
            }
            if (k == "B" || k == "H") {
                (k == "B" ? best : heads) = it->value().ToString();
                (k == "B" ? has_best : has_heads) = true;
                continue;
            }
            items.insert(k);
            top = std::max(top, std::stoi(k.substr(1, k.find('.') - 1)));
        }
        if (!it->status().ok()) res = "F|read " + it->status().ToString();
    }
    delete db;
    if (!res.empty()) return res;
    std::string v;
    for (const std::string& k : items) v += (v.empty() ? "" : " ") + k.substr(1);
    if (g_kind.empty() && z != (top ? std::to_string(top) : std::string())) return "Z|z=" + z;
    return "T|" + v + "|" + heads_kind(has_best, best, has_heads, heads) + "|" + files;
}

uint64_t hash_image(const Image& im)
{
    uint64_t h = 1469598103934665603ULL;
    auto mix = [&](const std::string& s) {
        for (unsigned char c : s) {
            h ^= c;
            h *= 1099511628211ULL;
        }
        h ^= 0xff;
        h *= 1099511628211ULL;
    };
    for (const auto& [n, c] : im) {
        mix(n);
        mix(c);
    }
    return h;
}

struct Rec {
    std::vector<Op> ops;
    std::vector<Inode> base_in;
    std::map<std::string, int> base_ns;
};

Rec take_recording()
{
    std::lock_guard<std::mutex> l(g_mu);
    return Rec{g_ops, g_base_inodes, g_base_ns};
}

Fs base_fs(const Rec& r)
{
    Fs s;
    s.in = r.base_in;
    for (Inode& x : s.in) x.dur = x.chunks.size();
    s.vdir = r.base_ns;
    s.ddir = r.base_ns;
    return s;
}

void cleanup_work()
{
    delete g_qenv;
    g_qenv = nullptr;
    tlac_common::cleanup_pid_tmp();
}

void ensure_work_dir()
{
    g_cfg.work = tlac_common::global_tmp().ensure("leveldb_tlac");
}

void init_cfg()
{
    g_cfg = Cfg{};
    g_cfg.cal = tlac_common::env_str("LEVELDB_LINK_CAL", "none");
    if (std::string b = tlac_common::env_str("LEVELDB_LINK_BUDGET"); !b.empty()) {
        g_cfg.budget = std::stod(b);
    }
    if (LDB_MANFAULT && g_cfg.depth != 1) die_msg("manifest fault rows need MaxCrash = 1");
    for (int b : parse_nums(LDB_SYNC)) g_cfg.sync.insert(b);
    for (int b : parse_nums(LDB_BIG)) g_cfg.big.insert(b);
    g_kind.clear();
    g_flush.clear();
    std::stringstream ss(LDB_SCRIPT);
    std::string t;
    while (ss >> t) {
        g_cfg.script.push_back(t);
        if (std::strchr("PMEF", t[0])) {
            int b = std::stoi(t.substr(1));
            g_kind[b] = t[0];
            if (t[0] != 'P') g_flush.insert(b);
        }
    }
}

int g_out_var = -1;
bool g_initialized = false;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    std::atexit(cleanup_work);
    init_cfg();
    tlac_common::init_model();
    g_out_var = tlac_common::var_index("out");
}

void record_model_out(std::set<std::string>& outs)
{
    tlac_v v = tlac_common::cur_var(g_out_var);
    if (tlac_v_len(v) != 8) return;
    int64_t c = tlac_common::fcn_int_at(v, 1);
    if (c == 0) return;
    int64_t dn = tlac_common::fcn_int_at(v, 2);
    std::string tag = tlac_common::fcn_str_at(v, 5);
    if (!tlac_common::fcn_bool_at(v, 3)) {
        outs.insert(std::to_string(c) + "|" + std::to_string(dn) + "|F|" + tag + "|" +
                    std::to_string(tlac_common::fcn_int_at(v, 8)));
        return;
    }
    tlac_v vitems = tlac_common::fcn_get_int(v, 4);
    size_t n = tlac_v_len(vitems);
    std::vector<std::string> items;
    items.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        tlac_v pair = tlac_v_set_elem(vitems, i);
        items.push_back(std::to_string(tlac_common::fcn_int_at(pair, 1)) + "." +
                        std::to_string(tlac_common::fcn_int_at(pair, 2)));
    }
    std::sort(items.begin(), items.end());
    std::string s = std::to_string(c) + "|" + std::to_string(dn) + "|T|";
    for (size_t i = 0; i < items.size(); ++i) {
        if (i) s += " ";
        s += items[i];
    }
    std::set<int64_t> logs = tlac_common::to_int_set(tlac_common::fcn_get_int(v, 6));
    std::set<int64_t> mans = tlac_common::to_int_set(tlac_common::fcn_get_int(v, 7));
    std::set<uint64_t> lu(logs.begin(), logs.end()), mu(mans.begin(), mans.end());
    outs.insert(s + "|" + tag + "|" + join_nums(lu) + "|" + join_nums(mu) + "|" +
                std::to_string(tlac_common::fcn_int_at(v, 8)));
}

struct BfsCtx {
    std::set<std::string> model_outs;
    size_t compared_states = 0;
};

int bfs_reset_cb(void* ud, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    c->compared_states++;
    record_model_out(c->model_outs);
    return TLAC_BFS_CB_OK;
}

int bfs_step_cb(void* ud, const char*, size_t, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    c->compared_states++;
    record_model_out(c->model_outs);
    return TLAC_BFS_CB_OK;
}

size_t bfs_save_cb(void* raw, void** buf)
{
    auto* c = static_cast<BfsCtx*>(raw);
    std::string payload = std::to_string(c->compared_states) + "\n";
    for (const auto& s : c->model_outs) {
        payload += s;
        payload += "\n";
    }
    void* mem = std::malloc(payload.size());
    if (!mem) std::abort();
    std::memcpy(mem, payload.data(), payload.size());
    *buf = mem;
    return payload.size();
}

int bfs_merge_cb(void* raw, const void* buf, size_t len)
{
    auto* c = static_cast<BfsCtx*>(raw);
    std::string payload(static_cast<const char*>(buf), len);
    std::istringstream iss(payload);
    std::string line;
    if (!std::getline(iss, line)) return 1;
    c->compared_states += static_cast<size_t>(std::strtoull(line.c_str(), nullptr, 10));
    while (std::getline(iss, line)) {
        if (!line.empty()) c->model_outs.insert(line);
    }
    return 0;
}

Rec record_script_run()
{
    ensure_work_dir();
    if (!g_qenv) g_qenv = new QueueEnv();
    std::string root = g_cfg.work + "/db";
    std::filesystem::remove_all(g_cfg.work);
    std::filesystem::create_directories(root);
    start_recording(root, {}, {});
    {
        CoreOpts co(g_qenv);
        leveldb::DB* db = nullptr;
        leveldb::Status s;
        with_deadline("open", [&] { s = leveldb::DB::Open(co.o, root, &db); });
        if (!s.ok()) die_msg("initial open: " + s.ToString());
        for (const std::string& it : g_cfg.script) run_item(db, it);
        stop_recording();
        g_qenv->drain();
        delete db;
        g_qenv->drain();
    }
    return take_recording();
}

bool collect_real_outcomes(const std::set<std::string>& allowed, bool stop_on_disallowed, std::set<std::string>& real_outs)
{
    auto t0 = std::chrono::steady_clock::now();
    bool capped = false;
    bool stopped = false;
    long mism = 0;

    auto over_budget = [&]() -> bool {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el > g_cfg.budget) capped = true;
        return capped || stopped;
    };

    auto note = [&](const std::string& tuple) {
        std::string key = norm_outcome(tuple);
        auto [it, inserted] = real_outs.insert(key);
        if (inserted && stop_on_disallowed && !allowed.count(key) && ++mism >= g_cfg.stop) {
            stopped = true;
        }
    };

    Rec r = record_script_run();
    std::map<uint64_t, std::string> cache1, cache2;
    std::set<uint64_t> reopened;

    auto reopen = [&](const Image& im, int dn) {
        std::string dir = g_cfg.work + "/r2";
        materialise(dir, im);
        std::vector<Inode> inodes;
        std::map<std::string, int> ns;
        for (const auto& [n, c] : im) {
            Inode x;
            if (!c.empty()) x.chunks.push_back(c);
            x.dur = x.chunks.size();
            ns[n] = static_cast<int>(inodes.size());
            inodes.push_back(x);
        }
        start_recording(dir, inodes, ns);
        leveldb::DB* db = nullptr;
        leveldb::Status s;
        {
            CoreOpts co(g_qenv);
            with_deadline("reopen", [&] { s = leveldb::DB::Open(co.o, dir, &db); });
            stop_recording();
            if (db) {
                g_qenv->drain();
                delete db;
            }
            g_qenv->drain();
        }
        Rec r2 = take_recording();
        Fs st2 = base_fs(r2);
        for (size_t p = 0; p <= r2.ops.size() && !over_budget(); p++) {
            if (p > 0) st2.apply(r2.ops[p - 1]);
            images_for(st2, [&](const Image& im2) {
                if (over_budget()) return;
                uint64_t h = hash_image(im2);
                auto it = cache2.find(h);
                std::string oc;
                if (it != cache2.end()) {
                    oc = it->second;
                } else {
                    std::string d3 = g_cfg.work + "/c2";
                    materialise(d3, im2);
                    oc = outcome_for_dir(d3);
                    cache2[h] = oc;
                }
                note("2|" + std::to_string(dn) + "|" + oc);
            });
        }
    };

    Fs st = base_fs(r);
    int dn = 0;
    for (size_t p = 0; p <= r.ops.size() && !over_budget(); p++) {
        if (p > 0) {
            st.apply(r.ops[p - 1]);
            if (r.ops[p - 1].t == 'M') dn++;
        }
        images_for(st, [&](const Image& im) {
            if (over_budget()) return;
            uint64_t h = hash_image(im);
            auto it = cache1.find(h);
            std::string oc;
            if (it != cache1.end()) {
                oc = it->second;
            } else {
                std::string d = g_cfg.work + "/c1";
                materialise(d, im);
                oc = outcome_for_dir(d);
                cache1[h] = oc;
            }
            note("1|" + std::to_string(dn) + "|" + oc);
            if (g_cfg.depth >= 2 && !reopened.count(h * 31 + dn)) {
                reopened.insert(h * 31 + dn);
                reopen(im, dn);
            }
        });
    }
    return capped;
}

int run_bfs_mode()
{
    tlac_bfs_opts opts{};
    tlac_common::parse_bfs_opts_from_env(opts);
    opts.save = bfs_save_cb;
    opts.merge = bfs_merge_cb;

    BfsCtx ctx{};
    auto t0 = std::chrono::steady_clock::now();
    tlac_bfs_stats st{};
    int rc = tlac_bfs_replay(&opts, bfs_reset_cb, bfs_step_cb, &ctx, &st);

    std::set<std::string> real_outs;
    bool stop_early = (g_cfg.cal != "none");
    bool capped = false;
    if (rc == TLAC_OK) {
        capped = collect_real_outcomes(ctx.model_outs, stop_early, real_outs);
    }

    size_t r_minus_m = 0;
    size_t m_minus_r = 0;
    for (const auto& s : real_outs) {
        if (!ctx.model_outs.count(s)) {
            if (r_minus_m < 5) std::fprintf(stderr, "R\\M: %s\n", s.c_str());
            r_minus_m++;
        }
    }
    for (const auto& s : ctx.model_outs) {
        if (!real_outs.count(s)) {
            if (m_minus_r < 5) std::fprintf(stderr, "M\\R: %s\n", s.c_str());
            m_minus_r++;
        }
    }
    size_t mismatches = r_minus_m + m_minus_r;
    if (capped) {
        std::fprintf(stderr, "leveldb link capped: budget=%.1fs exceeded (real=%zu model=%zu)\n",
                     g_cfg.budget, real_outs.size(), ctx.model_outs.size());
        st.truncated = 1;
        mismatches++;
    }
    cleanup_work();

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    return tlac_common::print_bfs_summary(st, real_outs.size(), mismatches, rc, secs);
}

std::set<std::string> g_fuzz_model_outs;
std::vector<std::pair<int, Image>> g_fuzz_images;
bool g_fuzz_ready = false;

void ensure_fuzz_ready()
{
    if (g_fuzz_ready) return;
    g_fuzz_ready = true;
    tlac_bfs_opts opts{};
    opts.cover_all_edges = TLAC_BFS_MIN_EDGE_COVER;
    opts.save = bfs_save_cb;
    opts.merge = bfs_merge_cb;
    BfsCtx ctx{};
    tlac_bfs_stats st{};
    if (tlac_bfs_replay(&opts, bfs_reset_cb, bfs_step_cb, &ctx, &st) != TLAC_OK) std::abort();
    g_fuzz_model_outs = std::move(ctx.model_outs);

    Rec r = record_script_run();
    Fs fs_st = base_fs(r);
    int dn = 0;
    std::set<uint64_t> seen;
    for (size_t p = 0; p <= r.ops.size(); p++) {
        if (p > 0) {
            fs_st.apply(r.ops[p - 1]);
            if (r.ops[p - 1].t == 'M') dn++;
        }
        images_for(fs_st, [&](const Image& im) {
            uint64_t key = hash_image(im) ^ (static_cast<uint64_t>(dn) * 1099511628211ULL);
            if (seen.insert(key).second) {
                g_fuzz_images.emplace_back(dn, im);
            }
        });
    }
    if (g_fuzz_images.empty()) std::abort();
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    ensure_fuzz_ready();
    if (size == 0) return 0;
    tlac_common::run_fuzz_trace(
        data, size, 16, false,
        [](size_t) {},
        [](const char*, size_t) { return true; });

    uint64_t pick = 0;
    for (size_t i = 0; i < 4 && i < size; ++i) {
        pick = (pick << 8) | data[i];
    }
    const auto& [dn, im] = g_fuzz_images[pick % g_fuzz_images.size()];
    std::string d = g_cfg.work + "/fuzz_c1";
    materialise(d, im);
    std::string oc = norm_outcome("1|" + std::to_string(dn) + "|" + outcome_for_dir(d));
    if (!g_fuzz_model_outs.count(oc)) {
        tlac_common::mismatch(true, "fuzz mismatch: real outcome %s not in model", oc.c_str());
    }
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
