#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
struct Rule { int dst, a, b, gv, gb; };
struct Ax3 { int a, b, c; };
struct Ont {
    int n, m, k, skipped;
    std::vector<int> classify;
    std::vector<Rule> rules;
    std::vector<std::pair<int,int>> nf1, incl;
    std::vector<Ax3> nf2, nf3, nf4, chains;
    int roles;
};
inline Ont load(const char* path) {
    FILE* f = fopen(path, "r");
    if (!f) { perror(path); exit(1); }
    auto rd = [&]() { int x; if (fscanf(f, "%d", &x) != 1) { fprintf(stderr, "bad input\n"); exit(1); } return x; };
    Ont o; o.n = rd(); o.m = rd(); o.k = rd(); int nr = rd(); o.skipped = rd();
    o.classify.resize(o.k); for (int& x : o.classify) x = rd();
    o.rules.resize(nr); for (auto& r : o.rules) { r.dst = rd(); r.a = rd(); r.b = rd(); r.gv = rd(); r.gb = rd(); }
    int c1 = rd(), c2 = rd(), c3 = rd(), c4 = rd(), ci = rd(), cc = rd(); o.roles = rd();
    auto two = [&](auto& v, int c) { v.resize(c); for (auto& p : v) { p.first = rd(); p.second = rd(); } };
    auto three = [&](auto& v, int c) { v.resize(c); for (auto& p : v) { p.a = rd(); p.b = rd(); p.c = rd(); } };
    two(o.nf1, c1); three(o.nf2, c2); three(o.nf3, c3); three(o.nf4, c4); two(o.incl, ci); three(o.chains, cc);
    fclose(f);
    return o;
}
inline double now() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
inline uint64_t mix(uint64_t x, uint64_t a) {
    uint64_t z = x * 0x9E3779B97F4A7C15ull + a; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull; return z ^ (z >> 27);
}
// count and order-independent hash of {(x, a) : a in S(x)}, from the bit columns
inline void report(const char* who, double secs, const Ont& o, const uint64_t* v, size_t W, int rounds) {
    unsigned long long count = 0, h = 0;
    for (int a = 0; a < o.n; a++)
        for (size_t w = 0; w < W; w++)
            for (uint64_t bits = v[a * W + w]; bits; bits &= bits - 1) {
                int x = w * 64 + __builtin_ctzll(bits); count++; h += mix(x, a);
            }
    printf("%s\tseconds=%.6f\trounds=%d\tpairs=%llu\thash=%016llx\n", who, secs, rounds, count, h);
}
inline void init(const Ont& o, std::vector<uint64_t>& v, size_t W) {
    for (int a = 0; a < o.n; a++) v[a * W + a / 64] |= 1ull << (a % 64);
    for (int x = 0; x < o.n; x++) v[x / 64] |= 1ull << (x % 64);   // col[top]
}
