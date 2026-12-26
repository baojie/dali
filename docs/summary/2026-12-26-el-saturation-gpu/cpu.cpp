#include <deque>
#include <unordered_map>
#include <unordered_set>
#include "common.h"
// bit vectors, one thread, a rule runs only if an input changed since it last ran
static void bitset_run(const Ont& o) {
    double t0 = now();
    size_t W = (o.n + 63) / 64, V = o.n + o.m;
    std::vector<uint64_t> v(V * W);
    init(o, v, W);
    std::vector<int> changed(V, 1);
    int round = 1;
    for (;; round++) {
        bool any = false;
        for (const Rule& r : o.rules) {
            if (changed[r.a] < round - 1 && (r.b < 0 || changed[r.b] < round - 1) && (r.gv < 0 || changed[r.gv] < round - 1)) continue;
            if (r.gv >= 0 && !(v[r.gv * W + r.gb / 64] >> (r.gb % 64) & 1)) continue;
            uint64_t diff = 0;
            uint64_t* d = &v[r.dst * W];
            const uint64_t* a = &v[r.a * W];
            if (r.b < 0) for (size_t w = 0; w < W; w++) { diff |= a[w] & ~d[w]; d[w] |= a[w]; }
            else { const uint64_t* b = &v[r.b * W]; for (size_t w = 0; w < W; w++) { uint64_t s = a[w] & b[w]; diff |= s & ~d[w]; d[w] |= s; } }
            if (diff) { changed[r.dst] = round; any = true; }
        }
        if (!any) break;
    }
    report("cpu-bitset", now() - t0, o, v.data(), W, round);
}
// ELK-style: a queue of new facts over hash sets
static void sparse_run(const Ont& o) {
    double t0 = now();
    int n = o.n, R = o.roles;
    std::vector<std::vector<int>> by1(n), role_up(R);
    std::vector<std::vector<std::pair<int,int>>> by2(n), by3(n);
    std::vector<std::unordered_map<int, std::vector<int>>> by4(n);   // filler name -> role -> conclusions
    for (auto& p : o.nf1) by1[p.first].push_back(p.second);
    for (auto& p : o.nf2) { by2[p.a].push_back({p.b, p.c}); by2[p.b].push_back({p.a, p.c}); }
    for (auto& p : o.nf3) by3[p.a].push_back({p.b, p.c});
    for (auto& p : o.nf4) by4[p.b][p.a].push_back(p.c);
    for (auto& p : o.incl) role_up[p.first].push_back(p.second);
    std::vector<std::unordered_set<int>> S(n);
    std::vector<std::unordered_map<int, std::unordered_set<int>>> succ(n), pred(n);   // role -> contexts
    std::deque<std::pair<int,int>> subq;
    std::deque<Ax3> edgeq;
    auto add = [&](int x, int a) { if (S[x].insert(a).second) subq.push_back({x, a}); };
    auto edge = [&](int x, int r, int y) { if (succ[x][r].insert(y).second) { pred[y][r].insert(x); edgeq.push_back({x, r, y}); } };
    for (int x = 0; x < n; x++) { add(x, x); add(x, 0); }
    while (!subq.empty() || !edgeq.empty()) {
        if (!subq.empty()) {
            auto [x, a] = subq.front(); subq.pop_front();
            for (int b : by1[a]) add(x, b);
            for (auto& [b, c] : by2[a]) if (S[x].count(b)) add(x, c);
            for (auto& [r, b] : by3[a]) edge(x, r, b);
            if (!by4[a].empty())
                for (auto& [r, cs] : by4[a]) { auto it = pred[x].find(r); if (it != pred[x].end()) for (int y : it->second) for (int c : cs) add(y, c); }
            if (a == 1) for (auto& [r, ys] : pred[x]) for (int y : ys) add(y, 1);
        } else {
            auto [x, r, y] = edgeq.front(); edgeq.pop_front();
            if (S[y].count(1)) add(x, 1);
            std::vector<int> sy(S[y].begin(), S[y].end());   // add may grow S[x] = S[y]
            for (int a : sy) { auto it = by4[a].find(r); if (it != by4[a].end()) for (int c : it->second) add(x, c); }
            for (int s : role_up[r]) edge(x, s, y);
            for (auto& ch : o.chains) {
                if (ch.a == r) { auto it = succ[y].find(ch.b); if (it != succ[y].end()) { std::vector<int> z(it->second.begin(), it->second.end()); for (int w : z) edge(x, ch.c, w); } }
                if (ch.b == r) { auto it = pred[x].find(ch.a); if (it != pred[x].end()) { std::vector<int> z(it->second.begin(), it->second.end()); for (int w : z) edge(w, ch.c, y); } }
            }
        }
    }
    double secs = now() - t0;
    unsigned long long count = 0, h = 0;
    for (int x = 0; x < n; x++) for (int a : S[x]) { count++; h += mix(x, a); }
    if (const char* dump = getenv("DUMP")) {
        FILE* f = fopen(dump, "w");
        std::vector<char> named(n, 0); for (int c : o.classify) named[c] = 1;
        for (int x : o.classify) if (!S[x].count(1)) for (int a : S[x]) if (a != x && named[a]) fprintf(f, "%d %d\n", x, a);
        for (int x : o.classify) if (S[x].count(1)) fprintf(f, "unsat %d\n", x);
        fclose(f);
    }
    printf("cpu-sparse\tseconds=%.6f\trounds=0\tpairs=%llu\thash=%016llx\n", secs, count, h);
}
int main(int argc, char** argv) {
    Ont o = load(argv[1]);
    sparse_run(o);
    double gb = double(o.n + o.m) * ((o.n + 63) / 64) * 8 / 1e9;
    if (gb <= 16) bitset_run(o); else printf("cpu-bitset\tskipped: %.1f GB\n", gb);
}
