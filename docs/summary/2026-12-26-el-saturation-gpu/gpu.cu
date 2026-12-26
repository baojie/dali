#include "common.h"
#define CK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { fprintf(stderr, "%s: %s\n", #x, cudaGetErrorString(e)); exit(1); } } while (0)
typedef unsigned long long u64;
// one thread per rule; atomic OR only where there are new bits
__global__ void step(const Rule* rules, int nr, u64* v, size_t W, int* changed, int round, int* any) {
    for (int i = blockIdx.x * blockDim.x + threadIdx.x; i < nr; i += gridDim.x * blockDim.x) {
        Rule r = rules[i];
        if (changed[r.a] < round - 1 && (r.b < 0 || changed[r.b] < round - 1) && (r.gv < 0 || changed[r.gv] < round - 1)) continue;
        if (r.gv >= 0 && !(v[r.gv * W + r.gb / 64] >> (r.gb % 64) & 1)) continue;
        u64 *d = v + r.dst * W, *a = v + r.a * W, *b = r.b < 0 ? nullptr : v + r.b * W;
        bool diff = false;
        for (size_t w = 0; w < W; w++) {
            u64 s = b ? a[w] & b[w] : a[w];
            if (s & ~d[w]) { atomicOr(d + w, s); diff = true; }
        }
        if (diff) { changed[r.dst] = round; *any = 1; }
    }
}
int main(int argc, char** argv) {
    Ont o = load(argv[1]);
    double t0 = now();
    int dev; CK(cudaGetDevice(&dev));              // context creation
    CK(cudaDeviceSynchronize());
    double t1 = now();
    size_t W = (o.n + 63) / 64, V = o.n + o.m, bytes = V * W * 8;
    std::vector<uint64_t> h(V * W);
    init(o, h, W);
    u64* v; Rule* rules; int *changed, *any;
    CK(cudaMalloc(&v, bytes));
    CK(cudaMalloc(&rules, o.rules.size() * sizeof(Rule)));
    CK(cudaMalloc(&changed, V * sizeof(int)));
    CK(cudaMalloc(&any, sizeof(int)));
    CK(cudaMemcpy(v, h.data(), bytes, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(rules, o.rules.data(), o.rules.size() * sizeof(Rule), cudaMemcpyHostToDevice));
    std::vector<int> ones(V, 1);
    CK(cudaMemcpy(changed, ones.data(), V * sizeof(int), cudaMemcpyHostToDevice));
    int nr = o.rules.size(), blocks = std::min(1024, nr / 256 + 1), round = 1;
    double t2 = now();
    for (;; round++) {
        int flag = 0;
        CK(cudaMemset(any, 0, sizeof(int)));
        step<<<blocks, 256>>>(rules, nr, v, W, changed, round, any);
        CK(cudaMemcpy(&flag, any, sizeof(int), cudaMemcpyDeviceToHost));
        if (!flag) break;
    }
    double t3 = now();
    CK(cudaMemcpy(h.data(), v, bytes, cudaMemcpyDeviceToHost));
    double t4 = now();
    fprintf(stderr, "context=%.3f upload=%.6f fixpoint=%.6f download=%.6f bytes=%zu\n", t1 - t0, t2 - t1, t3 - t2, t4 - t3, bytes);
    report("gpu", t4 - t1, o, h.data(), W, round);
}
