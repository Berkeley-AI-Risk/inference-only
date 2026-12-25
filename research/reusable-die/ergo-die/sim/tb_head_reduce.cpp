// tb_head_reduce: unit test of ergo_head_reduce.
// Each trial: eight candidates {48-bit signed accumulator, 16-bit signed bound, 15-bit index}; the testbench serves
// the unit's reads of (origin, word 0) with the sequencer's two-clock latency; the token must equal the reference
// (the largest acc * 2^bound compared exactly with 128-bit integers, the lower rank on ties; token = rank * 32,768 +
// index). Trial classes: random; near bounds (the real case: bounds 23 or 24); exact ties across ranks written
// with different (acc, bound) pairs; all equal; zeros and negatives only; bound differences of 48 and more.
//   tb_head_reduce [trials] [seed]
#include "Vergo_head_reduce.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <random>
static Vergo_head_reduce* t;
static uint64_t clk = 0;
static std::mt19937_64 rng(1);
struct Cand { int64_t acc; int bound; int idx; };
static Cand C[8];
static int pipe_origin[2] = {0, 0};
static int cmp(const Cand& a, const Cand& b) {          // sign of a - b as exact values acc * 2^bound
    int d = a.bound - b.bound;
    if (d >= 0) {
        if (d >= 64) return a.acc > 0 ? 1 : a.acc < 0 ? -1 : (b.acc < 0 ? 1 : b.acc > 0 ? -1 : 0);
        __int128 x = (__int128)a.acc * ((__int128)1 << d), y = b.acc;
        return x > y ? 1 : x < y ? -1 : 0;
    }
    return -cmp(b, a);
}
static void step() {
    t->clk = 0; t->eval();
    // read model: the address of two clocks ago
    int o = pipe_origin[1];
    uint64_t lo = (uint64_t(C[o].acc) & 0xFFFFFFFFFFFFull) | (uint64_t(uint16_t(C[o].bound)) << 48);
    t->rd_data[0] = uint32_t(lo); t->rd_data[1] = uint32_t(lo >> 32); t->rd_data[2] = uint32_t(C[o].idx) | (uint32_t(rng()) << 15);
    for (int w = 3; w < 8; w++) t->rd_data[w] = uint32_t(rng());           // bits above 78 are ignored by the unit
    pipe_origin[1] = pipe_origin[0]; pipe_origin[0] = t->busy ? t->rd_origin : int(rng() & 7);
    t->clk = 1; t->eval(); clk++;
}
static int64_t rnd48() { int64_t v = int64_t(rng() >> 16); return (v << 16) >> 16; }
int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    long trials = argc > 1 ? atol(argv[1]) : 200000;
    rng.seed(argc > 2 ? strtoull(argv[2], nullptr, 0) : 1);
    t = new Vergo_head_reduce;
    t->rst_n = 0; t->clear = 0; t->start = 0; step(); step(); t->rst_n = 1;
    long fails = 0, ties = 0, far = 0, cls[6] = {0};
    uint64_t busy_clocks = 0;
    for (long n = 0; n < trials; n++) {
        int k = int(rng() % 6); cls[k]++;
        for (int d = 0; d < 8; d++) {
            C[d].idx = int(rng() & 0x7FFF);
            switch (k) {
                case 0: C[d].acc = rnd48(); C[d].bound = int(int16_t(rng())); break;
                case 1: C[d].acc = rnd48() >> (rng() % 40); C[d].bound = 20 + int(rng() % 6); break;
                case 2: { int s = int(rng() % 20); int64_t base = (int64_t(rng() % 2000) - 1000); C[d].acc = base * (int64_t(1) << s); C[d].bound = 30 - s; break; }
                case 3: { int s = int(rng() % 12); C[d].acc = int64_t(77) << s; C[d].bound = -s; break; }
                case 4: C[d].acc = (rng() & 3) ? -int64_t(rng() % 5) : 0; C[d].bound = int(int16_t(rng())) / 256; break;
                default: C[d].acc = rnd48() >> (rng() % 47); C[d].bound = (rng() & 1) ? int(rng() % 200) - 100 : int(int16_t(rng())); break;
            }
        }
        if (k == 2 || k == 3) { int a = int(rng() & 7), b = int(rng() & 7); C[b].acc = C[a].acc; C[b].bound = C[a].bound; }
        int best = 0;
        for (int d = 1; d < 8; d++) if (cmp(C[d], C[best]) > 0) best = d;
        for (int d = 0; d < 8; d++) if (d != best && cmp(C[d], C[best]) == 0) { ties++; break; }
        for (int d = 0; d < 8; d++) if (abs(C[d].bound - C[best].bound) >= 48) { far++; break; }
        uint32_t want = uint32_t(best) * 32768u + uint32_t(C[best].idx);
        t->start = 1; step(); t->start = 0;
        long g = 0;
        while (t->busy && g < 1000) { step(); g++; busy_clocks++; }
        t->clk = 0; t->eval();
        if (!t->tok_valid || t->tok != want || t->win_rank != best) {
            fails++;
            if (fails < 10) printf("FAIL trial %ld class %d: token %u valid %d rank %d, want %u (rank %d)\n", n, k, t->tok, t->tok_valid, t->win_rank, want, best);
        }
        if ((rng() & 15) == 0) {                        // clear drops the token
            t->clear = 1; step(); t->clear = 0; t->clk = 0; t->eval();
            if (t->tok_valid || t->tok) { fails++; if (fails < 10) printf("FAIL: token after clear\n"); }
        }
        int idle = int(rng() % 4); for (int i = 0; i < idle; i++) step();
    }
    printf("%ld trials (classes: random %ld, near bounds %ld, scaled ties %ld, all equal %ld, zeros and negatives %ld, wide %ld); %ld with a tie for the largest value, %ld with a bound 48 or more from the winner's; %.1f clocks busy per reduction; %s: %ld failed\n",
           trials, cls[0], cls[1], cls[2], cls[3], cls[4], cls[5], ties, far, double(busy_clocks) / double(trials), fails ? "FAIL" : "PASS", fails);
    delete t;
    return fails ? 1 : 0;
}
