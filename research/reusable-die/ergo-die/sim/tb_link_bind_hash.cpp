// tb_link_bind_hash: rtl/link_bind_hash.sv against sim/link_bind_model.py.
//   Vlink_bind_hash_top KAT_FILE [seed] [mode]
// KAT_FILE: lines "kind n word_0 .. word_{n-1} digest" (hex words, most significant digit first), from
// link_bind_model.py --kat. Each message is fed one word per clock (mode gaps: with random idle clocks between
// words; mode tight: none, and the next message starts in the clock after the last word), zero-filled to a
// multiple of four words; `done` must come exactly once per message with the model's digest, and ovf must stay low.
// mode badlast: after the messages, w_last is given on the second word of a block; the test PASSES only if ovf
// rises. The other control of ovf is a build with RPC = 1 (12 clocks per block) run in mode tight: blocks then
// complete while the sponge is busy, ovf rises and the run must FAIL.
// mode model (no RTL clock is run): the C++ copy of the model, sim/link_bind_model.h, which the ring and sequencer
// benches use, against the Python model: every sponge vector of KAT_FILE, and every line of a fourth argument, a file
// from link_bind_model.py --bindkat (root, chain and token messages).
#include "Vlink_bind_hash_top.h"
#include "link_bind_model.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <random>
#include <sstream>
#include <string>
#include <vector>
#include <deque>
typedef std::vector<uint32_t> W;   // 8 x 32 bits, [0] least significant
static W hexw(const std::string& s) { W w(8); for (int i = 0; i < 8; i++) w[7 - i] = uint32_t(std::stoul(s.substr(8 * i, 8), nullptr, 16)); return w; }
int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    if (argc < 2) { printf("usage: KAT_FILE [seed] [gaps|tight|badlast]\n"); return 2; }
    std::mt19937_64 rng(argc > 2 ? strtoull(argv[2], nullptr, 0) : 1);
    std::string mode = argc > 3 ? argv[3] : "gaps";
    std::ifstream f(argv[1]); std::string line;
    struct Msg { int kind; std::vector<W> w; W dig; };
    std::vector<Msg> msgs;
    while (std::getline(f, line)) {
        std::istringstream is(line); Msg m; int n; std::string h;
        if (!(is >> m.kind >> n)) continue;
        for (int i = 0; i < n; i++) { is >> h; m.w.push_back(hexw(h)); }
        while (m.w.size() % 4) m.w.push_back(W(8, 0));
        is >> h; m.dig = hexw(h); msgs.push_back(m);
    }
    if (mode == "model") {
        long bad = 0, n = 0;
        auto tow = [](const W& w) { lbm::W o; for (int i = 0; i < 8; i++) o[i] = w[i]; return o; };
        for (auto& m : msgs) {
            std::vector<lbm::W> v; for (auto& w : m.w) v.push_back(tow(w));
            n++; if (lbm::bind_hash(m.kind, v) != tow(m.dig)) bad++;
        }
        long nb = 0;
        if (argc > 4) {
            std::ifstream g(argv[4]);
            while (std::getline(g, line)) {
                std::istringstream is(line); std::string k, h; if (!(is >> k)) continue;
                auto rd = [&]() { is >> h; return tow(hexw(h)); };
                nb++;
                if (k == "R") {
                    int origin; lbm::Ctx c; unsigned long gen; is >> origin >> gen >> c.position >> c.layer >> c.stage >> c.words; c.generation = uint32_t(gen);
                    lbm::W chain = rd(); std::vector<lbm::W> share; for (int i = 0; i < c.words; i++) share.push_back(rd());
                    if (lbm::root(origin, c, chain, share) != rd()) bad++;
                } else if (k == "C") {
                    std::vector<lbm::W> r; for (int i = 0; i < 8; i++) r.push_back(rd());
                    if (lbm::chain_next(r) != rd()) bad++;
                } else if (k == "T") {
                    lbm::W chain = rd(); unsigned long tok; is >> tok;
                    if (lbm::chain_token(chain, uint32_t(tok)) != rd()) bad++;
                } else bad++;
            }
        }
        printf("C++ model against the Python model: %ld sponge vectors, %ld binding messages; %s: %ld check(s) failed\n", n, nb, bad || !n || !nb ? "FAIL" : "PASS", bad);
        return bad || !n || !nb ? 1 : 0;
    }
    auto* t = new Vlink_bind_hash_top;
    long fails = 0, dones = 0; uint64_t clk = 0; bool saw_ovf = false;
    std::deque<W> expect;
    auto step = [&]() {
        t->clk = 0; t->eval();
        if (t->done) {
            dones++;
            if (expect.empty()) { fails++; printf("FAIL: done without a message at clock %llu\n", (unsigned long long)clk); }
            else { for (int i = 0; i < 8; i++) if (t->digest[i] != expect.front()[i]) { fails++; printf("FAIL: digest differs, message %ld\n", dones - 1); break; } expect.pop_front(); }
        } else for (int i = 0; i < 8; i++) if (t->digest[i]) { fails++; break; }
        if (t->ovf) saw_ovf = true;
        t->clk = 1; t->eval(); clk++;
    };
    t->rst_n = 0; t->clear = 0; t->w_valid = 0; t->w_last = 0; t->kind = 0; step(); step(); t->rst_n = 1;
    for (auto& m : msgs) {
        for (size_t i = 0; i < m.w.size(); i++) {
            if (mode == "gaps") while (rng() % 3 == 0) { t->w_valid = 0; step(); }
            t->w_valid = 1; t->w_last = i + 1 == m.w.size(); t->kind = m.kind;
            for (int k = 0; k < 8; k++) t->w_data[k] = m.w[i][k];
            if (t->w_last) expect.push_back(m.dig);
            step();
        }
        t->w_valid = 0; t->w_last = 0;
        if (mode == "gaps") { int g = int(rng() % 8); for (int i = 0; i < g; i++) step(); }
    }
    for (int i = 0; i < 12; i++) step();
    if (mode == "badlast") {   // w_last on a word that is not the fourth of its block: ovf must rise
        for (int i = 0; i < 2; i++) { t->w_valid = 1; t->w_last = i == 1; step(); }
        t->w_valid = 0; t->w_last = 0; for (int i = 0; i < 4; i++) step();
        printf("%s: ovf %d after w_last on the second word of a block\n", saw_ovf && !fails ? "PASS: 0 check(s) failed" : "FAIL", saw_ovf);
        return saw_ovf && !fails ? 0 : 1;
    }
    if (!expect.empty()) { fails++; printf("FAIL: %zu message(s) without a digest\n", expect.size()); }
    if (saw_ovf) { fails++; printf("FAIL: ovf rose\n"); }
    printf("%zu messages, %ld digests, mode %s, %llu clocks; %s: %ld check(s) failed\n", msgs.size(), dones, mode.c_str(), (unsigned long long)clk, fails ? "FAIL" : "PASS", fails);
    return fails ? 1 : 0;
}
