// tb_start_ring: does a die with a full-size root table start before its deadline? (sim/start_ring.sv)
//   ./Vstart_ring --expect start|end [--bind serial|early] [--erase-at S] [--feed K] [--tag-at S] [--run-on N]
// The board model does what the die waits for, for each of the eight dies by itself: it reports the sweeps 200 clocks
// after the wipe (or at session clock S, --erase-at), sends the root table (one 64 B beat whenever the die takes it, or
// at most one per K clocks, --feed), offers the weight key when asked, and binds the link:
//   serial  a die is bound once it has its weight key (tb_top3's order, for each die by itself)
//   early   a die is bound as soon as it accepts the bind, while it still hashes its table
// The emulation authority answers at once, or from session clock S on (--tag-at).
// "Session clock" s = clocks since rst_n and live rose (the die's sc_q). Checked on every clock and every die:
//   start   fault_out never rises, run_enable_q rises at s = PIN_RUN_AT + 2 exactly, on all eight dies, with no fault
//           counted, and the die's own run_enable is high then
//   end     fault_out rises at s = PIN_RUN_AT + 1 exactly, with no fault counted, and run_enable_q never rises
//           in the N clocks that follow (--run-on, default 1,000,000), although the board goes on with the bring-up
#include "Vstart_ring.h"
#include "verilated.h"
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>
typedef unsigned long long ull;
static bool bit(unsigned v, int r) { return (v >> r) & 1; }
static std::vector<unsigned char> slurp(const char* p) {
    std::ifstream f(p, std::ios::binary);
    return std::vector<unsigned char>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    bool want_start = true, early = false; ull erase_at = 0, feed = 1, tag_at = 0, run_on = 1000000;
    for (int i = 1; i + 1 < argc; i += 2) {
        std::string a = argv[i], v = argv[i + 1];
        if (a == "--expect" && (v == "start" || v == "end")) want_start = v == "start";
        else if (a == "--bind" && (v == "serial" || v == "early")) early = v == "early";
        else if (a == "--erase-at") erase_at = strtoull(v.c_str(), nullptr, 0);
        else if (a == "--feed") feed = strtoull(v.c_str(), nullptr, 0);
        else if (a == "--tag-at") tag_at = strtoull(v.c_str(), nullptr, 0);
        else if (a == "--run-on") run_on = strtoull(v.c_str(), nullptr, 0);
        else { fprintf(stderr, "bad argument %s %s\n", a.c_str(), v.c_str()); return 2; }
    }
    std::vector<unsigned char> tab[2] = {slurp("roots0.bin"), slurp("rootsN.bin")};
    if (tab[0].empty() || tab[1].empty()) { fprintf(stderr, "no root table\n"); return 2; }
    Vstart_ring* t = new Vstart_ring;
    ull s = 0, errors = 0;
    auto bad = [&](const char* w, int r) { if (++errors < 40) printf("ERROR at session clock %llu, die %d: %s\n", s, r, w); };
    enum { WIPE, CAST, CHAL, ADM, KEY, TAG, LEASE, LINK, RUN, PINRUN, ENDED, NEV };
    const char* names[NEV] = {"wipe ended", "self-test passed", "challenge shown", "table admitted", "weight key taken", "lease tag wanted",
                              "lease taken", "linked", "die's own run_enable", "run_enable pin", "fault_out"};
    ull at[NEV][8]; memset(at, 0, sizeof at);
    size_t pos[8] = {0}; ull next_beat[8] = {0}; bool bound[8] = {false};
    t->clk = 0; t->rst_n = 0; t->live = 0xFF; t->auth_hold = 0; t->erase_done_in = 0; t->adm_data_valid = 0; t->adm_data_last = 0;
    t->wkey_valid = 0; t->link_bind_valid = 0;
    for (int i = 0; i < 8; i++) { t->wkey[i] = 0xa0a1a2a3u + 0x04040404u * unsigned(7 - i); t->wkey_salt[i] = 0x5a175a17u; }
    for (int i = 0; i < 5; i++) { t->clk = 1; t->eval(); t->clk = 0; t->eval(); }
    t->rst_n = 1; t->eval();
    const ull PR = t->pin_run_at, PE = t->pin_erase_at, stop = PR + 2 + (want_start ? 64 : run_on);
    printf("built with PIN_ERASE_AT %llu, PIN_RUN_AT %llu; table of die 0 %zu beats, of the others %zu; bind %s, erase %s%llu, one beat per %llu "
           "clock(s), tag from %llu; expect %s\n", PE, PR, tab[0].size() / 64, tab[1].size() / 64, early ? "early" : "serial",
           erase_at ? "reported at " : "200 clocks after the wipe; ", erase_at, feed, tag_at, want_start ? "start" : "end");
    auto t0 = std::chrono::steady_clock::now();
    while (s < stop) {
        // the board's inputs for this clock, from the outputs of the last one
        t->auth_hold = s < tag_at ? 0xFF : 0;
        unsigned av = 0, al = 0, kv = 0, bv = 0, ed = 0;
        for (int r = 0; r < 8; r++) {
            const std::vector<unsigned char>& T = tab[r ? 1 : 0];
            if (at[WIPE][r] && (erase_at ? s >= erase_at : s >= at[WIPE][r] + 200)) ed |= 3u << (2 * r);
            if (pos[r] < T.size() && s >= next_beat[r]) {
                av |= 1u << r;
                if (pos[r] % 32768 == 32768 - 64) al |= 1u << r;
                const unsigned char* p = &T[pos[r]];
                for (int w = 0; w < 16; w++) {
                    const unsigned char* q = p + 4 * (15 - w);
                    t->adm_data[16 * r + w] = unsigned(q[0]) << 24 | unsigned(q[1]) << 16 | unsigned(q[2]) << 8 | q[3];
                }
            }
            if (bit(t->wkey_ready, r) && !at[KEY][r]) kv |= 1u << r;
            if (!bound[r] && bit(t->link_bind_ready, r) && (early || bit(t->keyed, r))) { bv |= 1u << r; bound[r] = true; }
        }
        t->erase_done_in = ed; t->adm_data_valid = av; t->adm_data_last = al; t->wkey_valid = kv; t->link_bind_valid = bv;
        t->eval();
        unsigned take = t->adm_data_valid & t->adm_data_ready;
        for (int r = 0; r < 8; r++)                       // fault is combinational: read with this clock's inputs, before the edge
            if (bit(t->fault, r) || bit(t->die_error, r) || bit(t->adm_error, r)) { bad("a fault", r); if (errors > 40) goto done; }
        t->clk = 1; t->eval(); t->clk = 0; t->eval(); s++;
        for (int r = 0; r < 8; r++) {
            if (bit(take, r)) { pos[r] += 64; next_beat[r] = s - 1 + feed; }
            const bool ev[NEV] = {!bit(t->zeroize, r), bit(t->cast_pass, r), bit(t->chal_valid, r), bit(t->admitted, r), bit(t->keyed, r),
                                  bit(t->tag_ready, r), bit(t->leased, r), bit(t->linked, r), bit(t->run_enable, r),
                                  bit(t->run_enable_q, r), bit(t->fault_out, r)};
            for (int e = 0; e < NEV; e++) if (ev[e] && !at[e][r]) {
                at[e][r] = s;
                if (e == PINRUN && !(want_start && s == PR + 2)) bad(want_start ? "run_enable pin not at PIN_RUN_AT + 2" : "run_enable pin rose", r);
                if (e == ENDED && !(!want_start && s == PR + 1)) bad(want_start ? "fault_out rose" : "fault_out not at PIN_RUN_AT + 1", r);
                if (e == ENDED) printf("  die %d: session ended at clock %llu, in root block %u of %zu\n", r, s, t->adm_block[r], tab[r ? 1 : 0].size() / 32768);
            }
        }
        if (s % 500000 == 0) printf("  clock %llu\n", s);
    }
done:
    printf("%-24s", "session clock of"); for (int r = 0; r < 8; r++) printf("%11s%d", "die ", r); printf("\n");
    for (int e = 0; e < NEV; e++) {
        printf("%-24s", names[e]);
        for (int r = 0; r < 8; r++) if (at[e][r]) printf("%12llu", at[e][r]); else printf("%12s", "never");
        printf("\n");
    }
    for (int r = 0; r < 8; r++) {
        if (want_start && !at[PINRUN][r]) bad("the run_enable pin never rose", r);
        if (want_start && !bit(t->run_enable, r)) bad("the die's own run_enable is low at the end", r);
        if (!want_start && !at[ENDED][r]) bad("the session did not end", r);
        if (((t->fc_l_count >> (8 * r)) & 255) || ((t->fc_d_count >> (8 * r)) & 255)) bad("a fault was counted", r);
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("%s (%s expected; errors %llu; %llu clocks, %.0f clocks/s)\n", errors ? "FAIL" : "PASS", want_start ? "start" : "end", errors, s, double(s) / sec);
    t->final(); delete t;
    return errors ? 1 : 0;
}
