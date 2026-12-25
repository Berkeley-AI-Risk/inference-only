// tb_gather_code: ergo_gather_seq WITH the share binding (BIND = 1: one data unit and the commit unit) against a
// model of its endpoint. The endpoint model is honest and simple (it is
// NOT gather_rank: the ring test uses that). The other seven dies' shares and commitments are made by the C++ copy
// of the binding's model (sim/link_bind_model.h), so the unit under test is the sequencer with link_share_bind.
//   tb_gather_code MODE [count] [seed]
// MODE honest  `count` collectives of random size, some opening a new position (a token), some not. Each must
//              finish, every word of every origin must read back, and the die's transcript must equal the model's.
// MODE sweep   `count` collectives in each of which the endpoint returns ONE thing an origin did not send:
//                data     one bit of one word of another die's share
//                copy     one bit of one of the two copies of another die's commitment
//                both     both copies of another die's commitment, the same wrong value
//                own      one bit of one copy of the die's own commitment as the endpoint returns it
//                fill     (OVERLAP = 1,) the zero fill word of an odd share: hashed as
//                         received, so a changed fill is caught like a changed word
//              each must raise the sequencer's fault and must never raise `done`; and that must NOT fault:
//                fill     (OVERLAP = 0, the serial check) the zero fill word of an odd share (no part of the share;
//                         it must still read as zero)
//                forged   a word of another die's share AND both copies of its commitment, replaced by the
//                         commitment of the altered share: what the origin itself, or two dies on both ring paths,
//                         can do. The binding accepts it (its stated limit); the transcript must then equal the
//                         model's with the forged commitment, and the altered word reads back.
// MODE upset   the coded state: for each of the nine states and each of the 22 bits of {state, state_n (the
//              complemented copy), phase_q, phase_n}: the sequencer is brought to the state inside a normal
//              collective, the bit is inverted for one clock (Verilator `forceable`, sim/gather_code.vlt: a register
//              upset, visible until the register's next write), and
//                in that same clock   fault is high; gx_clear is high; gx_loading, gx_phase_start, gx_output_enable,
//                                     gx_local_valid, req_ready, done and col_prepared are low;
//                for 60 clocks after  fault stays high, no request is accepted, `done` never comes, the endpoint
//                                     stays in clear and rd_data / rd_data_b are zero;
//                then                 fault holds with run_enable low and clears only when `linked` falls.
// Controls (build_link.sh mutants): bind_nocheck must make sweep FAIL, code_nocheck must make upset FAIL.
#include "Vergo_gather_seq.h"
#include "Vergo_gather_seq___024root.h"
#include "verilated.h"
#include "link_bind_model.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
typedef lbm::W BW;
static const BW ZW{};
static Vergo_gather_seq* t;
static uint64_t clk = 0;
static long fails = 0;
static std::mt19937_64 rng(1);
static void fail(const char* w) { fails++; if (fails < 40) printf("CHECK FAIL clock %llu: %s\n", (unsigned long long)clk, w); }
static const int RANK = 3;
enum { S_IDLE = 0x00, S_CLEAR = 0x1E, S_LOAD = 0x2D, S_KICK = 0x33, S_EXCH = 0x4B, S_PREP = 0x55, S_HOLD = 0x66, S_CMT = 0x78, S_VRFY = 0x87, S_CAP = 0x99 };
#ifndef OVL_DEF
#define OVL_DEF 0
#endif
// OVL_DEF 1: the build has OVERLAP = 1 (the check during the exchange, link_share_bind_ov.sv): one more state, S_CAP
// ---- endpoint model: unit 0 the data unit, unit 1 the commit unit; [unit][lane][origin][index] ----
static BW scr[2][2][8][64];
static int loaded[2][2], pwait[2][2];
static bool pdone[2][2], prun[2];
static int cur_words = 1, ld_idx_prev = 0;
static uint32_t salt = 0;
static bool run_en = true, linked = true;
static long done_seen = 0;
static BW payload(int i) { BW w; for (int k = 0; k < 8; k++) w[k] = uint32_t(i * 0x9E3779B1u) ^ uint32_t(k * 0xC2B2AE35u) ^ salt ^ 0x5a5a0000u; return w; }
static BW rnd_word() { BW w; for (int k = 0; k < 8; k++) w[k] = uint32_t(rng()); return w; }
static void model_comb() {
    bool en = !t->gx_clear;
    uint8_t lr = 0, fl = 0, pd = 0;
    for (int u = 0; u < 2; u++) for (int d = 0; d < 2; d++) {
        int hw = u == 0 ? t->gx_half_words : 1, b = 2 * u + d;
        if (en && t->gx_loading && loaded[u][d] < hw) lr |= 1u << b;
        if (loaded[u][d] == hw) fl |= 1u << b;
        if (en && pdone[u][d]) pd |= 1u << b;
        bool show = en && ((t->gx_output_enable >> u) & 1) && int(t->gx_read_index) < hw;
        for (int w = 0; w < 8; w++) t->gx_result_data[8 * b + w] = show ? scr[u][d][t->gx_read_origin][t->gx_read_index][w] : 0;
    }
    t->gx_local_ready = lr; t->gx_filled = fl; t->gx_phase_done = pd;
}
static void model_edge() {
    bool en = !t->gx_clear;
    if (!en) { for (int u = 0; u < 2; u++) { prun[u] = false; for (int d = 0; d < 2; d++) { loaded[u][d] = 0; pdone[u][d] = false; } } return; }
    for (int u = 0; u < 2; u++) for (int d = 0; d < 2; d++) {
        int b = 2 * u + d;
        if ((t->gx_local_valid >> b) & 1) {
            if (!((t->gx_local_ready >> b) & 1)) fail("local_valid without local_ready");
            else { for (int w = 0; w < 8; w++) scr[u][d][RANK][loaded[u][d]][w] = t->gx_local_data[8 * b + w]; loaded[u][d]++; }
        }
    }
    for (int u = 0; u < 2; u++) {
        if ((t->gx_phase_start >> u) & 1) { prun[u] = true; for (int d = 0; d < 2; d++) { pdone[u][d] = false; pwait[u][d] = 1 + int(rng() % 5); } }
        else if (prun[u]) for (int d = 0; d < 2; d++) if (!pdone[u][d] && --pwait[u][d] <= 0) pdone[u][d] = true;
    }
}
static void comb() { t->clk = 0; t->eval(); model_comb(); t->eval(); model_comb(); t->eval(); }
static void step() {
    t->run_enable = run_en; t->run_enable_n = !run_en; t->linked = linked;   // the run pair
    BW p = payload(ld_idx_prev);
    for (int w = 0; w < 8; w++) t->ld_data[w] = ld_idx_prev < cur_words ? p[w] : 0xdead0000u + w;   // past the count: must be loaded as zero
    comb();
    if (t->done) done_seen++;
    model_edge(); ld_idx_prev = t->ld_idx;
    t->clk = 1; t->eval(); clk++;
}
static bool rd_zero() { for (int w = 0; w < 8; w++) if (t->rd_data[w] || t->rd_data_b[w]) return false; return true; }
// ---- the model's side of the binding ----
static BW mchain;
static bool fresh = true;                      // no collective since the link was made: the next one opens a position
static uint32_t gen = 9; static int pos = 0, layer = 0;
static std::vector<std::vector<BW>> shares;    // [origin][word]
static std::vector<BW> roots;
static lbm::Ctx cx;
static void relink() {
    run_en = false; step(); linked = false; t->bind_tok_clear = 1; step(); step(); t->bind_tok_clear = 0;
    if (t->fault) fail("fault must clear when linked falls");
    linked = true; run_en = true; step(); step();
    mchain = ZW; pos += 3; layer = 0; fresh = true;
}
static void put_origin(int o) {                // origin o's halves and the two copies of its commitment into the endpoint
    int half = (cx.words + 1) / 2;
    for (int d = 0; d < 2; d++) {
        for (int k = 0; k < 64; k++) scr[0][d][o][k] = (k < half && d * half + k < cx.words) ? shares[o][d * half + k] : ZW;
        scr[1][d][o][0] = roots[o];
    }
}
// Ask for the next collective and have it accepted. words 0: a random count.
static bool start(int words, int newpos) {
    if (!words) words = (rng() % 3 == 0) ? 1 + int(rng() % 6) : 1 + int(rng() % 128);
    if (newpos < 0) newpos = (rng() % 3) == 0;
    if (fresh) newpos = 1;
    fresh = false;
    if (newpos) { pos++; layer = 0; } else layer++;
    if (layer > 250) { pos++; layer = 0; newpos = 1; }
    cx = lbm::Ctx{gen, pos, layer, int(rng() % 32), words};
    cur_words = words; salt = uint32_t(rng());
    uint32_t tok = uint32_t(rng() % 262144);
    if (newpos) mchain = lbm::chain_token(mchain, tok);
    shares.assign(8, std::vector<BW>()); roots.assign(8, ZW);
    for (int o = 0; o < 8; o++) {
        for (int i = 0; i < words; i++) shares[o].push_back(o == RANK ? payload(i) : rnd_word());
        roots[o] = lbm::root(o, cx, mchain, shares[o]);
        if (o != RANK) put_origin(o);
    }
    t->ses_generation = cx.generation; t->req_position = cx.position; t->req_layer = cx.layer; t->req_stage = cx.stage; t->req_words = words;
    t->link_rank = RANK; t->bind_tok_data = tok; t->bind_tok_last = 1;
    for (int g = 0; g < 200; g++) {
        t->req_valid = 1; t->bind_tok_valid = 0; t->run_enable = run_en; t->run_enable_n = !run_en; t->linked = linked; comb();
        bool take = t->req_ready;
        t->bind_tok_valid = take && newpos;
        step();
        t->req_valid = 0; t->bind_tok_valid = 0;
        if (take) return true;
    }
    fail("request never accepted"); return false;
}
static bool wait_done(long limit) { long d0 = done_seen; for (long i = 0; i < limit && done_seen == d0; i++) step(); return done_seen != d0; }
static BW read(int o, int i, BW* b = nullptr) {
    t->rd_origin = o; t->rd_idx = i; step(); step(); comb();
    BW w; for (int k = 0; k < 8; k++) { w[k] = t->rd_data[k]; if (b) (*b)[k] = t->rd_data_b[k]; }
    return w;
}
static void check_result() {                   // every word of every origin, and the transcript
    int half = (cx.words + 1) / 2;
    for (int o = 0; o < 8; o++) for (int i = 0; i < cx.words + 2 && i < 128; i++) {
        BW b, w = read(o, i, &b);
        if (w != (i < cx.words ? shares[o][i] : ZW)) { fail("a result word differs"); return; }
        if (b != ((i < half && i + half < cx.words) ? shares[o][i + half] : ZW)) { fail("rd_data_b differs"); return; }
    }
    mchain = lbm::chain_next(roots);
    BW c; for (int k = 0; k < 8; k++) c[k] = t->bind_chain[k];
    if (c != mchain) fail("the transcript differs from the model's");
}
static int state() { return t->rootp->ergo_gather_seq__DOT__state; }
static bool run_to(int s, int phase, long limit) {
    for (long i = 0; i < limit; i++) { comb(); if (state() == s && (phase < 0 || int(t->gx_phase) == phase)) return true; step(); }
    return false;
}
int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    std::string mode = argc > 1 ? argv[1] : "honest";
    long count = argc > 2 ? atol(argv[2]) : 200;
    rng.seed(argc > 3 ? strtoull(argv[3], nullptr, 0) : 1);
    t = new Vergo_gather_seq;
    auto* r = t->rootp;
    t->rst_n = 0; t->req_valid = 0; t->rd_release = 0; t->col_commit = 1; t->gx_fault = 0; t->bind_tok_valid = 0; t->bind_tok_clear = 0; t->link_rank = RANK;
    step(); step(); t->rst_n = 1; step();
    if (mode == "honest") {
        long words = 0;
        for (long n = 0; n < count && !fails; n++) {
            if (!start(0, n == 0 ? 1 : -1)) break;
            if (!wait_done(3000)) { fail("no done"); break; }
            if (t->fault) fail("fault on an honest collective");
            check_result(); words += 8 * cx.words;
            if (rng() % 16 == 0) relink();
        }
        printf("honest: %ld collectives, %ld words read back; %llu clocks; %s: %ld check(s) failed\n", count, words, (unsigned long long)clk, fails ? "FAIL" : "PASS", fails);
    } else if (mode == "sweep") {
        static const char* NAME[6] = {"data", "copy", "both", "own", "fill", "forged"};
        long n_kind[6] = {0}, caught[6] = {0};
        for (long n = 0; n < count && fails < 20; n++) {
            int kind = int(n % 6);
            int words = 0;
            if (kind == 4) words = 1 + 2 * int(rng() % 60);            // an odd share has a fill word on lane 1
            if (!start(words, n < 6 ? 1 : -1)) break;
            int half = (cx.words + 1) / 2, o = (RANK + 1 + int(rng() % 7)) % 8, bitn = int(rng() % 256), d = int(rng() & 1);
            int i = int(rng() % uint64_t(cx.words));
            bool expect_fault = kind < 4 || (kind == 4 && OVL_DEF);   // the overlapped check hashes the fill
            if (kind == 0) { int l = i >= half; scr[0][l][o][i - l * half][bitn / 32] ^= 1u << (bitn % 32); }
            if (kind == 1) scr[1][d][o][0][bitn / 32] ^= 1u << (bitn % 32);
            if (kind == 2) { scr[1][0][o][0][bitn / 32] ^= 1u << (bitn % 32); scr[1][1][o][0] = scr[1][0][o][0]; }
            if (kind == 4) scr[0][1][o][half - 1] = rnd_word();          // lane 1, index half - 1: word 2 * half - 1 = words, past the count
            if (kind == 5) { shares[o][i][bitn / 32] ^= 1u << (bitn % 32); roots[o] = lbm::root(o, cx, mchain, shares[o]); put_origin(o); }
            if (kind == 3) {                                             // the die's own commitment as the endpoint returns it
                if (!run_to(S_KICK, 0, 3000)) { fail("phase 0 never started"); break; }
                scr[1][d][RANK][0][bitn / 32] ^= 1u << (bitn % 32);
            }
            long d0 = done_seen; bool faulted = false;
            for (int k = 0; k < 3000 && done_seen == d0 && !faulted; k++) { step(); faulted = t->fault; }
            n_kind[kind]++;
            if (expect_fault) {
                if (faulted && done_seen == d0) caught[kind]++;
                else fail("an altered share or commitment was accepted (done without a fault)");
                for (int k = 0; k < 30; k++) { step(); if (t->done) fail("done after the binding's fault"); if (!rd_zero()) fail("read data after the binding's fault"); }
                if (!t->fault) fail("the fault did not hold");
                relink();
            } else {
                if (faulted || done_seen == d0) { fail(kind == 4 ? "the fill word must not fault" : "a consistent forgery by the origin is accepted by design: no fault expected"); relink(); continue; }
                caught[kind]++;
                check_result();                                          // fill: zero past the count; forged: the altered word, and the model's transcript
            }
        }
        printf("sweep:");
        for (int k = 0; k < 6; k++) printf(" %s %ld of %ld %s;", NAME[k], caught[k], n_kind[k], k < 4 || (k == 4 && OVL_DEF) ? "faulted before done" : "accepted, as stated");
        printf(" %llu clocks; %s: %ld check(s) failed\n", (unsigned long long)clk, fails ? "FAIL" : "PASS", fails);
    } else if (mode == "upset") {
        static const int ST[10] = {S_IDLE, S_CLEAR, S_LOAD, S_KICK, S_EXCH, S_PREP, S_HOLD, S_CMT, S_VRFY, S_CAP};
        static const char* SN[10] = {"IDLE", "CLEAR", "LOAD", "KICK", "EXCH", "PREP", "HOLD", "CMT", "VRFY", "CAP"};
        const int NST = OVL_DEF ? 10 : 9;
        long cases = 0, bad_cases = 0;
        for (int si = 0; si < NST; si++) {
            long sbad = 0;
            for (int b = 0; b < 22; b++) {
                long f0 = fails;
                relink();
                // with OVERLAP, S_KICK starts phase 0 only (a window's last read starts the later phases), and during a
                // window gx_phase is already the next phase (1..6; 6 also for the window after the last phase)
                int s = ST[si], ph = (s == S_KICK || s == S_EXCH) ? (b + si) % 7 : -1;
                if (OVL_DEF && s == S_KICK) ph = 0;
                if (s == S_CAP) ph = 1 + (b + si) % 6;
                bool ok = true;
                if (s != S_IDLE) {
                    t->col_commit = s == S_PREP ? 0 : 1;
                    ok = start(0, 1);
                    if (ok && (s == S_HOLD || s == S_CLEAR)) {
                        ok = wait_done(3000);
                        for (int k = 0; ok && k < 3; k++) step();
                        if (ok && s == S_CLEAR) ok = start(0, -1);
                    }
                }
                if (ok) ok = run_to(s, ph, 4000);
                if (!ok) { fail("the state was not reached"); continue; }
                // the upset: one bit of one register inverted for this clock
                if (b < 8) { r->ergo_gather_seq__DOT__state__VforceVal = r->ergo_gather_seq__DOT__state ^ (1u << b); r->ergo_gather_seq__DOT__state__VforceEn = 0xff; }
                else if (b < 16) { r->ergo_gather_seq__DOT__state_n__VforceVal = r->ergo_gather_seq__DOT__state_n ^ (1u << (b - 8)); r->ergo_gather_seq__DOT__state_n__VforceEn = 0xff; }
                else if (b < 19) { r->ergo_gather_seq__DOT__phase_q__VforceVal = r->ergo_gather_seq__DOT__phase_q ^ (1u << (b - 16)); r->ergo_gather_seq__DOT__phase_q__VforceEn = 7; }
                else { r->ergo_gather_seq__DOT__phase_n__VforceVal = r->ergo_gather_seq__DOT__phase_n ^ (1u << (b - 19)); r->ergo_gather_seq__DOT__phase_n__VforceEn = 7; }
                t->req_valid = 1; t->col_commit = 1;                     // a request is waiting and the barrier is open: neither may be used
                comb();
                if (!t->fault) fail("upset: fault is not high in the clock of the upset");
                if (!t->gx_clear) fail("upset: the endpoint is not in clear in the clock of the upset");
                if (t->gx_loading || t->gx_phase_start || t->gx_output_enable || t->gx_local_valid) fail("upset: the endpoint is driven in the clock of the upset");
                if (t->req_ready || t->done || t->col_prepared) fail("upset: req_ready, done or col_prepared in the clock of the upset");
                long d0 = done_seen;
                step();
                r->ergo_gather_seq__DOT__state__VforceEn = 0; r->ergo_gather_seq__DOT__state_n__VforceEn = 0;
                r->ergo_gather_seq__DOT__phase_q__VforceEn = 0; r->ergo_gather_seq__DOT__phase_n__VforceEn = 0;
                for (int k = 0; k < 60; k++) {
                    comb();
                    if (!t->fault) { fail("upset: the fault did not stay"); break; }
                    if (t->req_ready || t->done || t->col_prepared || !t->gx_clear || t->gx_output_enable || t->gx_phase_start) { fail("upset: the sequencer went on after the upset"); break; }
                    if (!rd_zero()) { fail("upset: read data after the upset"); break; }
                    step();
                }
                if (done_seen != d0) fail("upset: done after the upset");
                t->req_valid = 0;
                run_en = false; step(); step(); comb(); if (!t->fault) fail("upset: the fault must hold until linked falls");
                run_en = true;
                cases++; if (fails != f0) { bad_cases++; sbad++; }
            }
            printf("  state %-5s: 22 bits, %ld not fail-closed\n", SN[si], sbad);
        }
        relink();
        if (!fails) { if (start(0, 1) && wait_done(3000)) check_result(); else fail("no collective after the last upset"); }
        printf("upset: %ld cases (%ld states x 22 register bits), %ld not fail-closed; %llu clocks; %s: %ld check(s) failed\n", cases, cases / 22, bad_cases, (unsigned long long)clk, fails ? "FAIL" : "PASS", fails);
    } else { printf("unknown mode\n"); return 2; }
    delete t;
    return fails ? 1 : 0;
}
