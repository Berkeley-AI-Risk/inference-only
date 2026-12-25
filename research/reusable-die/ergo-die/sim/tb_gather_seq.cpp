// tb_gather_seq: unit test of ergo_gather_seq against a model of its endpoint. The model stands for gather_rank as seen at the gx_* ports (it is NOT the hardened
// module: the ring test uses that). It checks the sequencer's side of the protocol and, above all, the refusal rule
// on many random request streams.
//   N  NONCE: every exchange that reaches the endpoint (clear low) has a (generation, position, layer, stage) that
//      was not used since `linked` last fell, and link_sequence 0. Kept as a set in the testbench, independent of
//      the RTL's rule.
//   R  the sequencer faults exactly when the testbench's copy of the rule refuses (repeat, order, words, stage,
//      position bit 15), and after a refusal the endpoint stays in clear until `linked` falls.
//   P  protocol: the fields are constant while clear is low; clear is high for at least one clock between two
//      exchanges; loading delivers exactly 2 * half words, lane 0 then lane 1, word i from ld_idx i (zero past the
//      request's count); phase_start only when filled, phases 0..6 in order, each after the previous one is done
//      on both lanes; output_enable only after phase 6; done once per exchange and only then.
//   D  data: every (origin, word) read returns the model's word two clocks later, rd_data_b the word rd_half
//      further on; zero past the count; zero whenever no result is held (from the clock after the result ends).
//   T  time-out: for about one accepted request in forty the model never finishes one phase on one lane. The
//      sequencer must raise `fault` exactly COL_TIMEOUT + 2 clocks after the request was accepted, not before,
//      never give `done`, and hold the endpoint in clear and the fault until `linked` falls. (The unit build has
//      COL_TIMEOUT = COL_TIMEOUT_DEF, 3,000, far above the model's longest exchange.)
//   leaky  (third argument) the endpoint model returns its scratch words whatever output_enable and the count
//      are, so the D zero checks rest on the sequencer's own masks alone.
//   rail   (third argument; the page check) single faults on the run pair (run_enable,
//      run_enable_n) instead of the request streams: from reset, the decision off or on, one rail stuck (off: t at 1 or
//      f at 0; on: t at 0 or f at 1). Each case must raise `fault` within 2 clocks and never show req_ready while the
//      decision is off or the rails disagree with it from 2 clocks on. Exit 0 when all four pass (RAIL_PASS).
//   tb_gather_seq [requests] [seed] [leaky|rail]
#include "Vergo_gather_seq.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <random>
#include <set>
#include <string>
#include <tuple>
#ifndef COL_TIMEOUT_DEF
#define COL_TIMEOUT_DEF 65536
#endif
static bool leaky = false, m_hang = false; static int hang_phase = 0, hang_lane = 0;
static Vergo_gather_seq* t;
static uint64_t clk = 0;
static long fails = 0;
static std::mt19937_64 rng(1);
static void fail(const char* w) { fails++; if (fails < 40) printf("CHECK FAIL clock %llu: %s\n", (unsigned long long)clk, w); }
static bool bit(uint32_t v, int i) { return (v >> i) & 1; }
static uint32_t pat(int origin, int idx, int w, uint32_t salt) { return uint32_t(origin * 0x9E3779B1u) ^ uint32_t(idx * 0x85EBCA6Bu) ^ uint32_t(w * 0xC2B2AE35u) ^ salt; }
// ---- endpoint model ----
static const int RANK = 3;
static bool m_clear_prev = true, m_ready_out = false;
static int m_loaded[2], m_phase_next, m_wait[2];
static bool m_phase_run, m_done[2], m_all_done;
static uint32_t m_scr[2][8][64][8];
static uint32_t salt = 0;
struct Fields { uint32_t gen; int pos, layer, stage, half; uint32_t seq; bool operator!=(const Fields& o) const { return gen != o.gen || pos != o.pos || layer != o.layer || stage != o.stage || half != o.half || seq != o.seq; } };
static Fields m_f;
static std::set<std::tuple<uint32_t, int, int, int>> seen;
static long exchanges = 0;
// ---- request under way (testbench's knowledge) ----
static int cur_words = 0; static bool expect_run = false;
static int ld_idx_prev = 0;
static bool res_held = false; static uint64_t res_end = 0;
static int h_words = 0; static uint32_t h_salt = 0;   // the held result's collective
static int rd_pipe_o[2], rd_pipe_i[2]; static bool rd_pipe_v[2];
static long done_seen = 0;

static Fields fields() { return {uint32_t(t->gx_generation) | (uint32_t(t->gx_generation_high) << 16), t->gx_position, t->gx_layer_id, t->gx_stage_id, t->gx_half_words, t->gx_link_sequence}; }
static void model_comb() {   // endpoint outputs from the model state and this clock's gx inputs
    bool en = !t->gx_clear;
    uint8_t lr = 0, fl = 0, pd = 0;
    for (int d = 0; d < 2; d++) {
        if (en && t->gx_loading && m_loaded[d] < t->gx_half_words) lr |= 1u << d;
        if (m_loaded[d] == t->gx_half_words) fl |= 1u << d;
        if (en && m_done[d]) pd |= 1u << d;
    }
    t->gx_local_ready = lr; t->gx_filled = fl; t->gx_phase_done = pd;
    for (int d = 0; d < 2; d++) for (int w = 0; w < 8; w++)
        t->gx_result_data[8 * d + w] = (leaky || (en && t->gx_output_enable && t->gx_read_index < t->gx_half_words)) ?
            m_scr[d][t->gx_read_origin][t->gx_read_index][w] : 0;
}
static void model_edge() {   // called before the clock edge with settled signals
    bool en = !t->gx_clear;
    if (!en) {
        m_loaded[0] = m_loaded[1] = 0; m_phase_next = 0; m_phase_run = false; m_done[0] = m_done[1] = false; m_all_done = false;
    } else {
        Fields f = fields();
        if (m_clear_prev) {      // clear just fell: a new exchange
            m_f = f; exchanges++;
            auto key = std::make_tuple(f.gen, f.pos, f.layer, f.stage);
            if (seen.count(key)) fail("N an exchange reuses (generation, position, layer, stage) under the same link masters");
            seen.insert(key);
            if (f.seq != 0) fail("N link_sequence not zero");
            if (!expect_run) fail("R an exchange started for a request the rule refuses (or without a request)");
            if (f.half != (cur_words + 1) / 2) fail("P half_words is not ceil(words / 2)");
            for (int d = 0; d < 2; d++) for (int o = 0; o < 8; o++) for (int i = 0; i < 64; i++) for (int w = 0; w < 8; w++)
                m_scr[d][o][i][w] = (o != RANK && i < f.half && (d * f.half + i) < cur_words) ? pat(o, d * f.half + i, w, salt) : 0;
        } else if (f != m_f) fail("P a frame field changed while the endpoint was enabled");
        for (int d = 0; d < 2; d++) if (bit(t->gx_local_valid, d)) {
            if (!bit(t->gx_local_ready, d)) fail("P local_valid without local_ready");
            else {
                int i = d * f.half + m_loaded[d];
                if (ld_idx_prev != i) fail("P a word was loaded out of order");
                for (int w = 0; w < 8; w++) {
                    uint32_t want = i < cur_words ? pat(RANK, i, w, salt) : 0;
                    if (t->gx_local_data[8 * d + w] != want) { fail("P loaded word differs from the payload"); break; }
                    m_scr[d][RANK][m_loaded[d]][w] = t->gx_local_data[8 * d + w];
                }
                m_loaded[d]++;
            }
        }
        if (t->gx_local_valid == 3) fail("P both lanes loaded in one clock");
        if (t->gx_phase_start) {
            if (m_loaded[0] != f.half || m_loaded[1] != f.half) fail("P phase_start before both lanes are filled");
            if (t->gx_phase != m_phase_next) fail("P phase out of order");
            if (m_phase_next > 0 && !(m_done[0] && m_done[1])) fail("P phase_start before the previous phase was done");
            if (m_phase_next > 6) fail("P more than seven phases");
            if (t->gx_loading) fail("P loading during a phase");
            m_phase_run = true; m_done[0] = m_done[1] = false; m_wait[0] = 1 + int(rng() % 12); m_wait[1] = 1 + int(rng() % 12);
            m_phase_next++;
        } else if (m_phase_run) {
            for (int d = 0; d < 2; d++) if (!m_done[d] && !(m_hang && m_phase_next == hang_phase && d == hang_lane) && --m_wait[d] <= 0) m_done[d] = true;
            if (m_done[0] && m_done[1]) { m_phase_run = false; if (m_phase_next == 7) m_all_done = true; }
        }
        if (t->gx_output_enable && !m_all_done) fail("P output_enable before the seventh phase was done (the result would miss origins; the lane does not count phases)");
    }
    m_clear_prev = !en;
}
static bool rd_zero() { for (int w = 0; w < 8; w++) if (t->rd_data[w] || t->rd_data_b[w]) return false; return true; }
static bool run_en = true, linked = true;
static int rail_t = -1, rail_f = -1;        // rail test: a stuck value of run_enable / run_enable_n (-1: none)
static void step() {
    t->run_enable = rail_t >= 0 ? rail_t : run_en; t->run_enable_n = rail_f >= 0 ? rail_f : !run_en; t->linked = linked;
    for (int w = 0; w < 8; w++) t->ld_data[w] = ld_idx_prev < 128 ? pat(RANK, ld_idx_prev, w, salt) : 0;
    t->rd_origin = int(rng() & 7); t->rd_idx = int(rng() & 0x7f);
    t->clk = 0; t->eval(); model_comb(); t->eval(); model_comb(); t->eval();
    // read data check: the address of two clocks ago
    if (res_held && rd_pipe_v[1]) {
        int o = rd_pipe_o[1], i = rd_pipe_i[1], half = (h_words + 1) / 2;
        for (int w = 0; w < 8; w++) {
            uint32_t want = i < h_words ? pat(o, i, w, h_salt) : 0;
            uint32_t want_b = (i < half && i + half < h_words) ? pat(o, i + half, w, h_salt) : 0;
            if (t->rd_data[w] != want || t->rd_data_b[w] != want_b) { fail("D read word differs"); break; }
        }
        if (t->rd_half != half) fail("D rd_half");
    }
    if (!res_held && clk >= res_end + 1 && !rd_zero()) fail("D read data not zero while no result is held");
    if (t->done) {
        done_seen++;
        if (!m_all_done || !expect_run) fail("P done without seven finished phases");
        res_held = true; h_words = cur_words; h_salt = salt;
    }
    bool take = t->req_valid && t->req_ready;
    if (take || !run_en || (t->rd_release && res_held)) { if (res_held) res_end = clk; res_held = false; }
    rd_pipe_o[1] = rd_pipe_o[0]; rd_pipe_i[1] = rd_pipe_i[0]; rd_pipe_v[1] = rd_pipe_v[0] && res_held;
    rd_pipe_o[0] = t->rd_origin; rd_pipe_i[0] = t->rd_idx; rd_pipe_v[0] = res_held;
    model_edge();
    ld_idx_prev = t->ld_idx;
    t->clk = 1; t->eval(); clk++;
}
int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    long requests = argc > 1 ? atol(argv[1]) : 20000;
    rng.seed(argc > 2 ? strtoull(argv[2], nullptr, 0) : 1);
    leaky = argc > 3 && std::string(argv[3]) == "leaky";
    long timeouts = 0;
    if (argc > 3 && std::string(argv[3]) == "rail") {
        struct C { const char* name; bool on; int st, sf; } cs[] = {{"off, run_enable stuck at 1", false, 1, -1},
            {"off, run_enable_n stuck at 0", false, -1, 0}, {"on, run_enable stuck at 0", true, 0, -1}, {"on, run_enable_n stuck at 1", true, -1, 1}};
        int bad = 0;
        for (auto& c : cs) {
            t = new Vergo_gather_seq; clk = 0;
            run_en = c.on; linked = true; rail_t = c.st; rail_f = c.sf;
            t->rst_n = 0; t->req_valid = 1; t->rd_release = 0; t->col_commit = 1; t->gx_fault = 0;
            t->ses_generation = 5; t->req_position = 0; t->req_layer = 0; t->req_stage = 0; t->req_words = 4;
            step(); step(); t->rst_n = 1;
            long fault_at = -1, ready_late = 0, ready_off = 0;
            for (int k = 0; k < 200; k++) {
                t->clk = 0; t->eval(); model_comb(); t->eval();
                if (t->fault && fault_at < 0) fault_at = k;
                if (t->req_ready && !c.on) ready_off++;
                if (t->req_ready && k >= 2) ready_late++;
                step();
            }
            bool ok = fault_at >= 0 && fault_at <= 2 && ready_off == 0 && ready_late == 0;
            printf("RAIL %-32s fault from clock %ld; req_ready while off %ld clocks, from clock 2 %ld clocks: %s\n", c.name, fault_at, ready_off, ready_late, ok ? "PASS" : "FAIL");
            bad += !ok; delete t;
        }
        printf("run pair single faults: 4 cases; %s: %d check(s) failed\n%s\n", bad ? "FAIL" : "PASS", bad, bad ? "RAIL_FAIL" : "RAIL_PASS");
        return bad ? 1 : 0;
    }
    t = new Vergo_gather_seq;
    t->rst_n = 0; t->req_valid = 0; t->rd_release = 0; t->col_commit = 1; t->gx_fault = 0;
    step(); step(); t->rst_n = 1;
    // the testbench's copy of the rule
    bool last_valid = false; uint64_t last_hi = 0; uint32_t used = 0;
    uint32_t gen = 5; int pos = 0, layer = 0;
    long accepted = 0, refused = 0, relinks = 0, aborted = 0, refused_kind[6] = {0};
    for (long n = 0; n < requests && fails == 0; n++) {
        // choose a request: mostly a legal next one, sometimes an illegal one
        int kind = int(rng() % 16);
        uint32_t g = gen; int p = pos, l = layer, s = int(rng() % 32), words = 1 + int(rng() % 128);
        if (rng() % 3 == 0) words = 1 + int(rng() % 6);
        if (kind == 0) { if (++layer > 64) { layer = 0; pos++; } l = layer; }
        else if (kind == 1) { pos++; layer = 0; p = pos; l = 0; }
        else if (kind == 2 && (rng() & 3) == 0) { gen++; pos = 0; layer = 0; g = gen; p = 0; l = 0; }
        else if (kind == 3) { l = layer > 0 ? layer - 1 - int(rng() % layer) : 0; }                 // layer goes down (or a repeat at layer 0)
        else if (kind == 4) { p = pos > 0 ? pos - 1 : 0; }                                           // position goes down
        else if (kind == 5 && (rng() & 1)) { g = gen - 1; }                                          // generation goes down
        else if (kind == 6 && (rng() & 3) == 0) { words = (rng() & 1) ? 0 : 129 + int(rng() % 127); }
        else if (kind == 7 && (rng() & 3) == 0) { s = 32 + int(rng() % 224); }
        else if (kind == 8 && (rng() & 7) == 0) { p = pos | 0x8000; }
        // the rule
        uint64_t hi = (uint64_t(g) << 24) | (uint64_t(p & 0xffff) << 8) | uint64_t(l);
        bool same = last_valid && hi == last_hi;
        int why = words == 0 || words > 128 ? 0 : (p & 0x8000) ? 1 : s >= 32 ? 2 : (last_valid && hi < last_hi) ? 3 : (same && ((used >> s) & 1)) ? 4 : -1;
        expect_run = why < 0; cur_words = words; salt = uint32_t(rng());
        t->ses_generation = g; t->req_position = p; t->req_layer = l; t->req_stage = s; t->req_words = words;
        t->req_valid = 1;
        long guard = 0; bool took = false;
        while (!took && guard++ < 1000) { t->clk = 0; t->eval(); model_comb(); t->eval(); took = t->req_ready; step(); }
        t->req_valid = 0;
        if (!took) { fail("request never ready"); break; }
        if (!expect_run) {
            refused++; refused_kind[why]++;
            for (int i = 0; i < 40; i++) { step(); if (!t->gx_clear) fail("R the endpoint left clear after a refused request"); if (t->done) fail("R done after a refused request"); }
            if (!t->fault) fail("R a refused request did not raise fault");
            if (t->req_ready) fail("R ready while faulted");
            // the die revokes: run_enable falls, later linked falls (new masters): the history ends
            run_en = false; step(); step(); if (!t->fault) fail("R fault must hold until linked falls");
            linked = false; step(); step(); if (t->fault) fail("fault must clear when linked falls");
            linked = true; run_en = true; seen.clear(); last_valid = false; used = 0; relinks++;
            gen = 5 + uint32_t(rng() % 3); pos = int(rng() % 100); layer = int(rng() % 60);
            step();
            continue;
        }
        if (t->fault) fail("R fault on a legal request");
        last_hi = hi; used = (same ? used : 0) | (1u << s); last_valid = true;
        layer = l; pos = p; gen = g;
        long d0 = done_seen;
        bool abort = (rng() % 40) == 0; long abort_at = 2 + long(rng() % 150);
        if (!abort && (rng() % 40) == 0) {      // T: one phase never finishes on one lane
            m_hang = true; hang_phase = 1 + int(rng() % 7); hang_lane = int(rng() & 1);
            uint64_t acc = clk - 1;             // the clock the request was accepted in
            while (clk < acc + uint64_t(COL_TIMEOUT_DEF) + 2) { if (t->fault) { fail("T fault before the bound"); break; } step(); }
            if (!t->fault) fail("T no fault COL_TIMEOUT + 2 clocks after the request was accepted");
            if (done_seen != d0) fail("T done on a collective that could not finish");
            for (int i = 0; i < 20; i++) { step(); if (!t->gx_clear) fail("T the endpoint left clear after the time-out"); if (t->done) fail("T done after the time-out"); if (t->req_ready) fail("T ready while faulted"); }
            run_en = false; step(); step(); if (!t->fault) fail("T fault must hold until linked falls");
            linked = false; step(); step(); if (t->fault) fail("fault must clear when linked falls");
            linked = true; run_en = true; seen.clear(); last_valid = false; used = 0; relinks++; m_hang = false; timeouts++;
            gen = 5 + uint32_t(rng() % 3); pos = int(rng() % 100); layer = int(rng() % 60);
            step();
            continue;
        }
        guard = 0;
        while (done_seen == d0 && guard++ < 4000) {
            if (abort && guard == abort_at) {     // the die loses run_enable mid-exchange (with or without losing the link)
                bool relink = rng() & 1;
                run_en = false; if (relink) linked = false;
                step(); step(); run_en = true; linked = true;
                if (relink) { seen.clear(); last_valid = false; used = 0; relinks++; }
                aborted++; step();
                if (!t->gx_clear) fail("P endpoint not in clear after run_enable fell");
                break;
            }
            step();
        }
        if (done_seen == d0 && !(abort && guard >= abort_at)) { fail("no done"); break; }
        if (done_seen != d0) {
            accepted++;
            int hold = int(rng() % 30); for (int i = 0; i < hold; i++) step();
            if ((rng() % 8) == 0) { t->rd_release = 1; step(); t->rd_release = 0; step(); step(); step(); if (!t->gx_clear) fail("P endpoint not in clear after rd_release"); }
        }
    }
    printf("%ld requests%s: %ld ran to done, %ld refused (words %ld, position bit 15 %ld, stage >= 32 %ld, order %ld, stage reuse %ld), %ld aborted by run_enable, %ld timed out at COL_TIMEOUT = %d; %ld exchanges reached the endpoint; %ld re-links; %llu clocks; %s: %ld check(s) failed\n",
           requests, leaky ? " (leaky endpoint model)" : "", accepted, refused, refused_kind[0], refused_kind[1], refused_kind[2], refused_kind[3], refused_kind[4], aborted, timeouts, COL_TIMEOUT_DEF, exchanges, relinks,
           (unsigned long long)clk, fails ? "FAIL" : "PASS", fails);
    delete t;
    return fails ? 1 : 0;
}
