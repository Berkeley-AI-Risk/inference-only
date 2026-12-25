// tb_controls_ring: the controls ring test.
// Eight ergo_controls on one ring (controls_ring.sv). Every die is offered a token (tok_in_valid) on EVERY clock of
// the run, so any clock on which the egress gate is open shows up as token_valid.
//
// The testbench keeps its own permission flag per die, `may`: set only after it has, since the die's last
// revocation cause, (1) streamed that die's correct root blocks, (2) provisioned the weight key, (3) bound all
// eight dies and seen them linked. It clears `may` on every cause it injects (DENY = live low, a lane fault, a die
// fault, a wrong root block). Checked on every clock, for every die:
//   E1 token_valid -> may and live (no token without admission, key, link and operating permission)
//   E2 wkey_ready -> admitted and erased (the weight key only after the erase and admission)
//   E3 lane_key_valid -> keyed in the next clock, and lane_key == the derived key (the openers' key path). The
//      openers get KDF(provisioned master; MODEL, LAYOUT, admit_digest, demo salt) (rtl/ergo_wkey_kdf.sv), which
//      build_controls.sh computes with sim/wkey_kdf.py (checked there against OpenSSL) and passes as LANE_KEY_HEX;
//      lane_key must never equal the provisioned master key itself
//   E4 after `may` is set, a token is released within 4 clocks (the gate is not just closed for good)
//   P1 dp_permit (the datapath's permit) is never 1 while zeroize is 1
//   P2 dp_permit == run_enable whenever fault is 0
//   P3 dp_permit is 0 in the clock after a clock with fault 1 (it falls one clock after a fault)
//   P4 dp_permit does not depend on die_fault in the same clock: with every die's die_fault inverted for one
//      evaluation, dp_permit is unchanged (in ergo_die_top a same-clock path would close the loop
//      run_enable -> permit -> K/V fault -> die_fault)
// run_enable and dp_permit are the true rails of token pairs
// (run_enable_n, dp_permit_n are the false rails). Also checked on every clock and die:
//   X1 the two rails of each pair are complementary (a healthy die never shows a disagreement)
//   X2 the one fault line: die_error shows on fault_out the next clock; it falls only after live or rst_n low;
//      it rises only after die_error, a stop or with a back-off; it is high in every back-off clock
//      (fault_out is end_q, "the session has ended", so "rises only after" also admits
//      die_error_b, the counter's self-fault, a lease that ran out, not ready at PIN_RUN_AT and not erased at
//      PIN_ERASE_AT)
//   X4 the three status pins equal the board's model (sim/pin_model.h) on every clock and die:
//      fault_out = end, run_enable_q rises at clock PIN_RUN_AT + 2 of the session unless it has ended, zeroize_q
//      falls at PIN_ERASE_AT + 2 unless it has ended, and the die's session clock sc_q counts the clocks since
//      rst_n and live rose (it reads nothing else). Each bring-up waits for clock PIN_RUN_AT + 2 (the board waits
//      for run_enable) and checks the pins of the dies that are up, and of the dies that are not.
// and at the end X3: the fault counters hold exactly the faults this bench caused (class D: one each on dies 2, 3
// and 5; class L: none anywhere), so a DENY, a CLEAR or a neighbour's fault costs a healthy die nothing.
// (The lease, the rate limiter, the counter's limits and the single-upset test are in tb_ctl_harden.cpp.)
// Scenarios (in order): S0 no admission, S1 a wrong root block on die 2, S2 DENY on die 0 (K/V key rotation,
// zeroize length), S3 a lane fault on die 3 (revocation latch), S4 a die fault on die 5. After each cause the
// board does a group CLEAR (all live low for one clock) and brings every die up again, as the card does.
// S0 also checks that the sweeps not ended at PIN_ERASE_AT end the session on every die; S5 die 6's
// lease is withheld until after PIN_RUN_AT (its session ends; a lease given later does not bring its pins back);
// S6 die 4's sweeps end only after PIN_ERASE_AT (its session ends; the other dies come up).
#include "Vcontrols_ring.h"
#include "verilated.h"
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>
#include "pin_model.h"
#ifndef PIN_RUN_DEF
#error "build with -DPIN_RUN_DEF and -DPIN_ERASE_DEF (build_controls.sh ring)"
#endif

static Vcontrols_ring* t;
static uint64_t clk = 0;
static long fails = 0;
static bool may[8];
static uint64_t tokens[8], gate_checks = 0;
static int zeroize_run[8], max_zeroize_run[8];
static uint8_t WKEY[32], LKEY[32];
#ifndef LANE_KEY_HEX
#error "build with -DLANE_KEY_HEX (build_controls.sh)"
#endif
static std::vector<std::vector<uint32_t>> roots;   // 512-bit beats as 16 words (word 0 = bits 31:0)
static void fail(const char* what, int r) { fails++; if (fails < 40) printf("CHECK FAIL clock %llu die %d: %s\n", (unsigned long long)clk, r, what); }
static bool bit(uint32_t v, int i) { return (v >> i) & 1; }
static bool lane_key_ok(int r) {
    for (int w = 0; w < 8; w++) {
        uint32_t want = 0;
        for (int j = 0; j < 4; j++) want |= uint32_t(LKEY[31 - (4 * w + j)]) << (8 * j);   // big-endian 256-bit field
        if (t->lane_key[8 * r + w] != want) return false;
    }
    return true;
}
static uint8_t prev_lkv = 0, prev_fault = 0;
static bool x2_started = false, x2_p_rst = false;
static uint8_t x2_p_live = 0, x2_p_de = 0, x2_p_st = 0, x2_p_fo = 0;
static uint64_t dp_window = 0, p_checks = 0;
static PinModel pm;
static int late_die = -1;                     // S6: this die's erase lines rise at clock PIN_ERASE_AT + 16 of its session
static void step() {
    if (late_die >= 0 && pm.age[late_die] >= uint64_t(PIN_ERASE_DEF + 16)) { t->erase_done_in |= 3u << (2 * late_die); late_die = -1; }
    t->clk = 0; t->eval();
    // checks on this clock's settled outputs
    for (int r = 0; r < 8; r++) {
        gate_checks++;
        if (bit(t->token_valid, r)) {
            tokens[r]++;
            if (!may[r]) fail("E1 token released without admission, key, link and permission", r);
            if (!bit(t->live, r)) fail("E1 token released while live is low", r);
            uint32_t tok = (t->token_out[(18 * r) / 32] >> ((18 * r) % 32));
            if ((18 * r) % 32 > 14) tok |= t->token_out[(18 * r) / 32 + 1] << (32 - (18 * r) % 32);
            if ((tok & 0x3FFFF) != t->tok_in) fail("E1 released token differs from the head's token", r);
        }
        if (bit(t->wkey_ready, r) && !(bit(t->admitted, r) && bit(t->erased, r) && bit(t->erased_b, r)))
            fail("E2 weight key offered before admission and erase", r);
        if (bit(t->lane_key_valid, r) && !lane_key_ok(r)) fail("E3 lane key differs from the derived key", r);
        if (bit(prev_lkv, r) && !bit(t->keyed, r)) fail("E3 key taken but keyed is low", r);
        if (bit(t->zeroize, r)) { zeroize_run[r]++; if (zeroize_run[r] > max_zeroize_run[r]) max_zeroize_run[r] = zeroize_run[r]; }
        else zeroize_run[r] = 0;
    }
    // P4: invert die_fault for one evaluation; dp_permit must not move
    uint8_t dp = t->dp_permit, df = t->die_fault;
    t->die_fault = uint8_t(~df); t->eval();
    uint8_t dp_flip = t->dp_permit;
    t->die_fault = df; t->eval();
    for (int r = 0; r < 8; r++) {
        p_checks++;
        if (bit(dp, r) && bit(t->zeroize, r)) fail("P1 dp_permit high while zeroize is high", r);
        if (!bit(t->fault, r) && bit(dp, r) != bit(t->run_enable, r)) fail("P2 dp_permit differs from run_enable with no fault", r);
        if (bit(prev_fault, r) && bit(dp, r)) fail("P3 dp_permit still high the clock after a fault", r);
        if (bit(dp_flip, r) != bit(dp, r)) fail("P4 dp_permit depends on die_fault in the same clock", r);
        if (bit(dp, r) && !bit(t->run_enable, r)) dp_window++;
        if (bit(t->run_enable, r) == bit(t->run_enable_n, r)) fail("X1 the run pair's rails agree", r);
        if (bit(dp, r) == bit(t->dp_permit_n, r)) fail("X1 the dp_permit pair's rails agree", r);
        // X2 (fault_out is a session-sticky register, not die_error itself): a fault on
        // die_error shows on fault_out the next clock; fault_out falls only after a clock with live or rst_n low;
        // it rises only after die_error or a stop, or with a back-off; it is high through every back-off clock
        if (x2_started) {
            bool held = x2_p_rst && bit(x2_p_live, r);
            if (bit(x2_p_de, r) && held && !bit(t->fault_out, r)) fail("X2 die_error did not show on fault_out the next clock", r);
            if (bit(x2_p_fo, r) && !bit(t->fault_out, r) && held) fail("X2 fault_out fell with live and rst_n high", r);
            if (!bit(x2_p_fo, r) && bit(t->fault_out, r) && !(bit(x2_p_de, r) || bit(x2_p_st, r) || bit(t->fc_backoff, r) || pm.n_c[r]))
                fail("X2 fault_out rose with no fault, stop, back-off, expiry, not ready at PIN_RUN_AT or not erased at PIN_ERASE_AT", r);
        }
        if (bit(t->fc_backoff, r) && !bit(t->fault_out, r)) fail("X2 fault_out low during a back-off", r);
    }
    x2_started = true; x2_p_rst = t->rst_n; x2_p_live = t->live; x2_p_de = t->die_error; x2_p_st = t->fc_stopped;
    x2_p_fo = t->fault_out;
    prev_lkv = t->lane_key_valid; prev_fault = t->fault;
    for (int r = 0; r < 8; r++) pm.pre(r, pin_in(t, r));
    t->clk = 1; t->eval(); clk++;
    for (int r = 0; r < 8; r++) { std::string e = pin_post(pm, t, r); if (!e.empty()) fail(("X4 " + e).c_str(), r); }
}
static void run(int n) { for (int i = 0; i < n; i++) step(); }
template <class F> static bool wait_for(uint8_t mask, F sig, long limit) {
    for (long i = 0; i < limit; i++) { if ((sig() & mask) == mask) return true; step(); }
    return false;
}
// (a CLEAR of one clock ends a revoked die's revocation only two clocks after live rose
// again: the pin is registered twice before the revocation latches read it. Its new session then starts with
// die_error high, which ends it (end_q). A CLEAR of 3 clocks or more starts it clean. S3 uses 3.)
static void group_clear(int clocks = 1) { t->live = 0; for (int r = 0; r < 8; r++) may[r] = false; run(clocks); t->live = 0xFF; }
// One die up: sweeps finish 200 clocks after its zeroize falls; root blocks streamed; key; then (all dies) bind.
// no_lease = the dies whose lease the bench withholds (auth_hold, set by the caller), late_erase = a
// die whose sweeps end only at clock PIN_ERASE_AT + 16 of its session; both must have ended their session at
// clock PIN_RUN_AT + 2, when the bring-up checks the pins of every die (X4).
// stale = the dies the bench revoked in the previous session, before a CLEAR of one clock (see group_clear): their
// new session has ended at its start, and they too must show it at PIN_RUN_AT + 2.
static bool bringup(int bad_block_die = -1, uint8_t no_lease = 0, int late_erase = -1, uint8_t stale = 0) {
    t->erase_done_in = 0;
    long w = 0;
    while (t->zeroize && w < 40000) { step(); w++; }
    if (t->zeroize) { fail("zeroize never ended", -1); return false; }
    uint64_t z0 = clk;
    run(200);                                  // the die's sweeps (modelled): erase_done stays low meanwhile
    if (t->wkey_ready) fail("E2 key offered before the sweeps finished", -1);
    t->erase_done_in = late_erase >= 0 ? uint16_t(0xFFFF & ~(3u << (2 * late_erase))) : uint16_t(0xFFFF);
    late_die = late_erase;
    printf("  before admission: adm_error 0x%02x fault 0x%02x admitted 0x%02x adm_data_ready 0x%02x zeroize 0x%02x\n",
           t->adm_error, t->fault, t->admitted, t->adm_data_ready, t->zeroize);
    // admission: each die takes its beats at its own pace
    int idx[8] = {0};
    int total = int(roots.size());
    uint64_t a0 = clk;
    for (long i = 0; i < 20000; i++) {
        t->adm_data_valid = 0; t->adm_data_last = 0;
        for (int r = 0; r < 8; r++) if (idx[r] < total) {
            t->adm_data_valid |= 1u << r;
            if (idx[r] % 2 == 1) t->adm_data_last |= 1u << r;
            for (int j = 0; j < 16; j++) t->adm_data[16 * r + j] = roots[idx[r]][j] ^ ((r == bad_block_die && idx[r] == 3 && j == 0) ? 1u : 0u);
        }
        t->clk = 0; t->eval();     // outputs are sampled with this clock's inputs (never after the edge)
        if (uint8_t(t->admitted | t->revoked) == 0xFF) break;
        uint8_t take = t->adm_data_valid & t->adm_data_ready;
        step();
        for (int r = 0; r < 8; r++) if (bit(take, r)) idx[r]++;
    }
    t->adm_data_valid = 0; t->clk = 0; t->eval();
    if (bad_block_die >= 0) {
        if (!bit(t->adm_error, bad_block_die) && !bit(t->revoked, bad_block_die)) fail("S1 wrong root block not detected", bad_block_die);
        printf("S1: die %d adm_error %d fault %d revoked %d permit %d; other dies admitted 0x%02x\n", bad_block_die,
               bit(t->adm_error, bad_block_die), bit(t->fault, bad_block_die), bit(t->revoked, bad_block_die),
               bit(t->permit, bad_block_die), t->admitted);
    } else if (t->admitted != 0xFF) { fail("admission did not complete", -1); return false; }
    printf("  admission: %llu clocks after the sweeps (zeroize ended at clock %llu)\n", (unsigned long long)(clk - a0), (unsigned long long)z0);
    // weight key: offered only when the gate shows ready; valid is held for one clock
    uint8_t ok = t->admitted & ~t->revoked;
    // (the gate also waits for admit_digest, about 114 clocks after admission here)
    if (!wait_for(ok, [] { return uint8_t(t->wkey_ready); }, 2000 + (late_erase >= 0 ? long(PIN_ERASE_DEF) + 100 : 0L))) { fail("weight key gate never ready", -1); return false; }
    t->wkey_valid = ok; step(); t->wkey_valid = 0; step();
    // (keyed rises once the derived key is delivered, about 410 clocks after the take)
    if (!wait_for(ok, [] { return uint8_t(t->keyed); }, 2000)) { fail("key not taken", -1); return false; }
    if (bad_block_die >= 0) { printf("  keyed 0x%02x (the die with the wrong root block is not offered a key); no bind\n", t->keyed); return false; }
    // bind every die; LKA1 handshakes with both neighbours
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;
    uint64_t l0 = clk;
    // E1 is a per-die property (run_enable uses the die's own `linked`). With LKA2-EPH the dies do not link in
    // the same clock, so a die may release from the clock its own linked bit is seen, not from the clock all eight are.
    bool all = false;
    for (long i = 0; i < 3000000; i++) {
        uint8_t l = uint8_t(t->linked);
        for (int r = 0; r < 8; r++) if (bit(l, r) && bit(ok, r)) may[r] = true;
        if (l == 0xFF) { all = true; break; }
        step();
    }
    printf("  link: %s after %llu clocks (linked 0x%02x, fault 0x%02x); bring-up: linked at clock %llu of the session (die 0)\n",
           all ? "all eight dies linked" : "NOT linked", (unsigned long long)(clk - l0), t->linked, t->fault, (unsigned long long)pm.age[0]);
    if (!all) return false;
    for (int r = 0; r < 8; r++) may[r] = true;
    uint64_t before[8]; memcpy(before, tokens, sizeof before);
    run(4);
    for (int r = 0; r < 8; r++) if (!bit(no_lease, r) && tokens[r] == before[r]) fail("E4 no token after full bring-up", r);
    // the board waits for clock PIN_RUN_AT + 2 of the session, when run_enable_q rises on every die
    // that was up at PIN_RUN_AT; a die that was not has ended its session (fault_out, zeroize_q high)
    auto min_age = [] { uint64_t a = pm.age[0]; for (int r = 1; r < 8; r++) a = std::min(a, pm.age[r]); return a; };
    if (min_age() >= uint64_t(PIN_RUN_DEF + 2)) fail("X4 this bench's bring-up is longer than PIN_RUN_AT", -1);
    while (min_age() < uint64_t(PIN_RUN_DEF + 2)) step();
    uint8_t down = uint8_t(no_lease | stale | (late_erase >= 0 ? 1u << late_erase : 0u)), up = uint8_t(~down);
    for (int r = 0; r < 8; r++) if (bit(stale, r) && !(pm.why[r] & PinModel::W_FAULT)) fail("X4 a stale revocation was expected to end this session", r);
    t->clk = 0; t->eval();
    printf("  clock PIN_RUN_AT + 2 = %lld of the session: run_enable_q 0x%02x fault_out 0x%02x zeroize_q 0x%02x (dies expected up 0x%02x)\n",
           (long long)(PIN_RUN_DEF + 2), t->run_enable_q, t->fault_out, t->zeroize_q, up);
    for (int r = 0; r < 8; r++) {
        if (bit(up, r) && !(bit(t->run_enable_q, r) && !bit(t->fault_out, r) && !bit(t->zeroize_q, r)))
            fail("X4 a die that is up does not show run_enable_q (and fault_out, zeroize_q low) at clock PIN_RUN_AT + 2", r);
        if (bit(down, r) && !(!bit(t->run_enable_q, r) && bit(t->fault_out, r) && bit(t->zeroize_q, r)))
            fail("X4 a die that was not up at PIN_RUN_AT (or not erased at PIN_ERASE_AT) does not show an ended session", r);
    }
    return true;
}
static std::vector<uint32_t> kv_key(int r) { std::vector<uint32_t> k(8); for (int w = 0; w < 8; w++) k[w] = t->kv_record_key[8 * r + w]; return k; }

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    std::ifstream f("src/test-roots.hex");
    std::string line;
    while (std::getline(f, line)) {
        if (line.size() < 128) continue;
        std::vector<uint32_t> b(16);
        for (int j = 0; j < 16; j++) b[15 - j] = uint32_t(std::stoul(line.substr(8 * j, 8), nullptr, 16));
        roots.push_back(b);
    }
    if (roots.size() != 4) { printf("need src/test-roots.hex (4 beats)\n"); return 2; }
    for (int i = 0; i < 32; i++) WKEY[i] = uint8_t(0xa0 + i);
    for (int i = 0; i < 32; i++) { unsigned v; sscanf(LANE_KEY_HEX + 2 * i, "%2x", &v); LKEY[i] = uint8_t(v); }
    if (!memcmp(LKEY, WKEY, 32)) { printf("LANE_KEY_HEX is the master key\n"); return 2; }
    t = new Vcontrols_ring;
    pm.T = PIN_RUN_DEF; pm.E = PIN_ERASE_DEF;
    printf("PIN_ERASE_AT %lld, PIN_RUN_AT %lld (build_controls.sh: just above this bench's longest bring-up)\n", (long long)PIN_ERASE_DEF, (long long)PIN_RUN_DEF);
    for (int w = 0; w < 8; w++) {
        uint32_t v = 0; for (int j = 0; j < 4; j++) v |= uint32_t(WKEY[31 - (4 * w + j)]) << (8 * j);
        t->wkey[w] = v; t->wkey_salt[w] = 0x5a175a17u;   // the demo salt 5a17..5a17
        t->kv_emulation_seed[w] = 0x5eed0000u + w;   // FPGA/simulation emulation register, not entropy
    }
    t->rst_n = 0; t->live = 0xFF; t->die_fault = 0; t->lane_fault = 0; t->erase_done_in = 0; t->adm_data_valid = 0;
    t->wkey_valid = 0; t->tok_in_valid = 1; t->tok_in = 0x2A5A5; t->token_ready = 1; t->link_bind_valid = 0;
    for (int r = 0; r < 8; r++) may[r] = false;
    run(5); t->rst_n = 1;

    printf("S0: token offered on every clock, no admission data, no key, no bind (30,000 clocks)\n");
    run(30000);
    // the sweeps (erase_done_in) never ended, so at clock PIN_ERASE_AT every die's session ended
    t->clk = 0; t->eval();
    printf("  after 30,000 clocks with the sweeps not ended (PIN_ERASE_AT %lld): fault_out 0x%02x zeroize_q 0x%02x run_enable_q 0x%02x\n",
           (long long)PIN_ERASE_DEF, t->fault_out, t->zeroize_q, t->run_enable_q);
    if (!(t->fault_out == 0xFF && t->zeroize_q == 0xFF && t->run_enable_q == 0)) fail("S0 not erased at PIN_ERASE_AT: the session did not end on every die", -1);
    printf("S1: wrong root block on die 2 (others correct)\n");
    bringup(2);
    run(20000);
    group_clear();
    printf("S1: group CLEAR (one clock), bring-up with correct roots (die 2's revocation is stale at the start of the session)\n");
    if (!bringup(-1, 0, -1, 0x04)) { printf("FAIL: bring-up\n"); return 1; }
    run(1000);
    std::vector<uint32_t> k1 = kv_key(0);
    bool kv1 = bit(t->kv_key_valid, 0);

    printf("S2: DENY on die 0 (live low for one clock)\n");
    may[0] = false; max_zeroize_run[0] = 0; t->live = 0xFE; t->eval();
    if (bit(t->token_valid, 0)) fail("S2 token in the DENY clock", 0);
    step(); t->live = 0xFF;
    // the die acts on the registered pin, two clocks after the pin; until then the
    // pairs stay closed (pin_ok) and no token leaves (E1 also checks every clock: may[0] is false)
    for (int i = 0; i < 3 && !bit(t->zeroize, 0); i++) { t->clk = 0; t->eval(); if (bit(t->token_valid, 0)) fail("S2 token between the DENY and the wipe", 0); step(); }
    if (!bit(t->zeroize, 0)) fail("S2 no wipe within 3 clocks of the DENY", 0);
    uint64_t d0 = clk;
    long kv_low = 0;
    while (bit(t->zeroize, 0) && clk < d0 + 40000) { if (!bit(t->kv_key_valid, 0)) kv_low++; step(); }
    run(100);
    std::vector<uint32_t> k2 = kv_key(0);
    printf("  die 0: zeroize held %d clocks; K/V key valid before %d, low for %ld clocks, valid after %d, rotated %d; admitted %d keyed %d linked %d\n",
           max_zeroize_run[0], kv1, kv_low, bit(t->kv_key_valid, 0), k1 != k2, bit(t->admitted, 0), bit(t->keyed, 0), bit(t->linked, 0));
    if (max_zeroize_run[0] < 8195) fail("S2 zeroize shorter than ZEROIZE_CLOCKS+1", 0);
    if (!(kv1 && kv_low > 0 && bit(t->kv_key_valid, 0) && k1 != k2)) fail("S2 K/V record key not rotated", 0);
    if (bit(t->admitted, 0) || bit(t->keyed, 0)) fail("S2 admission or key survived the DENY", 0);
    run(20000);
    group_clear(); printf("S2: group CLEAR, bring-up\n");
    if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }
    std::vector<uint32_t> k3 = kv_key(0);
    if (k3 == k2 || k3 == k1) fail("S2 K/V key repeated after the group CLEAR", 0);

    printf("S3: lane fault on die 3 (one clock)\n");
    may[3] = false; t->lane_fault = uint32_t(1) << (4 * 3 + 1); t->eval();
    if (bit(t->token_valid, 3)) fail("S3 token in the lane-fault clock", 3);
    step(); t->lane_fault = 0;
    run(30000);
    printf("  die 3: revoked %d permit %d die_error %d zeroize %d lane_session_n %d keyed %d\n", bit(t->revoked, 3), bit(t->permit, 3),
           bit(t->die_error, 3), bit(t->zeroize, 3), bit(t->lane_session_n, 3), bit(t->keyed, 3));
    if (!(bit(t->revoked, 3) && !bit(t->permit, 3) && !bit(t->lane_session_n, 3))) fail("S3 revocation not latched", 3);
    group_clear(3); printf("S3: group CLEAR (3 clocks: die 3's revocation ends while live is low), bring-up\n");
    if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }

    printf("S4: die fault on die 5 (one clock)\n");
    may[5] = false; t->die_fault = 1u << 5; t->eval();
    if (bit(t->token_valid, 5)) fail("S4 token in the die-fault clock", 5);
    int s4_dp0 = bit(t->dp_permit, 5), s4_re0 = bit(t->run_enable, 5);
    step(); t->die_fault = 0; t->clk = 0; t->eval();
    int s4_dp1 = bit(t->dp_permit, 5);
    printf("  die 5: in the fault clock run_enable %d dp_permit %d; the next clock dp_permit %d\n", s4_re0, s4_dp0, s4_dp1);
    if (!(s4_dp0 == 1 && s4_re0 == 0 && s4_dp1 == 0)) fail("S4 dp_permit not exactly one clock late", 5);
    run(30000);
    printf("  die 5: revoked %d permit %d die_error %d zeroize %d\n", bit(t->revoked, 5), bit(t->permit, 5), bit(t->die_error, 5), bit(t->zeroize, 5));
    if (!(bit(t->revoked, 5) && bit(t->zeroize, 5))) fail("S4 die fault did not revoke and zeroize", 5);
    group_clear(); printf("S4: group CLEAR (one clock), bring-up (die 5's revocation is stale at the start of the session)\n");
    if (!bringup(-1, 0, -1, 0x20)) { printf("FAIL: bring-up\n"); return 1; }
    run(1000);

    printf("S5: group CLEAR, bring-up with die 6's lease withheld until after PIN_RUN_AT\n");
    group_clear(); t->auth_hold = 0x40;
    if (!bringup(-1, 0x40)) { printf("FAIL: bring-up\n"); return 1; }
    t->auth_hold = 0;
    uint64_t s5_tok = tokens[6];
    run(20000);
    t->clk = 0; t->eval();
    printf("  die 6, 20,000 clocks after its lease was given: fault_out %d run_enable_q %d zeroize_q %d; tokens released meanwhile %llu (the pins report; the die's own pairs gate)\n",
           bit(t->fault_out, 6), bit(t->run_enable_q, 6), bit(t->zeroize_q, 6), (unsigned long long)(tokens[6] - s5_tok));
    if (!(bit(t->fault_out, 6) && !bit(t->run_enable_q, 6) && bit(t->zeroize_q, 6))) fail("S5 a lease given after PIN_RUN_AT brought the pins back", 6);
    printf("S6: group CLEAR, bring-up with die 4's sweeps ending at clock PIN_ERASE_AT + 16\n");
    group_clear();
    if (!bringup(-1, 0, 4)) { printf("FAIL: bring-up\n"); return 1; }
    run(1000);

    printf("fault counters (L, D) per die:");
    for (int r = 0; r < 8; r++) {
        unsigned l = unsigned(t->fc_l_count >> (8 * r)) & 0xFF, d = unsigned(t->fc_d_count >> (8 * r)) & 0xFF;
        printf(" (%u, %u)", l, d);
        if (l != 0 || d != ((r == 2 || r == 3 || r == 5) ? 1u : 0u)) fail("X3 fault counter differs from the faults caused", r);
    }
    printf("\n");
    printf("tokens released per die:");
    for (int r = 0; r < 8; r++) printf(" %llu", (unsigned long long)tokens[r]);
    printf("\ndp_permit: %llu die-clocks checked (P1-P4); dp_permit high with run_enable low on %llu die-clocks (the fault clocks)",
           (unsigned long long)p_checks, (unsigned long long)dp_window);
    printf("\n");
    pm.report("X4");
    printf("%llu clocks, %llu die-clocks checked; %s: %ld check(s) failed\n", (unsigned long long)clk, (unsigned long long)gate_checks,
           fails ? "FAIL" : "PASS", fails);
    delete t;
    return fails ? 1 : 0;
}
