// tb_controls_ring: test (b) of revision 2's controls (worker the design team).
// Eight ergo_controls on one ring (controls_ring.sv). Every die is offered a token (tok_in_valid) on EVERY clock of
// the run, so any clock on which the egress gate is open shows up as token_valid.
//
// The testbench keeps its own permission flag per die, `may`: set only after it has, since the die's last
// revocation cause, (1) streamed that die's correct root blocks, (2) provisioned the weight key, (3) bound all
// eight dies and seen them linked. It clears `may` on every cause it injects (DENY = live low, a lane fault, a die
// fault, a wrong root block). Checked on every clock, for every die:
//   E1 token_valid -> may and live (no token without admission, key, link and operating permission)
//   E2 wkey_ready -> admitted and erased (the weight key only after the erase and admission)
//   E3 lane_key_valid -> keyed in the next clock, and lane_key == the provisioned key (the openers' key path)
//   E4 after `may` is set, a token is released within 4 clocks (the gate is not just closed for good)
//   P1 dp_permit (the datapath's permit, revision 3) is never 1 while zeroize is 1
//   P2 dp_permit == run_enable whenever fault is 0
//   P3 dp_permit is 0 in the clock after a clock with fault 1 (it falls one clock after a fault)
//   P4 dp_permit does not depend on die_fault in the same clock: with every die's die_fault inverted for one
//      evaluation, dp_permit is unchanged (in ergo_die_top a same-clock path would close the loop
//      run_enable -> permit -> K/V fault -> die_fault)
// Scenarios (in order): S0 no admission, S1 a wrong root block on die 2, S2 DENY on die 0 (K/V key rotation,
// zeroize length), S3 a lane fault on die 3 (revocation latch), S4 a die fault on die 5. After each cause the
// board does a group CLEAR (all live low for one clock) and brings every die up again, as the card does.
#include "Vcontrols_ring.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

static Vcontrols_ring* t;
static uint64_t clk = 0;
static long fails = 0;
static bool may[8];
static uint64_t tokens[8], gate_checks = 0;
static int zeroize_run[8], max_zeroize_run[8];
static uint8_t WKEY[32];
static std::vector<std::vector<uint32_t>> roots;   // 512-bit beats as 16 words (word 0 = bits 31:0)
static void fail(const char* what, int r) { fails++; if (fails < 40) printf("CHECK FAIL clock %llu die %d: %s\n", (unsigned long long)clk, r, what); }
static bool bit(uint32_t v, int i) { return (v >> i) & 1; }
static bool lane_key_ok(int r) {
    for (int w = 0; w < 8; w++) {
        uint32_t want = 0;
        for (int j = 0; j < 4; j++) want |= uint32_t(WKEY[31 - (4 * w + j)]) << (8 * j);   // big-endian 256-bit field
        if (t->lane_key[8 * r + w] != want) return false;
    }
    return true;
}
static uint8_t prev_lkv = 0, prev_fault = 0;
static uint64_t dp_window = 0, p_checks = 0;
static void step() {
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
        if (bit(t->lane_key_valid, r) && !lane_key_ok(r)) fail("E3 lane key differs from the provisioned key", r);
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
    }
    prev_lkv = t->lane_key_valid; prev_fault = t->fault;
    t->clk = 1; t->eval(); clk++;
}
static void run(int n) { for (int i = 0; i < n; i++) step(); }
template <class F> static bool wait_for(uint8_t mask, F sig, long limit) {
    for (long i = 0; i < limit; i++) { if ((sig() & mask) == mask) return true; step(); }
    return false;
}
static void group_clear() { t->live = 0; for (int r = 0; r < 8; r++) may[r] = false; step(); t->live = 0xFF; }
// One die up: sweeps finish 200 clocks after its zeroize falls; root blocks streamed; key; then (all dies) bind.
static bool bringup(int bad_block_die = -1) {
    t->erase_done_in = 0;
    long w = 0;
    while (t->zeroize && w < 40000) { step(); w++; }
    if (t->zeroize) { fail("zeroize never ended", -1); return false; }
    uint64_t z0 = clk;
    run(200);                                  // the die's sweeps (modelled): erase_done stays low meanwhile
    if (t->wkey_ready) fail("E2 key offered before the sweeps finished", -1);
    t->erase_done_in = 0xFFFF;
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
    if (!wait_for(ok, [] { return uint8_t(t->wkey_ready); }, 100)) { fail("weight key gate never ready", -1); return false; }
    t->wkey_valid = ok; step(); t->wkey_valid = 0; step();
    if ((t->keyed & ok) != ok) { fail("key not taken", -1); return false; }
    if (bad_block_die >= 0) { printf("  keyed 0x%02x (the die with the wrong root block is not offered a key); no bind\n", t->keyed); return false; }
    // bind every die; LKA1 handshakes with both neighbours
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;
    uint64_t l0 = clk;
    bool all = wait_for(0xFF, [] { return uint8_t(t->linked); }, 3000000);
    printf("  link: %s after %llu clocks (linked 0x%02x, fault 0x%02x)\n", all ? "all eight dies linked" : "NOT linked",
           (unsigned long long)(clk - l0), t->linked, t->fault);
    if (!all) return false;
    for (int r = 0; r < 8; r++) may[r] = true;
    uint64_t before[8]; memcpy(before, tokens, sizeof before);
    run(4);
    for (int r = 0; r < 8; r++) if (tokens[r] == before[r]) fail("E4 no token after full bring-up", r);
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
    t = new Vcontrols_ring;
    for (int w = 0; w < 8; w++) {
        uint32_t v = 0; for (int j = 0; j < 4; j++) v |= uint32_t(WKEY[31 - (4 * w + j)]) << (8 * j);
        t->wkey[w] = v;
        t->kv_emulation_seed[w] = 0x5eed0000u + w;   // FPGA/simulation emulation register, not entropy
    }
    t->rst_n = 0; t->live = 0xFF; t->die_fault = 0; t->lane_fault = 0; t->erase_done_in = 0; t->adm_data_valid = 0;
    t->wkey_valid = 0; t->tok_in_valid = 1; t->tok_in = 0x2A5A5; t->token_ready = 1; t->link_bind_valid = 0;
    for (int r = 0; r < 8; r++) may[r] = false;
    run(5); t->rst_n = 1;

    printf("S0: token offered on every clock, no admission data, no key, no bind (30,000 clocks)\n");
    run(30000);
    printf("S1: wrong root block on die 2 (others correct)\n");
    bringup(2);
    run(20000);
    group_clear();
    printf("S1: group CLEAR, bring-up with correct roots\n");
    if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }
    run(1000);
    std::vector<uint32_t> k1 = kv_key(0);
    bool kv1 = bit(t->kv_key_valid, 0);

    printf("S2: DENY on die 0 (live low for one clock)\n");
    may[0] = false; max_zeroize_run[0] = 0; t->live = 0xFE; t->eval();
    if (bit(t->token_valid, 0)) fail("S2 token in the DENY clock", 0);
    step(); t->live = 0xFF;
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
    group_clear(); printf("S3: group CLEAR, bring-up\n");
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
    group_clear(); printf("S4: group CLEAR, bring-up\n");
    if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }
    run(1000);

    printf("tokens released per die:");
    for (int r = 0; r < 8; r++) printf(" %llu", (unsigned long long)tokens[r]);
    printf("\ndp_permit: %llu die-clocks checked (P1-P4); dp_permit high with run_enable low on %llu die-clocks (the fault clocks)",
           (unsigned long long)p_checks, (unsigned long long)dp_window);
    printf("\n%llu clocks, %llu die-clocks checked; %s: %ld check(s) failed\n", (unsigned long long)clk, (unsigned long long)gate_checks,
           fails ? "FAIL" : "PASS", fails);
    delete t;
    return fails ? 1 : 0;
}
