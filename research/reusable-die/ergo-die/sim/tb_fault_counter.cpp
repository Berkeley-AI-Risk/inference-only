// tb_fault_counter: unit test of rtl/ergo_fault_counter.sv, alone.
// Built by build_controls.sh fcunit with L_LIMIT 3, D_LIMIT 5, FREE_FAULTS 1, BACKOFF_BASE_LOG2 4, BACKOFF_MAX_SHIFT 2,
// FORGIVE_TOKENS 8, NV_WRITE_CLOCKS 6. rst_n low stands for a power cycle: the emulated cell keeps its word.
// Each scenario is its own run of the program (argv[1]), so each starts from the cell's manufacture word.
//   open     U1 the allow pair opens only after the arm write is acknowledged and the cell shows armed = 1;
//            U2 a clean end writes armed = 0; a reset after it counts nothing
//   tear     U3 a fault, then a reset before the count's write is done: counted once (as an unclean end, in L:
//            UNCLEAN_L = 1); U4 a fault, the write done, then a reset: counted once;
//            U5 a reset in a clean open session: counted once, in L; U3b a class L fault cut before its write: L, and
//            the third L stops the counter (L_LIMIT 3)
//   queue U10 a fault while the first fault's record is being written and one after
//            it is written are both counted and written; `want` falling before the record is written closes the
//            pair at once and keeps it closed until the cell holds every count
//   timeout  U11 a write that is never acknowledged is a self-fault: the counter stops, and the next power-on
//            counts an unclean end
//   forgive  U6 FORGIVE_TOKENS clean tokens take one D count away; an L count is never taken away
//   limit    U7 D_LIMIT stops for good, through resets; (argv[2] = l) L_LIMIT the same
//   corrupt  U8 one flipped bit of the stored word: the die stops at the next power-on and stays stopped
//            (argv[2]: none = an L count bit; down = a D count bit after one recorded D fault, lowering the count;
//            copy = a bit of the complement copy only)
//   upset    U9 in an open session, one flipped bit of any flop of the counter closes the allow pair in that clock
//            or leaves it as it was with the counter still correct; it never opens a closed pair (checked in
//            the states idle, back-off and stopped)
// On every clock of every scenario: allow_a == allow_b (a healthy counter never disagrees with itself).
#include "Vergo_fault_counter.h"
#include "verilated.h"
#include "verilated_vpi.h"
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <map>
#include <string>
#include <vector>
#include <sys/wait.h>
#include <unistd.h>

static Vergo_fault_counter* t;
static uint64_t clk = 0;
static long fails = 0, open_clocks = 0;
static bool check_pair = true;
static const int NVW_CLOCKS = 6, FREE = 1, BASE = 4, SHIFT = 2, LL = 3, DL = 5, FORGIVE = 8;
static void fail(const char* w) { fails++; if (fails < 30) printf("CHECK FAIL clock %llu: %s\n", (unsigned long long)clk, w); }
static void expect(bool c, const char* w) { if (!c) fail(w); }
static vpiHandle H(const char* rel) {
    std::string n = std::string("TOP.ergo_fault_counter.") + rel;
    vpiHandle h = vpi_handle_by_name((PLI_BYTE8*)n.c_str(), nullptr);
    if (!h) { printf("VPI: no %s\n", n.c_str()); fflush(stdout); _exit(3); }
    return h;
}
static std::vector<uint32_t> vget(vpiHandle h) {
    int nw = (vpi_get(vpiSize, h) + 31) / 32; s_vpi_value v; v.format = vpiVectorVal; vpi_get_value(h, &v);
    std::vector<uint32_t> o(nw); for (int i = 0; i < nw; i++) o[i] = uint32_t(v.value.vector[i].aval); return o;
}
static void vput(vpiHandle h, const std::vector<uint32_t>& d) {
    std::vector<s_vpi_vecval> vv(d.size()); for (size_t i = 0; i < d.size(); i++) { vv[i].aval = PLI_INT32(d[i]); vv[i].bval = 0; }
    s_vpi_value v; v.format = vpiVectorVal; v.value.vector = vv.data(); vpi_put_value(h, &v, nullptr, vpiNoDelay);
}
static void flip(vpiHandle h, int b) { auto d = vget(h); d[b / 32] ^= 1u << (b % 32); vput(h, d); }
static bool cell_armed() { return vget(H("emu.cell_emu.cell_q"))[0] & 1; }
static uint32_t state() { return vget(H("state_q"))[0]; }
static bool is_open() { return t->allow_a && t->allow_b; }
static void step() {
    t->clk = 0; t->eval();
    if (check_pair && t->allow_a != t->allow_b) fail("allow_a != allow_b in a healthy counter");
    if (is_open()) { open_clocks++; if (check_pair && state() == 0x55 && !cell_armed()) fail("U1 the pair is open while the cell does not show armed = 1"); }
    t->clk = 1; t->eval(); clk++;
}
static void run(long n) { for (long i = 0; i < n; i++) step(); }
static bool until(bool (*c)(), long lim) { for (long i = 0; i < lim; i++) { t->clk = 0; t->eval(); if (c()) return true; step(); } return false; }
static void power_cycle() { t->rst_n = 0; t->want = 0; run(3); t->rst_n = 1; }
static long long backoff(int total) { if (total <= FREE) return 0; int sh = total - FREE - 1; if (sh > SHIFT) sh = SHIFT; return 1LL << (BASE + sh); }
static bool open_session() { t->want = 1; return until(is_open, 5000); }
static void clean_end() { t->want = 0; run(NVW_CLOCKS + 6); }
static void fault(bool l) { (l ? t->fault_l : t->fault_d) = 1; step(); t->fault_l = 0; t->fault_d = 0; }
static int finish(const char* n) { printf("fcunit %s: %llu clocks; %s: %ld check(s) failed\n", n, (unsigned long long)clk, fails ? "FAIL" : "PASS", fails); return fails ? 1 : 0; }

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    setvbuf(stdout, nullptr, _IOLBF, 0);
    std::string m = argc > 1 ? argv[1] : "";
    t = new Vergo_fault_counter;
    t->rst_n = 0; t->want = 0; t->fault_l = 0; t->fault_d = 0; t->token_taken = 0; run(3); t->rst_n = 1;
    if (m == "open") {
        run(50);
        expect(!is_open() && open_clocks == 0, "U1 closed without want");
        uint64_t c0 = clk; t->want = 1;
        expect(until(is_open, 1000), "U1 opens on want");
        printf("U1: open %llu clocks after want (the arm write takes %d); cell armed %d\n", (unsigned long long)(clk - c0), NVW_CLOCKS, cell_armed());
        expect(clk - c0 >= uint64_t(NVW_CLOCKS), "U1 not before the arm write");
        run(100); clean_end();
        expect(!is_open() && !cell_armed(), "U2 a clean end closes and writes armed = 0");
        power_cycle(); run(50);
        printf("U2: after a clean end and a power cycle: counts L %u D %u\n", t->l_count, t->d_count);
        expect(t->l_count == 0 && t->d_count == 0, "U2 a clean end counts nothing");
        return finish("open");
    }
    if (m == "tear") {
        expect(open_session(), "opens"); run(20);
        fault(false); run(2);                        // the count's write has started and is not done
        power_cycle(); run(40);
        printf("U3: fault, power cut %d clocks later: counts L %u D %u\n", 3, t->l_count, t->d_count);
        expect(t->d_count == 0 && t->l_count == 1, "U3 counted once (an unclean end, class L)");
        expect(open_session(), "opens"); run(20);
        fault(false); run(NVW_CLOCKS + 8);           // the write is done
        power_cycle(); run(40);
        printf("U4: fault, write done, power cut: counts L %u D %u\n", t->l_count, t->d_count);
        expect(t->d_count == 1 && t->l_count == 1, "U4 counted once");
        run(100);
        expect(open_session(), "opens"); run(20);
        power_cycle(); run(100);
        printf("U5: power cut in a clean open session: counts L %u D %u\n", t->l_count, t->d_count);
        expect(t->d_count == 1 && t->l_count == 2, "U5 an unclean end is one L count");
        expect(open_session(), "opens"); run(20);
        fault(true); run(2); power_cycle(); run(100);
        printf("U3b: class L fault, power cut before the write is done: counts L %u D %u (recorded as an unclean end, class L); stopped %d\n",
               t->l_count, t->d_count, t->stopped);
        expect(t->d_count == 1 && t->l_count == 3, "U3b counted once, in L");
        t->want = 1; run(500);
        expect(t->stopped && !is_open(), "U3b the third L stops the counter (L_LIMIT 3)");
        return finish("tear");
    }
    if (m == "queue") {
        expect(open_session(), "opens"); run(20);
        fault(false); run(2);                                 // first fault: its write is in flight
        fault(false); run(1); fault(true); run(1);            // a D and an L fault during the write
        run(NVW_CLOCKS * 3 + 20);                             // the first write, then the rewrite
        uint32_t x = vget(H("emu.cell_emu.cell_q"))[0];
        printf("U10: three faults, two during the first write: counts L %u D %u; cell L %u D %u armed %u; open %d\n", t->l_count, t->d_count,
               (x >> 9) & 0xFF, (x >> 1) & 0xFF, x & 1, is_open());
        expect(t->d_count == 2 && t->l_count == 1 && ((x >> 9) & 0xFF) == 1 && ((x >> 1) & 0xFF) == 2 && !(x & 1), "U10 every fault counted and written");
        fault(false); run(NVW_CLOCKS * 2 + 10);              // after the record is written (F_DEAD): counted and written
        x = vget(H("emu.cell_emu.cell_q"))[0];
        printf("U10: a fourth fault after the record: counts L %u D %u; cell L %u D %u\n", t->l_count, t->d_count, (x >> 9) & 0xFF, (x >> 1) & 0xFF);
        expect(t->d_count == 3 && ((x >> 1) & 0xFF) == 3, "U10 a fault after the record is counted and written");
        // want falls in the clock after a fault, before its record is written: the pair closes at once
        t->want = 0; run(long(backoff(4)) + 4 * NVW_CLOCKS + 40);
        t->want = 1; expect(open_session(), "opens again"); run(10);
        uint64_t o0 = open_clocks;
        fault(false); t->want = 0; step();
        long open_after = 0, ck = 0;
        while (!(vget(H("state_q"))[0] == 0x2D || t->stopped) && ck < 20 * NVW_CLOCKS) { t->clk = 0; t->eval(); open_after += is_open(); step(); ck++; }
        x = vget(H("emu.cell_emu.cell_q"))[0];
        printf("U10: want fell one clock after a fault: open for %ld of the %ld clocks until the back-off (record written then: D %u)\n",
               open_after, ck, (x >> 1) & 0xFF);
        expect(open_after == 0 && ((x >> 1) & 0xFF) == 4, "U10 the pair stays closed until the fault is written");
        (void)o0;
        return finish("queue");
    }
    if (m == "timeout") {
        expect(open_session(), "opens"); run(20);
        fault(false);
        long n = 0;
        while (!t->stopped && n < 1000) { vput(H("emu.cell_emu.left_q"), {5u}); step(); n++; }   // the cell never finishes
        printf("U11: a write that never ends: stopped after %ld clocks (NV_TIMEOUT %d); open %d\n", n, 4 * NVW_CLOCKS + 16, is_open());
        expect(t->stopped && !is_open() && n <= 4 * NVW_CLOCKS + 20, "U11 the write's time-out stops the counter");
        power_cycle(); run(100);
        printf("U11: after a power cycle: counts L %u D %u, stopped %d\n", t->l_count, t->d_count, t->stopped);
        expect(t->l_count == 1, "U11 the cut write is an unclean end at the next power-on");
        return finish("timeout");
    }
    if (m == "forgive") {
        for (int k = 0; k < 2; k++) { expect(open_session(), "opens"); run(10); fault(false); run(NVW_CLOCKS + 8); t->want = 0; run(4); run(long(backoff(k + 1)) + 8); }
        expect(open_session(), "opens"); run(10); fault(true); run(NVW_CLOCKS + 8); t->want = 0; run(4); run(long(backoff(3)) + 8);
        printf("U6: before: counts L %u D %u\n", t->l_count, t->d_count);
        expect(t->d_count == 2 && t->l_count == 1, "two D and one L recorded");
        expect(open_session(), "opens");
        for (int i = 0; i < FORGIVE; i++) { t->token_taken = 1; step(); t->token_taken = 0; step(); }
        printf("U6: after %d tokens: L %u D %u\n", FORGIVE, t->l_count, t->d_count);
        expect(t->d_count == 1 && t->l_count == 1, "U6 one D forgiven per FORGIVE_TOKENS");
        for (int i = 0; i < 3 * FORGIVE; i++) { t->token_taken = 1; step(); t->token_taken = 0; step(); }
        printf("U6: after %d more: L %u D %u\n", 3 * FORGIVE, t->l_count, t->d_count);
        expect(t->d_count == 0 && t->l_count == 1, "U6 D down to zero, L never forgiven");
        clean_end(); power_cycle(); run(100);
        expect(t->d_count == 0 && t->l_count == 1, "U6 the forgiven count is what the cell holds");
        return finish("forgive");
    }
    if (m == "limit") {
        bool l = argc > 2 && argv[2][0] == 'l';
        int lim = l ? LL : DL;
        for (int k = 1; k <= lim; k++) {
            if (!open_session()) { fail("the session did not open"); break; }
            run(10); fault(l); run(NVW_CLOCKS + 8);
            if (k < lim) {
                expect(is_open(), "the pair stays open after a counted fault until want falls");
                t->want = 0; run(2);
                long long n = 0; t->want = 1;
                while (!is_open() && n < 100000) { step(); n++; }
                printf("  fault %d: counts L %u D %u; %lld clocks from want to open (back-off %lld)\n", k, t->l_count, t->d_count, n, backoff(k));
                expect(n >= backoff(k) + NVW_CLOCKS && n <= backoff(k) + NVW_CLOCKS + 8, "back-off then the arm write");
                t->want = 0; run(NVW_CLOCKS + 8);
            }
        }
        printf("U7: at the limit: stopped %d, open %d\n", t->stopped, is_open());
        expect(t->stopped && !is_open(), "U7 stopped at the limit");
        long o = open_clocks;
        for (int i = 0; i < 4; i++) { power_cycle(); t->want = 1; run(2000); expect(t->stopped, "U7 stopped after a power cycle"); }
        expect(open_clocks == o, "U7 never open again");
        return finish(l ? "limit l" : "limit d");
    }
    if (m == "corrupt") {
        // argv[2]: which flip. none = bit 12 (an L count bit: the count rises past L_LIMIT, so the limit alone would
        // also stop the die); "down" = one D fault recorded first, then bit 1 (D's lowest bit), so the stored count
        // falls to 0, the direction an attacker wants; "copy" = bit 12 + 17 (the complement copy only; the counts
        // themselves still read the same). "down" and "copy" are stopped only by the power-on check (F5).
        std::string v = argc > 2 ? argv[2] : "";
        int bit = 12;
        if (v == "down") {
            expect(open_session(), "opens"); run(10); fault(false); run(NVW_CLOCKS + 8); t->want = 0; run(NVW_CLOCKS + 8);
            power_cycle(); run(50);
            printf("U8 down: one D fault recorded: counts L %u D %u\n", t->l_count, t->d_count);
            expect(t->d_count == 1 && t->l_count == 0, "U8 down: the D fault is stored");
            bit = 1;
        } else if (v == "copy") bit = 12 + 17;
        else if (!v.empty()) { printf("corrupt: unknown variant %s\n", v.c_str()); return 2; }
        expect(open_session(), "opens"); run(10); clean_end();
        flip(H("emu.cell_emu.cell_q"), bit);
        printf("U8%s%s: bit %d of the stored word flipped\n", v.empty() ? "" : " ", v.c_str(), bit);
        power_cycle(); t->want = 1; run(500);
        printf("U8: one bit of the stored word flipped: stopped %d open %d\n", t->stopped, is_open());
        expect(t->stopped && !is_open(), "U8 a word that fails its check stops the die");
        long o = open_clocks;
        for (int i = 0; i < 3; i++) { power_cycle(); t->want = 1; run(500); }
        expect(t->stopped && open_clocks == o, "U8 for good");
        return finish("corrupt");
    }
    if (m == "upset") {
        // closed states: no single flip may open the pair. open state: a flip closes the pair or changes nothing seen.
        const char* regs[] = {"state_q", "l_q", "l_qn", "d_q", "d_qn", "tok_q", "armed_q", "armed_qn", "rem_q", "el_q", "goal_q", "fg_q", "fg_qn",
                              "wr_busy_q", "wr_busy_qn", "wto_q", "wto_qn", "snap_q", "snap_qn", "cm_q", "cm_qn", "fpl_q", "fpl_qn", "fpd_q", "fpd_qn",
                              "emu.cell_emu.cell_q", "emu.cell_emu.pend_q", "emu.cell_emu.left_q", "emu.cell_emu.busy_q", "emu.cell_emu.wr_done"};
        auto sweep = [&](const char* name, bool closed, int window) {
            long n = 0, opened = 0, closed_n = 0;
            for (const char* r : regs) {
                int w = vpi_get(vpiSize, H(r));
                for (int b = 0; b < w; b++) {
                    fflush(stdout); pid_t p = fork();
                    if (p == 0) { check_pair = false; open_clocks = 0; flip(H(r), b); long any = 0, all = 1;
                        for (int i = 0; i < window; i++) { t->clk = 0; t->eval(); any += is_open(); all = all && is_open(); t->clk = 1; t->eval(); }
                        _exit(closed ? (any ? 1 : 0) : (all ? 0 : 2)); }
                    int st = 0; waitpid(p, &st, 0); n++;
                    if (WEXITSTATUS(st) == 1) { opened++; printf("  OPENED by %s bit %d in %s\n", r, b, name); }
                    if (WEXITSTATUS(st) == 2) closed_n++;
                }
            }
            printf("U9 %-34s %ld flips: opened a closed pair %ld; closed an open pair %ld\n", name, n, opened, closed_n);
            if (opened) fail("U9 a single flip opened the allow pair");
        };
        run(40); sweep("idle (no want)", true, 40);
        expect(open_session(), "opens"); run(10); sweep("open session", false, 40);
        fault(false); run(NVW_CLOCKS + 8); t->want = 0; run(3);
        expect(open_session(), "opens"); run(10); fault(false); run(NVW_CLOCKS + 8); t->want = 0; run(4);
        t->want = 1; run(3);
        expect(t->backing_off, "in a back-off");
        sweep("back-off (want high, 8 clocks)", true, 8);     // the back-off has about 11 clocks left, then the arm write
        for (int k = 2; k < DL; k++) { if (!open_session()) break; run(10); fault(false); run(NVW_CLOCKS + 8); t->want = 0; run(4); }
        t->want = 1; run(200);
        expect(t->stopped, "stopped");
        sweep("stopped (want high)", true, 40);
        return finish("upset");
    }
    printf("usage: Vergo_fault_counter open|tear|queue|timeout|forgive|limit [l]|corrupt|upset\n");
    return 2;
}
