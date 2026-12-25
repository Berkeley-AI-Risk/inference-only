// tb_link_ring: the die-link ring test.
// Eight link endpoints on one ring (link_ring.sv): ergo_controls + ergo_gather_seq, or ergo_peer_stub where the
// build's STUB_MASK says so. Real bring-up on every die (erase, root admission, weight key, bind and handshake), then
// collectives.   tb_link_ring SCENARIO [seed] [barrier]
//
// Checked on every clock and every die (step()):
//   Z  rd_data and rd_data_b are zero unless the die has raised `done` for a collective and has not yet accepted
//      the next request, been released or lost run_enable. While no verification read is running the testbench
//      drives RANDOM read addresses into every die, so a result that became readable early, or after a fault,
//      would show here.
//   D  `done` is raised only for a die with an accepted, unfinished request.
// Checked per collective (run_col + verify): every die that finished reads every word of every origin (its own
// included) equal to the payload the testbench gave that origin, rd_data_b equal to the word rd_half further on,
// and zero past the last word.
// Share binding (a build with BIND_DEF = 1): every die's sequencer needs the token of each new position.
// The testbench gives it in the clock the die accepts the first request of a (generation, position) it has not just
// used (its model of the sequencer's rule), the same token to every die: tok_of(generation, position). Every
// scenario then runs with the commit unit's flits on the links and the verification before `done`.
// Two more checks run in every scenario of a BIND build:
//   C  commit first: a die offers a data unit's flit of a collective only after it has taken both neighbours'
//      commitment frames of that collective (two flits each) and both neighbours have taken its own.
//   T  transcript: after every collective that all eight dies asked alike and finished, every die's transcript
//      (`chain`) equals the model's (sim/link_bind_model.h, tied to sim/link_bind_model.py by tb_link_bind_hash's
//      mode `model`): the tokens, every die's root over its payload, and the chaining.
//
// DETECTION TESTS.   tb_link_ring SCENARIO [seed] [barrier] [detect|control] [case]
// One die is the compromised die. The bench alters a word in that die's lane scratch (VPI; link_ring.sv says how)
// after the die received and checked it and before the die seals it for the next die, and puts the true word back
// once the next die holds the altered one. So the compromised die passes its own check, every frame on every link
// is correctly sealed, and the dies further along that ring direction hold a word their origin never sent.
//   relay    (a) one word of a relayed half-share
//   commit   (b) a relayed commitment on one ring direction; a die that sends two different commitments of its own
//   token    (c) one die is given another token for a position; one die asks another position
//   stale    (d) a relayed half-share and its commitment replaced by the ones the origin sent for the same
//                position, layer and stage under the generation before; one die is given the generation before
//   oneword  (e) a relayed sum-of-squares partial; the zero fill word of a one-word collective (the other lane's
//                word, which is no part of the share); a relayed head candidate. The
//                overlapped check (OVERLAP = 1) hashes the fill as received, so there the fill case is caught too.
// Forgery cases:
//   forge    the compromised die alters a relayed word AND puts the root recomputed over the altered share as that
//            lane's copy of the origin's commitment (the strongest single-die relay forgery)
//   forgeseu the same, and one upset (VPI) of the binding's rr_cceq on the first die after the compromised one, at the
//            origin's root (also: SEU=1 with forge). The two-rail verdict must still fault every affected die
//   pad      a padding slot of the units' interleave (LU > 1), altered in a relay die
//   parseu   one upset of a register that bounds the reads (words_q, half_q, hw_q, use_q) after done
//   scrseu   one upset of a scratch word after done (another origin's, the die's own), then a read of it
// Mode detect (default; the design as built): every honest die that holds an altered word or commitment must latch
// its sequencer fault and revoke, and must not raise `done`; a die that does finish must read every word equal to the
// origin's payload (check Z, on every clock, already says nothing is readable before `done`). Cases marked "frames"
// (another position, another generation) are caught by gather_lane's frame checks with or without the binding.
// Mode control (a build in which the binding's compare is disabled: mutant bind_nocheck or chain_notoken of
// build_link.sh, or the base design with BIND = 0): the run PASSES only if the same corruption went UNDETECTED:
// the affected dies raise `done` without a fault and read the altered word (or, for a commitment, hold two
// different copies; for a token, hold another transcript). The zero-fill case and the "frames" cases expect the
// same in both modes. `case` runs one case of the scenario (default: all).
#include "Vlink_ring.h"
#include "verilated.h"
#include "verilated_vpi.h"
#include "link_bind_model.h"
#include <functional>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <random>
#include <string>
#include <vector>

#ifndef COL_TIMEOUT_DEF
#define COL_TIMEOUT_DEF 65536
#endif
#ifndef LU_DEF
#define LU_DEF 1                        // link units per die (link_ring LU)
#endif
#ifndef BIND_DEF
#define BIND_DEF 0                      // 1: the ring is built with the share binding (link_ring BIND)
#endif
// flits per phase and receive lane of a 64-word collective: each unit sends one frame of ceil(32 / LU) words and its
// header (33 with one unit); with the share binding the commit unit adds a header and one word
static const int FPP = LU_DEF * (1 + (32 + LU_DEF - 1) / LU_DEF) + (BIND_DEF ? 2 : 0);
static const int NU_DEF = LU_DEF + (BIND_DEF ? 1 : 0);   // endpoint units per die (the unit tags 0 .. NU_DEF - 1)
static Vlink_ring* t;
static uint64_t clk = 0;
static long fails = 0;
static std::mt19937_64 rng(1);
static std::vector<std::vector<uint32_t>> roots;
#ifndef OVL_DEF
#define OVL_DEF 1
#endif
static uint8_t STUBS = 0;

static uint32_t PL[8][128][8];          // the payload each die offers for the current collective
static bool resvalid[8];                // the die holds a finished result (testbench's model)
static uint64_t res_end[8];             // clock at which resvalid last fell
static bool pending[8];                 // accepted request, no done yet
static bool scanning = false;           // verification reads own the read address
static uint64_t t_acc[8], t_done[8], t_tx[8];   // t_tx: first flit offered after the accept (0: none yet)
static long done_count[8];
static uint64_t fire_cnt[16];           // accepted flits per die and receive lane
static bool saw_tx[16];                 // a flit was offered on this die's transmit lane
static bool saw_fault[8], saw_seq_fault[8];
static long zero_checks = 0;
// link tamper: flip bit tbit of flit number tflit (counted from tcount0) offered to die tdie on lane tlane
static int tdie = -1, tlane = 0, tbit = 0; static uint64_t tflit = 0; static bool tdone = false; static uint64_t tclock = 0;
static bool tunit = false;              // the tamper inverts the flit's unit tag (bit 0) instead of a data bit
static bool tinv = false; static uint64_t tinv_clock = 0;   // the inverted tag names no unit (>= NU_DEF), first offered at this clock
static uint64_t t_dief[8];              // clock of each die's first fault since the last bring-up

static void fail(const char* what, int r) { fails++; if (fails < 60) printf("CHECK FAIL clock %llu die %d: %s\n", (unsigned long long)clk, r, what); }
static bool bit(uint32_t v, int i) { return (v >> i) & 1; }
static void set8(QData& f, int r, int v) { f = (f & ~(QData(0xff) << (8 * r))) | (QData(v & 0xff) << (8 * r)); }
static int get8(QData f, int r) { return int((f >> (8 * r)) & 0xff); }
static void set_rd(int r, int origin, int idx) {
    t->rd_origin = (t->rd_origin & ~(7u << (3 * r))) | (uint32_t(origin & 7) << (3 * r));
    t->rd_idx = (t->rd_idx & ~(QData(0x7f) << (7 * r))) | (QData(idx & 0x7f) << (7 * r));
}
static bool rd_zero(int r) {
    for (int w = 0; w < 8; w++) if (t->rd_data[8 * r + w] || t->rd_data_b[8 * r + w]) return false;
    return true;
}
static void serve() {
    for (int r = 0; r < 8; r++) {
        int idx = int((t->pl_idx >> (7 * r)) & 0x7f);
        for (int w = 0; w < 8; w++) t->pl_data[8 * r + w] = PL[r][idx][w];
    }
}
// flit insertion: record the flit number cap_at on lane ilane, offer it again when the lane has taken inj_at flits
static int ilane = -1; static uint64_t cap_at = 0, inj_at = 0; static bool cap_have = false, inj_done = false; static uint32_t cap[8];
static long inj_taken = 0; static uint64_t inj_clock = 0;
static uint64_t t_seqf[8];              // clock of each die's first sequencer fault since the last bring-up
static bool tok_lastv[8]; static uint64_t tok_last[8];
static uint64_t tok_writes = 0;
static uint32_t tok_of(uint64_t key) { return uint32_t((key * 0x9e3779b97f4a7c15ull) >> 40) % 262144u; }
static uint32_t tok_xor[8];             // detection test (c): die r is given tok_of(..) ^ tok_xor[r]
// ---- check C (commit first) ----
static int cm_rx[8][2], cm_tx[8][2];    // commitment flits of the running collective taken by die r on lane d / taken from it
static long cf_checks = 0;
static int wire_tag(int k) { return int((t->wire_unit[k / 4] >> (8 * (k % 4))) & 0xff); }
// ---- check T (the transcript against the model) ----
typedef lbm::W BW;
static BW mchain; static bool mchain_ok = false, mkey_v = false; static uint64_t mkey = 0; static long chain_checks = 0;
static BW die_chain(int r) { BW c; for (int w = 0; w < 8; w++) c[w] = t->chain[8 * r + w]; return c; }
// ---- the bench's hand inside one die's lane scratch (the compromised die of the detection tests) ----
static const int MAXW = 64 / LU_DEF;    // words per origin in a data unit's lane (ergo_controls: LINK_MAX_WORDS / LINK_UNITS)
static vpiHandle scr_arr[8][LU_DEF + 1][2];
static vpiHandle scr_slot(int die, int unit, int lane, int origin, int j) {
    vpiHandle& a = scr_arr[die][unit][lane];
    if (!a) {
        char n[200];
        snprintf(n, sizeof n, "TOP.link_ring.dies[%d].g.%sc.units[%d].frames.links[%d].lane.scratch", die, (STUBS >> die) & 1 ? "s." : "", unit, lane);
        a = vpi_handle_by_name((PLI_BYTE8*)n, nullptr);
        if (!a) { printf("no VPI handle for %s (the build needs --vpi and sim/link_tamper.vlt)\n", n); exit(2); }
    }
    vpiHandle w = vpi_handle_by_index(a, origin * (unit < LU_DEF ? MAXW : 1) + j);
    if (!w) { printf("no VPI handle for a scratch word\n"); exit(2); }
    return w;
}
// the compromised lane's sender state (gather_lane tx): with OVERLAP a die copies the halves of a phase out of its
// scratch in the window after the phase, so the bench alters a relayed word only once that window is over (the lane
// has started the next phase and has not yet read the word to send it) and puts the true word back when the lane has
// sent it. What the next die receives is the altered word, correctly sealed.
static vpiHandle tx_arr[8][LU_DEF + 1][2];
static int tx_get(int die, int unit, int lane) {
    vpiHandle& a = tx_arr[die][unit][lane];
    if (!a) {
        char n[200];
        snprintf(n, sizeof n, "TOP.link_ring.dies[%d].g.%sc.units[%d].frames.links[%d].lane.tx", die, (STUBS >> die) & 1 ? "s." : "", unit, lane);
        a = vpi_handle_by_name((PLI_BYTE8*)n, nullptr);
        if (!a) { printf("no VPI handle for %s (the build needs --vpi and sim/link_tamper.vlt)\n", n); exit(2); }
    }
    s_vpi_value v; v.format = vpiIntVal; vpi_get_value(a, &v); return v.value.integer;
}
static const int TX_DONE = 0x66;
// the sequencer's state and phase of a full die (link_tamper.vlt makes them readable)
static int seq_get(int die, const char* var) {
    char n[200]; snprintf(n, sizeof n, "TOP.link_ring.dies[%d].g.seq.%s", die, var);
    vpiHandle a = vpi_handle_by_name((PLI_BYTE8*)n, nullptr);
    if (!a) { printf("no VPI handle for %s (the build needs --vpi and sim/link_tamper.vlt)\n", n); exit(2); }
    s_vpi_value v; v.format = vpiIntVal; vpi_get_value(a, &v); vpi_release_handle(a); return v.value.integer;
}
static const int SEQ_S_EXCH = 0x4B;
static BW scr_get(int die, int unit, int lane, int origin, int j) {
    vpiHandle w = scr_slot(die, unit, lane, origin, j);
    s_vpi_value v; v.format = vpiVectorVal; vpi_get_value(w, &v);
    BW o; for (int i = 0; i < 8; i++) o[i] = v.value.vector[i].aval;
    vpi_release_handle(w); return o;
}
static void scr_put(int die, int unit, int lane, int origin, int j, const BW& x) {
    vpiHandle w = scr_slot(die, unit, lane, origin, j);
    s_vpi_vecval nv[8]; for (int i = 0; i < 8; i++) { nv[i].aval = x[i]; nv[i].bval = 0; }
    s_vpi_value v; v.format = vpiVectorVal; v.value.vector = nv; vpi_put_value(w, &v, nullptr, vpiNoDelay);
    vpi_release_handle(w);
}
// the place of payload word i of a `words`-word share: ergo_gather_seq's interleave (unit k % LU, word k / LU of the
// lane's half, k the index inside the half)
struct Slot { int unit, lane, j; };
static Slot slot_of(int i, int words) { int half = (words + 1) / 2, lane = i >= half, k = i - lane * half; return {k % LU_DEF, lane, k / LU_DEF}; }
static const BW ZW{};
struct Tamper {
    int die, unit, lane, origin, j;     // the word of `origin` in the compromised die's scratch
    int mode;                           // 0: altered when the slot holds `expect`; 1: when it changes to a new non-zero
                                        // word (a commitment); 2: held at `value` from now on (a zero fill word)
    BW expect; bool use_value; BW value; int flipbit;
    int state = 0;                      // 0 armed; 1 altered; 2 the next die on the lane holds the altered word and
                                        // the compromised die's own copy is the true word again
    BW snap, truth, bad; uint64_t t_alter = 0, t_seen = 0;
    int gate = 0;                       // relayed word (die != origin, modes 0, 1): 0 not arrived; 1 arrived, the
                                        // lane's phase not complete; 2 complete (tx T_DONE), the window may read it
    bool restored = false, seen = false, left = false;   // left: the lane's tx was out of T_DONE since the alteration
    std::function<BW(const BW&)> valfn;  // The altered value computed at alteration time from the true one
    int phase_gate = -1;                // >= 0: altered in the first clock the die's sequencer is in S_EXCH of this
                                        // phase (the phase after the one that brought the word: its window is over,
                                        // its lane has not sent it yet), whatever the slot holds then
};
static std::vector<Tamper> tampers;
static long tamper_marks = 0;           // leftover slots of the next die replaced by a marker (see tamper_step)
static void tamper_step() {             // after a clock edge
    for (auto& T : tampers) {
        if (T.state == 2) continue;
        BW cur = scr_get(T.die, T.unit, T.lane, T.origin, T.j);
        if (T.state == 0) {
            bool go = T.mode == 0 ? cur == T.expect : T.mode == 1 ? (cur != T.snap && cur != ZW) : true;
            if (T.phase_gate >= 0) go = seq_get(T.die, "state") == SEQ_S_EXCH && seq_get(T.die, "phase_q") == T.phase_gate;
            if (!go) continue;
            if (T.phase_gate < 0 && T.mode != 2 && T.die != T.origin) {         // a relayed word: after the die's window, before it is sent
                int tx = tx_get(T.die, T.unit, T.lane);
                if (T.gate == 0) T.gate = 1;
                if (T.gate == 1 && tx == TX_DONE) T.gate = 2;
                if (!(T.gate == 2 && tx != TX_DONE)) continue;
            }
            T.truth = T.mode == 2 ? ZW : cur;
            T.bad = cur;
            if (T.valfn) T.bad = T.valfn(cur); else if (T.use_value) T.bad = T.value; else T.bad[T.flipbit / 32] ^= 1u << (T.flipbit % 32);
            scr_put(T.die, T.unit, T.lane, T.origin, T.j, T.bad); T.state = 1; T.t_alter = clk;
            // The bench knows that the next die has the altered word when that die's slot holds it. In the replay
            // case the next die's slot still holds that very value from the earlier collective (scratch is not swept
            // between collectives). That leftover is overwritten by the frame of this phase before anything reads
            // it, so the bench may replace it by a marker without changing what the die does.
            int n = T.lane == 0 ? (T.die + 1) & 7 : (T.die + 7) & 7;
            if (scr_get(n, T.unit, T.lane, T.origin, T.j) == T.bad) {
                BW mk = T.bad; for (int w = 0; w < 8; w++) mk[w] = ~mk[w];
                scr_put(n, T.unit, T.lane, T.origin, T.j, mk); tamper_marks++;
            }
        } else {
            if (T.mode == 2 && cur != T.bad) scr_put(T.die, T.unit, T.lane, T.origin, T.j, T.bad);
            int n = T.lane == 0 ? (T.die + 1) & 7 : (T.die + 7) & 7;
            // the true word back once the next die holds the altered one, or once this lane has sent it (tx back in
            // T_DONE: the word was read in T_FILL), so the compromised die's own window never reads the altered word
            if (!T.seen && scr_get(n, T.unit, T.lane, T.origin, T.j) == T.bad) { T.seen = true; T.t_seen = clk; }
            int tx = T.mode != 2 ? tx_get(T.die, T.unit, T.lane) : TX_DONE;
            if (tx != TX_DONE) T.left = true;
            if (!T.restored && (T.seen || (T.mode != 2 && T.left && tx == TX_DONE))) {
                scr_put(T.die, T.unit, T.lane, T.origin, T.j, T.truth); T.restored = true;
            }
            if (T.seen && T.restored) T.state = 2;
        }
    }
}
static std::function<void()> arm_hook;  // run_col calls it once the collective's payloads are set
// ---- One single-event upset of the binding's 1-bit register rr_cceq (link_share_bind_ov) on one die ----
static int seu_die = -1, seu_origin = -1; static bool seu_done = false; static uint64_t seu_clock = 0;
static vpiHandle seu_h(int die, const char* var) {
    char n[200]; snprintf(n, sizeof n, "TOP.link_ring.dies[%d].g.seq.binding_ov.b.%s", die, var);
    vpiHandle a = vpi_handle_by_name((PLI_BYTE8*)n, nullptr);
    if (!a) { printf("no VPI handle for %s\n", n); exit(2); }
    return a;
}
static int seu_get(vpiHandle a) { s_vpi_value v; v.format = vpiIntVal; vpi_get_value(a, &v); return v.value.integer; }
static void seu_step() {
    if (seu_die < 0 || seu_done) return;
    static vpiHandle hv = nullptr, ho = nullptr, hc = nullptr; static int hd = -1;
    if (hd != seu_die) { hv = seu_h(seu_die, "rr_ver"); ho = seu_h(seu_die, "rr_o"); hc = seu_h(seu_die, "rr_cceq"); hd = seu_die; }
    int ver = seu_get(hv), o = seu_get(ho), cc = seu_get(hc);
    for (int s = 0; s < 2; s++) if (((ver >> s) & 1) && ((o >> (3 * s)) & 7) == seu_origin && !((cc >> s) & 1)) {
        s_vpi_value v; v.format = vpiIntVal; v.value.integer = cc | (1 << s); vpi_put_value(hc, &v, nullptr, vpiNoDelay);
        seu_done = true; seu_clock = clk;
        printf("  SEU: die %d, rr_cceq[%d] (root of origin %d, copies differ) flipped 0 -> 1 once at clock %llu\n", seu_die, s, seu_origin, (unsigned long long)clk);
        return;
    }
}
// one pair of 16-lane masks per clock, including idle clocks.
static std::vector<uint32_t>* route_trace = nullptr;

static void step() {
    if (!scanning) for (int r = 0; r < 8; r++) set_rd(r, int(rng() & 7), int(rng() & 0x7f));
    t->inj = 0;
    if (ilane >= 0 && cap_have && !inj_done && fire_cnt[ilane] == inj_at) { t->inj = 1u << ilane; for (int w = 0; w < 8; w++) t->inj_data[w] = cap[w]; }
    t->uflip = 0;
    if (tdie >= 0 && !tdone && fire_cnt[2 * tdie + tlane] == tflit) {
        if (tunit) { t->uflip = 1u << (2 * tdie + tlane); t->flip = 0; } else { t->flip = 1u << (2 * tdie + tlane); t->flip_bit = tbit; }
    } else t->flip = 0;
    t->clk = 0; t->eval();
    if (t->uflip && !tinv) {            // is the flit now offered on that link given a tag that names no unit?
        int i = 2 * tdie + tlane, from = tlane == 0 ? (tdie + 7) & 7 : (tdie + 1) & 7;
        if (((t->tx_offer >> (2 * from + tlane)) & 1) && (wire_tag(i) ^ 1) >= NU_DEF) { tinv = true; tinv_clock = clk; }
    }
    if (BIND_DEF) {
        t->tok_valid = 0;
        for (int r = 0; r < 8; r++) {
            if (!bit(t->linked, r)) tok_lastv[r] = false;
            if (!(bit(t->req_valid, r) && bit(t->req_ready, r))) continue;
            bool frames = bit(STUBS, r) && !bit(t->use_tb, r);     // a stub that follows the frames asks what they say
            uint64_t pos = frames ? (t->n_position[r / 2] >> (16 * (r % 2))) & 0xffff : (t->req_position[r / 2] >> (16 * (r % 2))) & 0xffff;
            uint64_t key = (uint64_t(frames ? t->n_generation[r] : t->ses_generation[r]) << 16) | pos;
            if (!tok_lastv[r] || key != tok_last[r]) { t->tok_valid |= 1u << r; t->tok_data[r] = tok_of(key) ^ tok_xor[r]; tok_writes++; }
            tok_lastv[r] = true; tok_last[r] = key;
        }
        t->eval();
    }
    serve(); t->eval();
    if (route_trace) route_trace->push_back((uint32_t(t->tx_offer) << 16) | t->rx_fire);
    for (int r = 0; r < 8; r++) {
        if (!bit(t->run_enable, r)) { if (resvalid[r]) res_end[r] = clk; resvalid[r] = false; pending[r] = false; }
        if (bit(t->done, r)) {
            if (!pending[r]) fail("D done without an accepted, unfinished request", r);
            pending[r] = false; resvalid[r] = true; t_done[r] = clk; done_count[r]++;
        }
        if (bit(t->req_valid, r) && bit(t->req_ready, r)) {
            if (resvalid[r]) res_end[r] = clk;
            resvalid[r] = false; pending[r] = true; t_acc[r] = clk; t_tx[r] = 0;
            cm_rx[r][0] = cm_rx[r][1] = cm_tx[r][0] = cm_tx[r][1] = 0;
        }
        if (BIND_DEF && pending[r]) for (int d = 0; d < 2; d++) {     // C: the link out of die r on lane d
            int k = d == 0 ? 2 * ((r + 1) & 7) : 2 * ((r + 7) & 7) + 1;
            if (((t->tx_offer >> (2 * r + d)) & 1) && wire_tag(k) < LU_DEF) {
                cf_checks++;
                if (cm_rx[r][0] < 2 || cm_rx[r][1] < 2 || cm_tx[r][0] < 2 || cm_tx[r][1] < 2) fail("C a data flit is offered before the commitments of phase 0 were exchanged", r);
            }
        }
        if (pending[r] && !t_tx[r] && (t->tx_offer >> (2 * r)) & 3) t_tx[r] = clk;
        if (bit(t->rd_release, r) && resvalid[r]) { resvalid[r] = false; res_end[r] = clk; }
        if (!resvalid[r] && clk >= res_end[r] + 1) { zero_checks++; if (!rd_zero(r)) fail("Z read data not zero outside a finished collective", r); }
        if (bit(t->fault, r)) { if (!saw_fault[r]) t_dief[r] = clk; saw_fault[r] = true; }
        if (bit(t->seq_fault, r)) { if (!saw_seq_fault[r]) t_seqf[r] = clk; saw_seq_fault[r] = true; }
    }
    for (int i = 0; i < 16; i++) {
        if (bit(t->rx_fire, i) && i == ilane) {
            if (t->inj & (1u << i)) { inj_done = true; inj_taken++; inj_clock = clk; }
            else if (!cap_have && fire_cnt[i] == cap_at) { for (int w = 0; w < 8; w++) cap[w] = t->obs_flit[w]; cap_have = true; }
        }
        if (bit(t->rx_fire, i)) { fire_cnt[i]++; if ((t->flip | t->uflip) & (1u << i)) { tdone = true; tclock = clk; } }
        if (BIND_DEF && bit(t->rx_fire, i) && wire_tag(i) == LU_DEF) {   // a commitment flit taken by die i / 2 on lane i % 2
            int r = i / 2, d = i % 2; cm_rx[r][d]++; cm_tx[d == 0 ? (r + 7) & 7 : (r + 1) & 7][d]++;
        }
        if (bit(t->tx_offer, i)) saw_tx[i] = true;
    }
    t->clk = 1; t->eval(); clk++;
    if (!tampers.empty()) tamper_step();
    seu_step();
}
static void run(long n) { for (long i = 0; i < n; i++) step(); }
template <class F> static bool wait_for(uint8_t mask, F sig, long limit) {
    for (long i = 0; i < limit; i++) { t->clk = 0; t->eval(); if ((sig() & mask) == mask) return true; step(); }
    return false;
}
static void group_clear() { t->req_valid = 0; t->live = 0; step(); t->live = 0xFF; }
static uint64_t link_clocks = 0;
static std::vector<std::vector<uint32_t>> masters_seen;     // die 0's lane-0 link master after each bring-up
static bool bringup() {
    t->erase_done_in = 0;
    t->emu_salt = 0x1000 + uint32_t(masters_seen.size());   // emulation only: other entropy material at every bring-up
    long w = 0;
    while (t->zeroize && w < 40000) { step(); w++; }
    if (t->zeroize) { fail("zeroize never ended", -1); return false; }
    run(200);
    t->erase_done_in = 0xFFFF;
    int idx[8] = {0};
    int total = int(roots.size());
    for (long i = 0; i < 20000; i++) {
        t->adm_data_valid = 0; t->adm_data_last = 0;
        for (int r = 0; r < 8; r++) if (idx[r] < total) {
            t->adm_data_valid |= 1u << r;
            if (idx[r] % 2 == 1) t->adm_data_last |= 1u << r;
            for (int j = 0; j < 16; j++) t->adm_data[16 * r + j] = roots[idx[r]][j];
        }
        t->clk = 0; t->eval();
        if (uint8_t(t->admitted | t->revoked) == 0xFF) break;
        uint8_t take = t->adm_data_valid & t->adm_data_ready;
        step();
        for (int r = 0; r < 8; r++) if (bit(take, r)) idx[r]++;
    }
    t->adm_data_valid = 0; t->clk = 0; t->eval();
    if (t->admitted != 0xFF) { fail("admission did not complete", -1); return false; }
    // the gate also waits for admit_digest (about 114 clocks here), and keyed rises once the derived key
    // has been delivered (about 410 clocks after the take)
    if (!wait_for(0xFF, [] { return uint8_t(t->wkey_ready); }, 2000)) { fail("weight key gate never ready", -1); return false; }
    t->wkey_valid = 0xFF; step(); t->wkey_valid = 0; step();
    if (!wait_for(0xFF, [] { return uint8_t(t->keyed); }, 2000)) { fail("key not taken", -1); return false; }
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;
    uint64_t l0 = clk;
    bool all = wait_for(0xFF, [] { return uint8_t(t->linked); }, 3000000);
    link_clocks = clk - l0;
    printf("  bring-up: erase, admission, key, bind; %s after %llu clocks (run_enable 0x%02x)\n", all ? "all eight dies linked" : "NOT linked",
           (unsigned long long)link_clocks, t->run_enable);
    if (!all) return false;
    run(4);
    {   // the link masters of this bring-up differ from every earlier one (so a nonce may be used again safely)
        std::vector<uint32_t> m(8); bool nz = false;
        for (int w = 0; w < 8; w++) { m[w] = t->obs_master[w]; nz |= m[w] != 0; }
        if (!nz) fail("link master is zero after the link", 0);
        for (auto& o : masters_seen) if (o == m) fail("link master repeats an earlier bring-up's", 0);
        masters_seen.push_back(m);
        printf("  link master of die 0, lane 0 (first 32 bits) %08x: differs from the %zu earlier one(s)\n", m[7], masters_seen.size() - 1);
    }
    if (t->run_enable != 0xFF) { fail("run_enable not high on all dies after bring-up", -1); return false; }
    for (int r = 0; r < 8; r++) { saw_fault[r] = false; saw_seq_fault[r] = false; }
    mchain = ZW; mchain_ok = true; mkey_v = false;         // new link masters: every die's transcript is zero
    if (BIND_DEF) for (int r = 0; r < 8; r++) if (die_chain(r) != ZW) fail("T the transcript is not zero after a new link", r);
    return true;
}

struct Col { int layer, stage, words, pos; uint32_t gen; };
static void set_fields(int r, const Col& c) {
    set8(t->req_layer, r, c.layer); set8(t->req_stage, r, c.stage); set8(t->req_words, r, c.words);
    uint32_t& pw = t->req_position[r / 2];
    pw = (pw & ~(0xffffu << (16 * (r % 2)))) | (uint32_t(c.pos & 0xffff) << (16 * (r % 2)));
    t->ses_generation[r] = c.gen;
}
static void new_payload(const Col cd[8]) {
    for (int r = 0; r < 8; r++) for (int i = 0; i < 128; i++) for (int w = 0; w < 8; w++)
        PL[r][i][w] = i < cd[r].words ? uint32_t(rng()) : 0xdead0000u + i;   // words past the count must never appear
}
// Every die in `mask` reads every origin and compares. Returns the number of words compared.
static long verify(uint8_t mask, int words) {
    scanning = true;
    std::vector<std::pair<int, int>> addr;
    int top = words + 2 > 128 ? 128 : words + 2;
    int half = (words + 1) / 2;
    for (int o = 0; o < 8; o++) {
        for (int i = 0; i < top; i++) addr.push_back({o, i});
        // indices past the count whose lane-local index wraps onto a real word must read zero too
        if (half + 64 < 128 && half + 64 >= top) addr.push_back({o, half + 64});
        if (127 >= top) addr.push_back({o, 127});
    }
    long n = 0;
    for (size_t k = 0; k <= addr.size(); k++) {
        if (k < addr.size()) for (int r = 0; r < 8; r++) if (bit(mask, r)) set_rd(r, addr[k].first, addr[k].second);
        step();
        if (k >= 1) {
            int o = addr[k - 1].first, i = addr[k - 1].second;
            for (int r = 0; r < 8; r++) if (bit(mask, r)) {
                if (int((t->rd_half >> (7 * r)) & 0x7f) != half) fail("rd_half", r);
                for (int w = 0; w < 8; w++) {
                    uint32_t want = i < words ? PL[o][i][w] : 0;
                    uint32_t want_b = (i < half && i + half < words) ? PL[o][i + half][w] : 0;
                    if (t->rd_data[8 * r + w] != want) { fail("result word differs from the origin's payload", r); break; }
                    if (t->rd_data_b[8 * r + w] != want_b) { fail("rd_data_b differs from the origin's payload", r); break; }
                }
                n++;
            }
        }
    }
    scanning = false;
    return n;
}
struct Run { uint8_t accepted = 0, finished = 0; uint64_t last_acc = 0, last_done = 0, first_acc = 0; long words_checked = 0; };
// One collective. cd[r]: what die r asks (normally all equal). ask: dies that ask at all. delay[r]: clocks before
// die r raises its request. limit: clocks to wait for the dies in `expect_done` (default: ask).
static bool stop_settled = false;       // run_col also ends once every die has finished or raised its sequencer fault
static Run run_col(const Col cd[8], uint8_t ask, const int delay[8], long limit, bool do_verify = true, uint8_t use_tb = 0xFF) {
    Run R;
    new_payload(cd);
    for (int r = 0; r < 8; r++) set_fields(r, cd[r]);
    if (arm_hook) { arm_hook(); arm_hook = nullptr; }
    long settled = 0;
    t->use_tb = use_tb;
    uint64_t t0 = clk;
    long before[8]; memcpy(before, done_count, sizeof before);
    uint8_t acc = 0;
    R.first_acc = ~0ull;
    for (long i = 0; i < limit; i++) {
        uint8_t rv = 0;
        t->clk = 0; t->eval();
        for (int r = 0; r < 8; r++) if (bit(ask, r) && !bit(acc, r) && clk - t0 >= uint64_t(delay[r])) {
            bool stub_frames = bit(STUBS, r) && !bit(use_tb, r);
            if (!stub_frames) rv |= 1u << r;
            else if (bit(t->need, r)) {
                bool same = get8(t->n_layer, r) == cd[r].layer && get8(t->n_stage, r) == cd[r].stage &&
                            int((t->n_position[r / 2] >> (16 * (r % 2))) & 0xffff) == cd[r].pos && t->n_generation[r] == cd[r].gen;
                if (!same) fail("stub: the frame's (generation, position, layer, stage) differ from the collective", r);
                rv |= 1u << r;
            }
        }
        t->req_valid = rv; t->eval();
        uint8_t fire = t->req_valid & t->req_ready;
        step();
        for (int r = 0; r < 8; r++) if (bit(fire, r)) {
            acc |= 1u << r; R.last_acc = clk - 1; if (R.first_acc == ~0ull) R.first_acc = clk - 1;
        }
        t->req_valid = 0;
        uint8_t fin = 0;
        for (int r = 0; r < 8; r++) if (done_count[r] > before[r]) fin |= 1u << r;
        R.finished = fin;
        if ((fin & ask) == ask) break;
        if (stop_settled) {
            uint8_t st = fin; for (int r = 0; r < 8; r++) if (saw_seq_fault[r] || saw_fault[r]) st |= 1u << r;
            if (st == 0xFF && ++settled > 200) break;
        }
    }
    R.accepted = acc;
    for (int r = 0; r < 8; r++) if (bit(R.finished, r) && t_done[r] > R.last_done) R.last_done = t_done[r];
    if (BIND_DEF) {                     // T: the model's transcript after this collective
        bool alike = ask == 0xFF && R.finished == 0xFF;
        for (int r = 1; r < 8; r++) alike = alike && cd[r].layer == cd[0].layer && cd[r].stage == cd[0].stage && cd[r].words == cd[0].words && cd[r].pos == cd[0].pos && cd[r].gen == cd[0].gen;
        for (int r = 0; r < 8; r++) alike = alike && !tok_xor[r];
        if (mchain_ok && alike && tampers.empty()) {
            const Col& c = cd[0];
            uint64_t key = (uint64_t(c.gen) << 16) | uint64_t(c.pos & 0xffff);
            if (!mkey_v || key != mkey) mchain = lbm::chain_token(mchain, tok_of(key));
            mkey = key; mkey_v = true;
            lbm::Ctx cx{c.gen, c.pos, c.layer, c.stage, c.words};
            std::vector<BW> roots;
            for (int o = 0; o < 8; o++) {
                std::vector<BW> share(c.words);
                for (int i = 0; i < c.words; i++) for (int w = 0; w < 8; w++) share[i][w] = PL[o][i][w];
                roots.push_back(lbm::root(o, cx, mchain, share));
            }
            mchain = lbm::chain_next(roots);
            t->clk = 0; t->eval();
            // with OVERLAP the transcript step runs on after done (it is not part of the collective's check; the next
            // collective's own root waits for it): give it up to 64 clocks
            if (OVL_DEF && BIND_DEF) for (int k = 0; k < 64; k++) {
                bool all = true; for (int r = 0; r < 8; r++) all = all && die_chain(r) == mchain;
                if (all) break;
                step(); t->clk = 0; t->eval();
            }
            for (int r = 0; r < 8; r++) { chain_checks++; if (die_chain(r) != mchain) fail("T the die's transcript differs from the model's", r); }
        } else mchain_ok = false;       // the model does not follow a collective that not all dies ran alike
    }
    if (do_verify && R.finished) R.words_checked = verify(R.finished, cd[0].words);
    return R;
}
static void all_same(Col cd[8], const Col& c) { for (int r = 0; r < 8; r++) cd[r] = c; }
static void delays(int d[8], int maxd) { for (int r = 0; r < 8; r++) d[r] = maxd ? int(rng() % uint64_t(maxd + 1)) : 0; }

// DESIGN.md section 2: the collectives of one decode step, in time order, with the words each die contributes.
// Words per die as rtl/ergo_vec.sv asks them (its req_words): 1 for a sum-of-squares partial and the head candidate,
// 64 for a vector, 128 for each half of the dense intermediate, 16 for the router scores (two scores per word),
// 32 for an expert's intermediate. (The 5-word and 65-word collectives at stages 27 and 28 are not in the design:
// they exercise odd counts.)
static std::vector<Col> schedule(int pos, uint32_t gen, int layers_dense, int layers_moe) {
    std::vector<Col> s;
    int L = 0;
    auto attn = [&](int layer) {
        s.push_back({layer, 1, 1, pos, gen}); s.push_back({layer, 2, 64, pos, gen}); s.push_back({layer, 3, 64, pos, gen});
        s.push_back({layer, 4, 1, pos, gen}); s.push_back({layer, 5, 1, pos, gen}); s.push_back({layer, 6, 64, pos, gen});
    };
    for (int i = 0; i < layers_dense; i++, L++) {
        attn(L);
        s.push_back({L, 7, 128, pos, gen}); s.push_back({L, 8, 128, pos, gen}); s.push_back({L, 9, 1, pos, gen});
        s.push_back({L, 27, 5, pos, gen}); s.push_back({L, 28, 65, pos, gen});
    }
    for (int i = 0; i < layers_moe; i++, L++) {
        attn(L);
        s.push_back({L, 7, 16, pos, gen}); s.push_back({L, 8, 64, pos, gen}); s.push_back({L, 9, 1, pos, gen});
        for (int k = 0; k < 8; k++) { s.push_back({L, 10 + k, 32, pos, gen}); s.push_back({L, 18 + k, 1, pos, gen}); }
        s.push_back({L, 26, 1, pos, gen});
    }
    s.push_back({64, 1, 1, pos, gen}); s.push_back({64, 2, 64, pos, gen}); s.push_back({64, 3, 1, pos, gen});
    return s;
}
static void status(const char* tag) {
    printf("  %s: run_enable 0x%02x fault 0x%02x seq_fault 0x%02x revoked 0x%02x busy 0x%02x zeroize 0x%02x linked 0x%02x\n", tag,
           t->run_enable, t->fault, t->seq_fault, t->revoked, t->busy, t->zeroize, t->linked);
}
static uint8_t mask_of(const bool a[8]) { uint8_t m = 0; for (int r = 0; r < 8; r++) if (a[r]) m |= 1u << r; return m; }
static bool good(const Col& c, int maxd, const char* what, uint8_t use_tb = 0xFF) {
    Col cd[8]; all_same(cd, c); int d[8]; delays(d, maxd);
    Run R = run_col(cd, 0xFF, d, 400000, true, use_tb);
    if (R.finished != 0xFF) { printf("  %s: finished 0x%02x accepted 0x%02x\n", what, R.finished, R.accepted); status(what); fail("a good collective did not finish on every die", -1); return false; }
    return true;
}

// ---- the detection tests (the header says what each scenario does) ----
static BW pl_word(int o, int i) { BW w; for (int k = 0; k < 8; k++) w[k] = PL[o][i][k]; return w; }
static BW read_word(int r, int o, int i) {     // die r's result word (o, i) through its read port
    scanning = true; set_rd(r, o, i); step(); step(); scanning = false;
    BW w; for (int k = 0; k < 8; k++) w[k] = t->rd_data[8 * r + k];
    return w;
}
// the dies further along lane `lane` than die c, up to the origin o (lane 0 runs to rank + 1, lane 1 to rank - 1)
static uint8_t downstream(int lane, int c, int o) {
    uint8_t m = 0;
    for (int r = lane == 0 ? (c + 1) & 7 : (c + 7) & 7; r != o; r = lane == 0 ? (r + 1) & 7 : (r + 7) & 7) m |= 1u << r;
    return m;
}
enum { K_DATA, K_COMMIT, K_OWN_COMMIT, K_FILL, K_TOKEN, K_POSITION, K_REPLAY, K_GENERATION, K_FORGE, K_PAD };
struct DCase { const char* what; int kind; Col col; int c, o, lane, word; };
static long detection(const std::string& sc, bool control, int only, int barrier, uint32_t GEN) {
    // col = {layer, stage, words, position, generation}; c the compromised die (or the odd die), o the origin
    static const DCase relay[] = {
        {"a word of die 1's first half, altered in die 3 (64 words)", K_DATA, {2, 2, 64, 7, GEN}, 3, 1, 0, 5},
        {"a word of die 2's second half, altered in die 6 (64 words)", K_DATA, {3, 6, 64, 7, GEN}, 6, 2, 1, 49},
        {"a word of die 7's first half, second frame, altered in die 0 (128 words)", K_DATA, {4, 7, 128, 7, GEN}, 0, 7, 0, 40},
        {"a word of die 4's second half, altered in die 1 (5 words)", K_DATA, {5, 27, 5, 7, GEN}, 1, 4, 1, 4},
    };
    static const DCase commit[] = {
        {"die 0's commitment on lane 0, altered in die 2 (64 words)", K_COMMIT, {2, 2, 64, 9, GEN}, 2, 0, 0, 0},
        {"die 6's commitment on lane 1, altered in die 4 (1 word)", K_COMMIT, {3, 1, 1, 9, GEN}, 4, 6, 1, 0},
        {"die 5 sends another commitment of its own on lane 1 than on lane 0 (16 words)", K_OWN_COMMIT, {4, 7, 16, 9, GEN}, 5, 5, 1, 0},
    };
    static const DCase token[] = {
        {"die 4 is given another token for the position", K_TOKEN, {0, 1, 1, 12, GEN}, 4, 4, 0, 0},
        {"die 4 asks position 13, the others 12 (frames)", K_POSITION, {0, 1, 1, 12, GEN}, 4, 4, 0, 0},
    };
    static const DCase stale[] = {
        {"die 7's first half and commitment replaced in die 2 by those of the generation before (6 words)", K_REPLAY, {1, 6, 6, 15, GEN + 1}, 2, 7, 0, 0},
        {"die 4 is given the generation before (frames)", K_GENERATION, {1, 6, 6, 15, GEN + 1}, 4, 4, 0, 0},
    };
    static const DCase oneword[] = {
        {"die 0's sum-of-squares partial, altered in die 1 (stage 1, 1 word)", K_DATA, {3, 1, 1, 21, GEN}, 1, 0, 0, 0},
        {"the zero fill word of die 7's one-word share on lane 1, altered in die 5 (not part of the share)", K_FILL, {3, 4, 1, 21, GEN}, 5, 7, 1, 0},
        {"die 2's head candidate, altered in die 5 (layer 64, stage 3, 1 word)", K_DATA, {64, 3, 1, 21, GEN}, 5, 2, 0, 0},
    };
    // The strongest single-die relay attack. The compromised die alters a relayed word AND replaces the
    // same lane's copy of the origin's commitment by the root recomputed over the altered share (it holds both).
    // (positions do not fall from one case to the next: after each case's re-link the bench runs one more collective
    // at that case's position, and the dies refuse a lower {generation, position, layer} after it; so the last case is
    // at position 21, layer 4, after case 2's 21, layer 3.)
    static const DCase forge[] = {
        {"forge: a word of die 1's first half and die 1's lane-0 commitment, both altered in die 3 (64 words)", K_FORGE, {2, 2, 64, 7, GEN}, 3, 1, 0, 5},
        {"forge: a word of die 4's second half and die 4's lane-1 commitment, both altered in die 1 (5 words)", K_FORGE, {5, 27, 5, 7, GEN}, 1, 4, 1, 4},
        {"forge: die 0's one-word partial and its lane-0 commitment, both altered in die 1 (1 word)", K_FORGE, {3, 1, 1, 21, GEN}, 1, 0, 0, 0},
        {"forge: a word of die 6's first half and die 6's lane-0 commitment, altered in die 0 (128 words)", K_FORGE, {4, 7, 128, 21, GEN}, 0, 6, 0, 40},
    };
    // A padding slot of the units' interleave (u + LU * j >= half: outside every leaf,
    // loaded as zero by an honest origin), altered in a relay die. Needs LU > 1 (with LU = 1 there is no padding):
    // the collective has half = LU + 1 words per lane, and the slot is unit LU - 1, j = 1. (words set below)
    static const DCase pad[] = {
        {"pad: a padding slot of die 3's lane-0 half, altered in die 1", K_PAD, {6, 9, 0, 23, GEN}, 1, 3, 0, 0},
        {"pad: a padding slot of die 5's lane-1 half, altered in die 0", K_PAD, {7, 10, 0, 23, GEN}, 0, 5, 1, 0},
    };
    const DCase* cases; int ncase;
    if (sc == "pad") { cases = pad; ncase = 2; } else
    if (sc == "forge" || sc == "forgeseu") { cases = forge; ncase = 4; } else
    if (sc == "relay") { cases = relay; ncase = 4; } else if (sc == "commit") { cases = commit; ncase = 3; }
    else if (sc == "token") { cases = token; ncase = 2; } else if (sc == "stale") { cases = stale; ncase = 2; }
    else { cases = oneword; ncase = 3; }
    const long LIMIT = LU_DEF == 1 ? 40000 : 12000;
    long collectives = 0;
    printf("mode %s: %s\n", control ? "control" : "detect", control ? "this build must let each corruption through (the zero fill and \"frames\" cases excepted)"
                                                                     : "every honest die that holds an altered word or commitment must fault before done");
    for (int ci = 0; ci < ncase; ci++) {
        if (only >= 0 && ci != only) continue;
        const DCase& dc = cases[ci];
        Col col = dc.col;
        if (dc.kind == K_PAD) {
            if (LU_DEF == 1) { printf("%s case %d: no padding with LU = 1 (nothing to alter); skipped\n", sc.c_str(), ci); continue; }
            col.words = 2 * (LU_DEF + 1);
        }
        bool needs_bind = dc.kind == K_COMMIT || dc.kind == K_OWN_COMMIT || dc.kind == K_TOKEN;
        printf("%s case %d: %s\n", sc.c_str(), ci, dc.what);
        if (needs_bind && !BIND_DEF) { printf("  this case needs a build with the share binding (BIND = 1)\n"); fails++; continue; }
        long f0 = fails;
        // a collective before, at the position before for the token case (so the case's collective opens a position)
        bool newpos = dc.kind == K_TOKEN || dc.kind == K_POSITION;
        bool oldgen = dc.kind == K_REPLAY || dc.kind == K_GENERATION;
        Col pre = {col.layer, 31, 3, newpos ? col.pos - 1 : col.pos, oldgen ? col.gen - 1 : col.gen};
        if (!good(pre, 20, "collective before")) break;
        collectives++;
        int half = (col.words + 1) / 2;
        std::vector<BW> old_half; BW old_root = ZW;
        if (dc.kind == K_REPLAY) {          // the same position, layer and stage under the generation before
            Col x = col; x.gen = col.gen - 1;
            if (!good(x, 20, "the collective under the generation before")) break;
            collectives++;
            for (int k = 0; k < half; k++) old_half.push_back(pl_word(dc.o, dc.lane * half + k));
            if (BIND_DEF) { old_root = scr_get(dc.c, LU_DEF, dc.lane, dc.o, 0); if (old_root == ZW) fail("the earlier commitment was not found", dc.c); }
        }
        Col cd[8]; all_same(cd, col); int d[8]; delays(d, 30);
        uint8_t aff = 0;
        tampers.clear();
        int lane = dc.lane;
        if (dc.kind == K_DATA || dc.kind == K_FORGE) lane = slot_of(dc.word, col.words).lane;
        if (dc.kind == K_DATA || dc.kind == K_FORGE || dc.kind == K_COMMIT || dc.kind == K_OWN_COMMIT || dc.kind == K_FILL || dc.kind == K_REPLAY || dc.kind == K_PAD) aff = downstream(lane, dc.c, dc.o);
        if (dc.kind == K_TOKEN) tok_xor[dc.c] = 1;
        if (dc.kind == K_POSITION) cd[dc.c].pos = col.pos + 1;
        if (dc.kind == K_GENERATION) cd[dc.c].gen = col.gen - 1;
        arm_hook = [&]() {
            auto add = [&](int die, int unit, int ln, int origin, int j, int mode) -> Tamper& {
                Tamper T{}; T.die = die; T.unit = unit; T.lane = ln; T.origin = origin; T.j = j; T.mode = mode; T.flipbit = (37 + 61 * ci) % 256;
                T.snap = scr_get(die, unit, ln, origin, j); tampers.push_back(T); return tampers.back();
            };
            // a zero word that the overlapped check hashes (the fill, a padding slot): altered
            // as a relayed word (after the compromised die's own window, before it sends it, then put back), so the
            // compromised die itself passes. A zero cannot show its own arrival, so the time is taken from the die's
            // sequencer: the word reaches die c in phase p = (ring distance from its origin) - 1 and is sent on in
            // phase p + 1; it is altered in the first clock of that phase's exchange.
            auto zero_relayed = [&](int unit, int ln, int j, uint32_t base) {
                int dist = ln == 0 ? (dc.c - dc.o + 8) & 7 : (dc.o - dc.c + 8) & 7;
                Tamper& T = add(dc.c, unit, ln, dc.o, j, 0); T.expect = ZW; T.use_value = true; T.phase_gate = dist;
                for (int w = 0; w < 8; w++) T.value[w] = base + w;
                return &T;
            };
            if (dc.kind == K_DATA) { Slot sl = slot_of(dc.word, col.words); add(dc.c, sl.unit, sl.lane, dc.o, sl.j, 0).expect = pl_word(dc.o, dc.word); }
            if (dc.kind == K_COMMIT) add(dc.c, LU_DEF, dc.lane, dc.o, 0, 1);
            if (dc.kind == K_FORGE) {
                Slot sl = slot_of(dc.word, col.words);
                Tamper& D = add(dc.c, sl.unit, sl.lane, dc.o, sl.j, 0); D.expect = pl_word(dc.o, dc.word);
                BW badw = D.expect; badw[D.flipbit / 32] ^= 1u << (D.flipbit % 32);
                int o = dc.o, c = dc.c, wi = dc.word; Col cc0 = col;
                Tamper& C = add(dc.c, LU_DEF, sl.lane, dc.o, 0, 1);
                C.valfn = [o, c, wi, cc0, badw](const BW& truth) -> BW {
                    lbm::Ctx x{cc0.gen, cc0.pos, cc0.layer, cc0.stage, cc0.words};
                    std::vector<BW> sh; for (int i = 0; i < cc0.words; i++) sh.push_back(pl_word(o, i));
                    BW chain = die_chain(c);
                    BW rt = lbm::root(o, x, chain, sh);
                    printf("  forge: model root of the true share %s the commitment die %d holds\n", rt == truth ? "EQUALS" : "DIFFERS FROM", c);
                    if (rt != truth) fail("forge: the bench's model root differs from the true commitment", c);
                    sh[wi] = badw;
                    return lbm::root(o, x, chain, sh);
                };
            }
            if (dc.kind == K_OWN_COMMIT) add(dc.o, LU_DEF, dc.lane, dc.o, 0, 1);
            if (dc.kind == K_PAD) zero_relayed(LU_DEF - 1, dc.lane, 1, 0x9ad00000u);
            if (dc.kind == K_FILL && BIND_DEF && OVL_DEF) zero_relayed(0, 1, 0, 0xf111f111u);
            else if (dc.kind == K_FILL) { Tamper& T = add(dc.c, 0, 1, dc.o, 0, 2); T.use_value = true; for (int w = 0; w < 8; w++) T.value[w] = 0xf111f111u + w; }
            if (dc.kind == K_REPLAY) {
                for (int k = 0; k < half; k++) {
                    Slot sl = slot_of(dc.lane * half + k, col.words);
                    Tamper& T = add(dc.c, sl.unit, sl.lane, dc.o, sl.j, 0); T.expect = pl_word(dc.o, dc.lane * half + k); T.use_value = true; T.value = old_half[k];
                }
                if (BIND_DEF) { Tamper& T = add(dc.c, LU_DEF, dc.lane, dc.o, 0, 1); T.use_value = true; T.value = old_root; }
            }
        };
        for (int r = 0; r < 8; r++) { saw_fault[r] = false; saw_seq_fault[r] = false; t_seqf[r] = 0; }
        bool wrong_expected = control && (dc.kind == K_DATA || dc.kind == K_REPLAY || dc.kind == K_FORGE);
        // SEU=1 upsets rr_cceq once on the first die downstream of the compromised one, for the origin's root
        seu_done = false; seu_die = -1;
        if (((getenv("SEU") && atoi(getenv("SEU"))) || sc == "forgeseu") && dc.kind == K_FORGE) { seu_die = lane == 0 ? (dc.c + 1) & 7 : (dc.c + 7) & 7; seu_origin = dc.o; }   // the dies will read altered words
        stop_settled = true;
        Run R = run_col(cd, 0xFF, d, LIMIT, !wrong_expected);
        stop_settled = false;
        t->clk = 0; t->eval();
        uint8_t sf = mask_of(saw_seq_fault), df = mask_of(saw_fault), fin = R.finished, rev = t->revoked, others = uint8_t(~aff);
        bool applied = true; for (auto& T : tampers) applied = applied && T.state == 2;
        printf("  altered words %zu, all relayed on %d; dies holding an altered word 0x%02x; finished 0x%02x, sequencer faults 0x%02x, die faults 0x%02x, revoked 0x%02x\n",
               tampers.size(), applied, aff, fin, sf, df, rev);
        if (tamper_marks) { printf("  (%ld leftover slot(s) of the next die held the replayed value already and were marked first)\n", tamper_marks); tamper_marks = 0; }
        if (!applied) fail("the bench's alteration did not reach the next die", dc.c);
        if (seu_die >= 0) {
            printf("  SEU die %d: upset applied %d, finished %d, sequencer fault %d, revoked %d\n", seu_die, seu_done, bit(fin, seu_die), bit(sf, seu_die), bit(rev, seu_die));
            if (bit(fin, seu_die)) {
                BW w = read_word(seu_die, dc.o, dc.word), tw = pl_word(dc.o, dc.word);
                printf("  SEU die %d reads word %d of die %d: %s\n", seu_die, dc.word, dc.o, w == tw ? "the TRUE word" : "the ALTERED word (forgery accepted)");
            }
        }
        bool frames = dc.kind == K_POSITION || dc.kind == K_GENERATION;
        if (frames) {                                   // gather_lane's descriptor and nonce carry position and generation
            // Whichever die first receives a frame of the other kind faults on its descriptor and stops sending;
            // the dies that then wait on it stall (they would time out: scenario cut). No die may finish.
            if (fin) fail("frames: a die finished", -1);
            if (!df) fail("frames: no die faulted", -1);
            if (sf) fail("frames: a sequencer fault (the frame checks come first; the binding is not reached)", -1);
            printf("  caught by the frame checks (not by the binding): %s; dies faulted 0x%02x, no die finished\n", df && !fin ? "yes" : "NO", df);
        } else if (dc.kind == K_FILL && (control || !(BIND_DEF && OVL_DEF))) {
            // not part of the share: never readable; the serial check (OVERLAP = 0) does not hash it. The overlapped check hashes it as received, so there this case is caught (below).
            if (df || fin != 0xFF) fail("zero fill: every die must finish without a fault", -1);
            Slot sl = {0, 1, 0};
            for (int r = 0; r < 8; r++) if (bit(aff, r) && scr_get(r, sl.unit, sl.lane, dc.o, sl.j) != tampers[0].bad) fail("zero fill: the altered word did not reach this die's scratch", r);
            printf("  the altered fill word is in the scratch of dies 0x%02x, is not readable (%ld words compared, zero past the count) and no die faults\n", aff, R.words_checked);
            if (getenv("FILLSEU") && atoi(getenv("FILLSEU"))) {   // One upset of the sequencer's words_q (bit 1) on one die
                int r = -1; for (int k = 0; k < 8; k++) if (bit(aff, k)) { r = k; break; }
                char n[200]; snprintf(n, sizeof n, "TOP.link_ring.dies[%d].g.seq.words_q", r);
                vpiHandle h = vpi_handle_by_name((PLI_BYTE8*)n, nullptr);
                if (!h) { printf("no VPI handle for %s\n", n); exit(2); }
                s_vpi_value v; v.format = vpiIntVal; vpi_get_value(h, &v); int w0 = v.value.integer;
                v.value.integer = w0 ^ 2; vpi_put_value(h, &v, nullptr, vpiNoDelay);
                scanning = true; set_rd(r, dc.o, 0); step(); step(); scanning = false;
                BW wb; for (int k = 0; k < 8; k++) wb[k] = t->rd_data_b[8 * r + k];
                printf("  FILLSEU: die %d words_q %d -> %d (one bit); rd_data_b of (origin %d, index 0) = %s\n", r, w0, w0 ^ 2, dc.o,
                       wb == tampers[0].bad ? "the FORGED fill word (never hashed, now readable)" : wb == ZW ? "zero" : "another word");
                v.value.integer = w0; vpi_put_value(h, &v, nullptr, vpiNoDelay);
            }
        } else if (dc.kind == K_TOKEN) {
            BW cx = die_chain(dc.c), c0 = die_chain((dc.c + 1) & 7);
            if (!control) {
                if (sf != 0xFF || rev != 0xFF) fail("token: every die must fault and revoke", -1);
                if (fin) fail("token: a die raised done", -1);
            } else {
                if (df || fin != 0xFF) fail("control: with the compare disabled every die must finish without a fault", -1);
                // (mutant bind_nocheck: the transcripts differ and nothing compares them; mutant chain_notoken: the
                // token is not in the transcript, so they are equal)
                printf("  UNDETECTED: all dies finished with another token on die %d; transcript of die %d %08x..., of die %d %08x... (%s)\n", dc.c, dc.c, cx[7],
                       (dc.c + 1) & 7, c0[7], cx == c0 ? "equal" : "different");
            }
        } else if (dc.kind == K_PAD && control) {
            if (df || fin != 0xFF) fail("control: with the padding not checked every die must finish without a fault", -1);
            printf("  UNDETECTED: dies 0x%02x raised done with an altered padding slot of die %d in their scratch\n", aff, dc.o);
        } else if (!control) {
            if ((sf & aff) != aff || (rev & aff) != aff) fail("a die that holds an altered word did not fault and revoke", -1);
            if (fin & aff) fail("a die that holds an altered word raised done", -1);
            if (df & others) fail("a die that holds no altered word faulted", -1);
            if (barrier ? fin != 0 : (fin & others) != others) fail(barrier ? "a die finished although the barrier is on" : "a die that holds no altered word did not finish", -1);
            printf("  sequencer fault, clocks after the die's request was accepted:");
            for (int r = 0; r < 8; r++) if (bit(aff, r)) printf(" die %d %lld", r, saw_seq_fault[r] ? (long long)(t_seqf[r] - t_acc[r]) : -1LL);
            printf("; %ld words compared on the dies that finished\n", R.words_checked);
            scanning = true;                            // the faulted dies: every address reads zero
            for (int o = 0; o < 8; o++) for (int i = 0; i < 66; i++) {
                for (int r = 0; r < 8; r++) set_rd(r, o, i);
                step();
                for (int r = 0; r < 8; r++) if (bit(aff, r) && !rd_zero(r)) fail("a faulted die shows read data", r);
            }
            scanning = false;
        } else {
            if (df || fin != 0xFF) fail("control: with the compare disabled every die must finish without a fault", -1);
            long wrong = 0;
            if (dc.kind == K_DATA || dc.kind == K_REPLAY || dc.kind == K_FORGE) {
                for (size_t k = 0; k < tampers.size(); k++) {
                    const Tamper& T = tampers[k];
                    if (T.unit == LU_DEF) continue;     // the commitment: not a readable word
                    int i = (dc.kind == K_DATA || dc.kind == K_FORGE) ? dc.word : dc.lane * half + int(k);
                    for (int r = 0; r < 8; r++) {
                        BW w = read_word(r, dc.o, i);
                        if (bit(aff, r)) { if (w == T.bad && w != T.truth) wrong++; else fail("control: this die should read the altered word", r); }
                        else if (w != T.truth) fail("control: this die should read the true word", r);
                    }
                }
                printf("  UNDETECTED: dies 0x%02x raised done and read %ld altered word(s) of die %d\n", aff, wrong, dc.o);
            } else {
                for (int r = 0; r < 8; r++) if (bit(aff, r)) { if (scr_get(r, LU_DEF, 0, dc.o, 0) != scr_get(r, LU_DEF, 1, dc.o, 0)) wrong++; else fail("control: this die should hold two different copies of the commitment", r); }
                printf("  UNDETECTED: dies 0x%02x raised done although their two copies of die %d's commitment differ (%ld dies)\n", aff, dc.o, wrong);
            }
        }
        printf("  case %d: %s\n", ci, fails == f0 ? "as expected" : "NOT as expected");
        tampers.clear(); for (int r = 0; r < 8; r++) tok_xor[r] = 0;
        run(500);
        group_clear();
        if (!bringup()) { fail("bring-up after the case", -1); break; }
        Col post = pre; post.stage = 30;               // (the next case's `pre` may have the same position and layer)
        if (!good(post, 20, "collective after the re-link")) break;
        collectives++;
    }
    return collectives;
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    setvbuf(stdout, nullptr, _IOLBF, 0);
    std::string sc = argc > 1 ? argv[1] : "pos";
    uint64_t seed = argc > 2 ? strtoull(argv[2], nullptr, 0) : 1;
    int barrier = argc > 3 ? atoi(argv[3]) : 0;
    rng.seed(seed);
#ifdef STUB_MASK_DEF
    STUBS = STUB_MASK_DEF;
#endif
    std::ifstream f("src/test-roots.hex");
    std::string line;
    while (std::getline(f, line)) {
        if (line.size() < 128) continue;
        std::vector<uint32_t> b(16);
        for (int j = 0; j < 16; j++) b[15 - j] = uint32_t(std::stoul(line.substr(8 * j, 8), nullptr, 16));
        roots.push_back(b);
    }
    if (roots.size() != 4) { printf("need src/test-roots.hex (4 beats)\n"); return 2; }
    t = new Vlink_ring;
    for (int w = 0; w < 8; w++) { t->wkey[w] = 0xa0a1a2a3u + 0x04040404u * w; t->wkey_salt[w] = 0x5a175a17u; t->kv_emulation_seed[w] = 0x5eed0000u + w; }
    t->rst_n = 0; t->live = 0xFF; t->die_fault = 0; t->erase_done_in = 0; t->adm_data_valid = 0; t->wkey_valid = 0;
    t->link_bind_valid = 0; t->barrier = barrier; t->req_valid = 0; t->rd_release = 0; t->use_tb = 0xFF; t->flip = 0; t->flip_bit = 0;
    t->cut = 0; t->inj = 0; t->obs_sel = 0;
    t->tok_valid = 0;
    run(5); t->rst_n = 1;
    printf("scenario %s, seed %llu, barrier %d, stub mask 0x%02x%s\n", sc.c_str(), (unsigned long long)seed, barrier, STUBS, BIND_DEF ? (OVL_DEF ? ", share binding (BIND = 1), check during the exchange (OVERLAP = 1)" : ", share binding (BIND = 1), serial check (OVERLAP = 0)") : "");
    if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }
    const uint32_t GEN = 0x00010007;
    Col cd[8]; int d[8];
    long collectives = 0, words_checked = 0;

    if (sc == "route") {
        // replay token 0, layer 1 on all eight real endpoints. The input
        // has one start clock per expert collective, on a common time base.
        // Change generation between trials so position 0 can be reused.
        if (argc != 5 || STUBS || !BIND_DEF) return 2;
        std::ifstream plan(argv[4]);
        for (int trial = 0; trial < 4; ++trial) {
            // A first request on a fresh ring starts one clock earlier than
            // a request with a prior result. Run the preceding SSQ (stage 9)
            // in every trial, so all four expert windows begin in the latter state.
            all_same(cd, Col{1, 9, 1, 0, GEN + uint32_t(trial)});
            delays(d, 0);
            Run prior = run_col(cd, 0xff, d, 40000);
            if (prior.finished != 0xff || prior.accepted != 0xff || !prior.words_checked || fails)
                return 1;
            run(64);
            std::vector<uint32_t> trace;
            route_trace = &trace;
            uint64_t base = clk;
            for (int j = 0; j < 16; ++j) {
                uint64_t start;
                if (!(plan >> start) || start > 2000000 || clk > base + start) {
                    fprintf(stderr, "missing or overlapping route start, trial %d stage %d\n", trial, 10 + j);
                    return 2;
                }
                run(long(base + start - clk));
                // ergo_vec steps 37 and 42: GQ_E (32 words), then SSQ (one).
                all_same(cd, Col{1, 10 + j, j < 8 ? 32 : 1, 0, GEN + uint32_t(trial)});
                delays(d, 0);
                Run result = run_col(cd, 0xff, d, 40000);
                if (result.finished != 0xff || result.accepted != 0xff ||
                    result.first_acc != base + start || result.last_acc != result.first_acc ||
                    !result.words_checked || fails) {
                    fail("route collective failed or missed its launch clock", -1);
                    return 1;
                }
                ++collectives;
            }
            run(64);
            route_trace = nullptr;
            std::ofstream out("route-" + std::to_string(trial) + ".bin", std::ios::binary);
            out.write(reinterpret_cast<const char*>(trace.data()), trace.size() * sizeof(uint32_t));
            out.close();
            if (!out || trace.size() != clk - base) return 2;
        }
        if (!chain_checks || !cf_checks) fail("route binding checks missing", -1);
    } else if (sc == "pos" || sc == "stub") {
        // two positions; one dense layer, one MoE layer, the final stages; each die asks at its own random time
        uint8_t use_tb = sc == "stub" ? uint8_t(~STUBS) : 0xFF;      // stubs follow the frames in the first pass
        static const int MAXD[4] = {0, 60, 700, 5000};
        for (int pass = 0; pass < (sc == "stub" ? 2 : 1); pass++) {
            if (pass == 1) { use_tb = 0xFF; printf("stubs scheduled by the testbench (tb_use_tb = 1)\n"); }
            else if (sc == "stub") printf("stubs follow the frames (tb_use_tb = 0)\n");
            for (int p = 0; p < 2; p++) {
                int pos = sc == "stub" ? 40 + 2 * pass + p : (p == 0 ? 0 : 511);
                std::vector<Col> s = schedule(pos, GEN, 1, 1);
                for (size_t i = 0; i < s.size(); i++) {
                    all_same(cd, s[i]); int maxd = MAXD[rng() % 4]; delays(d, maxd);
                    if (sc == "stub") for (int r = 0; r < 8; r++) if (bit(STUBS, r) && !bit(use_tb, r)) d[r] = 0;   // a following stub is ready at once
                    Run R = run_col(cd, 0xFF, d, 400000, true, use_tb);
                    collectives++; words_checked += R.words_checked;
                    if (R.finished != 0xFF) { fail("collective did not finish on every die", -1); status("stuck"); break; }
                    printf("  pos %3d layer %2d stage %2d words %3d  max request delay %4d: first accept to last done %6llu clocks, last accept to last done %5llu; %ld words compared\n",
                           s[i].pos, s[i].layer, s[i].stage, s[i].words, maxd, (unsigned long long)(R.last_done - R.first_acc),
                           (unsigned long long)(R.last_done - R.last_acc), R.words_checked);
                    if (fails) break;
                }
                if (fails) break;
            }
            if (fails) break;
        }
        if (!fails && sc == "pos") {
            // rd_release: the result goes away on the dies that release it; the next collective still runs
            t->rd_release = 0x55; step(); t->rd_release = 0; run(6);
            for (int r = 0; r < 8; r++) if ((r % 2 == 0) && !rd_zero(r)) fail("read data after rd_release", r);
            Col c = {64, 4, 7, 511, GEN};
            if (good(c, 30, "after rd_release")) collectives++;
            // a new generation may start at position 0 again
            Col c2 = {0, 1, 3, 0, GEN + 1};
            if (good(c2, 30, "new generation")) collectives++;
        }
        printf("%ld collectives, %ld words compared\n", collectives, words_checked);
    } else if (sc == "timing") {
        // all eight dies ask in the same clock; the sequencers are idle (first) or hold the previous result (later)
        static const int W[] = {1, 1, 2, 4, 5, 8, 16, 32, 33, 48, 64, 64, 65, 96, 127, 128, 128, 9, 18, 3};   // 9, 18, 3 added for link units
        int stage = 0;
        printf("  words  half  frames/phase/lane  clocks (accept to done)  per die: min max   accept to the first flit offered (clear, key derivation, load, first seal)\n");
        for (int w : W) {
            Col c = {3, stage++, w, 9, GEN}; all_same(cd, c); delays(d, 0);
            Run R = run_col(cd, 0xFF, d, 400000);
            if (R.finished != 0xFF) { fail("timing collective did not finish", -1); break; }
            uint64_t mn = ~0ull, mx = 0;
            for (int r = 0; r < 8; r++) { uint64_t x = t_done[r] - t_acc[r]; if (x < mn) mn = x; if (x > mx) mx = x; }
            collectives++; words_checked += R.words_checked;
            printf("  %5d  %4d  %17d  %23llu  %llu %llu   %llu\n", w, (w + 1) / 2, (w + 1) / 2 > 32 ? 2 : 1, (unsigned long long)(R.last_done - R.first_acc),
                   (unsigned long long)mn, (unsigned long long)mx, (unsigned long long)(t_tx[0] - t_acc[0]));
        }
    } else if (sc == "flip" || sc == "utag") {
        // an adversary on the board inverts one bit of one flit. Cases: {die, lane, flit number, bit}
        struct F { int die, lane; uint64_t flit; int bit; const char* what; };
        static const F cases[] = {
            {2, 0, 0, 5, "tag bit of the first header (phase 0)"},
            {5, 1, 0, 200, "descriptor bit of the first header (phase 0)"},
            {1, 1, uint64_t(FPP * 3 + 7), 77, "ciphertext bit, phase 3"},
            {6, 0, uint64_t(FPP * 7 - 1), 255, "ciphertext bit, last flit of the last phase"},
            {3, 0, uint64_t(FPP * 6), 131, "descriptor bit of the last phase's header"},
        };
        // utag (link units only): the same five flits, but the board inverts bit 0 of the flit's unit tag, so the
        // flit goes to another unit of the receiving die; that unit opens it under another nonce and must fault
        tunit = sc == "utag";
        if (tunit && NU_DEF == 1) { printf("utag needs a build with more than one endpoint unit (LU > 1 or BIND = 1)\n"); fails++; }
        int ci = 0;
        for (const F& fc : cases) {
            if (tunit && fails) break;
            printf("flip %d: %s; die %d receive lane %d, flit %llu, bit %d\n", ci, fc.what, fc.die, fc.lane, (unsigned long long)fc.flit, fc.bit);
            Col c0 = {ci, 1, 64, 7, GEN};          // each case has its own layer id: nothing is asked twice under one set of masters
            if (!good(c0, 100, "collective before the flip")) break;
            collectives++;
            Col c = {ci, 2, 64, 7, GEN}; all_same(cd, c); delays(d, 50);
            for (int i = 0; i < 16; i++) fire_cnt[i] = 0;
            tdie = fc.die; tlane = fc.lane; tflit = fc.flit; tbit = fc.bit; tdone = false; tinv = false;
            Run R = run_col(cd, 0xFF, d, 60000);
            t->clk = 0; t->eval();
            // utag: a flit whose tag names a unit that is not receiving (it has taken all its flits of the phase, as
            // with the last flit of the last phase) is never taken: the link stalls with no flit accepted, as a cut
            // link does, until the sequencer's collective time-out (COL_TIMEOUT, 65,536 clocks) faults the waiting
            // dies. The bench then waits past the time-out with the tag still flipped (lifted earlier, the held flit
            // goes to its own unit and the collective ends correctly); every die still in the
            // collective must then fault.
            bool stalled = false;
            if (tunit && !tdone) {
                stalled = true;
                printf("  the flit with the flipped tag was not taken (%s): link stalled; waiting for the time-out, the tag still flipped\n",
                       tinv ? "its tag names no unit" : "the unit it names is not receiving");
                run(70000);
                tdie = -1;
            }
            bool others_fault = false;
            for (int r = 0; r < 8; r++) if (r != fc.die && (saw_fault[r] || bit(t->revoked, r))) others_fault = true;
            printf("  flit flipped at clock %llu: %d; die %d: fault seen %d, revoked %d, done %d; other dies: finished 0x%02x, any fault %d; %ld words compared on finished dies\n",
                   (unsigned long long)tclock, tdone, fc.die, saw_fault[fc.die], bit(t->revoked, fc.die), bit(R.finished, fc.die),
                   R.finished & ~(1u << fc.die), others_fault, R.words_checked);
            if (!tdone && !stalled) fail("the flit to flip never came", fc.die);
            if (tinv) {                         // a tag that names no unit faults the receiving die at once (ergo_controls)
                printf("  the inverted tag names no unit (%d units): die %d faulted %lld clock(s) after the flit was offered\n", NU_DEF, fc.die,
                       saw_fault[fc.die] ? (long long)(t_dief[fc.die] - tinv_clock) : -1LL);
                if (!saw_fault[fc.die] || t_dief[fc.die] > tinv_clock + 1) fail("utag: a tag that names no unit must fault the receiving die at once", fc.die);
            }
            if (!saw_fault[fc.die] || !bit(t->revoked, fc.die)) fail("flip: the receiving die did not fault and revoke", fc.die);
            if (bit(R.finished, fc.die)) fail("flip: the receiving die raised done", fc.die);
            if (others_fault && !stalled) fail("flip: another die faulted", -1);
            if (stalled) for (int r = 0; r < 8; r++) if (!bit(R.finished, r) && !saw_fault[r]) fail("utag stall: a die still in the collective did not time out", r);
            if (barrier && R.finished) fail("flip: a die finished although the barrier is on", -1);
            // without the barrier a fault in phase p stops the die at ring distance k at phase p + k: only dies with
            // p + k > 6 can finish (their data is verified above)
            int ph = int(fc.flit / FPP);
            for (int r = 0; r < 8; r++) if (bit(R.finished, r)) {
                int k = (r - fc.die + 8) % 8; if (k > 4) k = 8 - k;
                if (ph + k <= 6) fail("flip: a die finished that the faulted die should have stalled", r);
            }
            printf("  phase of the flipped flit %d: dies that may finish without the barrier are at ring distance > %d\n", ph, 6 - ph);
            scanning = true;                    // the faulted die: every address reads zero
            for (int o = 0; o < 8; o++) for (int i = 0; i < 66; i++) { set_rd(fc.die, o, i); step(); if (!rd_zero(fc.die)) fail("flip: the faulted die shows read data", fc.die); }
            scanning = false;
            tdie = -1;
            run(2000);
            group_clear();
            if (!bringup()) { fail("bring-up after the flip", -1); break; }
            Col c1 = {ci, 2, 64, 7, GEN};      // the same collective again under the new link masters
            if (!good(c1, 100, "collective after the re-link")) break;
            collectives++;
            ci++;
        }
    } else if (sc == "repeat") {
        // R1 all eight dies ask for a collective a second time: all refuse, no flit is offered
        Col a = {5, 2, 64, 100, GEN}, b = {5, 3, 5, 100, GEN};
        if (good(a, 40, "A") && good(b, 40, "B")) {
            collectives += 2;
            for (int i = 0; i < 16; i++) saw_tx[i] = false;
            all_same(cd, a); delays(d, 0);
            Run R = run_col(cd, 0xFF, d, 3000, false);
            bool any_tx = false; for (int i = 0; i < 16; i++) any_tx |= saw_tx[i];
            t->clk = 0; t->eval();
            printf("R1 all eight repeat (layer 5, stage 2, position 100): accepted 0x%02x, finished 0x%02x, sequencer faults 0x%02x, revoked 0x%02x, any flit offered %d\n",
                   R.accepted, R.finished, mask_of(saw_seq_fault), t->revoked, any_tx);
            if (mask_of(saw_seq_fault) != 0xFF || t->revoked != 0xFF) fail("R1: a repeated collective was not refused on every die", -1);
            if (R.finished || any_tx) fail("R1: a repeated collective ran", -1);
        }
        group_clear(); if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }
        // R2 one die repeats while the others go on: that die refuses and revokes, the others wait
        if (good(a, 40, "A") && good(b, 40, "B")) {
            collectives += 2;
            Col n = {5, 4, 1, 100, GEN}; all_same(cd, n); cd[6] = a; delays(d, 20);
            Run R = run_col(cd, 0xFF, d, 30000, false);
            t->clk = 0; t->eval();
            printf("R2 die 6 repeats, the others ask the next collective: finished 0x%02x, sequencer faults 0x%02x, revoked 0x%02x, die faults 0x%02x, busy 0x%02x\n",
                   R.finished, mask_of(saw_seq_fault), t->revoked, mask_of(saw_fault), t->busy);
            if (mask_of(saw_seq_fault) != 0x40 || t->revoked != 0x40) fail("R2: only die 6 must refuse and revoke", -1);
            if (R.finished) fail("R2: a die finished", -1);
            if (t->busy != 0xBF) fail("R2: the other dies must still wait", -1);
        }
        group_clear(); if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }
        // R3 after the re-link the same collective is accepted again (new link masters)
        if (good(a, 40, "A after the re-link")) { collectives++; printf("R3 the same collective is accepted after a re-link (new masters)\n"); }
        // R4 stage ids out of time order are accepted once each, then refused: 10, 18, 11, 19, then 18 again
        Col s10 = {6, 10, 32, 100, GEN}, s18 = {6, 18, 1, 100, GEN}, s11 = {6, 11, 32, 100, GEN}, s19 = {6, 19, 1, 100, GEN};
        if (good(s10, 10, "10") && good(s18, 10, "18") && good(s11, 10, "11") && good(s19, 10, "19")) {
            collectives += 4;
            all_same(cd, s18); delays(d, 0);
            Run R = run_col(cd, 0x01, d, 3000, false);
            t->clk = 0; t->eval();
            printf("R4 stages 10, 18, 11, 19 accepted; die 0 asks stage 18 again: sequencer faults 0x%02x, revoked 0x%02x, finished 0x%02x\n",
                   mask_of(saw_seq_fault), t->revoked, R.finished);
            if (mask_of(saw_seq_fault) != 0x01 || t->revoked != 0x01) fail("R4: stage reuse not refused", 0);
        }
    } else if (sc == "never") {
        Col a = {0, 1, 64, 3, GEN};
        if (good(a, 40, "A")) collectives++;
        Col b = {0, 2, 65, 3, GEN}; all_same(cd, b); delays(d, 30);
        Run R = run_col(cd, 0xF7, d, 40000, false);          // die 3 does not ask
        t->clk = 0; t->eval();
        printf("die 3 does not ask for 40,000 clocks: accepted 0x%02x, finished 0x%02x, busy 0x%02x, faults 0x%02x, revoked 0x%02x\n",
               R.accepted, R.finished, t->busy, mask_of(saw_fault), t->revoked);
        if (R.accepted != 0xF7 || R.finished || t->busy != 0xF7 || mask_of(saw_fault) || t->revoked) fail("never: the others must wait without a fault or a result", -1);
        // now die 3 asks: the same payloads (new_payload is not called again: use the fields already set)
        long before[8]; memcpy(before, done_count, sizeof before);
        uint64_t t0 = clk;
        for (long i = 0; i < 100000; i++) {
            t->clk = 0; t->eval();
            t->req_valid = 0x08; t->eval();
            bool fire = t->req_valid & t->req_ready;
            step(); t->req_valid = 0;
            if (fire) break;
        }
        uint8_t fin = 0;
        for (long i = 0; i < 100000 && fin != 0xFF; i++) { step(); fin = 0; for (int r = 0; r < 8; r++) if (done_count[r] > before[r]) fin |= 1u << r; }
        printf("die 3 asks: finished 0x%02x after %llu clocks\n", fin, (unsigned long long)(clk - t0));
        if (fin != 0xFF) fail("never: the collective did not finish once the late die asked", -1);
        else { words_checked += verify(0xFF, 65); collectives++; }
    } else if (sc == "revoke") {
        Col a = {0, 1, 64, 3, GEN};
        if (good(a, 40, "A")) collectives++;
        // die 5 loses its permission (live low for one clock) in the middle of a 128-word collective
        Col b = {0, 2, 128, 3, GEN}; all_same(cd, b); delays(d, 0);
        new_payload(cd); for (int r = 0; r < 8; r++) set_fields(r, cd[r]);
        long before[8]; memcpy(before, done_count, sizeof before);
        t->req_valid = 0xFF; t->eval();
        if (t->req_ready != 0xFF) fail("revoke: requests not ready", -1);
        step(); t->req_valid = 0;
        long at = 400 + long(rng() % 1500);
        run(at);
        t->clk = 0; t->eval();
        uint8_t busy_before = t->busy;
        t->live = 0xDF; step(); t->live = 0xFF;
        run(40000);
        t->clk = 0; t->eval();
        uint8_t fin = 0; for (int r = 0; r < 8; r++) if (done_count[r] > before[r]) fin |= 1u << r;
        printf("die 5 denied %ld clocks into a 128-word collective (busy then 0x%02x): 40,000 clocks later finished 0x%02x, busy 0x%02x, die faults 0x%02x, run_enable 0x%02x, linked 0x%02x\n",
               at, busy_before, fin, t->busy, mask_of(saw_fault), t->run_enable, t->linked);
        if (busy_before != 0xFF) fail("revoke: the collective was not running when die 5 was denied", -1);
        if (fin) fail("revoke: a die finished", -1);
        if (t->run_enable != 0xDF || t->linked != 0xDF) fail("revoke: die 5, and only die 5, must have lost run_enable and its link", -1);
        if (t->busy != 0xDF) fail("revoke: the other dies must still wait", -1);
        if (mask_of(saw_fault) & 0xDF) fail("revoke: another die faulted", -1);
        group_clear();
        if (!bringup()) { printf("FAIL: bring-up\n"); return 1; }
        if (good(a, 40, "A after the re-link") && good(b, 40, "B after the re-link")) { collectives += 2; printf("after the board's group clear and a new bring-up the same collectives run\n"); }
    } else if (sc == "mismatch") {
        // one die asks another stage, generation, position, layer or word count than the other seven: a neighbour's
        // descriptor compare (or its own) fails; nobody finishes. (The word count shows at the next phase: the odd
        // die's second frame of phase 0 meets its neighbour's phase 1.)
        struct M { const char* what; Col odd; bool expect_fault; };
        Col base = {2, 6, 64, 20, GEN};
        static const M cases[] = {
            {"die 4 asks stage 5 instead of 6", {2, 5, 64, 20, GEN}, true},
            {"die 4 has another generation", {2, 6, 64, 20, GEN + 1}, true},
            {"die 4 has another position", {2, 6, 64, 21, GEN}, true},
            {"die 4 has another layer", {3, 6, 64, 20, GEN}, true},
            {"die 4 asks 66 words instead of 64", {2, 6, 66, 20, GEN}, true},
        };
        for (const M& m : cases) {
            Col a = {2, 1, 1, 20, GEN};
            if (!good(a, 40, "A")) break;
            collectives++;
            all_same(cd, base); cd[4] = m.odd; delays(d, 30);
            Run R = run_col(cd, 0xFF, d, 30000, false);
            t->clk = 0; t->eval();
            printf("%s: finished 0x%02x, die faults 0x%02x, revoked 0x%02x, busy 0x%02x\n", m.what, R.finished, mask_of(saw_fault), t->revoked, t->busy);
            if (R.finished) fail("mismatch: a die finished", -1);
            if (m.expect_fault && !t->revoked) fail("mismatch: no die faulted", -1);
            group_clear();
            if (!bringup()) { fail("bring-up", -1); break; }
        }
    } else if (sc == "cut" || sc == "replay") {
        // The collective time-out. COL_TIMEOUT_DEF is ergo_gather_seq's COL_TIMEOUT in this build.
        //   cut     the link into die 2, receive lane 0, carries nothing from 1,500 clocks into a 64-word collective.
        //   replay  the board offers die 2 a flit a second time: case 0 the phase-0 header again right after it was
        //           taken; case 1 that header again where the phase-3 header is due.
        // Every die that is waiting must raise its sequencer fault exactly COL_TIMEOUT + 2 clocks after its own
        // request was accepted (not before), revoke, and never give `done`; the die that took the bad flit faults at
        // once (gather_lane). A die that had finished (case 1 without the barrier: ring distance 4) holds a verified
        // result and has no time-out until it asks again; it then asks the next collective and must time out too.
        const uint64_t B = COL_TIMEOUT_DEF;
        int ncase = sc == "cut" ? 1 : 2;
        for (int cs = 0; cs < ncase; cs++) {
            Col a = {cs, 1, 64, 3, GEN};
            if (!good(a, 40, "A")) break;
            collectives++;
            Col b = {cs, 2, 64, 3, GEN}; all_same(cd, b); delays(d, 0);
            new_payload(cd); for (int r = 0; r < 8; r++) set_fields(r, cd[r]);
            long before[8]; memcpy(before, done_count, sizeof before);
            for (int i = 0; i < 16; i++) fire_cnt[i] = 0;
            for (int r = 0; r < 8; r++) { saw_fault[r] = false; saw_seq_fault[r] = false; t_seqf[r] = 0; }
            if (sc == "replay") { ilane = 2 * 2 + 0; t->obs_sel = ilane; cap_at = 0; inj_at = cs == 0 ? 1 : FPP * 3; cap_have = false; inj_done = false; inj_taken = 0; }
            t->req_valid = 0xFF; t->eval();
            if (t->req_ready != 0xFF) fail("requests not ready", -1);
            step(); t->req_valid = 0;
            uint64_t acc = clk - 1;
            if (sc == "cut") { run(1500); t->cut = 1u << (2 * 2 + 0); }
            while (clk < acc + B - 100) step();
            t->clk = 0; t->eval();
            uint8_t fin = 0; for (int r = 0; r < 8; r++) if (done_count[r] > before[r]) fin |= 1u << r;
            uint8_t victim = sc == "replay" ? 0x04 : 0x00;
            printf("%s case %d: %llu clocks after the requests (100 before the bound): finished 0x%02x busy 0x%02x die faults 0x%02x sequencer faults 0x%02x revoked 0x%02x",
                   sc.c_str(), cs, (unsigned long long)(clk - acc), fin, t->busy, mask_of(saw_fault), mask_of(saw_seq_fault), t->revoked);
            if (sc == "replay") printf("; inserted flits taken %ld (clock %llu after the requests)", inj_taken, (unsigned long long)(inj_clock - acc));
            printf("\n");
            if (sc == "replay" && inj_taken != 1) fail("replay: the inserted flit was not taken exactly once", 2);
            if (mask_of(saw_seq_fault)) fail("a sequencer fault before the bound", -1);
            if (mask_of(saw_fault) != victim || t->revoked != victim) fail("before the bound only the die that took the bad flit may have faulted", -1);
            if (barrier && fin) fail("a die finished although the barrier is on", -1);
            if (uint8_t(t->busy | fin | victim) != 0xFF || (t->busy & (fin | victim))) fail("every other die must be waiting or have finished", -1);
            uint8_t waiting = t->busy;
            while (clk < acc + B + 40) step();
            t->clk = 0; t->eval();
            uint8_t fin2 = 0; for (int r = 0; r < 8; r++) if (done_count[r] > before[r]) fin2 |= 1u << r;
            printf("  %llu clocks after the requests: finished 0x%02x busy 0x%02x sequencer faults 0x%02x revoked 0x%02x run_enable 0x%02x; fault clock after the request, per waiting die:",
                   (unsigned long long)(clk - acc), fin2, t->busy, mask_of(saw_seq_fault), t->revoked, t->run_enable);
            for (int r = 0; r < 8; r++) if (bit(waiting, r)) printf(" %lld", saw_seq_fault[r] ? (long long)(t_seqf[r] - acc) : -1LL);
            printf("\n");
            if (mask_of(saw_seq_fault) != waiting) fail("time-out: not exactly the waiting dies raised the sequencer fault", -1);
            for (int r = 0; r < 8; r++) if (bit(waiting, r) && saw_seq_fault[r] && t_seqf[r] != acc + B + 2) fail("time-out: the fault is not COL_TIMEOUT + 2 clocks after the request", r);
            if (uint8_t(t->revoked) != uint8_t(waiting | victim)) fail("time-out: not every waiting die revoked", -1);
            if (fin2 != fin || t->busy) fail("time-out: a die finished or is still busy after the bound", -1);
            scanning = true;                    // every die that did not finish reads zero at every address
            for (int o = 0; o < 8; o++) for (int i = 0; i < 66; i++) {
                for (int r = 0; r < 8; r++) set_rd(r, o, i);
                step();
                for (int r = 0; r < 8; r++) if (!bit(fin, r) && !rd_zero(r)) fail("a die without a result shows read data", r);
            }
            scanning = false;
            if (fin) {
                // the dies that finished ask the next collective; nobody answers: they time out as well
                words_checked += verify(fin, 64);
                Col c = {cs, 3, 1, 3, GEN}; all_same(cd, c); for (int r = 0; r < 8; r++) set_fields(r, cd[r]);
                t->clk = 0; t->eval(); t->req_valid = fin; t->eval();
                if ((t->req_ready & fin) != fin) fail("the finished dies are not ready for the next request", -1);
                step(); t->req_valid = 0;
                uint64_t acc2 = clk - 1;
                while (clk < acc2 + B + 40) step();
                t->clk = 0; t->eval();
                printf("  the finished dies (0x%02x) ask the next collective: sequencer faults 0x%02x revoked 0x%02x; fault clock after that request:", fin, mask_of(saw_seq_fault), t->revoked);
                for (int r = 0; r < 8; r++) if (bit(fin, r)) printf(" %lld", saw_seq_fault[r] ? (long long)(t_seqf[r] - acc2) : -1LL);
                printf("\n");
                for (int r = 0; r < 8; r++) if (bit(fin, r) && (!saw_seq_fault[r] || t_seqf[r] != acc2 + B + 2)) fail("time-out of the next collective on a die that had finished", r);
            }
            if (t->revoked != 0xFF) fail("in the end every die must be revoked", -1);
            t->cut = 0; ilane = -1;
            group_clear();
            if (!bringup()) { fail("bring-up after the time-out", -1); break; }
            if (!good(a, 40, "A after the board's group clear") || !good(b, 40, "B after the board's group clear")) break;
            collectives += 2;
            printf("  after the board's group clear and a new bring-up the same collectives run\n");
        }
    } else if (sc == "parseu" || sc == "scrseu") {
        // parseu: after a finished one-word collective, one bit of one of the registers
        // that bound die 3's reads (words_q, half_q, hw_q, use_q; case 0..3) is flipped once; then a read of the zero
        // fill (origin 5, index 0: rd_data_b) is made. The die must fault and show nothing. scrseu: after a
        // finished 64-word collective, one bit of one scratch word of die 2 is flipped (case 0: a word of die 5's
        // share; case 1: a word of its own share); the die must read the true word before and, after the flip,
        // fault and show nothing when that word is read.
        bool control = argc > 4 && std::string(argv[4]) == "control";
        int only = argc > 5 ? atoi(argv[5]) : -1;
        if (!(BIND_DEF && OVL_DEF)) { printf("%s needs BIND = 1 and OVERLAP = 1\n", sc.c_str()); fails++; }
        const char* pv[4] = {"words_q", "half_q", "hw_q", "use_q"};
        int ncase = sc == "parseu" ? 4 : 2;
        for (int ci = 0; ci < ncase && BIND_DEF && OVL_DEF; ci++) {
            if (only >= 0 && ci != only) continue;
            long f0 = fails;
            Col c = {8, 11 + ci, sc == "parseu" ? 1 : 64, 25 + ci, GEN};
            if (!good(c, 20, "the collective")) break;
            collectives++;
            int r = sc == "parseu" ? 3 : 2;
            for (int k = 0; k < 8; k++) saw_seq_fault[k] = false;
            bool shown = false;
            if (sc == "parseu") {
                char n[200]; snprintf(n, sizeof n, "TOP.link_ring.dies[%d].g.seq.%s", r, pv[ci]);
                vpiHandle h = vpi_handle_by_name((PLI_BYTE8*)n, nullptr);
                if (!h) { printf("no VPI handle for %s\n", n); exit(2); }
                s_vpi_value v; v.format = vpiIntVal; vpi_get_value(h, &v); int v0 = v.value.integer;
                int b = (ci == 3 && LU_DEF == 1) ? 0 : 1;
                v.value.integer = v0 ^ (1 << b); vpi_put_value(h, &v, nullptr, vpiNoDelay);
                scanning = true; set_rd(r, 5, 0); step(); step(); scanning = false;
                shown = !rd_zero(r);
                printf("parseu case %d: die %d %s %d -> %d (one bit); then a read of (origin 5, index 0): sequencer fault %d, read data %s\n",
                       ci, r, pv[ci], v0, v0 ^ (1 << b), saw_seq_fault[r], shown ? "SHOWN" : "zero");
                v.value.integer = v0; vpi_put_value(h, &v, nullptr, vpiNoDelay);
            } else {
                int o = ci == 0 ? 5 : r, i = ci == 0 ? 7 : 40;
                Slot sl = slot_of(i, c.words);
                BW tw = pl_word(o, i), w0 = read_word(r, o, i);
                if (w0 != tw) fail("scrseu: before the upset the die must read the true word", r);
                if (saw_seq_fault[r]) fail("scrseu: a fault before the upset", r);
                BW x = scr_get(r, sl.unit, sl.lane, o, sl.j);
                if (x != tw) fail("scrseu: the scratch slot does not hold the word (bench's slot map)", r);
                x[3] ^= 1u << 17; scr_put(r, sl.unit, sl.lane, o, sl.j, x);
                step();
                BW w1 = read_word(r, o, i);
                shown = w1 != ZW;
                printf("scrseu case %d: die %d, word %d of die %d (unit %d, lane %d, j %d) one bit flipped in the scratch after done; the read shows %s; sequencer fault %d\n",
                       ci, r, i, o, sl.unit, sl.lane, sl.j, w1 == x ? "the ALTERED word" : w1 == ZW ? "zero" : w1 == tw ? "the true word" : "another word", saw_seq_fault[r]);
            }
            if (!control) {
                if (!saw_seq_fault[r]) fail("the die did not fault", r);
                if (shown) fail("the die showed data", r);
            } else {
                if (saw_seq_fault[r]) fail("control: the die faulted", r);
                printf("  UNDETECTED (control)\n");
            }
            printf("  case %d: %s\n", ci, fails == f0 ? "as expected" : "NOT as expected");
            run(500);
            group_clear();
            if (!bringup()) { fail("bring-up after the case", -1); break; }
        }
    } else if (sc == "relay" || sc == "commit" || sc == "token" || sc == "stale" || sc == "oneword" || sc == "forge" || sc == "forgeseu" || sc == "pad") {
        bool control = argc > 4 && std::string(argv[4]) == "control";
        int only = argc > 5 ? atoi(argv[5]) : -1;
        collectives += detection(sc, control, only, barrier, GEN);
    } else { printf("unknown scenario\n"); return 2; }

    if (BIND_DEF) {
        printf("%ld commit-first checks (C), %ld transcript checks against the model (T)\n", cf_checks, chain_checks);
        if ((sc == "pos" || sc == "timing") && (!cf_checks || !chain_checks)) { fails++; printf("CHECK FAIL: check C or T never ran\n"); }
    }
    printf("%llu clocks; %ld collectives finished and verified; %ld zero checks (Z); %s: %ld check(s) failed\n", (unsigned long long)clk, collectives,
           zero_checks, fails ? "FAIL" : "PASS", fails);
    delete t;
    return fails ? 1 : 0;
}
