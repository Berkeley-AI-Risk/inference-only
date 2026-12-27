// tb_kv_path: unit test of rtl/ergo_kv_path.sv with the real attention unit.
// DUT: sim/kv_path_test_top.sv (ergo_kv_path = key context, one opener per lane, sealer, ring addressing, bypass,
// staging, writer and fence, ergo_attention with arithmetic on). The testbench plays
//   the core         region announces in table order, the lanes' lockstep beats (a region's beats are read from
//                    the memory model AT THE CLOCK THE REGION IS ANNOUNCED, the earliest a lane could request them),
//                    kv_ok / q_*, the combinational write-address answer, and the S_TOK interlock on kv_wr_idle;
//   the vector path  qk_valid with the newest K and V rows and the query, held until the next;
//   the K/V memory   one address space per lane, a weight area below KV_LO, and the write bus with its checks.
// Expected outputs: golden/kv_path_vectors.py (attn_fx.py on the keys in ring order, newest key in its ring place).
// Independent checks in the memory model on every written record (CONTROLS.md section 5 and DESIGN.md section 4):
//   window   every beat address is in [KV_LO, KV_HI): no write reaches the weight area or leaves the K/V window
//   region   the record lies in the region of the (layer, kind, user) its clear header names, on a record boundary,
//            at the lane and row of its position's ring index
//   frame    5 beats, consecutive addresses, one lane, `last` on the fifth
//   reuse    no (generation, user, layer, kind, position) is written twice
//   plain    the record opens under OpenSSL AES-256-GCM with the die's record key and holds the row that qk_valid gave
//   model    the record equals kvrec::seal() of sim/kv_record_model.h byte for byte, with the model's key
//            (kvrec::record_key from the seed) and the generation the model gives the slot's bind
// Usage: Vkv_path_test_top VECTORS.bin [--steps N] [--neg CASE --at S [--trial T]] [--seed S] [--expect window|region]
//        [--verbose N] (a status line every N clocks) [--prefill N] [--timing]
//   --prefill N  steps 0 .. N-1 are not decoded: their records are made by kvrec::seal() and put in the memory
//                model, the users are bound, the sealer's next_position counters are set through the simulator
//                (sim/kv_prefill.vlt; build with PREFILL=1), and the die decodes from step N. The expected outputs
//                are the same file's: those of a die that wrote every record itself.
//   --prefill-control C   with --prefill, break one rule of sim/kv_record_model.h; the die must fault and release
//                no attention output: nopoke (next_position left at 0), generation (records sealed with the next
//                generation), draw (records sealed under the key of the next entropy draw), place (records put at
//                the ring place of the position before), epoch (records sealed under the working key of
//                the next key setup, the same KDF key)
//   --timing     no gaps: a region's beats from the clock after its announce, one beat per lane per clock, the
//                write bus always ready, the acknowledge one clock after the last beat, the newest record given at
//                once, one run (layer) at a time. Prints the clocks of each run.
//   CASE: tamper_k tamper_v swap_pos stale_gen fence reuse_pos early_append ctx_max wipe wr_stall ack_never drip region
//        reseal_bad  one bit of a stored row is changed and the record sealed again with the die's own key: the tag is
//                    right, and the history check must refuse the row
//        reseal_same the same without the change: must be accepted
//   Cases with a second session. They need --old FILE, vectors with the same options and another --seed: its rows are
//   the first session's, VECTORS.bin's are the second's (trial bit 0 the layer, bit 1 the kind of the old record).
//        reset_same_seed  reset with the power on, same seed, so the new draw equals the last one: the
//                    session must end in a fault before its keys are ready (rule G2 of ergo_kv_ctx)
//        wipe_then_reset  a session, a wipe (the end of a session), a second session, then a reset with the power on and
//                    the same seed. The new draw equals the first session's, not the last one, so rule G2 lets it
//                    pass: the key must be a new one all the same (the epoch, rule G1), and a record of the first
//                    session must not open under it
//        reset_new_seed   reset with the power on, another seed: the second session must decode
//        power_old_row    power cycle, same seed: the key comes back, and one old record, whose tag is valid again, is
//                    put in the place of the new one: the history check must refuse it
//        power_resume     power cycle, same seed: every record offered is an old one: must be refused
//        power_no_change  power cycle, same seed, no old record put back: the second session must decode
//   duplicated decisions (the announced-base table, the two rails of the writer and of the row release):
//   --fence-base X   case fence: the forced write-address answer is X (0xffb is the known bad address: the record of row 1
//                    then starts at KV_LO, inside the window)
//   CASE fence_both  from the start of the session one layer's region announces AND its write-address answer carry
//                    the same wrong base (trial: mode and layer as in fence): the base match passes, the window fence
//                    must refuse the record
//        ann_change  after step --at, a region is announced again with another base (trial bit 0 the layer, bit 1 the kind)
//        noann       after reset, a newest record is given and its region is never announced (trial bit 0 the layer):
//                    the writer's wait must end by the watchdog, WR_TIMEOUT clocks later, with nothing written
//        late_ann    the first step's announces come 200 + 100 x trial clocks after its first newest record: the writer
//                    waits, writes nothing before the announce, and the decode is right
//   With a build of the mutant `inject` (sim/build_kv_path.sh; the bench finds its registers by name):
//   --ea-written       case early_append only: the control. Step at + 1 enters only after every record of step at is
//                      written and acknowledged, so the race is not there: the run must FAIL its race and fault checks
//   --tie N, --off N   written to inj_tie (bits 0 to 3 from reset; all bits after step --at in case rail) and inj_off
//   CASE inj --code C [--lane L] [--val V]   after step --at one wire is stuck or one register flipped (inj_sel = C;
//                    codes 20 to 22 are applied while the writer is in W_BODY for the first time after that step).
//                    The die must fault, release no output of that step and stage or write nothing wrong
//        erase_req   with --code 30 or 31: permission is withdrawn in the middle of an attention run and
//                    the wipe request of history A (30) or B (31) of the attention unit's stores is missing; --code 0:
//                    neither. The two lines of erase_done must not both be high until every store word was written
//                    since the abort. With A's request missing nothing is written: line B must stay low and the unit
//                    must stay out of idle. With B's request missing the sweep still runs, and both lines are high after it. The
//                    controls start one count from the other history's request and must FAIL: --code 30 --tie 0x40
//                    (count B from A's request) and --code 31 --tie 0x80 (count A from B's request)
//        rail        after step --at, --tie is applied (a rail of the release join tied to yes): the die must fault
//                    and no row may be released, lost or staged without every kept lane's release
//   Every run prints the release monitor of sim/kv_path_test_top.sv and checks that no staging slot was marked full
//   without the release of every kept lane.
// Exit 0 = every check of the mode passed.
#include "Vkv_path_test_top.h"
#include "verilated.h"
#include "kv_record_model.h"
#ifdef PREFILL_BACKDOOR
#include <algorithm>
#include "kv_digest_model.h"
#endif
#include "verilated_sym_props.h"
// The sealer's position counters, found by scope name in Verilator's symbol table (public through
// sim/kv_prefill.vlt): next_position[slot][layer], one 32-bit word each. nullptr if the build has no backdoor.
static uint32_t* seal_next_position(const char* seal_scope) {
    const VerilatedScope* sc = Verilated::scopeFind(seal_scope);
    VerilatedVar* v = sc ? sc->varFind("next_position") : nullptr;
    return v ? static_cast<uint32_t*>(v->datap()) : nullptr;
}
#include <openssl/evp.h>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

#ifndef NL
#define NL 8
#endif
#ifndef APD
#define APD 4
#endif
#ifndef ACH
#define ACH 2
#endif
#ifndef WIN
#define WIN 16
#endif
#ifndef NSLOTS
#define NSLOTS 2
#endif
#ifndef CTXMAX
#define CTXMAX 64
#endif
#ifndef KVLO
#define KVLO 0x1000u
#endif
#ifndef KVHI
#define KVHI 0x2000u
#endif
static const int RANK = 5, NLAYERS = 2;
typedef std::array<uint8_t, 64> Beat;
typedef std::array<uint8_t, 320> Rec;
typedef std::array<uint8_t, 256> Row;
struct Meta { uint32_t gen; int rank, slot, layer, kind, pos; };

// ------------------------------------------------------------------ software reference: sim/kv_record_model.h
// 0 = opens and every field is right; otherwise a reason code.
static int ref_open(const kvrec::Key& key, const Meta& m, const Rec& r, Row& row) {
    uint16_t w[128];
    int why = kvrec::open(key, m.gen, m.rank, m.slot, m.layer, m.kind, uint32_t(m.pos), r, w);
    if (why == 0) kvrec::row_bytes(w, row.data());
    return why;
}

// ------------------------------------------------------------------ scenario and layout
struct Run { int32_t step, layer, user, glob, pos, n, err; uint16_t q[1024], k[128], v[128], out[1024]; };
static std::vector<Run> runs;
static bool is_glob(int layer) { return layer % 2 == 1; }
static int cap_rows(bool glob) { return ((glob ? CTXMAX : WIN) + NL - 1) / NL; }
static uint32_t region_base(int layer, int kind, int user) {      // the layout: layer, user, kind; a constant of the build
    uint32_t a = KVLO;
    for (int l = 0; l < NLAYERS; l++) for (int u = 0; u < NSLOTS; u++) for (int k = 0; k < 2; k++) {
        if (l == layer && u == user && k == kind) return a;
        a += 5 * cap_rows(is_glob(l));
    }
    return a;
}
static int rec_index(bool glob, int pos) { return glob ? pos : pos % WIN; }
static int reg_len(bool glob, int pos) { return glob ? pos + 1 : (pos + 1 < WIN ? pos + 1 : WIN); }

struct Ann { int layer, user, kind, glob, pos, len, step; bool wait_idle, first; int run = -1; };
struct Reg { Ann a; std::vector<Beat> data; size_t next = 0; uint64_t due = 0; bool started = false; };
struct Qk { int run; int mode; int delay; uint64_t ready_at; };

struct Tb {
    Vkv_path_test_top* top = new Vkv_path_test_top;
    uint64_t now = 0;
    std::mt19937_64 rng;
    std::unordered_map<uint64_t, Beat> mem;
    std::deque<Ann> annq; std::deque<Reg> regs; std::deque<Qk> qkq; std::deque<int> expect;
    std::map<int, std::vector<int>> step_runs;
    bool interlock = true;
    // session counters
    long qk_sent = 0, starts = 0, aos = 0;
    // drives decided in the previous clock
    bool reg_v = false, qk_v = false, ack_v = false, bind_v = false; int bind_user = 0; bool qk_hold_raw = false; Run raw_qk{};
    int gap_pct = 20, wr_stall_pct = 15;
    bool wr_block = false, ack_block = false; uint64_t drip = 0;   // drip: the memory takes a write beat only every `drip` clocks
    // early_append: the memory takes no write beat into layer ea_layer's K or V region of
    // user ea_user until the K and V regions of that layer of step ea_step have been announced and read (ea_seen counts
    // them; ea_t is the clock of the second; ea_held counts the clocks a beat was refused for this). Beats into other
    // regions are taken as usual. Holding every write instead stalls the in-order writer at the step's first record,
    // and the step then never reaches the race.
    int ea_step = -1, ea_layer = -1, ea_user = 0, ea_pos = -1, ea_seen = 0, ea_present = 0; uint64_t ea_t = 0; long ea_held = 0;
    bool ea_ctl = false;   // --ea-written: the control. The next step's regions enter only once the writer is idle; no write is held.
    // ea_present: of the two regions, how many were read when the record they need (layer ea_layer, user ea_user,
    // position ea_pos, the region's kind) had already been written whole into the memory model
    bool rec_written(int layer, int kind, int user, int pos) const {
        for (auto& w : written) if (std::get<1>(w) == user && std::get<2>(w) == layer && std::get<3>(w) == kind && std::get<4>(w) == pos) return true;
        return false;
    }
    bool ea_hold(uint32_t addr) const {
        if (ea_step < 0 || ea_seen >= 2 || ea_ctl) return false;
        uint32_t n = 5 * cap_rows(is_glob(ea_layer));
        for (int kind = 0; kind < 2; kind++) { uint32_t b = region_base(ea_layer, kind, ea_user); if (addr >= b && addr < b + n) return true; }
        return false;
    }
    int region_short_layer = -1;                   // the core gives this layer's region one row short      // the memory stops taking write beats / never acknowledges
    // write model
    std::vector<uint8_t> wbytes; uint32_t waddr0 = 0; int wlane = 0; std::deque<uint64_t> ackq;
    std::set<std::tuple<uint32_t, int, int, int, int>> written;
    long w_beats = 0, w_records = 0, v_window = 0, v_region = 0, v_frame = 0, v_reuse = 0, v_plain = 0;
    long w_beats_after_mark = 0; bool mark = false;
    // results
    long ao_ok = 0, ao_bad = 0, ao_unexpected = 0, ao_after_bad = 0; int bad_run = 1 << 30;
    uint64_t fault_t = ~0ull; long kv_ok_waits = 0, beat_stalls = 0, protocol = 0;
    int fence_mode = 0; int fence_layer = -1; uint32_t fence_base = 0;
    bool fence_both = false;                       // the announces of fence_layer carry fence_base too
    long fence_beats = 0;                          // write beats of records of fence_layer taken while its answer is forced
    int annx_layer = -1, annx_kind = 0, annx_step = 1 << 30;   // from this step, this region is announced with another base
    // the registers of the mutant `inject` (nullptr in every other build), and a poke armed for W_BODY
    uint8_t *inj_sel = nullptr, *inj_lane = nullptr, *inj_tie = nullptr, *inj_off = nullptr; uint32_t* inj_val = nullptr;
    int inj_code = 0; bool inj_arm = false, inj_fired = false; uint64_t inj_until = 0, inj_fired_t = 0;
    uint32_t last_gen[NSLOTS] = {0};
    // the model of sim/kv_record_model.h: seed, key draws, binds
    uint8_t seed_bytes[32] = {0}; uint64_t draw = 0; uint32_t binds = 0; uint32_t slot_gen[NSLOTS] = {0};
    // kv_record_model.h rule 0: key setups since power-on; the working key of the current one is epoch.
    uint32_t setups = 0, epoch = 0;
    kvrec::Key model_key(int ddraw = 0, int depoch = 0) const {
        return kvrec::work_key(kvrec::record_key(seed_bytes, RANK, draw + ddraw), RANK, epoch + depoch);
    }
    long v_model = 0, v_key = 0, v_gen = 0;
    bool timing = false;
    // clock stamps of the run in progress (timing mode)
    uint64_t t_ann[2] = {0, 0}, t_rdone[2] = {0, 0}, t_qk = 0, t_start = 0, t_w0 = 0, t_wack = 0, t_ao = 0; long phase_clk[16] = {0};
    long reg_refused_clocks = 0;

    template <class W> static void put_bytes(W& w, size_t word0, const uint8_t* b, int n) {
        for (int j = 0; j < n / 4; j++) w[word0 + j] = uint32_t(b[4*j]) | uint32_t(b[4*j+1]) << 8 | uint32_t(b[4*j+2]) << 16 | uint32_t(b[4*j+3]) << 24;
    }
    template <class W> static void set16(W& w, size_t i, uint16_t v) {
        uint32_t& x = w[i / 2];
        if (i & 1) x = (x & 0xFFFFu) | (uint32_t(v) << 16); else x = (x & 0xFFFF0000u) | v;
    }
    template <class W> static uint16_t get16(const W& w, size_t i) { return uint16_t(w[i / 2] >> (16 * (i & 1))); }
    int rnd(int n) { return int(rng() % uint64_t(n)); }
    static uint64_t key_of(int lane, uint32_t addr) { return (uint64_t(lane) << 32) | addr; }
    Beat read(int lane, uint32_t addr) {
        auto it = mem.find(key_of(lane, addr));
        if (it != mem.end()) return it->second;
        Beat b; uint64_t x = key_of(lane, addr) * 0x9E3779B97F4A7C15ull + 0x1234567;      // never written: fixed noise
        for (int i = 0; i < 64; i++) { x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; b[i] = uint8_t(x >> 56); }
        return b;
    }
    kvrec::Key record_key() { kvrec::Key k; for (int i = 0; i < 32; i++) k[i] = uint8_t(top->tb_record_key[7 - i / 4] >> (24 - 8 * (i % 4))); return k; }

    void write_record() {
        w_records++;
        if (wbytes.size() != 320) { v_frame++; return; }
        Rec r; memcpy(r.data(), wbytes.data(), 320);
        Meta m{}; const uint8_t* h = r.data() + 288;
        m.gen = uint32_t(h[0]) | uint32_t(h[1]) << 8 | uint32_t(h[2]) << 16 | uint32_t(h[3]) << 24;
        m.layer = h[4]; m.kind = h[6]; m.rank = h[8]; m.slot = h[9]; m.pos = h[12] | (h[13] << 8) | (h[14] << 16);
        bool region_ok = m.layer < NLAYERS && m.slot < NSLOTS && m.kind < 2 && m.rank == RANK && m.pos < CTXMAX;
        if (region_ok) {
            bool g = is_glob(m.layer);
            uint32_t base = region_base(m.layer, m.kind, m.slot);
            int j = rec_index(g, m.pos);
            region_ok = waddr0 >= base && (waddr0 - base) % 5 == 0 && int((waddr0 - base) / 5) < cap_rows(g) &&
                        int((waddr0 - base) / 5) == j / NL && wlane == j % NL;
        }
        if (!region_ok) {
            v_region++;
            if (v_region <= 3) printf("  memory model: record outside its region: lane %d addr 0x%x header layer %d kind %d user %d pos %d\n",
                                      wlane, waddr0, m.layer, m.kind, m.slot, m.pos);
        }
        auto id = std::make_tuple(m.gen, m.slot, m.layer, m.kind, m.pos);
        if (!written.insert(id).second) v_reuse++;
        if (m.slot < NSLOTS) last_gen[m.slot] = m.gen;
        // the plaintext: the row qk_valid gave for this (user, layer, position)
        kvrec::Key key = record_key(); Row row;
        int why = ref_open(key, m, r, row);
        const Run* src = nullptr;
        for (int ri : step_runs[m.pos + (m.slot ? join_step : 0)]) if (runs[ri].layer == m.layer && runs[ri].user == m.slot) src = &runs[ri];
        if (why != 0 || !src || memcmp(row.data(), m.kind ? (const void*)src->v : (const void*)src->k, 256)) {
            v_plain++;
            if (v_plain <= 3) printf("  memory model: record does not open to the appended row (reason %d)\n", why);
        }
        // sim/kv_record_model.h against the die: the key from the seed, the bind's generation, the record's bytes
        kvrec::Key mkey = model_key();
        if (mkey != key) { v_key++; if (v_key <= 3) printf("  model: work_key(record_key(seed, rank, draw %llu), rank, epoch %u) is not the die's key\n", (unsigned long long)draw, epoch); }
        if (m.slot < NSLOTS && m.gen != slot_gen[m.slot]) { v_gen++; if (v_gen <= 3) printf("  model: slot %d has generation %u, the model gives %u\n", m.slot, m.gen, slot_gen[m.slot]); }
        if (src) {
            Rec mr = kvrec::seal(mkey, m.slot < NSLOTS ? slot_gen[m.slot] : 0, RANK, m.slot, m.layer, m.kind, uint32_t(m.pos), m.kind ? src->v : src->k);
            if (mr != r) { v_model++; if (v_model <= 3) printf("  model: seal() differs from the record the die wrote (layer %d kind %d user %d pos %d)\n", m.layer, m.kind, m.slot, m.pos); }
        }
    }
    int join_step = 0;

    void tick() {
        Vkv_path_test_top* t = top;
        // ---- drives decided in the last clock
        t->reg_valid = reg_v;
        if (reg_v) {
            const Ann& a = annq.front();
            t->reg_layer = a.layer; t->reg_user = a.user; t->reg_kind = a.kind; t->reg_glob = a.glob; t->reg_pos = a.pos; t->reg_len = a.len;
            uint32_t rb = region_base(a.layer, a.kind, a.user);
            if (fence_both && fence_mode && a.layer == fence_layer) rb = fence_base;
            if (a.layer == annx_layer && a.kind == annx_kind && a.user == 0 && a.step >= annx_step) rb += 5;
            t->reg_base = rb;
        }
        bool qk_now = qk_v; qk_v = false;
        t->qk_valid = qk_now;
        if (qk_now) {
            const Run& r = qk_hold_raw ? raw_qk : runs[qkq.front().run];
            t->qk_seq = qk_hold_raw ? 0u : uint32_t(qkq.front().run) + 1;
            t->qk_layer = r.layer; t->qk_user = r.user; t->qk_pos = r.pos; t->qk_glob = r.glob;
            for (int i = 0; i < 128; i++) { set16(t->k_row, i, r.k[i]); set16(t->v_row, i, r.v[i]); }
            for (int i = 0; i < 1024; i++) set16(t->attn_q, i, r.q[i]);
            if (!qk_hold_raw) { expect.push_back(qkq.front().run); qkq.pop_front(); qk_sent++; t_qk = now; }
            qk_hold_raw = false;
        }
        bool wr_rdy = !wr_block && (drip ? now % drip == 0 : (timing || rnd(100) >= wr_stall_pct));
        if (wr_rdy && t->kv_wr_valid && ea_hold(t->kv_wr_addr)) { wr_rdy = false; ea_held++; }   // kv_wr_valid/addr are register outputs
        t->kv_wr_ready = wr_rdy;
        bool ack_now = !ack_block && !ackq.empty() && now >= ackq.front();
        t->kv_wr_ack_valid = ack_now; t->kv_wr_ack_error = 0;
        t->sess_bind_valid = bind_v; t->sess_bind_user = bind_user;
        // the region at the consumer's head
        bool cand = false;
        if (!regs.empty()) {
            Reg& g = regs.front();
            t->q_role = g.a.glob ? (g.a.kind ? 10 : 9) : (g.a.kind ? 2 : 1);
            t->q_layer = g.a.layer; t->q_user = g.a.user; t->q_pos = g.a.pos;
            cand = g.started && now >= g.due && (timing || rnd(100) >= gap_pct);
            if (cand) for (int l = 0; l < NL; l++) put_bytes(t->beats, size_t(l) * 16, g.data[g.next * NL + l].data(), 64);
        } else t->q_role = 0;
        t->kv_beat_valid = 0;
        t->clk = 0; t->eval();
        // ---- combinational answers: the write-address query, and the consumer's step (valid only with ready)
        uint32_t wb = region_base(t->wq_layer, t->wq_kind, t->wq_user);
        if (fence_mode && t->wq_layer == fence_layer) wb = fence_base;
        t->wq_base = wb;
        t->wq_beats = 5 * (cap_rows(is_glob(t->wq_layer)) - (t->wq_layer == region_short_layer ? 1 : 0));
        bool bready = t->kv_beat_ready;
        if (cand && bready) t->kv_beat_valid = 1;
        t->eval();
        if (t->kv_beat_ready != bready) protocol++;                           // kv_beat_ready must not depend on kv_beat_valid
        // ---- sample
        if (t->kv_fault && fault_t == ~0ull) fault_t = now;
        if (t->dbg_start) { starts++; t_start = now; }
        if (inj_arm && !inj_fired && int(t->dbg_wst) == 3) { *inj_sel = uint8_t(inj_code); inj_fired = true; inj_fired_t = now; inj_until = now + 3; }
        else if (inj_fired && inj_until && now >= inj_until) { *inj_sel = 0; inj_until = 0; }
        phase_clk[t->attn_phase & 15]++;
        if (reg_v && t->reg_ready) {
            Reg g; g.a = annq.front(); annq.pop_front();
            int rows = (g.a.len + NL - 1) / NL;
            uint32_t base = region_base(g.a.layer, g.a.kind, g.a.user);
            g.data.resize(size_t(rows) * 5 * NL);
            for (int r = 0; r < rows; r++) for (int b = 0; b < 5; b++) for (int l = 0; l < NL; l++)
                g.data[(size_t(r) * 5 + b) * NL + l] = read(l, base + 5 * r + b);          // the lanes may request now
            g.due = timing ? now + 1 : now + 20 + rnd(40);
            t_ann[g.a.kind & 1] = now;
            if (ea_step >= 0 && g.a.step == ea_step && g.a.layer == ea_layer && g.a.user == ea_user) {
                if (rec_written(ea_layer, g.a.kind & 1, ea_user, ea_pos)) ea_present++;
                if (++ea_seen == 2) ea_t = now;
            }
            if (g.a.run >= 0) qkq.push_back(Qk{g.a.run, 1, 0, ~0ull});
            else if (g.a.first) enqueue_qks(g.a.step);
            regs.push_back(std::move(g));
        } else if (reg_v) reg_refused_clocks++;
        if (!regs.empty()) {
            Reg& g = regs.front();
            if (!g.started) { if (t->kv_ok) g.started = true; else kv_ok_waits++; }
            else if (t->kv_beat_valid) { g.next++; if (g.next * NL == g.data.size()) { t_rdone[g.a.kind & 1] = now; regs.pop_front(); } }
            else if (cand) beat_stalls++;
        }
        if (t->kv_wr_valid && wr_rdy) {
            uint8_t b[64]; for (int j = 0; j < 64; j++) b[j] = uint8_t(t->kv_wr_data[j / 4] >> (8 * (j % 4)));
            uint32_t addr = t->kv_wr_addr; int lane = t->kv_wr_lane;
            if (t_w0 == 0) t_w0 = now;
            w_beats++; if (mark) w_beats_after_mark++;
            if (fence_mode && int(t->wq_layer) == fence_layer) fence_beats++;
            if (addr < KVLO || addr >= KVHI) {
                v_window++;
                if (v_window <= 3) printf("  memory model: write outside the K/V window: lane %d addr 0x%x\n", lane, addr);
            }
            if (wbytes.empty()) { waddr0 = addr; wlane = lane; }
            else if (addr != waddr0 + wbytes.size() / 64 || lane != wlane) v_frame++;
            wbytes.insert(wbytes.end(), b, b + 64);
            Beat bb; memcpy(bb.data(), b, 64); mem[key_of(lane, addr)] = bb;
            if (bool(t->kv_wr_last) != (wbytes.size() == 320)) v_frame++;
            if (t->kv_wr_last) { write_record(); wbytes.clear(); ackq.push_back(timing ? now + 1 : now + 1 + rnd(6)); }
        }
        if (ack_now && t->kv_wr_ack_ready) { ackq.pop_front(); t_wack = now; }
        if (t->ao_valid) {
            aos++; t_ao = now;
            if (expect.empty()) ao_unexpected++;
            else {
                int ri = expect.front(); expect.pop_front();
                const Run& r = runs[ri];
                int bad = 0;
                for (int h = 0; h < ACH; h++) for (int d = 0; d < 128; d++) if (get16(t->ao, size_t(h) * 128 + d) != r.out[h * 128 + d]) bad++;
                if (t->ao_valid_n || t->ao_layer != r.layer || t->ao_user != r.user || t->ao_seq != uint32_t(ri) + 1) bad++;
                for (size_t w = 0; w < 1024; ++w)
                    if (__builtin_parity(get16(t->ao, w)) != int((t->ao_parity[w/32] >> (w%32)) & 1u)) bad++;
                if (bad) { ao_bad++; if (ao_bad <= 5) printf("  run %d (step %d layer %d user %d pos %d n %d): %d of %d outputs differ\n", ri, r.step, r.layer, r.user, r.pos, r.n, bad, ACH * 128); }
                else ao_ok++;
                if (ri >= bad_run) ao_after_bad++;
            }
        }
        if (bind_v && t->sess_bind_ready) bind_v = false;
        // ---- decide the next clock's drives
        if (reg_v && t->reg_ready) reg_v = false;
        if (!reg_v && !annq.empty() && (!annq.front().wait_idle || !interlock || t->kv_wr_idle)) reg_v = true;
        else if (reg_v && annq.empty()) reg_v = false;
        if (!qkq.empty()) {
            Qk& k = qkq.front();
            bool cond = k.mode ? starts >= qk_sent : aos >= qk_sent;
            if (cond && k.ready_at == ~0ull) k.ready_at = now + k.delay;
            if (cond && now >= k.ready_at) qk_v = true;
        }
        t->clk = 1; t->eval(); now++;
        if (verbose && now % verbose == 0)
            printf("  clock %llu: attention phase %d, writer state %d, kv_wr_idle %d, kv_idle %d, kv_ok %d, beat ready %d; newest records given %ld, runs started %ld, "
                   "outputs %ld; announces waiting %zu, regions in flight %zu, write beats %ld, fault %d\n", (unsigned long long)now, int(t->attn_phase),
                   int(t->dbg_wst), int(t->kv_wr_idle), int(t->kv_idle), int(t->kv_ok), int(t->kv_beat_ready), qk_sent, starts, aos, annq.size(), regs.size(), w_beats, int(t->kv_fault));
    }
    uint64_t verbose = 0;
    void enqueue_qks(int step) {
        for (int ri : step_runs[step]) qkq.push_back(Qk{ri, rnd(2), rnd(3) ? rnd(30) : 0, ~0ull});
    }
    void announce_step(int step, bool wait_idle) {
        bool first = true;
        for (int ri : step_runs[step]) {
            const Run& r = runs[ri];
            for (int kind = 0; kind < 2; kind++) {
                annq.push_back(Ann{r.layer, r.user, kind, r.glob, r.pos, reg_len(r.glob, r.pos), step, wait_idle && first, first});
                first = false;
            }
        }
    }
    bool bind(int user) {
        bool setup = top->sess_bound == 0;           // a bind while no slot is bound is a key setup (rule 0)
        bind_v = true; bind_user = user;
        for (int i = 0; i < 2000 && !((top->sess_bound >> user) & 1); i++) tick();
        bind_v = false;
        bool ok = (top->sess_bound >> user) & 1;
        if (ok) { slot_gen[user] = kvrec::bind_generation(binds); binds++; if (setup) epoch = setups++; }
        return ok;
    }
    // sim/kv_record_model.h: the records of one run's position, made by the model and put where the die reads them
    std::string pf_ctl;
    void prefill_run(const Run& r) {
        kvrec::Key key = model_key(pf_ctl == "draw" ? 1 : 0, pf_ctl == "epoch" ? 1 : 0);
        for (int kind = 1; kind >= 0; kind--) {                 // V before K: the order is free (rule 4)
            Rec rec = kvrec::seal(key, slot_gen[r.user] + (pf_ctl == "generation" ? 1 : 0), RANK, r.user, r.layer, kind, uint32_t(r.pos), kind ? r.v : r.k);
            kvrec::Place pl = kvrec::place(region_base(r.layer, kind, r.user), r.glob, uint32_t(r.pos + (pf_ctl == "place" ? WIN - 1 : 0)), WIN, NL);
            for (int b = 0; b < 5; b++) { Beat x; memcpy(x.data(), rec.data() + 64 * b, 64); mem[key_of(pl.lane, pl.addr + b)] = x; }
            written.insert(std::make_tuple(slot_gen[r.user], r.user, r.layer, kind, r.pos));
        }
    }
    // timing mode: one run (one layer of one user) alone, with its clocks
    bool play_run(int ri) {
        const Run& r = runs[ri];
        size_t want = aos + 1;
        t_w0 = 0; for (auto& x : phase_clk) x = 0;
        uint64_t t0 = now;
        for (int kind = 0; kind < 2; kind++) { Ann a{r.layer, r.user, kind, r.glob, r.pos, reg_len(r.glob, r.pos), r.step, kind == 0, false}; a.run = kind == 0 ? ri : -1; annq.push_back(a); }
        bool got = false;
        for (; now - t0 < 4000000;) {
            tick();
            if (fault_t != ~0ull) return false;
            if (size_t(aos) >= want && annq.empty() && regs.empty() && qkq.empty()) { got = true; break; }
        }
        if (!got) return false;
        uint64_t t_out = t_ao;
        for (int i = 0; i < 20000 && !(top->kv_wr_idle && top->kv_idle); i++) tick();
        printf("timing: step %d layer %d (%s) user %d position %d, %d records: K region announced at clock 0, V at %llu; newest record given %llu; "
               "attention start %llu; K region's last beat %llu, V region's %llu; first write beat %llu, last acknowledge %llu; output %llu; path idle %llu; "
               "clocks by attention phase:", r.step, r.layer, r.glob ? "global" : "sliding", r.user, r.pos, r.n,
               (unsigned long long)(t_ann[1] - t_ann[0]), (unsigned long long)(t_qk - t_ann[0]), (unsigned long long)(t_start - t_ann[0]),
               (unsigned long long)(t_rdone[0] - t_ann[0]), (unsigned long long)(t_rdone[1] - t_ann[0]), (unsigned long long)(t_w0 - t_ann[0]),
               (unsigned long long)(t_wack - t_ann[0]), (unsigned long long)(t_out - t_ann[0]), (unsigned long long)(now - t_ann[0]));
        for (int k = 0; k < 16; k++) if (phase_clk[k]) printf(" %d:%ld", k, phase_clk[k]);
        printf("\n");
        return true;
    }
    // one decode step: announce its regions, give its newest records, wait for its outputs. false = fault or timeout.
    bool play_step(int step, int overlap_next = -1) {
        if (timing) { for (int ri : step_runs[step]) if (!play_run(ri)) return false; return true; }
        size_t want = aos + step_runs[step].size();
        long qk_want = qk_sent + long(step_runs[step].size());
        announce_step(step, true);
        bool overlapped = false;
        for (uint64_t t0 = now; now - t0 < 400000;) {
            tick();
            if (fault_t != ~0ull) return false;
            if (overlap_next >= 0 && !overlapped && qkq.empty() && qk_sent >= qk_want && (!ea_ctl || (top->kv_wr_idle && ackq.empty()))) {
                // the next step's regions enter the table without the interlock, the clock after this step's last
                // newest record was given: that record cannot have been sealed and written yet
                interlock = false; announce_step(overlap_next, false); overlapped = true;
            }
            if (size_t(aos) >= want && annq.empty() && regs.empty() && qkq.empty() && !overlapped && !(ea_ctl && overlap_next >= 0)) return true;
        }
        return false;
    }
    bool wait_idle(int limit = 20000) { for (int i = 0; i < limit && !top->kv_idle; i++) tick(); return top->kv_idle; }
    // qk_v too: a newest record the abandoned session had armed for the next clock must not be given (qkq
    // is empty by then)
    void new_session() { qk_sent = 0; starts = 0; aos = 0; expect.clear(); annq.clear(); regs.clear(); qkq.clear(); reg_v = false; qk_v = false; }
};

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc < 2) { fprintf(stderr, "usage: %s VECTORS.bin [options]\n", argv[0]); return 2; }
    bool ea_written = false;
    std::string neg, expect_v, pf_ctl, old_file; int at = 3, trial = 0, steps_lim = 1 << 30; uint64_t seed = 488, verbose_arg = 0; int prefill = 0; bool timing = false;
    bool fence_base_set = false; uint32_t fence_base_arg = 0; int inj_code = 0, inj_lane = 0, tie = 0, off = 0; uint32_t inj_val = 0x800;
    for (int i = 2; i < argc; i++) {
        std::string o = argv[i];
        if (o == "--neg" && i + 1 < argc) neg = argv[++i];
        else if (o == "--at" && i + 1 < argc) at = atoi(argv[++i]);
        else if (o == "--trial" && i + 1 < argc) trial = atoi(argv[++i]);
        else if (o == "--ea-written") ea_written = true;
        else if (o == "--steps" && i + 1 < argc) steps_lim = atoi(argv[++i]);
        else if (o == "--seed" && i + 1 < argc) seed = strtoull(argv[++i], nullptr, 0);
        else if (o == "--expect" && i + 1 < argc) expect_v = argv[++i];
        else if (o == "--verbose" && i + 1 < argc) verbose_arg = strtoull(argv[++i], nullptr, 0);
        else if (o == "--prefill" && i + 1 < argc) prefill = atoi(argv[++i]);
        else if (o == "--timing") timing = true;
        else if (o == "--old" && i + 1 < argc) old_file = argv[++i];
        else if (o == "--fence-base" && i + 1 < argc) { fence_base_arg = uint32_t(strtoul(argv[++i], nullptr, 0)); fence_base_set = true; }
        else if (o == "--code" && i + 1 < argc) inj_code = atoi(argv[++i]);
        else if (o == "--lane" && i + 1 < argc) inj_lane = atoi(argv[++i]);
        else if (o == "--val" && i + 1 < argc) inj_val = uint32_t(strtoul(argv[++i], nullptr, 0));
        else if (o == "--tie" && i + 1 < argc) tie = int(strtol(argv[++i], nullptr, 0));
        else if (o == "--off" && i + 1 < argc) off = int(strtol(argv[++i], nullptr, 0));
        else if (o == "--prefill-control" && i + 1 < argc) pf_ctl = argv[++i];
        else if (o[0] != '+') { fprintf(stderr, "unknown option %s\n", o.c_str()); return 2; }      // +verilator+... is the simulator's
    }
    FILE* f = fopen(argv[1], "rb");
    if (!f) { perror(argv[1]); return 2; }
    int32_t hdr[5];
    if (fread(hdr, 4, 5, f) != 5 || hdr[0] != 0x4B565033) { fprintf(stderr, "bad vector file\n"); return 2; }
    if (hdr[1] != APD || hdr[2] != WIN || hdr[3] > NSLOTS) { fprintf(stderr, "vector file is for P %d, WIN %d, %d users; this build is P %d, WIN %d, %d slots\n", hdr[1], hdr[2], hdr[3], APD, WIN, NSLOTS); return 2; }
    runs.resize(hdr[4]);
    for (auto& r : runs) if (fread(&r, sizeof(Run), 1, f) != 1) { fprintf(stderr, "short vector file\n"); return 2; }
    fclose(f);
    if (region_base(NLAYERS, 0, 0) != KVHI) { fprintf(stderr, "layout: the regions end at 0x%x, KV_HI is 0x%x\n", region_base(NLAYERS, 0, 0), KVHI); return 2; }
    Tb tb; tb.rng.seed(seed + 1000 * trial); tb.verbose = verbose_arg; tb.timing = timing;
    int last_step = 0;
    for (size_t i = 0; i < runs.size(); i++) {
        tb.step_runs[runs[i].step].push_back(int(i)); last_step = runs[i].step;
        if (runs[i].user == 1 && runs[i].pos == 0) tb.join_step = runs[i].step;
    }
    int nsteps = last_step + 1 < steps_lim ? last_step + 1 : steps_lim;
    Vkv_path_test_top* top = tb.top;
    top->rst_n = 0; top->wipe = 0; top->permit = 1; top->rank = RANK; top->sess_end = 0;
    {   // the registers of the mutant `inject`, if this build has them
        const VerilatedScope* sc = Verilated::scopeFind("TOP.kv_path_test_top.dut");
        auto var = [&](const char* n) -> void* { VerilatedVar* v = sc ? sc->varFind(n) : nullptr; return v ? v->datap() : nullptr; };
        tb.inj_sel = static_cast<uint8_t*>(var("inj_sel")); tb.inj_lane = static_cast<uint8_t*>(var("inj_lane"));
        tb.inj_tie = static_cast<uint8_t*>(var("inj_tie")); tb.inj_off = static_cast<uint8_t*>(var("inj_off"));
        tb.inj_val = static_cast<uint32_t*>(var("inj_val"));
        bool have = tb.inj_sel && tb.inj_lane && tb.inj_tie && tb.inj_off && tb.inj_val;
        if (!have && (tie || off || neg == "inj" || neg == "rail" || neg == "erase_req")) { fprintf(stderr, "--tie, --off, --neg inj, --neg rail and --neg erase_req need a build with the mutant `inject`\n"); return 2; }
        if (have) { *tb.inj_sel = 0; *tb.inj_lane = uint8_t(inj_lane); *tb.inj_val = inj_val; *tb.inj_tie = uint8_t(tie & 0x0f); *tb.inj_off = uint8_t(off);
                    printf("inject build: inj_tie 0x%x from reset (0x%x in all), inj_off 0x%x\n", tie & 0x0f, tie, off); }
    }
    for (int w = 0; w < 8; w++) {
        uint32_t x = uint32_t(tb.rng()); top->seed[w] = x;
        for (int k = 0; k < 4; k++) tb.seed_bytes[31 - 4 * w - k] = uint8_t(x >> (8 * k));     // byte 0 = bits [255:248]
    }
    { uint32_t sw[8]; kvrec::seed_words(tb.seed_bytes, sw); for (int w = 0; w < 8; w++) if (sw[w] != top->seed[w]) { fprintf(stderr, "seed_words\n"); return 2; } }
    for (int i = 0; i < 4; i++) tb.tick();
    top->rst_n = 1;
    long fails = 0;
    auto check = [&](bool ok, const char* what) { if (!ok) { fails++; printf("CHECK FAILED: %s\n", what); } };
    printf("build: %d lanes, P %d, %d heads computed, WIN %d, %d slots, CTX_MAX %d, K/V window [0x%x, 0x%x); vectors: %zu runs, %d steps; seed %llu\n",
           NL, APD, ACH, WIN, NSLOTS, CTXMAX, KVLO, KVHI, runs.size(), last_step + 1, (unsigned long long)(seed + 1000 * trial));
    check(tb.bind(0), "bind user 0");
    for (int i = 0; i < 200 && !top->tb_keys_ready; i++) tb.tick();
    check(tb.record_key() == kvrec::work_key(kvrec::record_key(tb.seed_bytes, RANK, 0), RANK, 0),
          "the die's record key after power-on is kvrec::work_key(kvrec::record_key(seed, rank, 0), rank, 0)");
    check(top->tb_key_epoch == tb.epoch, "the die's key epoch is the model's");
    check(tb.slot_gen[0] == 1, "the first bind has generation 1");
    if (prefill > 0) {
#ifdef PREFILL_BACKDOOR
        if (!neg.empty() || prefill >= nsteps) { fprintf(stderr, "--prefill N goes with a plain decode and N < steps\n"); return 2; }
        bool two = NSLOTS > 1 && tb.join_step > 0 && prefill > tb.join_step;
        tb.pf_ctl = pf_ctl;
        if (two) check(tb.bind(1), "bind user 1");
        long recs = 0;
        for (int s = 0; s < prefill; s++) for (int ri : tb.step_runs[s]) { tb.prefill_run(runs[ri]); recs += 2; }
        uint32_t* np = seal_next_position("TOP.kv_path_test_top.dut.seal");
        if (!np) { fprintf(stderr, "--prefill: the sealer's next_position is not reachable\n"); return 2; }
        if (pf_ctl != "nopoke") for (int l = 0; l < NLAYERS; l++) {
            np[0 * NLAYERS + l] = uint32_t(prefill < CTXMAX ? prefill : CTXMAX);
            if (two) np[1 * NLAYERS + l] = uint32_t(prefill - tb.join_step);
        }
        // Simulation-only initialization for a normal prefix. Use the
        // original vectors, never a root supplied by a caller or by memory.
        const VerilatedScope* scope = Verilated::scopeFind("TOP.kv_path_test_top.dut.digest");
        VerilatedVar* roots = scope ? scope->varFind("root_q") : nullptr;
        if (!roots) { fprintf(stderr, "--prefill: missing digest fixture storage\n"); return 2; }
        const int sliding = kvd::clog4(WIN), global = std::max(sliding, kvd::clog4(CTXMAX));
        for (int u = 0; u < (two ? 2 : 1); ++u) {
            int first = u ? tb.join_step : 0;
            int pos = prefill - first;
            if (pos <= 0 || pos >= CTXMAX) continue;
            for (int l = 0; l < NLAYERS; ++l) {
                kvd::Scan scan{is_glob(l), uint32_t(pos), WIN};
                for (int kind = 0; kind < 2; ++kind) {
                    kvd::Tree tree(scan.glob ? global : sliding);
                    for (uint32_t j = 0; j < scan.len(); ++j) {
                        if (j == scan.jn()) continue;
                        uint32_t p = scan.pos_of(j);
                        const Run* src = nullptr;
                        for (int ri : tb.step_runs.at(first + int(p)))
                            if (runs[ri].user == u && runs[ri].layer == l) src = &runs[ri];
                        if (!src || src->pos != int(p) || bool(src->glob) != scan.glob) {
                            fprintf(stderr, "--prefill: missing reference row\n"); return 2;
                        }
                        uint8_t bytes[256];
                        kvrec::row_bytes(kind ? src->v : src->k, bytes);
                        tree.set(j, kvd::leaf(u, l, kind, p, bytes));
                    }
                    const kvd::Dig digest = tree.root();
                    auto* words = static_cast<uint32_t*>(roots->datap()) + 8 * ((u * NLAYERS + l) * 2 + kind);
                    for (int i = 0; i < 8; ++i) {
                        const auto* b = digest.data() + 4*i;
                        words[i] = uint32_t(b[0]) | uint32_t(b[1]) << 8 | uint32_t(b[2]) << 16 | uint32_t(b[3]) << 24;
                    }
                }
            }
        }
        printf("prefill: OpenSSL SHA3-256 reference history for step %d\n", prefill);
        printf("prefill: %ld records of steps 0 to %d made by kvrec::seal() (generations %u%s) and placed by kvrec::place(); "
               "next_position set through the simulator; the die decodes from step %d\n", recs, prefill - 1, tb.slot_gen[0],
               two ? " and 2" : "", prefill);
#else
        fprintf(stderr, "--prefill needs a build with PREFILL=1 (sim/kv_prefill.vlt)\n"); return 2;
#endif
    }
    auto play = [&](int from, int to) -> int {            // returns the first step that did not complete, or `to`
        for (int s = from; s < to; s++) {
            if (s == tb.join_step && tb.join_step > 0 && NSLOTS > 1 && !((top->sess_bound >> 1) & 1)) check(tb.bind(1), "bind user 1");
            if (!tb.play_step(s)) return s;
        }
        return to;
    };
    auto first_run = [&](int step, int layer, int user) -> int {
        for (int ri : tb.step_runs[step]) if (runs[ri].layer == layer && runs[ri].user == user) return ri;
        return -1;
    };
    auto old_pos = [&](int layer, int pos) -> int {       // the position of a stored record that the run at pos reads: any but the newest
        bool g = is_glob(layer); int len = reg_len(g, pos), jn = rec_index(g, pos), j = tb.rnd(len); while (j == jn) j = tb.rnd(len);
        return g ? j : pos - ((pos - j) & (WIN - 1));
    };
    auto load_runs = [&](const char* name, std::vector<Run>& to) -> bool {      // a vector file made with the same options
        FILE* g = fopen(name, "rb"); int32_t h[5]; if (!g) { perror(name); return false; }
        bool ok = fread(h, 4, 5, g) == 5 && memcmp(h, hdr, sizeof h) == 0;
        if (ok) { to.resize(size_t(h[4])); for (auto& r : to) ok = ok && fread(&r, sizeof(Run), 1, g) == 1; }
        fclose(g); return ok;
    };
    auto settle = [&](int n) { for (int i = 0; i < n; i++) tb.tick(); };
    auto expect_fault = [&](const char* name, int badrun) {
        // after the injection: a fault, no output of the bad run or of a later one, no write after a short drain,
        // the attention unit out of its run
        settle(400);
        long wb = tb.w_beats; settle(2000);
        printf("%s: fault %s at clock %llu; outputs after the injection: %ld correct, %ld wrong, %ld of the bad run or later; "
               "write beats in 2,000 clocks after the fault settled: %ld; attention phase %d; kv_idle %d\n",
               name, tb.fault_t != ~0ull ? "raised" : "NOT RAISED", (unsigned long long)tb.fault_t, tb.ao_ok, tb.ao_bad, tb.ao_after_bad,
               tb.w_beats - wb, int(top->attn_phase), int(top->kv_idle));
        check(tb.fault_t != ~0ull, "the case must fault");
        check(top->kv_fault, "kv_fault stays up until a wipe");
        if (std::strcmp(name, "inj") != 0 && std::strcmp(name, "rail") != 0)
            check(!top->kv_logic_fault, "an external fault is class D, never class L");
        check(tb.ao_after_bad == 0, "no attention output from the bad run or after it");
        check(tb.ao_bad == 0 && tb.ao_unexpected == 0, "outputs before the bad run are right");
        check(tb.w_beats == wb, "no write after the fault");
        check(top->attn_phase == 0, "the attention unit is held out of its run (abort)");
        (void)badrun;
    };

    if (neg.empty() || neg == "ctx_max") {
        int upto1 = neg == "ctx_max" && nsteps > CTXMAX ? CTXMAX : nsteps;       // ctx_max: stop where user 0 is at its limit
        int done = play(prefill, upto1);
        tb.wait_idle();
        printf("decode: %d of %d steps completed; attention outputs equal to attn_fx %ld, different %ld, unexpected %ld; kv_fault %d attn_err %d\n",
               done, upto1, tb.ao_ok, tb.ao_bad, tb.ao_unexpected, int(top->kv_fault), int(top->attn_err));
        if (!pf_ctl.empty()) {
            for (int i = 0; i < 400; i++) tb.tick();
            printf("prefill control (%s): fault %s; attention outputs released %ld; steps completed %d\n", pf_ctl.c_str(),
                   tb.fault_t != ~0ull ? "raised" : "NOT RAISED", tb.aos, done - prefill);
            check(tb.fault_t != ~0ull && top->kv_fault, "a prefill that breaks a rule must fault");
            check(tb.aos == 0, "no attention output is released");
            check(done == prefill, "no step completes");
            printf("KVPATH prefill-control-%s %s (%ld failed checks)\n", pf_ctl.c_str(), fails ? "FAIL" : "PASS", fails);
            delete top; return fails ? 1 : 0;
        } else if (expect_v.empty()) {
            long want = 0; for (int s = prefill; s < upto1; s++) want += long(tb.step_runs[s].size());
            check(done == upto1 && tb.fault_t == ~0ull, "every step completes without a fault");
            check(tb.ao_ok == want && tb.ao_bad == 0 && tb.ao_unexpected == 0, "every attention output equals the model");
            check(!top->attn_err, "no attention arithmetic error");
            check(!top->kv_logic_fault, "no internal K/V disagreement");
        }
        if (neg == "ctx_max" && fails == 0) {
            // a token at CTX_MAX: the announce and the newest record are refused; nothing faults, starts or is written
            long wb = tb.w_beats, st = tb.starts; tb.reg_refused_clocks = 0;
            tb.annq.push_back(Ann{0, 0, 0, 0, CTXMAX, WIN, 0, false, false});
            tb.raw_qk = runs[0]; tb.raw_qk.pos = CTXMAX; tb.raw_qk.layer = 0; tb.raw_qk.user = 0; tb.raw_qk.glob = 0;
            settle(50); tb.qk_hold_raw = true; tb.qk_v = true; settle(3000);
            printf("ctx_max: announce at position %d refused for %ld clocks; kv_ctx_full %d; fault %d; starts %ld; write beats %ld; kv_idle %d\n",
                   CTXMAX, tb.reg_refused_clocks, int(top->kv_ctx_full), int(top->kv_fault), tb.starts - st, tb.w_beats - wb, int(top->kv_idle));
            check(tb.reg_v && tb.reg_refused_clocks > 2900, "the announce at CTX_MAX is never taken");
            check(top->kv_ctx_full == 1, "kv_ctx_full is raised for user 0 and for no other user");
            check(!top->kv_fault && tb.starts == st && tb.w_beats == wb && top->kv_idle, "no fault, no run, no write");
            check(top->sess_bound == (1 << NSLOTS) - 1, "every user stays bound at the context limit (nothing is revoked)");
            // the core withdraws the refused announce; the other user decodes on, to its own limit
            tb.annq.clear(); tb.reg_v = false; top->reg_valid = 0; tb.tick();
            if (nsteps > upto1) {
                long ok1 = tb.ao_ok, want1 = 0; for (int s = upto1; s < nsteps; s++) want1 += long(tb.step_runs[s].size());
                int d1 = play(upto1, nsteps); tb.wait_idle();
                printf("ctx_max: user 0 at its limit; the other user decodes steps %d to %d: %d steps completed, %ld of %ld outputs equal to the model; "
                       "kv_ctx_full %d; fault %d\n", upto1, nsteps - 1, d1 - upto1, tb.ao_ok - ok1, want1, int(top->kv_ctx_full), int(top->kv_fault));
                check(d1 == nsteps && tb.ao_ok - ok1 == want1 && tb.ao_bad == 0 && !top->kv_fault, "the other user is not affected by user 0's context limit");
                check(top->kv_ctx_full == 1, "kv_ctx_full stays for user 0 only");
                // the other user at its own limit
                tb.reg_refused_clocks = 0;
                tb.annq.push_back(Ann{1, 1, 0, 1, CTXMAX, CTXMAX + 1, 0, false, false});
                settle(500);
                check(tb.reg_v && tb.reg_refused_clocks > 450 && top->kv_ctx_full == 3 && !top->kv_fault, "user 1's announce at CTX_MAX is refused the same way");
                tb.annq.clear(); tb.reg_v = false; top->reg_valid = 0; tb.tick();
            }
            // the board ends the session; a new one (new generation) starts again at position 0
            tb.new_session(); top->reg_valid = 0;
            top->sess_end = 1; for (int i = 0; i < 200 && (top->sess_bound & 1); i++) tb.tick();
            check(!(top->sess_bound & 1), "the slot is released at the end of the session");
            top->sess_end = 0; check(tb.bind(0), "bind again");
            check(!(top->kv_ctx_full & 1), "kv_ctx_full is cleared by the new session");
            check(NSLOTS < 2 || nsteps <= upto1 || (top->kv_ctx_full & 2), "the other user's kv_ctx_full stays until its own session ends");
            long ok0 = tb.ao_ok; int upto = tb.join_step > 0 ? (tb.join_step < 4 ? tb.join_step : 4) : 4;
            int d2 = play(0, upto); tb.wait_idle();
            printf("ctx_max: new session: %d of %d steps, %ld outputs equal to the model, generation %u\n", d2, upto, tb.ao_ok - ok0, tb.last_gen[0]);
            check(d2 == upto && tb.ao_bad == 0 && tb.fault_t == ~0ull, "the new session decodes from position 0");
        }
    } else if (neg == "tamper_k" || neg == "tamper_v" || neg == "swap_pos") {
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        int layer = trial & 1, kind = neg == "tamper_v" ? 1 : (neg == "swap_pos" ? (trial >> 1) & 1 : 0);
        bool g = is_glob(layer); int pos = at + 1, len = reg_len(g, pos), jn = rec_index(g, pos);
        uint32_t base = region_base(layer, kind, 0);
        auto addr_of = [&](int j, int b) { return std::make_pair(j % NL, base + 5 * (j / NL) + b); };
        int a = tb.rnd(len); while (a == jn) a = tb.rnd(len);
        if (neg == "swap_pos") {
            int b = tb.rnd(len); while (b == jn || b == a) b = tb.rnd(len);
            for (int k = 0; k < 5; k++) { auto pa = addr_of(a, k), pb = addr_of(b, k);
                Beat x = tb.read(pa.first, pa.second), y = tb.read(pb.first, pb.second);
                tb.mem[Tb::key_of(pa.first, pa.second)] = y; tb.mem[Tb::key_of(pb.first, pb.second)] = x; }
            printf("%s: layer %d kind %d: records %d and %d exchanged before position %d\n", neg.c_str(), layer, kind, a, b, pos);
        } else {
            int beat = tb.rnd(5), bit = tb.rnd(512); auto pa = addr_of(a, beat);
            Beat x = tb.read(pa.first, pa.second); x[bit / 8] ^= uint8_t(1 << (bit % 8)); tb.mem[Tb::key_of(pa.first, pa.second)] = x;
            printf("%s: layer %d kind %d: record %d beat %d bit %d flipped before position %d\n", neg.c_str(), layer, kind, a, beat, bit, pos);
        }
        tb.bad_run = first_run(at + 1, layer, 0);
        tb.ao_ok = 0; bool done = tb.play_step(at + 1);
        check(!done, "the step with the bad record does not complete");
        expect_fault(neg.c_str(), tb.bad_run);
    } else if (neg == "reseal_bad" || neg == "reseal_same") {
        // This case: a record is made again with the die's own key, so its tag is right. reseal_bad changes one bit of
        // the row; only the history check can refuse it. reseal_same changes nothing and must be accepted.
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        int layer = trial & 1, kind = (trial >> 1) & 1, pos = at + 1, p = old_pos(layer, pos);
        const Run& src = runs[first_run(p, layer, 0)]; check(src.pos == p, "source row");
        uint16_t row[128]; memcpy(row, kind ? src.v : src.k, sizeof row);
        kvrec::Key key = tb.record_key(); kvrec::Place pl = kvrec::place(region_base(layer, kind, 0), is_glob(layer), uint32_t(p), WIN, NL);
        bool same0 = true; auto rec0 = kvrec::seal(key, tb.slot_gen[0], RANK, 0, layer, kind, uint32_t(p), row);
        for (int b = 0; b < 5; b++) { Beat x = tb.read(pl.lane, pl.addr + b); if (memcmp(x.data(), rec0.data() + 64 * b, 64)) same0 = false; }
        check(same0, "the record sealed here from the honest row equals the die's own record in memory");
        if (neg == "reseal_bad") { int w = tb.rnd(128), b = tb.rnd(16); row[w] ^= uint16_t(1u << b); printf("reseal: word %d bit %d changed\n", w, b); }
        auto rec = kvrec::seal(key, tb.slot_gen[0], RANK, 0, layer, kind, uint32_t(p), row);
        uint16_t back[128]; check(kvrec::open(key, tb.slot_gen[0], RANK, 0, layer, kind, uint32_t(p), rec, back) == 0, "the new record opens with a valid tag and check block");
        for (int b = 0; b < 5; b++) { Beat x; memcpy(x.data(), rec.data() + 64 * b, 64); tb.mem[Tb::key_of(pl.lane, pl.addr + b)] = x; }
        printf("%s: layer %d kind %d position %d resealed before position %d\n", neg.c_str(), layer, kind, p, pos);
        tb.ao_ok = 0;
        if (neg == "reseal_same") { bool done = tb.play_step(at + 1); check(done && tb.fault_t == ~0ull && tb.ao_bad == 0, "the unchanged record is accepted"); }
        else { tb.bad_run = first_run(at + 1, layer, 0); bool done = tb.play_step(at + 1); check(!done, "the step with the changed row does not complete"); expect_fault(neg.c_str(), tb.bad_run); }
    } else if (neg == "reset_same_seed" || neg == "reset_new_seed" || neg == "power_old_row" || neg == "power_no_change" || neg == "power_resume") {
        // The first session's rows come from --old FILE (the same scenario with other rows). Its records stay in the memory
        // model. Then the die is reset with its power on (reset_*), or its power is cycled: a new model of the die, every
        // register at its power-up value (power_*). The seed is the same, except in reset_new_seed.
        std::vector<Run> second = runs, first;
        if (old_file.empty() || !load_runs(old_file.c_str(), first) || first.size() != second.size()) { fprintf(stderr, "--neg %s needs --old FILE: vectors made with the same options and another --seed\n", neg.c_str()); return 2; }
        long differ = 0;
        for (size_t i = 0; i < first.size(); i++) {
            if (first[i].step != second[i].step || first[i].layer != second[i].layer || first[i].user != second[i].user || first[i].pos != second[i].pos) { fprintf(stderr, "--old FILE has other steps\n"); return 2; }
            differ += memcmp(first[i].k, second[i].k, sizeof first[i].k) != 0 && memcmp(first[i].v, second[i].v, sizeof first[i].v) != 0;
        }
        check(differ == long(first.size()), "every K and V row of the first session differs from the second session's row");
        runs = first;
        check(play(0, at + 1) == at + 1 && tb.ao_bad == 0, "steps of the first session"); check(tb.wait_idle(), "idle");
        const int layer = trial & 1, kind = (trial >> 1) & 1, pos = at + 1, p = old_pos(layer, pos);
        const kvrec::Place pl = kvrec::place(region_base(layer, kind, 0), is_glob(layer), uint32_t(p), WIN, NL);
        const kvrec::Key key1 = tb.record_key(); const uint32_t gen1 = tb.slot_gen[0];
        Rec old; for (int b = 0; b < 5; b++) { Beat x = tb.read(pl.lane, pl.addr + b); memcpy(old.data() + 64 * b, x.data(), 64); }
        const auto written1 = tb.written;
        const bool power = neg.compare(0, 6, "power_") == 0;
        tb.new_session(); tb.ackq.clear(); tb.wbytes.clear();
        if (power) {
            uint32_t s[8]; for (int w = 0; w < 8; w++) s[w] = top->seed[w];
            top->final(); delete top; top = tb.top = new Vkv_path_test_top;
            top->wipe = 0; top->permit = 1; top->rank = RANK; top->sess_end = 0; for (int w = 0; w < 8; w++) top->seed[w] = s[w];
            tb.setups = 0;
        } else {
            top->reg_valid = 0;
            if (neg == "reset_new_seed") { top->seed[0] ^= 0x5a5a5a5au; for (int k = 0; k < 4; k++) tb.seed_bytes[31 - k] = uint8_t(top->seed[0] >> (8 * k)); }
        }
        top->rst_n = 0; for (int i = 0; i < 8; i++) tb.tick();
        top->rst_n = 1;
        tb.draw = 0; tb.binds = 0; for (auto& g : tb.slot_gen) g = 0; tb.written.clear(); tb.fault_t = ~0ull;
        runs = second; tb.ao_ok = 0; const long wb = tb.w_beats;
        const bool bound = tb.bind(0);
        if (neg == "reset_same_seed") {
            // The die takes the request at once and makes the key only then. The rule compares the new draw at the end of
            // that key setup, so wait for the setup to end: with a fault, or with the keys ready.
            bool ready = false; int n = 0;
            for (; n < 5000 && !ready && tb.fault_t == ~0ull; n++) { tb.tick(); ready = top->tb_keys_ready; }
            printf("reset_same_seed: reset with the power on and the same seed; request %s; after %d clocks: keys %s, fault %s; write beats after the reset %ld\n",
                   bound ? "taken" : "not taken", n, ready ? "READY" : "not ready", tb.fault_t != ~0ull ? "raised" : "NOT RAISED", tb.w_beats - wb);
            check(bound, "the request is taken, so the key setup runs");
            check(!ready, "the die doesn't use a key made from a repeated draw");
            check(tb.fault_t != ~0ull && top->kv_fault, "the repeated draw is a fault");
            tb.annq.clear(); tb.bad_run = 0; tb.aos = 0;
            tb.announce_step(at + 1, false); settle(5000);       // the old rows are all still in memory
            check(tb.aos == 0 && tb.starts == 0, "attention doesn't start on the old rows");
            check(!top->tb_keys_ready && top->kv_fault, "the fault stays and the keys never become ready");
            check(tb.w_beats == wb, "nothing is written");
        } else {
            check(bound, "a new session");
            for (int i = 0; i < 200 && !top->tb_keys_ready; i++) tb.tick();
            const kvrec::Key key2 = tb.record_key(); uint16_t back[128];
            const int why = kvrec::open(key2, tb.slot_gen[0], RANK, 0, layer, kind, uint32_t(p), old, back);
            printf("%s: the new session has %s key and generation %u (before: %u); the old record of layer %d kind %d position %d %s under it\n", neg.c_str(),
                   key1 == key2 ? "the SAME" : "another", tb.slot_gen[0], gen1, layer, kind, p, why == 0 ? "opens with a valid tag" : "does not open");
            if (neg == "reset_new_seed") check(key1 != key2 && why != 0, "another seed gives another key, and the old record does not open");
            else check(key1 == key2 && gen1 == tb.slot_gen[0] && why == 0, "after a power cycle with the same seed the key and the generation are the same, and the old record's tag is valid");
            if (neg == "power_resume") {
                // the board goes on where the first session stopped: every row it offers is an old one with a valid tag
                tb.bad_run = 0; tb.ao_ok = 0;
                const bool done = tb.play_step(at + 1);
                check(!done, "the step that reads the old rows does not complete");
                expect_fault("power_resume", 0);
            } else {
                check(play(0, at + 1) == at + 1 && tb.ao_bad == 0, "the second session decodes with the right outputs"); check(tb.wait_idle(), "idle");
                long again = 0; for (auto& w : tb.written) again += written1.count(w);
                printf("%s: %ld of the %zu records of the second session repeat a record name of the first%s\n", neg.c_str(), again, tb.written.size(),
                       key1 == key2 ? " under the same key" : ", under another key");
                if (neg == "power_old_row") {
                    for (int b = 0; b < 5; b++) { Beat x; memcpy(x.data(), old.data() + 64 * b, 64); tb.mem[Tb::key_of(pl.lane, pl.addr + b)] = x; }
                    printf("power_old_row: the first session's record is put back before position %d\n", pos);
                    tb.bad_run = first_run(at + 1, layer, 0); tb.ao_ok = 0;
                    const bool done = tb.play_step(at + 1);
                    check(!done, "the step that reads the old row does not complete");
                    expect_fault("power_old_row", tb.bad_run);
                } else {
                    tb.ao_ok = 0; const bool done = tb.play_step(at + 1);
                    check(done && tb.fault_t == ~0ull && tb.ao_bad == 0, "without the old row the next step completes with the right outputs");
                }
            }
        }
    } else if (neg == "stale_gen") {
        check(play(0, at + 1) == at + 1, "steps of the first session"); tb.wait_idle();
        Beat old[5]; uint32_t base = region_base(1, 0, 0);
        for (int k = 0; k < 5; k++) old[k] = tb.read(0, base + k);                 // layer 1 (global) K record of position 0
        uint32_t gen0 = tb.last_gen[0];
        tb.new_session();
        top->sess_end = (1 << NSLOTS) - 1; for (int i = 0; i < 400 && top->sess_bound; i++) tb.tick();
        check(top->sess_bound == 0, "the slots are released");
        top->sess_end = 0; check(tb.bind(0), "bind again");
        long ok0 = tb.ao_ok;
        check(tb.play_step(0), "position 0 of the new session"); tb.wait_idle();
        printf("stale_gen: first session generation %u, new session generation %u; position 0 decoded again (%ld outputs equal)\n", gen0, tb.last_gen[0], tb.ao_ok - ok0);
        check(tb.last_gen[0] > gen0, "the new session has a larger generation");
        for (int k = 0; k < 5; k++) tb.mem[Tb::key_of(0, base + k)] = old[k];      // the old session's record put back
        tb.bad_run = first_run(1, 1, 0);
        tb.ao_ok = 0; bool done = tb.play_step(1);
        check(!done, "the step that reads the stale record does not complete");
        expect_fault("stale_gen", tb.bad_run);
    } else if (neg == "fence") {
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        tb.fence_mode = 1 + (trial % 4); tb.fence_layer = (trial >> 2) & 1;
        if (tb.fence_mode == 1) tb.fence_base = KVLO - 5 * (1 + tb.rnd(8));            // a weight address just below the window
        else if (tb.fence_mode == 2) tb.fence_base = KVHI - 2;                         // the record would run over the top
        else if (tb.fence_mode == 3) tb.fence_base = 0x40000000u + tb.rnd(1000);       // far away
        else tb.fence_base = 5 * tb.rnd(100);                                          // the bottom of the weight area
        if (fence_base_set) tb.fence_base = fence_base_arg;                            // a chosen address (0xffb)
        tb.bad_run = first_run(at + 1, tb.fence_layer, 0);
        long wb = tb.w_beats, vw = tb.v_window, vr = tb.v_region; tb.ao_ok = 0;
        bool done = tb.play_step(at + 1);
        printf("fence: for layer %d the write-address answer is 0x%x (mode %d: %s); write beats issued after that %ld; "
               "memory-model window violations %ld\n", tb.fence_layer, tb.fence_base, tb.fence_mode,
               tb.fence_mode == 1 ? "just below the window" : tb.fence_mode == 2 ? "the record would run over the top" :
               tb.fence_mode == 3 ? "far above" : "the bottom of the weight area", tb.w_beats - wb, tb.v_window - vw);
        printf("fence: write beats of layer %d's records taken with the forced answer %ld; memory-model region violations %ld\n",
               tb.fence_layer, tb.fence_beats, tb.v_region - vr);
        if (expect_v.empty()) { check(!done, "the step does not complete"); expect_fault("fence", tb.bad_run); check(tb.v_window == vw, "no beat outside the window was issued");
            // the wrong answer is refused before the record's first beat
            check(tb.fence_beats == 0 && tb.v_region == vr, "no beat of a record whose base answer was forced was issued"); }
    } else if (neg == "fence_both") {
        // the core lies twice, the same way. From the start of the session the announces of one layer's
        // regions carry a wrong base and the write-address answer for that layer is the same wrong base, so the
        // base match passes. The window fence must still refuse the record (control: mutant nofence, --expect window).
        tb.fence_mode = 1 + (trial % 4); tb.fence_layer = (trial >> 2) & 1; tb.fence_both = true;
        if (tb.fence_mode == 1) tb.fence_base = KVLO - 5 * (1 + tb.rnd(8));
        else if (tb.fence_mode == 2) tb.fence_base = KVHI - 2;
        else if (tb.fence_mode == 3) tb.fence_base = 0x40000000u + tb.rnd(1000);
        else tb.fence_base = 5 * tb.rnd(100);
        if (fence_base_set) tb.fence_base = fence_base_arg;
        tb.bad_run = first_run(0, tb.fence_layer, 0);
        long wb = tb.w_beats, vw = tb.v_window; tb.ao_ok = 0;
        bool done = tb.play_step(0);
        printf("fence_both: layer %d's regions are announced with base 0x%x and the write-address answer is the same (mode %d); "
               "write beats issued %ld; memory-model window violations %ld\n", tb.fence_layer, tb.fence_base, tb.fence_mode, tb.w_beats - wb, tb.v_window - vw);
        if (expect_v.empty()) { check(!done, "the step does not complete"); expect_fault("fence_both", tb.bad_run); check(tb.v_window == vw, "no beat outside the window was issued"); }
    } else if (neg == "ann_change") {
        // a region announced with one base in every step so far is announced with another (5 beats on)
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        tb.annx_layer = trial & 1; tb.annx_kind = (trial >> 1) & 1; tb.annx_step = at + 1;
        tb.bad_run = first_run(at + 1, tb.annx_layer, 0); tb.ao_ok = 0;
        uint64_t t0 = tb.now;
        bool done = tb.play_step(at + 1);
        printf("ann_change: step %d announces the %s region of layer %d, user 0, with base 0x%x (it was 0x%x); fault %s %llu clocks after the step began\n",
               at + 1, tb.annx_kind ? "V" : "K", tb.annx_layer, region_base(tb.annx_layer, tb.annx_kind, 0) + 5, region_base(tb.annx_layer, tb.annx_kind, 0),
               tb.fault_t != ~0ull ? "raised" : "NOT RAISED", (unsigned long long)(tb.fault_t != ~0ull ? tb.fault_t - t0 : 0));
        check(!done, "the step does not complete");
        expect_fault("ann_change", tb.bad_run);
    } else if (neg == "noann") {
        // a newest record whose region was never announced. The writer waits for the announce; the
        // watchdog ends the wait with a fault WR_TIMEOUT clocks later; no beat is written.
        int ri = first_run(0, trial & 1, 0);
        tb.raw_qk = runs[ri]; tb.bad_run = 0; tb.ao_ok = 0;
        uint64_t t0 = tb.now; tb.qk_hold_raw = true; tb.qk_v = true;
        for (int i = 0; i < WRTO + 1500 && tb.fault_t == ~0ull; i++) tb.tick();
        printf("noann: the newest record of layer %d, position 0 was given at clock %llu and its regions were never announced; fault %s %llu clocks later "
               "(WR_TIMEOUT %d); write beats %ld\n", runs[ri].layer, (unsigned long long)t0, tb.fault_t != ~0ull ? "raised" : "NOT RAISED",
               (unsigned long long)(tb.fault_t != ~0ull ? tb.fault_t - t0 : 0), WRTO, tb.w_beats);
        check(tb.fault_t != ~0ull && tb.fault_t - t0 >= WRTO, "the wait for the announce is ended by the watchdog, not before");
        expect_fault("noann", 0);
        check(tb.w_beats == 0, "no beat is written for a region that was not announced");
    } else if (neg == "late_ann") {
        // the announces of step 0 come late, after its first newest record was given and sealed. The
        // writer waits (it is in W_BASE or W_CHECK), nothing is written before the announce, the step is right.
        int ri0 = tb.step_runs[0][0], wait = 200 + 100 * trial;
        tb.qkq.push_back(Qk{ri0, 0, 0, ~0ull});
        settle(wait);
        int wst = int(top->dbg_wst); long wb0 = tb.w_beats;
        check((wst == 1 || wst == 2) && wb0 == 0 && tb.qk_sent == 1, "the writer is waiting for the announce (W_BASE or W_CHECK) and has written nothing");
        size_t want = tb.step_runs[0].size(); uint64_t t0 = tb.now;
        for (int ri : tb.step_runs[0]) for (int kind = 0; kind < 2; kind++) {
            const Run& r = runs[ri];
            Ann a{r.layer, r.user, kind, r.glob, r.pos, reg_len(r.glob, r.pos), 0, false, false}; a.run = (kind == 0 && ri != ri0) ? ri : -1; tb.annq.push_back(a);
        }
        bool got = false;
        while (tb.now - t0 < 400000 && tb.fault_t == ~0ull) { tb.tick(); if (size_t(tb.aos) >= want && tb.annq.empty() && tb.regs.empty() && tb.qkq.empty()) { got = true; break; } }
        tb.wait_idle();
        printf("late_ann: the first newest record was given %d clocks before its regions were announced (writer state %d then, %ld beats written); "
               "step 0 %s, %ld of %zu outputs equal to the model; fault %d\n", wait, wst, wb0, got ? "completed" : "DID NOT COMPLETE", tb.ao_ok, want, int(top->kv_fault));
        check(got && tb.fault_t == ~0ull && tb.ao_ok == long(want) && tb.ao_bad == 0, "step 0 completes with the right outputs after the late announce");
        int upto = tb.join_step > 0 && tb.join_step < 5 ? tb.join_step : 5;
        int d2 = play(1, upto); tb.wait_idle();
        check(d2 == upto && tb.fault_t == ~0ull && tb.ao_bad == 0 && tb.ao_unexpected == 0, "the decode goes on after it");
    } else if (neg == "inj") {
        // the mutant `inject`: after step `at`, one wire is stuck or one register is flipped (see
        // sim/build_kv_path.sh for the codes). The die must fault; nothing of the step is released or written wrong.
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        bool poke = inj_code >= 20 && inj_code <= 22;
        tb.bad_run = tb.step_runs[at + 1].front(); tb.ao_ok = 0;
        long wb = tb.w_beats; uint64_t t0 = tb.now;
        if (poke) { tb.inj_code = inj_code; tb.inj_arm = true; } else *tb.inj_sel = uint8_t(inj_code);
        bool done = tb.play_step(at + 1);
        printf("inj: code %d, lane %d, value 0x%x, after step %d (%s%s); write beats of the step %ld; fault %s %llu clocks after the step began\n", inj_code, inj_lane, inj_val, at,
               poke ? "applied in the writer's W_BODY" : "held from the step's first clock", poke ? (tb.inj_fired ? ", applied" : ", NOT APPLIED") : "",
               tb.w_beats - wb, tb.fault_t != ~0ull ? "raised" : "NOT RAISED", (unsigned long long)(tb.fault_t != ~0ull ? tb.fault_t - t0 : 0));
        check(!poke || tb.inj_fired, "the register was flipped while a record was being written");
        check(!done, "the step does not complete");
        expect_fault("inj", tb.bad_run);
    } else if (neg == "erase_req") {
        // The two completion checks of the store sweep each start from a wipe request of their own.
        const VerilatedScope* sc = Verilated::scopeFind("TOP.kv_path_test_top.dut.attn.store_sweep");
        VerilatedVar* wv = sc ? sc->varFind("inj_writes") : nullptr;
        if (!wv || (inj_code != 0 && inj_code != 30 && inj_code != 31)) { fprintf(stderr, "erase_req: needs the mutant `inject` and --code 0, 30 or 31\n"); return 2; }
        const uint32_t* writes = static_cast<const uint32_t*>(wv->datap());
        const uint32_t depth = CTXMAX / APD;          // words of the stores
        check(play(0, at + 1) == at + 1, "steps before the abort"); tb.wait_idle();
        *tb.inj_sel = uint8_t(inj_code); *tb.inj_tie = uint8_t(tie);
        tb.announce_step(at + 1, true);
        for (int i = 0; i < 20000 && int(top->attn_phase) != 6; i++) tb.tick();       // S_PV: the stores hold values
        check(int(top->attn_phase) == 6 && top->erase_done == 3, "an attention run is in its last pass, both erase lines high");
        tb.new_session(); top->reg_valid = 0;         // the core drops the step
        long ao0 = tb.aos; uint32_t w0 = *writes; uint64_t t0 = tb.now;
        top->permit = 0;
        const int WINDOW = 1000;                      // clocks; the permission comes back after the first half
        long early = 0, both = 0; uint64_t low = 0, high = 0; bool seen_low = false, seen_idle = false; int lines_low = 0;
        for (int i = 0; i < WINDOW; i++) {
            if (i == WINDOW / 2) top->permit = 1;
            tb.tick();
            uint64_t dt = tb.now - t0; int e = top->erase_done;
            lines_low |= ~e & 3;
            if (e != 3 && !seen_low) { seen_low = true; low = dt; }
            // both lines fall 2 clocks after permission does; from clock 5 on, high lines are a claim of completion
            if (e == 3 && (seen_low || dt > 4)) { both++; if (!high) high = dt; if (*writes - w0 < depth) early++; }
            if (int(top->attn_phase) == 1) seen_idle = true;
        }
        printf("erase_req: code %d, tie 0x%x: permission withdrawn in the last pass of step %d; erase_done first low %llu clocks later (0 = never), "
               "lines seen low 0x%x, both high again after %llu (0 = never), both high in %ld of %d clocks, %ld of them before all %u store words were written; "
               "store writes %u; the unit %s idle; outputs %ld\n", inj_code, tie, at + 1, (unsigned long long)low, lines_low, (unsigned long long)high, both, WINDOW, early,
               depth, *writes - w0, seen_idle ? "reached" : "did not reach", tb.aos - ao0);
        check(seen_low && early == 0, "erase_done is not both high after the abort until every store word was written");
        if (inj_code == 30) check(both == 0 && !seen_idle, "without A's request nothing is erased: erase_done stays low and the unit does not become ready");
        else check(both > 0 && seen_idle, "with A's request the stores are erased and the unit becomes ready");
        check(tb.aos == ao0, "no attention output after the abort");
        *tb.inj_sel = 0; *tb.inj_tie = 0; settle(100);
        check(top->erase_done == 3 && int(top->attn_phase) == 1, "with both requests back the sweep completes and the unit is idle");
    } else if (neg == "rail") {
        // the mutant `inject`: after step `at`, a rail of the release join is tied to yes (--tie bits 4, 5).
        // One rail alone must release nothing: the rails disagree, the die faults, and the monitor sees no row
        // released without a home.
        check(play(0, at + 1) == at + 1, "steps before the tie"); tb.wait_idle();
        long x0 = top->mon_xfers, l0 = top->mon_lost, u0 = top->mon_unready, p0 = top->mon_partial;
        *tb.inj_tie = uint8_t(tie);
        tb.bad_run = tb.step_runs[at + 1].front(); tb.ao_ok = 0;
        uint64_t t0 = tb.now;
        bool done = tb.play_step(at + 1);
        printf("rail: inj_tie 0x%x after step %d; fault %s %llu clocks later; since then the monitor saw %ld clocks with a release, %ld rows lost, "
               "%ld clocks with row_ready and no row, %ld partial stagings\n", tie, at, tb.fault_t != ~0ull ? "raised" : "NOT RAISED",
               (unsigned long long)(tb.fault_t != ~0ull ? tb.fault_t - t0 : 0), long(top->mon_xfers) - x0, long(top->mon_lost) - l0, long(top->mon_unready) - u0, long(top->mon_partial) - p0);
        check(!done, "the step does not complete");
        expect_fault("rail", tb.bad_run);
        check(long(top->mon_lost) == l0 && long(top->mon_unready) == u0 && long(top->mon_partial) == p0, "no row was released without being staged whole, and no row_ready was raised without a row");
    } else if (neg == "wr_stall" || neg == "ack_never") {
        // the memory stops taking write beats (wr_stall) or takes them and never acknowledges
        // (ack_never) from the step after `at`. The writer's time-out must fault the path; no output is released.
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        if (neg == "wr_stall") tb.wr_block = true; else tb.ack_block = true;
        tb.bad_run = first_run(at + 1, 0, 0); tb.ao_ok = 0;
        uint64_t t0 = tb.now;
        bool done = tb.play_step(at + 1);
        printf("%s: the memory %s from clock %llu; fault %s %llu clocks later\n", neg.c_str(),
               neg == "wr_stall" ? "takes no write beat" : "never acknowledges a record", (unsigned long long)t0,
               tb.fault_t != ~0ull ? "raised" : "NOT RAISED", (unsigned long long)(tb.fault_t != ~0ull ? tb.fault_t - t0 : 0));
        check(!done, "the step does not complete");
        expect_fault(neg.c_str(), tb.bad_run);
    } else if (neg == "drip") {
        // from the step after `at` the memory takes one write beat every WR_TIMEOUT - 8
        // clocks, so no single beat waits as long as the bound. The per-record bound must fault the path.
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        tb.drip = WRTO - 8; tb.bad_run = first_run(at + 1, 0, 0); tb.ao_ok = 0;
        uint64_t t0 = tb.now;
        bool done = tb.play_step(at + 1);
        printf("drip: the memory takes one write beat every %llu clocks from clock %llu; fault %s %llu clocks later\n",
               (unsigned long long)tb.drip, (unsigned long long)t0, tb.fault_t != ~0ull ? "raised" : "NOT RAISED",
               (unsigned long long)(tb.fault_t != ~0ull ? tb.fault_t - t0 : 0));
        check(!done, "the step does not complete");
        expect_fault("drip", tb.bad_run);
    } else if (neg == "region") {
        // the core's region size is one row short for layer (trial & 1): the record of a position in
        // the region's last row is refused (a fault), before any of its beats is written
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        tb.region_short_layer = trial & 1; tb.bad_run = -1; tb.ao_ok = 0;
        bool g = is_glob(tb.region_short_layer);
        int exp_step = -1;                     // the first step with a record of that layer in the region's last row
        for (int st = at + 1; st < nsteps && exp_step < 0; st++)
            for (int ri : tb.step_runs[st]) if (runs[ri].layer == tb.region_short_layer && rec_index(g, runs[ri].pos) / NL >= cap_rows(g) - 1) exp_step = st;
        long wb = tb.w_beats; int s = at + 1, done_to = s;
        for (; s < nsteps; s++) {
            if (s == tb.join_step && tb.join_step > 0 && NSLOTS > 1 && !((top->sess_bound >> 1) & 1)) check(tb.bind(1), "bind user 1");
            if (!tb.play_step(s)) break;
            done_to = s + 1;
        }
        printf("region: layer %d's region given one row short (%d of %d rows); steps %d to %d completed, step %d %s (expected to stop at "
               "step %d); fault %s; write beats %ld; memory-model region violations %ld\n", tb.region_short_layer, cap_rows(g) - 1, cap_rows(g),
               at + 1, done_to - 1, s, s < nsteps ? "did not" : "(none left)", exp_step, tb.fault_t != ~0ull ? "raised" : "NOT RAISED",
               tb.w_beats - wb, tb.v_region);
        check(exp_step >= 0 && s == exp_step, "the path stops at the first record in the shortened region's last row, not before");
        check(tb.fault_t != ~0ull && top->kv_fault, "the refused record faults the path");
        check(tb.v_region == 0, "no beat outside its region was written");
    } else if (neg == "reuse_pos") {
        check(play(0, at + 1) == at + 1, "steps before the injection"); tb.wait_idle();
        long wb = tb.w_beats;
        tb.raw_qk = runs[first_run(at - (trial % 2), 0, 0)];                        // a position already sealed: the last one, or the one before
        tb.bad_run = 0; tb.ao_ok = 0;
        tb.qk_hold_raw = true; tb.qk_v = true;
        printf("reuse_pos: the newest record of position %d (already sealed) is given again\n", tb.raw_qk.pos);
        expect_fault("reuse_pos", 0);
        check(tb.w_beats == wb && tb.v_reuse == 0, "nothing is written for a position already sealed");
    } else if (neg == "early_append") {
        check(play(0, at) == at, "steps before"); tb.wait_idle();
        tb.bad_run = tb.step_runs[at + 1].back(); tb.ao_ok = 0;
        // The race is forced. The memory takes no write beat into the bad run's layer
        // until that layer's K and V regions of step at + 1 have been announced and read, so step at's newest record
        // of that layer is certainly not in memory when they are read.
        // The bad run is the last run of step at + 1, so its layer is step at's last record.
        tb.ea_step = at + 1; tb.ea_layer = runs[tb.bad_run].layer; tb.ea_user = runs[tb.bad_run].user; tb.ea_seen = 0; tb.ea_ctl = ea_written;
        { int pr = first_run(at, tb.ea_layer, tb.ea_user); tb.ea_pos = pr >= 0 ? runs[pr].pos : -1; }
        long wb0 = tb.w_beats;
        bool done = tb.play_step(at, at + 1);
        check(!done, "the overlapped step does not complete");
        printf("early_append: step %d's regions entered the table while step %d's records were being written (no interlock); writes into "
               "layer %d held until its K and V regions of step %d were read: %s (clock %llu); regions read with step %d's record (position %d) already written %d of 2; "
               "clocks a beat was held %ld; write beats in the step %ld; fault %s (clock %llu)\n", at + 1, at, tb.ea_layer, at + 1,
               tb.ea_seen >= 2 ? "yes" : "NO", (unsigned long long)tb.ea_t, at, tb.ea_pos, tb.ea_present, tb.ea_held,
               tb.w_beats - wb0, tb.fault_t != ~0ull ? "raised" : "NOT RAISED", (unsigned long long)tb.fault_t);
        check(tb.ea_seen >= 2, "the race was forced: both regions were read before the record they need was written");
        // A held beat is not required: the sealer may not yet have offered the record when the regions are read. What
        // the race needs is checked directly in the memory model.
        check(tb.ea_pos >= 0 && tb.ea_present == 0, "both regions were read before the record they need was written whole");
        int ea_end = int(tb.rec_written(tb.ea_layer, 0, tb.ea_user, tb.ea_pos)) + int(tb.rec_written(tb.ea_layer, 1, tb.ea_user, tb.ea_pos));
        printf("early_append: step %d's records of layer %d, user %d, position %d in the memory model at the end: %d of 2 (shows the lookup finds them)\n",
               at, tb.ea_layer, tb.ea_user, tb.ea_pos, ea_end);
        check(tb.fault_t == ~0ull || tb.fault_t >= tb.ea_t, "the fault came after the regions were read");
        expect_fault("early_append", tb.bad_run);
    } else if (neg == "wipe") {
        check(play(0, at + 1) == at + 1, "steps before the wipe"); tb.wait_idle();
        tb.announce_step(at + 1, true);
        int run_for = 30 + tb.rnd(400);
        for (int i = 0; i < run_for; i++) tb.tick();
        long ao0 = tb.aos;
        top->wipe = 1; tb.tick();          // an output registered at the edge before wipe rose is still seen in this clock
        tb.new_session(); top->reg_valid = 0;
        long aow = tb.aos;
        uint64_t w0 = tb.now; while ((top->erase_done != 3) && tb.now - w0 < 100000) tb.tick();
        uint64_t sweep = tb.now - w0;
        for (int i = 0; i < 20; i++) tb.tick();
        check(tb.aos == aow, "no attention output during the wipe");
        check(top->sess_bound == 0, "every slot is unbound by the wipe");
        top->wipe = 0; settle(20);
        tb.draw++;                             // a wipe is a revocation episode: the KDF drew again
        printf("wipe: zeroize %d clocks into step %d (%ld outputs of the step before it); erase_done both high %llu clocks after wipe rose; kv_fault %d\n",
               run_for, at + 1, ao0, (unsigned long long)sweep, int(top->kv_fault));
        check(!top->kv_fault, "a wipe is not a fault");
        tb.ackq.clear(); tb.wbytes.clear();
        check(tb.bind(0), "bind after the wipe");
        long ok0 = tb.ao_ok, bad0 = tb.ao_bad; int upto = tb.join_step > 0 && tb.join_step < 4 ? tb.join_step : 4;
        int d2 = play(0, upto); tb.wait_idle();
        printf("wipe: new session after the wipe: %d of %d steps, %ld outputs equal to the model, %ld different\n", d2, upto, tb.ao_ok - ok0, tb.ao_bad - bad0);
        check(d2 == upto && tb.ao_bad == bad0 && tb.fault_t == ~0ull, "the die decodes again after the wipe");
    } else if (neg == "wipe_then_reset") {
        // Session 1, a wipe (what the end of a session does here), session 2, then a reset with the power on and the same
        // seed. The random draw after the reset is session 1's again, but the last draw was session 2's.
        check(play(0, at + 1) == at + 1, "steps of session 1"); tb.wait_idle();
        const int layer = trial & 1, kind = (trial >> 1) & 1, p = old_pos(layer, at + 1);
        const kvrec::Place pl = kvrec::place(region_base(layer, kind, 0), is_glob(layer), uint32_t(p), WIN, NL);
        Rec old; for (int b = 0; b < 5; b++) { Beat x = tb.read(pl.lane, pl.addr + b); memcpy(old.data() + 64 * b, x.data(), 64); }
        const kvrec::Key key1 = tb.record_key(); const uint32_t gen1 = tb.slot_gen[0]; const uint32_t ep1 = top->tb_key_epoch;
        uint16_t back[128];
        check(kvrec::open(key1, gen1, RANK, 0, layer, kind, uint32_t(p), old, back) == 0, "session 1's record opens under session 1's key");
        top->wipe = 1; tb.tick(); tb.new_session(); top->reg_valid = 0;
        uint64_t w0 = tb.now; while ((top->erase_done != 3) && tb.now - w0 < 100000) tb.tick();
        for (int i = 0; i < 20; i++) tb.tick();
        top->wipe = 0; settle(200); tb.draw++; tb.ackq.clear(); tb.wbytes.clear();
        check(tb.bind(0), "bind of session 2"); check(play(0, 4) == 4, "steps of session 2"); tb.wait_idle();
        const kvrec::Key key2 = tb.record_key();
        tb.new_session(); top->reg_valid = 0; tb.ackq.clear(); tb.wbytes.clear();
        top->rst_n = 0; for (int i = 0; i < 8; i++) tb.tick();
        top->rst_n = 1;
        tb.draw = 0; tb.binds = 0; for (auto& g : tb.slot_gen) g = 0; tb.written.clear(); tb.fault_t = ~0ull;
        const bool bound = tb.bind(0); bool ready = false; int n = 0;
        for (; n < 5000 && !ready && tb.fault_t == ~0ull; n++) { tb.tick(); ready = top->tb_keys_ready; }
        const kvrec::Key key3 = tb.record_key();
        const int why = kvrec::open(key3, tb.slot_gen[0], RANK, 0, layer, kind, uint32_t(p), old, back);
        printf("wipe_then_reset: after the reset with the same seed: request %s; after %d clocks: keys %s, fault %s; key setup number %u (session 1: %u); the key %s session 1's and %s session 2's; generation %u (session 1: %u); session 1's record %s\n",
               bound ? "taken" : "not taken", n, ready ? "ready" : "NOT READY", tb.fault_t != ~0ull ? "RAISED" : "not raised", unsigned(top->tb_key_epoch), ep1,
               key3 == key1 ? "EQUALS" : "differs from", key3 == key2 ? "EQUALS" : "differs from", tb.slot_gen[0], gen1, why == 0 ? "OPENS" : "does not open");
        check(bound && ready && tb.fault_t == ~0ull, "the draw differs from the last one, so the keys are made without a fault");
        check(tb.slot_gen[0] == gen1, "the session number repeats, so only the key can tell the sessions apart");
        check(key3 != key1, "the key after the reset isn't session 1's key");
        check(key3 != key2, "the key after the reset isn't session 2's key");
        check(why != 0, "session 1's record doesn't open under the new key");
        if (ready) { check(play(0, at + 1) == at + 1 && tb.ao_bad == 0, "the session after the reset decodes with the right outputs"); tb.wait_idle(); }
    } else { fprintf(stderr, "unknown case %s\n", neg.c_str()); return 2; }

    // the weight area: nothing in the memory model below KV_LO or at or above KV_HI was ever written
    long outside = 0; for (auto& kv : tb.mem) { uint32_t a = uint32_t(kv.first); if (a < KVLO || a >= KVHI) outside++; }
    printf("memory model: %ld records (%ld beats) written; violations: window %ld, region %ld, frame %ld, position reuse %ld, plaintext %ld; "
           "beats stored outside the K/V window %ld; kv_beat_ready depended on kv_beat_valid in %ld clocks\n",
           tb.w_records, tb.w_beats, tb.v_window, tb.v_region, tb.v_frame, tb.v_reuse, tb.v_plain, outside, tb.protocol);
    printf("model (sim/kv_record_model.h): of the records the die wrote, %ld differ from kvrec::seal(), %ld were under a key that is not the model's working key (kvrec::work_key), "
           "%ld carried a generation other than kvrec::bind_generation()\n", tb.v_model, tb.v_key, tb.v_gen);
    printf("stream: %llu clocks; %ld attention runs started; kv_ok waited %ld clocks; beats stalled by kv_beat_ready %ld clocks\n",
           (unsigned long long)tb.now, tb.starts, tb.kv_ok_waits, tb.beat_stalls);
    printf("release monitor (sim/kv_path_test_top.sv): %u clocks with a release, %u staging slots filled without every kept lane's release, "
           "%u clocks with a release and no slot filled, %u clocks with row_ready and no row\n", unsigned(top->mon_xfers), unsigned(top->mon_partial),
           unsigned(top->mon_lost), unsigned(top->mon_unready));
    if (!expect_v.empty()) {
        long v = expect_v == "window" ? tb.v_window : tb.v_region;
        printf("CONTROL (%s): the memory model saw %ld violations: %s\n", expect_v.c_str(), v, v > 0 ? "DETECTED" : "NOT DETECTED");
        delete top; return v > 0 ? 0 : 1;
    }
    check(tb.v_window == 0 && tb.v_region == 0 && tb.v_frame == 0 && tb.v_reuse == 0 && tb.v_plain == 0 && outside == 0, "the memory model's write checks");
    check(tb.protocol == 0, "kv_beat_ready is independent of kv_beat_valid");
    check(top->mon_partial == 0, "no staging slot was marked full without the release of every kept lane");
    if (neg.empty()) check(top->mon_lost == 0 && top->mon_unready == 0, "in a decode without a fault no released row is lost and no row_ready meets an empty lane");
    check(tb.v_model == 0 && tb.v_key == 0 && tb.v_gen == 0, "the bench-side record model equals the die (bytes, key, generation)");
    printf("KVPATH %s %s (%ld failed checks)\n", neg.empty() ? "decode" : neg.c_str(), fails ? "FAIL" : "PASS", fails);
    delete top;
    return fails ? 1 : 0;
}
