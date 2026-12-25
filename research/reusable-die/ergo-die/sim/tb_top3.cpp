// tb_top3: end-to-end function test through the REAL die top with the REAL die link. Top: sim/die_top_ring3.sv = one ergo_die_top at rank R (controls, collective sequencer,
// datapath with the AES-256-GCM page openers) and seven ergo_peer_stub at the other ranks on one board ring. R is the
// build's REAL (default 0; the bench reads it from real_rank); the image must be die R's (build_image.py --die R).
// The bench holds the memory model over the reference image, the K/V write bus with the fence check, the token
// feed, the comparison with the reference stream, the bring-up and the page sealing.
//
// Bring-up (all eight dies, nothing forced): reset, zeroize, erase lines, admission of the test root blocks
// (sim/gen_controls_vectors.py), weight key, bind, handshake with both neighbours. run_enable must be high on all eight.
//
// Memory: the plaintext image of die R (sim/build_image.py --die R). Every weight page is sealed here with OpenSSL
// AES-256-GCM exactly as ergo_page_open opens it: one page = PAGE beats (68 = 4,352 B; the layout's page) of one lane, IV = 0^64 || page,
// AAD = "NDIE-IMMUTABLE-PAGE-v1\0" || MODEL || LAYOUT || 0^64 || page, page = {rank R, lane[6:0], 22'(beat
// address / PAGE)}; the 128-bit tag is served on the lane's tag request (1 to 4 tags per tag beat, tag p at bits
// [128p +: 128], first tag byte highest). The K/V area [KV_LO, KV_HI) starts empty, takes the die's writes and
// serves them back raw (the die seals and opens its own records). A write outside the fence or inside an image
// region is an error. Demo key 0xa0..0xbf only.
// 0xa0..0xbf is the image's MASTER key, given to every die's wkey; the openers hold the derived key
// lane_key = KDF(master; MODEL, LAYOUT, admit_digest, salt) (rtl/ergo_wkey_kdf.sv), which build_top3.sh derives with
// sim/wkey_kdf.py and passes as LANE_KEY_HEX; the bench seals with it. --sealed DIR serves pages sealed in advance by
// sim/seal_image.py instead (DIR/dieR.sealed, .idx), and compares each one with its own seal under LANE_KEY_HEX
// ("pages differing from the bench's seal"): 0 for an image sealed with the KDF, every page for one sealed under the
// master key itself (a negative control), which the die must reject (opener faults; run with PROBE=1 to count
// the beats the lanes released to their MACs).
//
// Die link: the seven stubs join every collective from this bench's schedule (tb_use_tb = 1): in the clock after
// the real die's sequencer accepts a request, the stubs are given the link fields that sequencer was given (link
// generation, link position, layer, stage, words: ergo_die_top maps its 20-bit position and the session generation
// onto them); stub r's payload is die r's golden G record for that (token, layer, stage), the token being the
// die's own position. Checked for every collective:
//   C1 the real die's request is in the golden stream for die R with the same word count;
//   C2 it is the next one in the order of die R's G records in die_stream.idx (a difference is reported and
//      counted as an order difference; the run goes on, since the stubs follow the die);
//   C3 what the real die sent, as each of the seven stubs received and authenticated it (origin R), equals die R's
//      golden record word for word; the first mismatch is printed with (token, layer, stage, word).
// Tokens: the ids file, one per step, the next when the die has released its token; token_out is compared with
// the golden token. Clocks are counted per token and per collective (request accepted to the die's `done`).
// Other checks on every clock: no memory request while the real die's run_enable is low; no fault or revocation on
// any die (the run stops and prints the die's fault flags).
//
//   cd BUILD_DIR && ./Vdie_top_ring3 IMAGE.img STREAM_DIR IDS.txt KV_LO KV_HI [options]
//     --scenario S         clean (default), or early_token: the board writes token 0 into the real die right after
//                          its erase lines rise, before admission, key and link, while its run_enable is low. The die
//                          must make no memory request until run_enable (checked on every clock) and then decode as in
//                          clean. The control mutant go_ungated (build_top3.sh MUTANT) must fail it.
//                          link_tamper: once the real die has asked for its second collective, bit 0 of the next
//                          flit it accepts on receive lane 0 is inverted (die_top_ring3's flip). The receiver must
//                          fault (a die fault that is neither the K/V path's nor a lane's), so the run must FAIL;
//                          with --after-fault it measures what the die still does once run_enable has fallen.
//     --after-fault N      after the first fault keep running N clocks (default 0) and print, for the clock before
//                          the fault and each clock from it, the real die's run_enable, the lanes with a memory
//                          request and the K/V write beats taken (the datapath's permit, dp_permit,
//                          falls one clock after a fault that is not the K/V path's own)
//     --rank R             the rank the build's REAL must have (a check that the image and the build agree; default 0)
//     --tokens N           decode steps (default 2)
//     --stop-after C       stop after C collectives have been finished and compared (0 = no limit). The smoke test
//                          is --tokens 1 --stop-after 1: bring-up, the embedding page through the GCM opener, and
//                          the first collective (the partial sum of squares of the embedding share) over the ring.
//     --lat L              memory latency in clocks (default 20)
//     --rate R             the memory gives each lane at most R beats (or tag beats) per clock, on average (a credit of
//                          R per clock, at most 2 banked); 0 (default) = no limit
//     --maxclk M           clock limit after bring-up (default 40,000,000)
//     --generation G       the board's ses_generation (default 1)
//     --save FILE          write a checkpoint of the model right after bring-up (needs a build with SAVABLE=1, the default of build_top3.sh)
//     --restore FILE       start from such a checkpoint instead of the bring-up (same build only)
//     --sealed DIR         serve the weight pages from DIR/die<R>.sealed (sim/seal_image.py), not sealed here
//     --salt HEX           the salt offered to the dies with the master key (default SALT_HEX, the salt this bench and
//                          the sealing tool seal with); another value is the wrong-salt tamper
//     --verbose V          1: one line per collective; 2: also the vector program's steps
#include "Vdie_top_ring3.h"
#include "verilated.h"
#ifdef TB_SAVABLE
#include "verilated_save.h"
#endif
#include <openssl/evp.h>
#ifdef TB_PROBE_RELEASED
#include "verilated_syms.h"
#endif
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fcntl.h>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>
#include "ergo_identity.h"

#ifndef PAGE_DEF
#define PAGE_DEF 68
#endif
static const int N = 128, PAGE = PAGE_DEF;           // build_top3.sh passes the layout's page
static Vdie_top_ring3* t;
static uint64_t clk = 0, errors = 0;
static void err(const char* what) { errors++; if (errors < 60) printf("clk %llu ERROR: %s\n", (unsigned long long)clk, what); }
// the real die's board pins, checked on every clock from reset.
// rst_clk is the clock at which rst_n rose; live is high from the start, so the die's session clock is at most
// clk - rst_clk. P1: run_enable rises at the fixed clock PIN_RUN_AT + 2 of the session (within 32 clocks: the reset and the
// pins pass registers), never before. P2: zeroize falls only after PIN_ERASE_AT + 2. P3: fault_out
// stays low in a run with no fault (clean, early_token). At the end of a run past the window: run_enable has risen
// and zeroize has fallen. --pin-stop 1: stop at the first pin error (the cheap controls of build_top3.sh MUTANT).
static bool pin_check = false, pin_stop = false, pin_run_seen = false, pin_wipe_fell = false, pin_fault_seen = false;
static uint64_t rst_clk = 0, pin_run_clk = 0, pin_wipe_clk = 0, pin_fault_clk = 0, pin_errors = 0;
static void pin_err(const char* what) {
    pin_errors++; err(what);
    if (pin_stop) { printf("FAIL (pin check, --pin-stop): %s\n", what); fflush(stdout); _exit(1); }
}
static inline uint32_t wbit(const uint32_t* w, int i) { return (w[i / 32] >> (i % 32)) & 1; }
static inline bool bit(uint32_t v, int i) { return (v >> i) & 1; }

// ---------------- the image and the golden stream ----------------
struct Region { uint64_t base, n, off; std::string name; };
static std::vector<Region> regs;
static const uint8_t* img = nullptr;
static std::unordered_map<uint64_t, std::vector<uint8_t>> kvmem;     // (lane << 32 | addr) -> 64 bytes
static uint64_t KV_LO, KV_HI, miss_reads = 0;
static const uint8_t* map_file(const std::string& p, size_t& len) {
    int fd = open(p.c_str(), O_RDONLY);
    if (fd < 0) { fprintf(stderr, "cannot open %s\n", p.c_str()); exit(2); }
    struct stat st; fstat(fd, &st); len = size_t(st.st_size);
    void* m = mmap(nullptr, len, PROT_READ, MAP_PRIVATE, fd, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    return static_cast<const uint8_t*>(m);
}
static const Region* region_of(uint64_t a) {
    static const Region* last = nullptr;
    if (last && a >= last->base && a < last->base + last->n) return last;
    for (const Region& r : regs) if (a >= r.base && a < r.base + r.n) { last = &r; return last; }
    return nullptr;
}
// the plaintext beat at (lane, addr) of the image; zero outside every region
static void plain_beat(int lane, uint64_t a, uint8_t out[64], bool count_miss) {
    const Region* r = region_of(a);
    if (!r) { memset(out, 0, 64); if (count_miss) miss_reads++; return; }
    memcpy(out, img + r->off + (uint64_t(lane) * r->n + (a - r->base)) * 64, 64);
}
struct GRec { uint64_t count, off; };
static std::map<uint64_t, GRec> grec;                                  // (layer, stage, token, die) -> words
static std::map<std::string, GRec> vrec;                               // "name layer token die" -> value
static const uint8_t* sbin = nullptr;
static uint64_t gkey(int L, int st, int tk, int d) { return (uint64_t(L) << 40) | (uint64_t(st) << 32) | (uint64_t(tk) << 8) | uint64_t(d); }
struct Sched { int layer, stage, words; };
static int R = 0;                               // the real die's rank (--rank)
static std::map<int, std::vector<Sched>> order;                        // token -> die R's G records in idx order

// ---------------- page sealing (as ergo_page_open opens) ----------------
static EVP_CIPHER_CTX* ectx;
static uint8_t KEY[32], WKEY[32], MODEL_ID[32], LAYOUT_ID[32], SALT[32];   // KEY: the derived lane key; WKEY: the master
#ifndef SALT_HEX
#error "SALT_HEX (the image salt the bench seals with) must be defined"
#endif
#ifndef LANE_KEY_HEX
#error "build with build_top3.sh (LANE_KEY_HEX)"
#endif
// --sealed: pages sealed in advance; record = first + lane * npages + page - base
struct SealReg { uint32_t base, npages; uint64_t first; };
static std::vector<SealReg> sregs;
static const uint8_t* simg = nullptr; static size_t simg_len = 0;
static uint64_t seal_diff = 0, seal_missing = 0, seal_served = 0;
static void hex_bytes(const char* h, uint8_t* b, int n) { for (int i = 0; i < n; i++) { unsigned v; sscanf(h + 2 * i, "%2x", &v); b[i] = uint8_t(v); } }
struct Sealed { uint8_t ct[PAGE * 64]; uint8_t tag[16]; };
static uint64_t pages_sealed = 0;
static void seal(int lane, uint32_t lp, Sealed& s) {
    uint8_t pt[PAGE * 64], iv[12] = {0}, aad[99];
    uint32_t page = (uint32_t(R) << 29) | (uint32_t(lane) << 22) | lp; // the die's page_base = {link_rank, lane} << 22
    for (int b = 0; b < PAGE; b++) plain_beat(lane, uint64_t(lp) * PAGE + b, pt + 64 * b, false);
    for (int k = 0; k < 4; k++) iv[8 + k] = uint8_t(page >> (24 - 8 * k));
    memcpy(aad, "NDIE-IMMUTABLE-PAGE-v1", 23); memcpy(aad + 23, MODEL_ID, 32); memcpy(aad + 55, LAYOUT_ID, 32); memset(aad + 87, 0, 8);
    for (int k = 0; k < 4; k++) aad[95 + k] = uint8_t(page >> (24 - 8 * k));
    int n = 0;
    EVP_EncryptInit_ex(ectx, EVP_aes_256_gcm(), nullptr, KEY, iv);
    EVP_EncryptUpdate(ectx, nullptr, &n, aad, 99);
    EVP_EncryptUpdate(ectx, s.ct, &n, pt, PAGE * 64);
    EVP_EncryptFinal_ex(ectx, s.ct + n, &n);
    EVP_CIPHER_CTX_ctrl(ectx, EVP_CTRL_GCM_GET_TAG, 16, s.tag);
    pages_sealed++;
}
// a small per-lane cache: a page's PAGE data beats and its tag are asked for close together
struct LaneCache { std::unordered_map<uint32_t, Sealed> m; std::deque<uint32_t> fifo; };
static std::vector<LaneCache> cache(N);
static const Sealed& page_of(int lane, uint32_t lp) {
    LaneCache& c = cache[size_t(lane)];
    auto it = c.m.find(lp);
    if (it != c.m.end()) return it->second;
    if (c.fifo.size() >= 24) { c.m.erase(c.fifo.front()); c.fifo.pop_front(); }
    c.fifo.push_back(lp);
    Sealed& s = c.m[lp]; seal(lane, lp, s);
    if (simg) {                                          // --sealed: serve the sealing tool's page, compare with ours
        const SealReg* g = nullptr;
        for (const SealReg& r : sregs) if (lp >= r.base && lp < r.base + r.npages) { g = &r; break; }
        if (!g) { seal_missing++; err("--sealed: a page outside every sealed region"); return s; }
        const uint64_t rec = g->first + uint64_t(lane) * g->npages + (lp - g->base), sz = uint64_t(PAGE) * 64 + 16;
        if ((rec + 1) * sz > simg_len) { seal_missing++; err("--sealed: record past the end of the file"); return s; }
        const uint8_t* p = simg + rec * sz;
        if (memcmp(p, s.ct, size_t(PAGE) * 64) || memcmp(p + PAGE * 64, s.tag, 16)) seal_diff++;
        memcpy(s.ct, p, size_t(PAGE) * 64); memcpy(s.tag, p + PAGE * 64, 16);
        seal_served++;
    }
    return s;
}
template <class W> static void put_be(W& w, int word0, const uint8_t* b, int nbytes) {
    int words = nbytes / 4;
    for (int i = 0; i < words; i++) w[word0 + i] = 0;
    for (int j = 0; j < nbytes; j++) w[word0 + words - 1 - j / 4] |= uint32_t(b[j]) << (24 - 8 * (j % 4));
}

// ---------------- the bench state ----------------
struct Req { bool tag; uint64_t addr; uint64_t ready; };
static std::vector<std::deque<Req>> q(N);
static int LAT = 20, VERB = 0, TOKENS = 2;
static uint8_t STUBS = 0xFE;                   // the stubs' ranks: every rank but R
static double RATE = 0;                         // --rate: beats per lane per clock the memory gives (0 = no limit)
static std::vector<double> credit(N, 0.0);
static uint64_t beats_in = 0, tags_in = 0, kv_beats_in = 0, kv_writes = 0, kv_bad = 0, kv_records = 0, i2_bad = 0;
static int acks_due = 0;
// tokens
static std::vector<uint32_t> ids;
static bool feeding = false;                    // bring-up finished: tokens may be fed
static bool early_token = false, early_pulse = false;   // --scenario early_token: token 0 is written during bring-up
static int tok_fed = 0, tok_out = 0;
static uint64_t tok_clk0 = 0;
// collectives
struct Coll { int layer = 0, stage = 0, words = 0, pos = 0; uint64_t t_req = 0; bool gold = false; uint32_t lgen = 0; int lpos = 0; };
static Coll dc, sc;                             // the real die's current collective; the stubs' current collective
static bool pending = false;                    // dc not yet given to the stubs
static uint8_t go_mask = 0, done_mask = 0;      // stubs that still have to take sc; stubs that finished sc
static bool sc_active = false;                  // sc taken or being taken, not yet scanned
static bool scanning = false; static int scan_j = 0;
static uint64_t colls_req = 0, colls_done = 0, colls_checked = 0, c1_bad = 0, order_diff = 0, c3_bad_words = 0, c3_bad_colls = 0,
                words_checked = 0, stub_hold = 0, stub_join_max = 0;
static std::map<int, size_t> next_in_order;     // token -> index into order[token]
struct Stat { uint64_t n = 0, sum = 0, mn = ~0ull, mx = 0; };
static std::map<int, Stat> by_words;            // words -> clocks from the accepted request to done
static uint64_t tok_link_clocks = 0, tok_colls = 0;
static bool first_mismatch_printed = false;
static uint64_t last_progress = 0, descs_done = 0;
static int last_pc = -1, last_layer = -1;
static bool stop_fault = false;
static bool link_tamper = false; static int tamper_state = 0;      // 0 not armed, 1 flipping, 2 done
static uint64_t fault_clk = 0, AFTER = 0, i2_before_fault = 0;
struct Row { uint64_t clk; int re, nreq, wr; };
static Row prev_row{0, 0, 0, 0};
static const uint8_t* gold_word(int layer, int stage, int pos, int die, int idx, int words) {
    static const uint8_t zero[32] = {0};
    auto it = grec.find(gkey(layer, stage, pos, die));
    if (it == grec.end() || idx >= words || uint64_t(idx) >= it->second.count) return zero;
    return sbin + it->second.off + uint64_t(idx) * 32;
}

// PROBE=1: every lane's `released` (beats released to its MAC), summed each clock; the run's maximum
static std::vector<const uint32_t*> rel_ptr;
static uint64_t rel_max = 0;
static uint64_t released_total() {
#ifdef TB_PROBE_RELEASED
    if (rel_ptr.empty()) {
        for (auto& kv : *Verilated::threadContextp()->scopeNameMap()) {
            const VerilatedVar* v = kv.second->varFind("released");
            if (v) rel_ptr.push_back(static_cast<const uint32_t*>(v->datap()));
        }
        if (rel_ptr.size() != size_t(N)) { printf("PROBE: found %zu `released` counters, expected %d\n", rel_ptr.size(), N); exit(2); }
    }
    uint64_t s = 0; for (const uint32_t* p : rel_ptr) s += *p;
    return s;
#else
    return 0;
#endif
}

static void step() {
    // ---------------- inputs for this clock ----------------
    t->tok_we = 0;
    if (early_pulse) { t->tok_we = 1; t->tok_id = ids[0]; early_pulse = false; }
    else if (feeding && t->sched_done && bit(t->run_enable, R) && tok_fed == tok_out && tok_fed < TOKENS) {
        t->tok_we = 1; t->tok_id = ids[size_t(tok_fed)]; tok_fed++; tok_clk0 = clk; tok_link_clocks = 0; tok_colls = 0;
        printf("clk %llu token %d fed (id %u)\n", (unsigned long long)clk, tok_fed - 1, ids[size_t(tok_fed - 1)]);
    }
    // memory read ports: sealed weight pages, raw K/V beats
    for (int l = 0; l < N; l++) {
        bool v = false;
        if (RATE > 0) credit[size_t(l)] = std::min(credit[size_t(l)] + RATE, 2.0);
        if (!q[size_t(l)].empty() && q[size_t(l)].front().ready <= clk && (RATE <= 0 || credit[size_t(l)] >= 1.0)) {
            if (RATE > 0) credit[size_t(l)] -= 1.0;
            Req r = q[size_t(l)].front(); q[size_t(l)].pop_front(); v = true;
            uint32_t m = 1u << (l % 32);
            t->rsp_tag[l / 32] = (t->rsp_tag[l / 32] & ~m) | (r.tag ? m : 0);
            if (r.tag) {
                uint32_t first = uint32_t(r.addr >> 2); int n = int(r.addr & 3) + 1;
                for (int j = 0; j < 16; j++) t->rsp_data[16 * l + j] = 0;
                for (int p = 0; p < n; p++) put_be(t->rsp_data, 16 * l + 4 * p, page_of(l, first + uint32_t(p)).tag, 16);
                tags_in++;
            } else if (r.addr >= KV_LO && r.addr < KV_HI) {
                auto it = kvmem.find((uint64_t(l) << 32) | r.addr);
                if (it == kvmem.end()) memset(&t->rsp_data[16 * l], 0, 64); else memcpy(&t->rsp_data[16 * l], it->second.data(), 64);
                kv_beats_in++;
            } else {
                if (!region_of(r.addr)) miss_reads++;
                memcpy(&t->rsp_data[16 * l], page_of(l, uint32_t(r.addr / PAGE)).ct + 64 * (r.addr % PAGE), 64);
                beats_in++;
            }
        }
        uint32_t m = 1u << (l % 32);
        t->rsp_valid[l / 32] = v ? (t->rsp_valid[l / 32] | m) : (t->rsp_valid[l / 32] & ~m);
    }
    t->kv_wr_ack_valid = acks_due > 0;
    // stubs: the next collective, once the last one has been finished and compared
    if (pending && !sc_active) {
        sc = dc; pending = false; sc_active = true; go_mask = STUBS; done_mask = 0;
        t->st_layer = uint8_t(sc.layer); t->st_stage = uint8_t(sc.stage); t->st_words = uint8_t(sc.words); t->st_position = uint16_t(sc.lpos);
        t->st_generation = sc.lgen;
        stub_hold += clk - (sc.t_req + 1);
    }
    t->st_go = go_mask;
    if (scanning) { t->st_rd_origin = uint8_t(R); t->st_rd_idx = uint8_t(std::min(scan_j, 127)); }
    if (link_tamper && tamper_state == 0 && colls_req >= 2) tamper_state = 1;
    t->flip = tamper_state == 1 ? uint16_t(1u << (2 * R)) : uint16_t(0); t->flip_bit = 0;
    t->clk = 0; t->eval();
    // stub payload: the word each stub's sequencer names, in the same clock
    for (int r = 0; r < 8; r++) {
        if (r == R) continue;
        int idx = int((t->st_ld_idx >> (7 * r)) & 0x7f);
        memcpy(&t->st_ld_data[8 * r], gold_word(sc.layer, sc.stage, sc.pos, r, idx, sc.words), 32);
    }
    t->eval();
    // ---------------- what this clock shows (before the edge) ----------------
    uint8_t taken = t->st_taken & go_mask, sdone = t->st_done;
    bool oreq = t->obs_req, odone = t->obs_done;
    int o_layer = t->obs_layer, o_stage = t->obs_stage, o_words = t->obs_words, o_pos = int(t->obs_position);
    uint32_t o_lgen = t->obs_link_generation; int o_lpos = t->obs_link_position;
    bool any_req = false;
    for (int w = 0; w < 4; w++) any_req |= t->req_valid[w] != 0;
    if (pin_check && t->rst_n) {
        uint64_t s = clk - rst_clk, PR = t->pin_run_at_o, PE = t->pin_erase_at_o;
        if (t->real_pin_run && !pin_run_seen) {
            pin_run_seen = true; pin_run_clk = clk;
            if (s < PR + 2) pin_err("P1: the run_enable pin rose before PIN_RUN_AT + 2");
            else if (s > PR + 32) pin_err("P1: the run_enable pin rose later than PIN_RUN_AT + 32");
        }
        if (!t->real_pin_wipe && !pin_wipe_fell) {
            pin_wipe_fell = true; pin_wipe_clk = clk;
            if (s < PE + 2) pin_err("P2: the zeroize pin fell before PIN_ERASE_AT + 2");
        }
        if (t->real_pin_fault && !pin_fault_seen) {
            pin_fault_seen = true; pin_fault_clk = clk;
            if (!link_tamper) pin_err("P3: the fault_out pin rose in a run with no fault");
        }
    }
    if (any_req) {
        if (!bit(t->run_enable, R)) { i2_bad++; err("memory request while the real die's run_enable is low"); }
        for (int l = 0; l < N; l++) if (wbit(&t->req_valid[0], l))
            q[size_t(l)].push_back(Req{wbit(&t->req_tag[0], l) != 0, t->req_addr[l], clk + uint64_t(LAT)});
    }
    bool wr = t->kv_wr_valid && t->kv_wr_ready, wr_last = t->kv_wr_last;
    if (tamper_state == 1 && ((t->rx_fire >> (2 * R)) & 1)) {
        tamper_state = 2;
        printf("clk %llu link_tamper: bit 0 of the flit the real die takes on receive lane 0 inverted (collective %llu asked)\n",
               (unsigned long long)clk, (unsigned long long)colls_req);
    }
    Row row{clk, int(bit(t->run_enable, R)), 0, int(wr)};
    for (int l = 0; l < N; l++) row.nreq += int(wbit(&t->req_valid[0], l));
    uint64_t wr_addr = t->kv_wr_addr; int wr_lane = t->kv_wr_lane;
    std::vector<uint8_t> wr_data;
    if (wr) { wr_data.resize(64); memcpy(wr_data.data(), &t->kv_wr_data[0], 64); }
    bool ack_taken = t->kv_wr_ack_valid && t->kv_wr_ack_ready;
    bool tokv = t->token_valid && t->token_ready; uint32_t tokval = t->token_out;
    bool ddone = t->desc_done; uint32_t didx = t->done_idx; int drole = t->done_role;
    int pcv = t->vec_pc, lyv = t->vec_layer;
    bool link_moves = t->rx_fire != 0;
    uint8_t bad_dies = feeding ? uint8_t(t->fault | t->revoked | t->die_error | t->st_seq_fault | uint8_t(~t->run_enable)) : uint8_t(0);
    t->clk = 1; t->eval();
    // ---------------- after the edge ----------------
    if (wr) {
        kv_writes++;
        if (wr_addr < KV_LO || wr_addr >= KV_HI || region_of(wr_addr)) {
            kv_bad++; err("K/V write outside the fence");
            printf("  lane %d addr %llu\n", wr_lane, (unsigned long long)wr_addr);
        } else kvmem[(uint64_t(wr_lane) << 32) | wr_addr] = wr_data;
        if (wr_last) { acks_due++; kv_records++; }
    }
    if (ack_taken) acks_due--;
    // the real die asked for a collective
    if (oreq) {
        if (pending) err("the real die asked for a collective before the stubs were given the last one");
        dc = Coll{o_layer, o_stage, o_words, o_pos, clk, false, o_lgen, o_lpos};
        colls_req++; pending = true; last_progress = clk;
        auto it = grec.find(gkey(o_layer, o_stage, o_pos, R));
        dc.gold = it != grec.end() && int(it->second.count) == o_words;
        if (!dc.gold) {
            c1_bad++; err("C1 the real die's collective is not in the golden stream for die R (or has another length)");
            printf("  token %d layer %d stage %d words %d\n", o_pos, o_layer, o_stage, o_words);
        }
        size_t& k = next_in_order[o_pos];
        const std::vector<Sched>& ord = order[o_pos];
        if (k >= ord.size() || ord[k].layer != o_layer || ord[k].stage != o_stage) {
            order_diff++;
            if (order_diff < 10) {
                printf("clk %llu ORDER: token %d collective %zu is (layer %d, stage %d); the stream's order has ", (unsigned long long)clk, o_pos, k, o_layer, o_stage);
                if (k < ord.size()) printf("(layer %d, stage %d)\n", ord[k].layer, ord[k].stage); else printf("no more\n");
            }
        }
        k++;
        if (VERB) printf("clk %llu collective %llu: token %d layer %d stage %d words %d (link generation 0x%x, link position %d)\n",
                         (unsigned long long)clk, (unsigned long long)colls_req, o_pos, o_layer, o_stage, o_words, o_lgen, o_lpos);
    }
    if (odone) {
        uint64_t d = clk - dc.t_req;
        Stat& s = by_words[dc.words]; s.n++; s.sum += d; s.mn = std::min(s.mn, d); s.mx = std::max(s.mx, d);
        tok_link_clocks += d; tok_colls++; colls_done++; last_progress = clk;
        if (VERB) printf("clk %llu   done on the real die after %llu clocks\n", (unsigned long long)clk, (unsigned long long)d);
    }
    // stubs
    if (taken) { go_mask &= uint8_t(~taken); if (!go_mask) stub_join_max = std::max(stub_join_max, clk - sc.t_req); }
    if (sc_active && !scanning) {
        done_mask |= sdone & STUBS;
        if (done_mask == STUBS && go_mask == 0) { scanning = true; scan_j = 0; }
    } else if (scanning) {
        // the address of scan step j was shown before this edge; the data of step j - 1 is in the read registers now
        int half = (sc.words + 1) / 2;
        if (scan_j >= 1) {
            int i = scan_j - 1;
            for (int r = 0; r < 8; r++) {
                if (r == R) continue;
                if (int((t->st_rd_half >> (7 * r)) & 0x7f) != half) err("stub rd_half");
                for (int part = 0; part < 2; part++) {
                    int w = part ? i + half : i;
                    if (part && w >= sc.words) {      // past the count: must read zero
                        for (int j = 0; j < 8; j++) if (t->st_rd_data_b[8 * r + j]) { err("stub reads a non-zero word past the count"); break; }
                        continue;
                    }
                    const uint32_t* got = part ? &t->st_rd_data_b[8 * r] : &t->st_rd_data[8 * r];
                    const uint8_t* want = gold_word(sc.layer, sc.stage, sc.pos, R, w, sc.words);
                    words_checked++;
                    if (sc.gold && memcmp(got, want, 32)) {
                        c3_bad_words++;
                        if (!first_mismatch_printed) {
                            first_mismatch_printed = true; errors++;
                            const uint32_t* e = reinterpret_cast<const uint32_t*>(want);
                            printf("clk %llu MISMATCH token %d layer %d stage %d word %d (as stub %d received it from origin R)\n  rtl  ",
                                   (unsigned long long)clk, sc.pos, sc.layer, sc.stage, w, r);
                            for (int j = 7; j >= 0; j--) printf("%08x", got[j]);
                            printf("\n  gold ");
                            for (int j = 7; j >= 0; j--) printf("%08x", e[j]);
                            printf("\n");
                        }
                    }
                }
            }
        }
        if (scan_j == half) {
            static uint64_t bad_before = 0;
            if (c3_bad_words != bad_before) {
                c3_bad_colls++;
                printf("clk %llu collective token %d layer %d stage %d: %llu of %d x 7 received words differ from the golden stream\n", (unsigned long long)clk,
                       sc.pos, sc.layer, sc.stage, (unsigned long long)(c3_bad_words - bad_before), sc.words);
                bad_before = c3_bad_words;
            } else if (VERB) printf("clk %llu   origin %d equals the golden stream on all seven stubs (%d words)\n", (unsigned long long)clk, R, sc.words);
            scanning = false; sc_active = false; colls_checked++;
        } else scan_j++;
    }
    if (tokv) {
        auto it = vrec.find("token 2 " + std::to_string(tok_out) + " -1");
        if (it == vrec.end()) for (auto& kv : vrec) if (kv.first.rfind("token ", 0) == 0 && kv.first.find(" " + std::to_string(tok_out) + " -1") != std::string::npos) { it = vrec.find(kv.first); break; }
        int32_t gold = -1;
        if (it != vrec.end()) memcpy(&gold, sbin + it->second.off, 4);
        bool ok = int32_t(tokval) == gold;
        if (!ok) errors++;
        printf("clk %llu TOKEN %d: die gives %u, golden stream %d %s; %llu clocks for the step, %llu of them inside %llu collectives\n",
               (unsigned long long)clk, tok_out, tokval, gold, ok ? "OK" : "MISMATCH", (unsigned long long)(clk - tok_clk0),
               (unsigned long long)tok_link_clocks, (unsigned long long)tok_colls);
        tok_out++; last_progress = clk;
    }
    if (ddone) {
        descs_done++; last_progress = clk;
        if (descs_done <= 4 || VERB > 1) printf("clk %llu region %u finished (role %d)\n", (unsigned long long)clk, didx, drole);
    }
    if (pcv != last_pc || lyv != last_layer) {
        if (VERB > 1) printf("clk %llu vec layer %d pc %d\n", (unsigned long long)clk, lyv, pcv);
        last_pc = pcv; last_layer = lyv; last_progress = clk;
    }
    if (link_moves) last_progress = clk;
    if (stop_fault && AFTER && clk <= fault_clk + AFTER)
        printf("  after-fault clk %llu (+%llu): run_enable %d, lanes requesting %d, K/V write beat %d\n", (unsigned long long)clk,
               (unsigned long long)(clk - fault_clk), row.re, row.nreq, row.wr);
    if (bad_dies && !stop_fault) {
        stop_fault = true; errors++; fault_clk = clk; i2_before_fault = i2_bad;
        if (AFTER) {
            printf("  after-fault clk %llu (-1): run_enable %d, lanes requesting %d, K/V write beat %d\n", (unsigned long long)prev_row.clk,
                   prev_row.re, prev_row.nreq, prev_row.wr);
            printf("  after-fault clk %llu (+0): run_enable %d, lanes requesting %d, K/V write beat %d\n", (unsigned long long)clk,
                   row.re, row.nreq, row.wr);
        }
        int lf = 0, of = 0, rf = 0;
        for (int l = 0; l < N; l++) { lf += int(wbit(&t->lane_faults[0], l)); of += int(wbit(&t->open_faults[0], l)); rf += int(wbit(&t->lane_fault_rx[0], l)); }
#ifdef TB_PROBE_RELEASED
        printf("clk %llu PROBE: beats released to the MACs, all lanes, this clock %llu, most in any clock so far %llu\n",
               (unsigned long long)clk, (unsigned long long)released_total(), (unsigned long long)rel_max);
#endif
        printf("clk %llu FAULT: fault 0x%02x revoked 0x%02x die_error 0x%02x run_enable 0x%02x linked 0x%02x stub sequencer faults 0x%02x\n"
               "  real die: kv_fault %d attn_err %d num_err %d core_fault %d link_fault %d; lanes with fault %d, opener fault %d, receive fault %d; vec layer %d pc %d\n",
               (unsigned long long)clk, t->fault, t->revoked, t->die_error, t->run_enable, t->linked, t->st_seq_fault,
               int(t->kv_fault), int(t->attn_err), int(t->num_err), int(t->core_fault), int(t->link_fault), lf, of, rf, lyv, pcv);
        printf("  the page check prot_status 0x%04x: layout_bad %d layout_ok %d hide_fault %d hide_cause 0x%02x root_table_ok %d root_fault %d root_cause 0x%02x\n",
               unsigned(t->prot_status), int(t->prot_status >> 15) & 1, int(t->prot_status >> 14) & 1, int(t->prot_status >> 13) & 1,
               unsigned(t->prot_status >> 8) & 31, int(t->prot_status >> 7) & 1, int(t->prot_status >> 6) & 1, unsigned(t->prot_status) & 63);
    }
    prev_row = row;
#ifdef TB_PROBE_RELEASED
    { uint64_t rt = released_total(); if (rt > rel_max) rel_max = rt; }
#endif
    clk++;
}
static void run(long n) { for (long i = 0; i < n; i++) step(); }
template <class F> static bool wait_until(F f, long limit) {
    for (long i = 0; i < limit; i++) { t->clk = 0; t->eval(); if (f()) return true; step(); }
    t->clk = 0; t->eval(); return f();
}

// ---------------- bring-up ----------------
static std::vector<std::vector<uint32_t>> roots;
static std::vector<std::vector<uint32_t>> real_roots;       // empty = the real die takes the test table too
#ifndef REAL_RPB
#define REAL_RPB 4
#endif
static bool bringup() {
    auto t0 = std::chrono::steady_clock::now();
    t->erase_done_in = 0; t->emu_salt = 0x3000;
    if (!wait_until([] { return t->zeroize == 0; }, 80000)) { err("zeroize never ended"); return false; }
    printf("  zeroize ended at clock %llu\n", (unsigned long long)clk);
    run(200);                                             // the stubs' sweeps (modelled)
    t->erase_done_in = 0xFFFF;
    if (!wait_until([] { return bit(t->erased, R) && bit(t->erased_b, R); }, 40000)) { err("the real die's erase lines never rose"); return false; }
    if (early_token) {                                    // the board writes token 0 now, while run_enable is low
        if (bit(t->run_enable, R)) { err("run_enable is already high before admission"); return false; }
        if (!wait_until([] { return t->sched_done != 0; }, 40000)) { err("the schedule ROM never loaded"); return false; }
        early_pulse = true; step(); tok_fed = 1;
        printf("  early_token: token 0 (id %u) written at clock %llu with run_enable 0x%02x\n", ids[0], (unsigned long long)clk, t->run_enable);
    }
    int idx[8] = {0};
    // hashing a 64-layer root table takes 2.6 million clocks; a build with a later start deadline waits as long as it
    const long adm_limit = std::max(2000000L, long(t->pin_run_at_o));
    for (long i = 0; i < adm_limit; i++) {
        t->adm_data_valid = 0; t->adm_data_last = 0;
        for (int r = 0; r < 8; r++) {
            const auto& rt = (r == R && !real_roots.empty()) ? real_roots : roots;      // per die
            int half = (r == R && !real_roots.empty()) ? REAL_RPB / 2 : 2;
            if (idx[r] >= int(rt.size())) continue;
            t->adm_data_valid |= uint8_t(1u << r);
            if (idx[r] % half == half - 1) t->adm_data_last |= uint8_t(1u << r);
            for (int j = 0; j < 16; j++) t->adm_data[16 * r + j] = rt[size_t(idx[r])][size_t(j)];
        }
        t->clk = 0; t->eval();
        if (uint8_t(t->admitted | t->revoked) == 0xFF) break;
        uint8_t take = t->adm_data_valid & t->adm_data_ready;
        step();
        for (int r = 0; r < 8; r++) if (bit(take, r)) idx[r]++;
    }
    t->adm_data_valid = 0; t->clk = 0; t->eval();
    printf("  admission: admitted 0x%02x adm_error 0x%02x revoked 0x%02x (clock %llu)\n", t->admitted, t->adm_error, t->revoked, (unsigned long long)clk);
    if (t->admitted != 0xFF) { err("admission did not complete on all eight dies"); return false; }
    if (!wait_until([] { return t->wkey_ready == 0xFF; }, 20000)) { err("weight key gate never ready"); return false; }   // after admit_digest
    t->wkey_valid = 0xFF; step(); t->wkey_valid = 0;
    if (!wait_until([] { return t->keyed == 0xFF; }, 20000)) { printf("  keyed 0x%02x\n", t->keyed); err("the weight key was not taken on all eight dies"); return false; }
    printf("  keyed 0x%02x (clock %llu)\n", t->keyed, (unsigned long long)clk);
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;
    uint64_t l0 = clk;
    bool all = wait_until([] { return t->linked == 0xFF || t->revoked != 0; }, 3000000) && t->linked == 0xFF;
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("  link: linked 0x%02x after %llu clocks; run_enable 0x%02x; bring-up took %llu clocks, %.0f s (%.0f clocks/s)\n", t->linked,
           (unsigned long long)(clk - l0), t->run_enable, (unsigned long long)clk, secs, double(clk) / secs);
    if (!all) { err("not all eight dies linked"); return false; }
    run(4);
    if (t->run_enable != 0xFF) { err("run_enable not high on all eight dies after bring-up"); return false; }
    return true;
}

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    Verilated::commandArgs(argc, argv);
    if (argc < 6) {
        fprintf(stderr, "usage: %s IMAGE STREAM_DIR IDS KV_LO KV_HI [--scenario clean|early_token|link_tamper] [--rank R] [--tokens N] [--stop-after C] [--lat L] [--maxclk M] "
                        "[--generation G] [--save FILE] [--restore FILE] [--verbose V] [--after-fault N] [--pin-stop 1]\n", argv[0]);
        return 2;
    }
    std::string image = argv[1], sdir = argv[2], idsf = argv[3], SC = "clean", save_file, restore_file, sealed_dir, salt_hex = SALT_HEX;
    KV_LO = strtoull(argv[4], nullptr, 0); KV_HI = strtoull(argv[5], nullptr, 0);
    uint64_t MAXCLK = 40000000ull, STOP_AFTER = 0; uint32_t GEN = 1;
    for (int i = 6; i + 1 < argc; i += 2) {
        std::string k = argv[i];
        if (k == "--tokens") TOKENS = atoi(argv[i + 1]);
        else if (k == "--maxclk") MAXCLK = strtoull(argv[i + 1], nullptr, 0);
        else if (k == "--lat") LAT = atoi(argv[i + 1]);
        else if (k == "--rate") RATE = atof(argv[i + 1]);
        else if (k == "--verbose") VERB = atoi(argv[i + 1]);
        else if (k == "--scenario") SC = argv[i + 1];
        else if (k == "--rank") R = atoi(argv[i + 1]);
        else if (k == "--stop-after") STOP_AFTER = strtoull(argv[i + 1], nullptr, 0);
        else if (k == "--generation") GEN = uint32_t(strtoul(argv[i + 1], nullptr, 0));
        else if (k == "--save") save_file = argv[i + 1];
        else if (k == "--restore") restore_file = argv[i + 1];
        else if (k == "--after-fault") AFTER = strtoull(argv[i + 1], nullptr, 0);
        else if (k == "--sealed") sealed_dir = argv[i + 1];
        else if (k == "--salt") salt_hex = argv[i + 1];
        else if (k == "--pin-stop") pin_stop = atoi(argv[i + 1]) != 0;
        else { fprintf(stderr, "unknown option %s\n", k.c_str()); return 2; }
    }
    if (SC != "clean" && SC != "early_token" && SC != "link_tamper") { fprintf(stderr, "unknown scenario %s (clean, early_token, link_tamper)\n", SC.c_str()); return 2; }
    // Check the command-line fence against the same bytes as the schedule.
    uint64_t bound_lo, bound_hi;
    if (!(std::ifstream("fence.txt") >> bound_lo >> bound_hi) || KV_LO != bound_lo || KV_HI != bound_hi) {
        fprintf(stderr, "Unexpected Ergo K/V fence\n");
        return 2;
    }
    if (!verify_ergo_input(R, image, image + ".idx")) {
        fprintf(stderr, "Ergo identity mismatch for rank %d\n", R);
        return 2;
    }
    early_token = SC == "early_token"; link_tamper = SC == "link_tamper"; STUBS = uint8_t(0xFF & ~(1u << R));
#ifndef TB_SAVABLE
    if (!save_file.empty() || !restore_file.empty()) { fprintf(stderr, "--save / --restore need a build with SAVABLE=1\n"); return 2; }
#endif
    size_t len;
    img = map_file(image, len);
    {
        std::ifstream f(image + ".idx"); std::string line;
        while (std::getline(f, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream s(line); int role, layer, expert; std::string name; Region r;
            s >> role >> name >> layer >> expert >> r.base >> r.n >> r.off; r.name = name; regs.push_back(r);
        }
    }
    for (const Region& r : regs) if (r.base % PAGE) { fprintf(stderr, "region %s base %llu is not on a page boundary\n", r.name.c_str(), (unsigned long long)r.base); return 2; }
    sbin = map_file(sdir + "/die_stream.bin", len);
    {
        std::ifstream f(sdir + "/die_stream.idx"); std::string line;
        while (std::getline(f, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream s(line); std::string kind, name, dt; int L, st, tk, d; GRec g;
            s >> kind >> name >> L >> st >> tk >> d >> dt >> g.count >> g.off;
            if (kind == "G") { grec[gkey(L, st, tk, d)] = g; if (d == R) order[tk].push_back(Sched{L, st, int(g.count)}); }
            else vrec[name + " " + std::to_string(L) + " " + std::to_string(tk) + " " + std::to_string(d)] = g;
        }
    }
    { std::ifstream f(idsf); uint32_t v; while (f >> v) ids.push_back(v); }
    if (int(ids.size()) < TOKENS) { fprintf(stderr, "ids: %zu < %d\n", ids.size(), TOKENS); return 2; }
    {
        std::ifstream f("src/test-roots.hex"); std::string line;
        while (std::getline(f, line)) {
            if (line.size() < 128) continue;
            std::vector<uint32_t> b(16);
            for (int j = 0; j < 16; j++) b[size_t(15 - j)] = uint32_t(std::stoul(line.substr(size_t(8 * j), 8), nullptr, 16));
            roots.push_back(b);
        }
        if (roots.size() != 4) { fprintf(stderr, "need src/test-roots.hex (run from the build folder)\n"); return 2; }
    }
#ifdef REAL_ROOTS_FILE
    {   // the real die's root blocks, derived from the image by seal_image.py / page_roots.py
        std::ifstream f(REAL_ROOTS_FILE); std::string line;
        while (std::getline(f, line)) {
            if (line.size() < 128) continue;
            std::vector<uint32_t> b(16);
            for (int j = 0; j < 16; j++) b[size_t(15 - j)] = uint32_t(std::stoul(line.substr(size_t(8 * j), 8), nullptr, 16));
            real_roots.push_back(b);
        }
        if (real_roots.empty()) { fprintf(stderr, "need %s (run from the build folder)\n", REAL_ROOTS_FILE); return 2; }
        printf("real die's root table: %zu beats from %s, %d roots per block\n", real_roots.size(), REAL_ROOTS_FILE, REAL_RPB);
    }
#endif
    for (int i = 0; i < 32; i++) WKEY[i] = uint8_t(0xa0 + i);
    hex_bytes(LANE_KEY_HEX, KEY, 32);
    if (!memcmp(KEY, WKEY, 32)) { fprintf(stderr, "LANE_KEY_HEX is the master key\n"); return 2; }
    hex_bytes(MODEL_HEX, MODEL_ID, 32); hex_bytes(LAYOUT_HEX, LAYOUT_ID, 32);
    if (salt_hex.size() != 64) { fprintf(stderr, "--salt needs 64 hex digits\n"); return 2; }
    hex_bytes(salt_hex.c_str(), SALT, 32);
    if (!sealed_dir.empty()) {
        std::string f = sealed_dir + "/die" + std::to_string(R) + ".sealed";
        simg = map_file(f, simg_len);
        std::ifstream g(f + ".idx"); std::string line;
        while (std::getline(g, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream ss(line); SealReg r; ss >> r.base >> r.npages >> r.first; sregs.push_back(r);
        }
        printf("sealed image %s: %zu regions, %zu bytes (pages served from it, compared with this bench's seal)\n", f.c_str(), sregs.size(), simg_len);
    }
    printf("weight key: master (wkey) a0..bf; salt offered (wkey_salt) %s%s; lane key the bench seals with (derived, KDF, salt %s) %s\n",
           salt_hex.c_str(), salt_hex == SALT_HEX ? "" : " (NOT the sealing salt: wrong-salt tamper)", SALT_HEX, LANE_KEY_HEX);
    ectx = EVP_CIPHER_CTX_new();
    printf("scenario %s; real die at rank %d; image %s: %zu regions; stream: %zu collectives (%zu per token for die %d); tokens %d; KV [%llu, %llu); generation %u\n",
           SC.c_str(), R, image.c_str(), regs.size(), grec.size(), order[0].size(), R, TOKENS, (unsigned long long)KV_LO, (unsigned long long)KV_HI, GEN);

    t = new Vdie_top_ring3;
    t->eval();
    if (int(t->real_rank) != R) { fprintf(stderr, "the build's real die is at rank %d, --rank says %d\n", int(t->real_rank), R); return 2; }
    for (int w = 0; w < 8; w++) {
        uint32_t v = 0; for (int j = 0; j < 4; j++) v |= uint32_t(WKEY[31 - (4 * w + j)]) << (8 * j);
        t->wkey[w] = v; t->kv_emulation_seed[w] = 0x488c0de0u + uint32_t(w);
        v = 0; for (int j = 0; j < 4; j++) v |= uint32_t(SALT[31 - (4 * w + j)]) << (8 * j);
        t->wkey_salt[w] = v;
    }
    t->rst_n = 0; t->live = 0xFF; t->erase_done_in = 0; t->adm_data_valid = 0; t->adm_data_last = 0; t->wkey_valid = 0;
    t->link_bind_valid = 0; t->emu_salt = 0x3000; t->ses_generation = GEN; t->go = 1; t->tok_we = 0; t->tok_id = 0; t->token_ready = 1;
    t->kv_wr_ready = 1; t->kv_wr_ack_valid = 0; t->kv_wr_ack_error = 0; t->st_go = 0; t->st_use_tb = 0xFF; t->st_layer = 0; t->st_stage = 0;
    t->st_words = 0; t->st_position = 0; t->st_generation = 0; t->st_rd_origin = 0; t->st_rd_idx = 0; t->flip = 0; t->flip_bit = 0;
    auto t0 = std::chrono::steady_clock::now();
    bool up = false;
    if (!restore_file.empty()) {
#ifdef TB_SAVABLE
        VerilatedRestore is; is.open(restore_file.c_str());
        if (!is.isOpen()) { fprintf(stderr, "cannot open %s\n", restore_file.c_str()); return 2; }
        // Check fixed-size fixture identifiers before loading any previous model state.
        for (const auto* id : {ergo_identity::model_sha256, ergo_identity::layout_sha256}) {
            for (int i = 0; i < 64; ++i) {
                uint8_t byte = 0;
                is >> byte;
                if (byte != uint8_t(id[i])) {
                    fprintf(stderr, "Checkpoint has a different Ergo fixture identity\n");
                    return 2;
                }
            }
        }
        is >> *t; is.close();
        t->ses_generation = GEN;
        t->eval();
        up = t->linked == 0xFF && t->run_enable == 0xFF;
        printf("restored the model from %s: linked 0x%02x run_enable 0x%02x (clock counts below start at 0 here)\n", restore_file.c_str(), t->linked, t->run_enable);
#endif
    } else {
        run(5); t->rst_n = 1; rst_clk = clk; pin_check = true;
        printf("bring-up\n");
        up = bringup();
#ifdef TB_SAVABLE
        if (up && !save_file.empty()) {
            VerilatedSave os; os.open(save_file.c_str());
            if (!os.isOpen()) { fprintf(stderr, "Cannot save checkpoint\n"); return 2; }
            for (const auto* id : {ergo_identity::model_sha256, ergo_identity::layout_sha256})
                for (int i = 0; i < 64; ++i) os << uint8_t(id[i]);
            os << *t; os.close();
            printf("  checkpoint written to %s\n", save_file.c_str());
        }
#endif
    }
    uint64_t clk_up = clk;
    if (up) {
        feeding = true; last_progress = clk; if (early_token) tok_clk0 = clk;
        while (tok_out < TOKENS && clk - clk_up < MAXCLK && !(stop_fault && clk > fault_clk + AFTER)) {
            step();
            if (STOP_AFTER && colls_checked >= STOP_AFTER) break;
            if (clk - last_progress > 400000) {
                printf("clk %llu NO PROGRESS for 400000 clocks: vec layer %d pc %d, starved %d, collective pending %d, stubs to take 0x%02x, stubs done 0x%02x\n",
                       (unsigned long long)clk, int(t->vec_layer), int(t->vec_pc), int(t->starved), int(pending), go_mask, done_mask);
                errors++; break;
            }
        }
        // the stubs' comparison of the last collective (the token can leave before it has ended)
        for (int i = 0; i < 400 && (sc_active || pending) && !stop_fault; i++) step();
    }
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("tokens out %d of %d; clocks %llu (%llu after bring-up); regions finished %llu\n", tok_out, TOKENS, (unsigned long long)clk,
           (unsigned long long)(clk - clk_up), (unsigned long long)descs_done);
    printf("collectives: asked %llu, finished on the real die %llu, compared on the stubs %llu; not in the stream %llu; order differences %llu; "
           "received words compared %llu, differing %llu (in %llu collectives)\n",
           (unsigned long long)colls_req, (unsigned long long)colls_done, (unsigned long long)colls_checked, (unsigned long long)c1_bad,
           (unsigned long long)order_diff, (unsigned long long)words_checked, (unsigned long long)c3_bad_words, (unsigned long long)c3_bad_colls);
    printf("clocks per collective on the real die (request accepted to done), by words per die:\n");
    for (auto& kv : by_words) printf("  %3d words: %llu collectives, %llu to %llu clocks, mean %.0f\n", kv.first, (unsigned long long)kv.second.n,
                                     (unsigned long long)kv.second.mn, (unsigned long long)kv.second.mx, double(kv.second.sum) / double(kv.second.n));
    printf("stubs: asked at most %llu clocks after the real die; %llu clocks in all held back by the comparison of the collective before\n",
           (unsigned long long)stub_join_max, (unsigned long long)stub_hold);
    printf("memory: weight beats %llu, tag beats %llu, K/V beats read %llu, pages sealed %llu, reads outside every region %llu; "
           "K/V writes %llu beats, %llu records, outside the fence %llu; requests without run_enable %llu\n",
           (unsigned long long)beats_in, (unsigned long long)tags_in, (unsigned long long)kv_beats_in, (unsigned long long)pages_sealed,
           (unsigned long long)miss_reads, (unsigned long long)kv_writes, (unsigned long long)kv_records, (unsigned long long)kv_bad, (unsigned long long)i2_bad);
    if (stop_fault) printf("requests without run_enable: %llu before the fault clock, %llu from it on (%llu clocks followed)\n",
                           (unsigned long long)i2_before_fault, (unsigned long long)(i2_bad - i2_before_fault), (unsigned long long)AFTER);
    if (simg) printf("sealed image (--sealed): pages served %llu, differing from this bench's seal under the derived key %llu, "
                     "not in the sealed image %llu\n", (unsigned long long)seal_served, (unsigned long long)seal_diff, (unsigned long long)seal_missing);
#ifdef TB_PROBE_RELEASED
    printf("PROBE: beats released to the MACs, all lanes: %llu at the end, at most %llu in any clock\n",
           (unsigned long long)released_total(), (unsigned long long)rel_max);
#endif
    printf("simulation: %.0f s, %.1f clocks/s\n", secs, double(clk) / secs);
    if (pin_check) {
        uint64_t PR = t->pin_run_at_o, PE = t->pin_erase_at_o;
        printf("pins (P1-P3; PIN_ERASE_AT %llu, PIN_RUN_AT %llu, reset released at clock %llu): run_enable rose %s%llu, zeroize fell %s%llu, "
               "fault_out rose %s%llu; pin errors %llu\n", (unsigned long long)PE, (unsigned long long)PR, (unsigned long long)rst_clk,
               pin_run_seen ? "at clock " : "never; ", (unsigned long long)(pin_run_seen ? pin_run_clk : 0),
               pin_wipe_fell ? "at clock " : "never; ", (unsigned long long)(pin_wipe_fell ? pin_wipe_clk : 0),
               pin_fault_seen ? "at clock " : "never; ", (unsigned long long)(pin_fault_seen ? pin_fault_clk : 0), (unsigned long long)pin_errors);
        if (!link_tamper && clk > rst_clk + PR + 32 && !pin_run_seen) err("P1: the run_enable pin never rose");
        if (clk > rst_clk + PE + 8 && !pin_wipe_fell && !pin_fault_seen) err("P2: the zeroize pin never fell");
    }
    bool reached = STOP_AFTER ? colls_checked >= STOP_AFTER : tok_out == TOKENS;
    bool pass = up && errors == 0 && reached;
    if (order_diff) printf("NOTE: %llu collective(s) came in another order than die 0's records in die_stream.idx (not counted as an error)\n", (unsigned long long)order_diff);
    printf("%s (errors %llu)%s\n", pass ? "PASS" : "FAIL", (unsigned long long)errors,
           STOP_AFTER ? " [stopped after the requested number of collectives: not a whole token]" : "");
    t->final(); delete t;
    return pass ? 0 : 1;
}
