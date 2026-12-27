// TEST ONLY: eight-die page-checking card. See ../README.md for the test conditions.
// Two builds of the same bench:
//   split (default): Vcard_board (the real ergo_card.sv, its dies replaced by sockets) and one compiled model of the real
//     die, Vcb_die, used eight times, one thread each. Die-to-die wires with no register on them (link ready, commit AND)
//     are settled by repeating the low phase until no die's inputs change.
//   -DFLAT: Vcard_board holds the eight real dies.
// Working directory: rankR/ (R = 0..7) with roots.hex, root-block-digests.hex, dieR.sealed(.idx) and the ROM files.
#include "Vcard_board.h"
#ifndef FLAT
#include "Vcb_die.h"
#endif
#include "verilated.h"
#ifdef TB_SAVABLE
#include "verilated_save.h"
#endif
#include "cb_obs.h"
#include "cb_sizes.h"      // N_LANES, KV_LO, KV_HI, SI_BITS, SO_BITS
#include <algorithm>
#include <atomic>
#include <functional>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fcntl.h>
#include <fstream>
#include <immintrin.h>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <thread>
#include <unistd.h>
#include <vector>
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
static const int N = N_LANES, PAGE = 68;
static u64 clk = 0, rst_clk = 0, errors = 0;
static auto T0 = std::chrono::steady_clock::now();
static double secs() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count(); }
#define LOG(...) do { printf("[%9.1f s clk %9llu] ", secs(), (unsigned long long)clk); printf(__VA_ARGS__); printf("\n"); } while (0)
#define ERR(...) do { if (++errors < 60) { printf("ERROR "); LOG(__VA_ARGS__); } } while (0)
template <class T> static inline u32* W32(T& x) { return reinterpret_cast<u32*>(&x); }   // few lanes: a 32-bit port, not an array
static double rss_gb() { std::ifstream f("/proc/self/status"); std::string s; while (std::getline(f, s)) if (s.rfind("VmHWM", 0) == 0) return atof(s.c_str() + 6) / 1048576; return 0; }

static std::unique_ptr<VerilatedContext> bctx; static std::unique_ptr<Vcard_board> b;
static const u32* obs_p[8];
static inline u32 ob(int r, int f) { return obs_p[r][f]; }
#ifndef FLAT
static std::unique_ptr<VerilatedContext> dctx[8]; static std::unique_ptr<Vcb_die> d[8];
static const int SIW = SI_BITS / 32, SOW = SO_BITS / 32;
static std::atomic<u32> go_seq{0}, n_left{0}; static u8 run_mask = 0; static bool quit = false; static std::vector<std::thread> pool;
static u64 passes = 0, die_evals = 0;
static void worker(int r) {
    u32 seen = 0;
    for (;;) {
        u32 s; int spin = 0; while ((s = go_seq.load(std::memory_order_acquire)) == seen) { if (++spin > 200000) std::this_thread::yield(); else _mm_pause(); }
        seen = s; if (quit) return;
        if ((run_mask >> r) & 1) d[r]->eval();
        n_left.fetch_sub(1, std::memory_order_release);
    }
}
static void start(u8 mask) { run_mask = mask; n_left.store(8, std::memory_order_relaxed); go_seq.fetch_add(1, std::memory_order_release); }
static void finish() { while (n_left.load(std::memory_order_acquire)) _mm_pause(); }
static void settle() {
    b->clk = 0;
    for (int k = 0;; k++) {
        for (int r = 0; r < 8; r++) memcpy(&b->so[size_t(SOW * r)], &d[r]->so[0], SOW * 4);
        b->eval();
        u8 m = 0;
        for (int r = 0; r < 8; r++) if (memcmp(&d[r]->si[0], &b->si[size_t(SIW * r)], SIW * 4)) { memcpy(&d[r]->si[0], &b->si[size_t(SIW * r)], SIW * 4); m |= u8(1 << r); }
        if (k == 0) { m = 0xFF; for (int r = 0; r < 8; r++) { d[r]->clk = 0; d[r]->rst_n = b->rst_n; } }
        if (!m) return;
        if (k > 12) { ERR("the board does not settle"); exit(3); }
        passes++; die_evals += u64(__builtin_popcount(m));
        start(m); finish();
    }
}
static void edge() { for (int r = 0; r < 8; r++) d[r]->clk = 1; die_evals += 8; start(0xFF); b->clk = 1; b->eval(); finish(); }
#else
static void settle() { b->clk = 0; b->eval(); }
static void edge() { b->clk = 1; b->eval(); }
#endif

// ---------------- memory: sealed pages and the K/V window of each die ----------------
struct SReg { u32 base, np; u64 first; };
struct Req { bool tag; u32 addr; u64 ready; };
struct Die {
    const u8* img = nullptr; size_t len = 0; std::vector<SReg> regs; std::vector<u8> kv;
    std::vector<std::deque<Req>> q; std::vector<double> credit; std::vector<std::vector<u32>> roots;
    size_t ri = 0; int acks = 0; u64 beats = 0, tags = 0, kvr = 0, kvw = 0;
    const u8* rec(int lane, u32 page) const {
        for (const SReg& g : regs) if (page >= g.base && page < g.base + g.np) {
            u64 o = (g.first + u64(lane) * g.np + page - g.base) * (PAGE * 64 + 16); return o + PAGE * 64 + 16 <= len ? img + o : nullptr; }
        return nullptr;
    }
} D[8];
static const u8* map_file(const std::string& p, size_t& len) {
    int fd = open(p.c_str(), O_RDONLY); struct stat s; if (fd < 0 || fstat(fd, &s)) { fprintf(stderr, "cannot open %s\n", p.c_str()); exit(2); }
    len = size_t(s.st_size); void* m = mmap(nullptr, len, PROT_READ, MAP_PRIVATE, fd, 0); if (m == MAP_FAILED) { perror("mmap"); exit(2); } return (const u8*)m;
}
static int LAT = 20; static double RATE = 1.04; static int RPB = 1024;
static u64 stray = 0, kvbad = 0, unperm = 0;

// ---------------- collectives ----------------
static u64 max_gap = 0, max_wait = 0, max_dgap = 0; static u32 gap_key = 0, wait_key = 0;
struct Coll { u64 a0 = 0, d0 = 0; u32 key; int words; u8 asked = 0, done = 0; std::vector<u8> sent; u64 sm[8][2] = {{0}}, rm[8][8][2] = {{{0}}}; };
static std::vector<Coll> colls; static std::map<u32, size_t> cidx; static std::vector<u32> order[8];
static int cur[8] = {-1, -1, -1, -1, -1, -1, -1, -1}; static u64 treq[8] = {0}; static bool waiting[8] = {false};
static u64 words_ok = 0, words_bad = 0, gold_bad = 0, gold_ok = 0, completed = 0;
struct Rd { bool a, b; u8 o, i, h; int c; }; static Rd q1[8], q2[8];
// golden stream (full setting only)
struct GRec { u64 count, off; }; static std::map<u64, GRec> grec; static std::vector<long> gtok; static const u8* sbin = nullptr;
static u64 gkey(u64 L, u64 st, u64 tk, u64 die) { return L << 40 | st << 32 | tk << 8 | die; }

static u64 H = 0x9e3779b97f4a7c15ull; static FILE* hf = nullptr;
static inline void hash_bytes(const void* p, size_t n) { const u8* c = (const u8*)p; u64 w; while (n >= 8) { memcpy(&w, c, 8); H = (H ^ w) * 0xff51afd7ed558ccdull; H ^= H >> 32; c += 8; n -= 8; } if (n) { w = 0; memcpy(&w, c, n); H = (H ^ w) * 0xff51afd7ed558ccdull; H ^= H >> 32; } }
#define HB(x) hash_bytes(&b->x, sizeof(b->x))

static std::vector<u32> ids; static int fed = 0, out = 0, TOKENS = 2; static bool force = false, forced = false; static std::vector<long> toks;
static u64 first_pin[8], last_pin[8], wipe_fall[8], lost[8], link_clk[8], tok_clk = 0, stop_clk = 0; static bool pin_seen[8], wfell[8], had[8], fpin[8];
static u64 token_events = 0, req_clocks[8] = {0}; static bool uneven = false;
static u8 wkey_pulse = 0, bind_pulse = 0, adm_on = 0; static bool cause_printed[8];
static u32 prot_or[8], open_or[8];              // everything the page check and the openers reported since the key was taken

// The bench acts on what a clock showed before its edge. After the edge the flat model's outputs already show the next clock, the
// split model's do not: so conditions are judged here, after settle(), the same in both.
static std::function<bool()> cond; static bool cond_hit = false; static u8 seen_run = 0, seen_sched = 0;
static void step() {
    // ---- inputs ----
    b->tok_we = 0;
    if (!force && b->rst_n && seen_run == 0xFF && seen_sched == 0xFF && fed == out && fed < TOKENS) {
        b->tok_we = 1; b->tok_id = ids[size_t(fed)]; tok_clk = clk; LOG("token %d fed (id %u)", fed, ids[size_t(fed)]); fed++; }
    if (force && !forced && clk == rst_clk + b->pin_run_at_o + 4096) { b->tok_we = 1; b->tok_id = ids[0]; forced = true; LOG("token written to all dies although run_enable pins are 0x%02x", b->run_enable); }
    b->wkey_valid = wkey_pulse; b->link_bind_valid = bind_pulse; b->adm_data_valid = 0; b->adm_data_last = 0;
    for (int r = 0; r < 8; r++) {
        Die& m = D[r];
        if (((adm_on >> r) & 1) && m.ri < m.roots.size()) {
            b->adm_data_valid |= u8(1 << r); if (int(m.ri % size_t(RPB / 2)) == RPB / 2 - 1) b->adm_data_last |= u8(1 << r);
            memcpy(&b->adm_data[size_t(16 * r)], m.roots[m.ri].data(), 64); }
        for (int l = 0; l < N; l++) {
            const int g = r * N + l; auto& q = m.q[size_t(l)]; double& c = m.credit[size_t(l)]; c = std::min(c + RATE, 2.0); bool v = false;
            if (!q.empty() && q.front().ready <= clk && c >= 1.0) {
                c -= 1.0; Req x = q.front(); q.pop_front(); v = true; u32* o = &b->rsp_data[size_t(16 * g)];
                const u32 bm = 1u << (g % 32);
                if (x.tag) W32(b->rsp_tag)[g / 32] |= bm; else W32(b->rsp_tag)[g / 32] &= ~bm;
                if (x.tag) {
                    memset(o, 0, 64);
                    for (u32 p = 0; p <= (x.addr & 3); p++) { const u8* s = m.rec(l, (x.addr >> 2) + p); if (!s) { stray++; continue; }
                        for (int j = 0; j < 16; j++) o[4 * p + 3 - u32(j / 4)] |= u32(s[PAGE * 64 + j]) << (24 - 8 * (j % 4)); }
                    m.tags++;
                } else if (x.addr >= KV_LO && x.addr < KV_HI) { memcpy(o, &m.kv[(size_t(l) * (KV_HI - KV_LO) + x.addr - KV_LO) * 64], 64); m.kvr++; }
                else { const u8* s = m.rec(l, x.addr / PAGE); if (s) memcpy(o, s + 64 * (x.addr % PAGE), 64); else { memset(o, 0, 64); stray++; ERR("read outside the image: die %d lane %d addr %u", r, l, x.addr); } m.beats++; }
            }
            const u32 bm = 1u << (g % 32); if (v) W32(b->rsp_valid)[g / 32] |= bm; else W32(b->rsp_valid)[g / 32] &= ~bm;
        }
        if (m.acks > 0) b->kv_wr_ack_valid |= u8(1 << r); else b->kv_wr_ack_valid &= u8(~(1 << r));
    }
    settle();
    // ---- what this clock shows ----
    seen_run = b->run_enable; seen_sched = b->sched_done; cond_hit = cond && cond();
    if (hf) {
        HB(run_enable); HB(zeroize); HB(erased); HB(erased_b); HB(fault_out); HB(adm_data_ready); HB(admitted); HB(adm_busy); HB(wkey_ready); HB(keyed);
        HB(link_bind_ready); HB(linked); HB(link_busy); HB(col_prepared); HB(sched_done); HB(token_valid); HB(token_out); HB(req_valid); HB(req_tag); HB(req_addr);
        HB(kv_wr_valid); HB(kv_wr_lane); HB(kv_wr_addr); HB(kv_wr_data); HB(kv_wr_last); HB(kv_wr_ack_ready); HB(desc_done); HB(run_done); HB(starved);
        HB(ctx_full); HB(kv_ctx_full); HB(done_idx); HB(done_role); HB(vec_pc); HB(vec_layer);
        for (int r = 0; r < 8; r++) hash_bytes(obs_p[r], OBS_WORDS * 4);
        if (clk % 256 == 255) fprintf(hf, "%llu %016llx\n", (unsigned long long)clk, (unsigned long long)H);
    }
    u8 adm_take = b->adm_data_valid & b->adm_data_ready, ack_take = b->kv_wr_ack_valid & b->kv_wr_ack_ready, wr = b->kv_wr_valid & b->kv_wr_ready;
    u8 tv = b->token_valid & b->token_ready;
    if (tv) {
        token_events++; bool same = tv == 0xFF; long t[8];
        for (int r = 0; r < 8; r++) { t[r] = long((b->token_out[size_t(18 * r / 32)] >> (18 * r % 32)) | (18 * r % 32 > 14 ? u64(b->token_out[size_t(18 * r / 32 + 1)]) << (32 - 18 * r % 32) : 0)) & 0x3ffff; if (t[r] != t[0]) same = false; }
        LOG("TOKEN %d mask 0x%02x: %ld %ld %ld %ld %ld %ld %ld %ld (%llu clocks for the step)", out, tv, t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], (unsigned long long)(clk - tok_clk));
        if (!same) { uneven = true; ERR("C2 the dies' tokens differ or are not on the same clock"); }
        if (!gtok.empty() && (size_t(out) >= gtok.size() || t[0] != gtok[size_t(out)])) ERR("C2 the token is not the golden token %ld", size_t(out) < gtok.size() ? gtok[size_t(out)] : -1L);
        toks.push_back(t[0]); out++;
    }
    for (int r = 0; r < 8; r++) {
        Die& m = D[r]; const bool run = ob(r, O_run_int) != 0; bool any = false;
        for (int l = 0; l < N; l++) { int g = r * N + l; if ((W32(b->req_valid)[g / 32] >> (g % 32)) & 1) { any = true;
            m.q[size_t(l)].push_back(Req{((W32(b->req_tag)[g / 32] >> (g % 32)) & 1) != 0, b->req_addr[size_t(g)], clk + u64(LAT)}); } }
        if (any) { req_clocks[r]++; if (!run) { unperm++; ERR("C6 die %d asks memory without internal run permission", r); } }
        if ((wr >> r) & 1) {
            u32 a = b->kv_wr_addr[size_t(r)]; int ln = int(u64(b->kv_wr_lane) >> (7 * r)) & 0x7f;
            if (a < KV_LO || a >= KV_HI || ln >= N) { kvbad++; ERR("C6 die %d writes outside the K/V window: lane %d addr %u", r, ln, a); }
            else memcpy(&m.kv[(size_t(ln) * (KV_HI - KV_LO) + a - KV_LO) * 64], &b->kv_wr_data[size_t(16 * r)], 64);
            m.kvw++; }
        // pins
        const u64 s = clk - rst_clk;
        if (b->rst_n) {
            if (((b->run_enable >> r) & 1) && !pin_seen[r]) { pin_seen[r] = true; first_pin[r] = s; }
            if (!((b->zeroize >> r) & 1) && !wfell[r]) { wfell[r] = true; wipe_fall[r] = s; }
            if (((b->fault_out >> r) & 1) && !fpin[r]) { fpin[r] = true; last_pin[r] = clk; LOG("die %d: fault_out pin high", r); }
            if (((b->linked >> r) & 1) && !link_clk[r]) { link_clk[r] = clk; }
            if (run) had[r] = true;
            if (had[r]) { prot_or[r] |= ob(r, O_prot); open_or[r] |= ob(r, O_open_fault); }
            if (had[r] && !run && !lost[r]) { lost[r] = clk; }
            if ((ob(r, O_fault) || (had[r] && !run)) && !cause_printed[r]) { cause_printed[r] = true;
                LOG("die %d STOP: run %d revoked %u die_error %u adm_error %u lane %u opener %u rx %u kv %u attn %u num %u core %u link %u prot 0x%04x (table_ok %u root_fault %u root_cause 0x%02x)%s",
                    r, int(run), ob(r, O_revoked), ob(r, O_die_error), ob(r, O_adm_error), ob(r, O_lane_fault), ob(r, O_open_fault), ob(r, O_rx_fault), ob(r, O_kv_fault), ob(r, O_attn_err),
                    ob(r, O_num_err), ob(r, O_core_fault), ob(r, O_link_fault), ob(r, O_prot), (ob(r, O_prot) >> 7) & 1, (ob(r, O_prot) >> 6) & 1, ob(r, O_prot) & 63,
                    waiting[r] ? (" waiting " + std::to_string(clk - treq[r]) + " clocks for a collective").c_str() : "");
                if (!stop_clk) stop_clk = clk; }
        }
        // collectives
        if (ob(r, O_req)) {
            u32 key = ob(r, O_pos) << 16 | ob(r, O_layer) << 8 | ob(r, O_stage); int w = int(ob(r, O_words));
            auto it = cidx.find(key); if (it == cidx.end()) { it = cidx.emplace(key, colls.size()).first; colls.emplace_back(); colls.back().key = key; colls.back().a0 = clk; colls.back().words = w; colls.back().sent.resize(8 * 128 * 32); }
            Coll& c = colls[it->second]; if (c.words != w) ERR("C3 die %d asks %d words, another die %d (key %06x)", r, w, c.words, key);
            if ((c.asked >> r) & 1) ERR("C3 die %d asks collective %06x twice", r, key);
            c.asked |= u8(1 << r); if (clk - c.a0 > max_gap) { max_gap = clk - c.a0; gap_key = key; } order[r].push_back(key); cur[r] = int(it->second); treq[r] = clk; waiting[r] = true;
        }
        if (ob(r, O_done) && cur[r] >= 0) { Coll& c = colls[size_t(cur[r])]; if (!c.done) c.d0 = clk; c.done |= u8(1 << r); waiting[r] = false; if (clk - treq[r] > max_wait) { max_wait = clk - treq[r]; wait_key = c.key; } if (clk - c.d0 > max_dgap) max_dgap = clk - c.d0; if (c.done == 0xFF) { completed++; LOG("collective %06x complete: asked over %llu clocks", c.key, (unsigned long long)(clk - c.a0)); } }
        if (ob(r, O_ld_v) && cur[r] >= 0) {
            Coll& c = colls[size_t(cur[r])]; u32 i = ob(r, O_ld_i); memcpy(&c.sent[(size_t(r) * 128 + i) * 32], &obs_p[r][O_ld_d], 32); c.sm[r][i / 64] |= 1ull << (i % 64);
            if (sbin) { auto g = grec.find(gkey((c.key >> 8) & 255, c.key & 255, c.key >> 16, u64(r)));
                if (g == grec.end() || int(g->second.count) != c.words || memcmp(sbin + g->second.off + u64(i) * 32, &obs_p[r][O_ld_d], 32)) { if (gold_bad++ < 8) ERR("C4 die %d word %u of collective %06x differs from golden", r, i, c.key); } else gold_ok++; } }
        Rd x{ob(r, O_rd_a1) != 0, ob(r, O_rd_b1) != 0, u8(ob(r, O_rd_o)), u8(ob(r, O_rd_i)), u8(ob(r, O_rd_h)), cur[r]};
        if (q2[r].c >= 0) for (int p = 0; p < 2; p++) if (p ? q2[r].b : q2[r].a) {
            Coll& c = colls[size_t(q2[r].c)]; u32 i = u32(q2[r].i) + (p ? q2[r].h : 0u), o = q2[r].o; const u32* got = &obs_p[r][p ? O_rd_db : O_rd_da];
            if (!((c.rm[r][o][i / 64] >> (i % 64)) & 1)) {
                bool ok = ((c.sm[o][i / 64] >> (i % 64)) & 1) && !memcmp(got, &c.sent[(size_t(o) * 128 + i) * 32], 32);
                if (ok) words_ok++; else if (words_bad++ < 8) ERR("C4 die %d reads another word than die %u sent: collective %06x word %u", r, o, c.key, i);
                c.rm[r][o][i / 64] |= 1ull << (i % 64); } }
        q2[r] = q1[r]; if (!ob(r, O_rd_hold)) q2[r].a = q2[r].b = false; q1[r] = x;
    }
    edge();
    for (int r = 0; r < 8; r++) { if ((adm_take >> r) & 1) D[r].ri++; if ((ack_take >> r) & 1) D[r].acks--; if (((wr & b->kv_wr_last) >> r) & 1) D[r].acks++; }
    clk++;
    if (clk % 25000 == 0) LOG("progress: linked 0x%02x run_enable 0x%02x fed %d out %d collectives complete %llu errors %d", b->linked, b->run_enable, fed, out, (unsigned long long)completed, int(errors));
    static double tl = 0; static u64 cl = 0;
    if (clk % 50000 == 0) { double s = secs(); LOG("progress: %.1f clocks/s; linked 0x%02x run pins 0x%02x; collectives done %llu; peak memory %.2f GB", double(clk - cl) / (s - tl), b->linked, b->run_enable, (unsigned long long)completed, rss_gb()); tl = s; cl = clk; }
}
template <class F> static bool until(F f, u64 lim) { cond = f; bool r = false; for (u64 i = 0; i < lim && !r; i++) { step(); r = cond_hit; } cond = nullptr; return r; }
static u8 omask(int f) { u8 m = 0; for (int r = 0; r < 8; r++) if (ob(r, f)) m |= u8(1 << r); return m; }
static bool rule(bool ok, const char* t) { printf("RULE %s: %s\n", t, ok ? "holds" : "FAILS"); return ok; }

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    std::map<std::string, std::string> a; for (int i = 1; i + 1 < argc; i += 2) a[argv[i]] = argv[i + 1];
    const std::string dir = a["--dir"], sc = a.count("--scenario") ? a["--scenario"] : "clean";
    if (a.count("--tokens")) TOKENS = atoi(a["--tokens"].c_str());
    if (a.count("--rpb")) RPB = atoi(a["--rpb"].c_str());
    u64 WAIT = 200000; if (a.count("--after")) WAIT = strtoull(a["--after"].c_str(), nullptr, 0);
    const bool page = sc == "wrong_page", na = sc == "wrong_slot", nb = sc == "wrong_key", nbr = na || nb; force = nbr;
    if (!(sc == "clean" || page || nbr) || dir.empty()) { fprintf(stderr, "--dir DIR --scenario clean|wrong_page|wrong_slot|wrong_key --ids FILE [--gold DIR] [--hash FILE] [--save F] [--restore F]\n"); return 2; }
    if (chdir(dir.c_str())) { perror("chdir"); return 2; }
    { std::ifstream f(a["--ids"]); u32 v; while (f >> v) ids.push_back(v); if (int(ids.size()) < TOKENS) { fprintf(stderr, "too few ids\n"); return 2; } }
    if (a.count("--gold")) {
        size_t n; sbin = map_file(a["--gold"] + "/die_stream.bin", n); std::ifstream f(a["--gold"] + "/die_stream.idx"); std::string line; std::map<u64, long> gt;
        while (std::getline(f, line)) { if (line.empty() || line[0] == '#') continue; std::istringstream s(line); std::string k, nm, dt; long L, st, tk, dd; GRec g;
            s >> k >> nm >> L >> st >> tk >> dd >> dt >> g.count >> g.off; if (k == "G") grec[gkey(u64(L), u64(st), u64(tk), u64(dd))] = g;
            else if (nm == "token") { int32_t v; memcpy(&v, sbin + g.off, 4); gt[u64(tk)] = v; } }
        for (auto& x : gt) gtok.push_back(x.second);
        LOG("golden stream: %zu collective shares, %zu tokens, first token %ld", grec.size(), gtok.size(), gtok.empty() ? -1L : gtok[0]); }
    for (int r = 0; r < 8; r++) {
        Die& m = D[r]; std::string p = "rank" + std::to_string(r) + "/", s = p + "die" + std::to_string(r) + ".sealed";
        m.img = map_file(page && r == 3 ? s + ".tampered" : s, m.len); m.q.resize(size_t(N)); m.credit.assign(size_t(N), 2.0); m.kv.assign(size_t(N) * (KV_HI - KV_LO) * 64, 0);
        std::ifstream f(s + ".idx"); std::string line; while (std::getline(f, line)) if (!line.empty() && line[0] != '#') { SReg g; std::istringstream(line) >> g.base >> g.np >> g.first; m.regs.push_back(g); }
        std::ifstream g(p + "roots.hex"); while (std::getline(g, line)) if (line.size() >= 128) { std::vector<u32> w(16); for (size_t j = 0; j < 16; j++) w[15 - j] = u32(std::stoul(line.substr(8 * j, 8), nullptr, 16)); m.roots.push_back(w); }
        if (m.regs.empty() || m.roots.empty() || m.roots.size() % size_t(RPB / 2)) { fprintf(stderr, "bad files for rank %d\n", r); return 2; }
    }
    bctx = std::make_unique<VerilatedContext>(); b = std::make_unique<Vcard_board>(bctx.get());
    b->clk = 0; b->rst_n = 0; b->live = 0; b->go = 0xFF; b->token_ready = 0xFF; b->kv_wr_ready = 0xFF;
    for (int j = 0; j < 8; j++) {     // demo master key a0..bf, demo salt 5a17.., the bench's K/V seed
        u32 w = 0, s = j == 7 ? 0x5a175a17u : 0x5a175a17u; for (int k = 0; k < 4; k++) w |= u32(0xa0 + 4 * (7 - j) + k) << (24 - 8 * k);
        b->wkey[size_t(j)] = w; b->wkey_salt[size_t(j)] = s; b->kv_seed[size_t(j)] = 0x488c0de0u + u32(j); }
#ifndef FLAT
    for (int r = 0; r < 8; r++) {     // one compiled die, eight copies; each reads its rank's files and position in its first eval
        dctx[r] = std::make_unique<VerilatedContext>(); int pos = na && r == 4 ? 6 : r, sk = nb && r == 4 ? 6 : pos;
        static std::string args[8][3]; args[r][0] = "tb"; args[r][1] = "+LINKPOS=" + std::to_string(pos); args[r][2] = "+LINKSK=" + std::to_string(sk);
        const char* av[3] = {args[r][0].c_str(), args[r][1].c_str(), args[r][2].c_str()}; dctx[r]->commandArgs(3, av);
        if (chdir(("rank" + std::to_string(r)).c_str())) { perror("rank dir"); return 2; }
        d[r] = std::make_unique<Vcb_die>(dctx[r].get()); d[r]->clk = 0; d[r]->rst_n = 0; d[r]->eval(); obs_p[r] = &d[r]->obs[0];
        if (chdir("..")) return 2;
    }
    b->eval();
    for (int r = 0; r < 8; r++) pool.emplace_back(worker, r);
#else
    if (nbr) { fprintf(stderr, "the neighbor scenarios need the split model\n"); return 2; }
    b->eval(); for (int r = 0; r < 8; r++) obs_p[r] = &b->obs[size_t(r * OBS_WORDS)];
#endif
    LOG("models made (%.2f GB); scenario %s", rss_gb(), sc.c_str());
    if (a.count("--hash")) { hf = fopen(a["--hash"].c_str(), "w"); setvbuf(hf, nullptr, _IOLBF, 0); }
    bool up = false;
#ifdef TB_SAVABLE
    if (a.count("--restore")) { VerilatedRestore v; const std::string f = a["--restore"]; v.open((f + ".board").c_str()); v >> *b; v.close();
#ifndef FLAT
        for (int r = 0; r < 8; r++) { VerilatedRestore w; w.open((f + ".die" + std::to_string(r)).c_str()); w >> *d[r]; w.close(); }
#endif
        std::ifstream s(f + ".bench"); s >> clk >> rst_clk; for (int r = 0; r < 8; r++) { int x, y; s >> x >> wipe_fall[r] >> y >> link_clk[r]; wfell[r] = x; had[r] = y; D[r].ri = D[r].roots.size(); }
        up = bool(s); LOG("restored from %s", f.c_str()); if (!up) return 2; }
#endif
    if (!up) {
        for (int i = 0; i < 5; i++) step();
        b->rst_n = 1; b->live = 0xFF; rst_clk = clk; LOG("phase reset released");
        if (!until([] { return omask(O_wipe) == 0; }, 80000) || !until([] { return (b->erased & b->erased_b) == 0xFF; }, 40000)) ERR("C1 the wipe never ended");
        LOG("phase wipe ended; admission"); adm_on = 0xFF;
        if (!until([] { return b->admitted == 0xFF || omask(O_revoked); }, 2000000) || b->admitted != 0xFF) ERR("C1 admission incomplete: 0x%02x", b->admitted);
        adm_on = 0; LOG("phase admitted 0x%02x", b->admitted);
        if (!until([] { return b->wkey_ready == 0xFF; }, 40000)) ERR("C1 no key gate"); wkey_pulse = 0xFF; step(); wkey_pulse = 0;
        if (!until([] { return b->keyed == 0xFF; }, 40000)) ERR("C1 keyed 0x%02x", b->keyed);
        LOG("phase keyed 0x%02x", b->keyed); bind_pulse = 0xFF; step(); bind_pulse = 0;
        if (nbr) until([] { return clk > rst_clk + b->pin_run_at_o + 4096; }, 3000000);
        else if (!until([] { return b->linked == 0xFF || omask(O_revoked); }, 3000000) || b->linked != 0xFF) ERR("C1 linked 0x%02x", b->linked);
        double s = secs(); LOG("phase linked 0x%02x; bring-up %.1f clocks/s", b->linked, double(clk) / s);
#ifdef TB_SAVABLE
        if (a.count("--save")) { const std::string f = a["--save"]; settle(); VerilatedSave v; v.open((f + ".board").c_str()); v << *b; v.close();
#ifndef FLAT
            for (int r = 0; r < 8; r++) { VerilatedSave w; w.open((f + ".die" + std::to_string(r)).c_str()); w << *d[r]; w.close(); }
#endif
            std::ofstream o(f + ".bench"); o << clk << " " << rst_clk; for (int r = 0; r < 8; r++) o << " " << int(wfell[r]) << " " << wipe_fall[r] << " " << int(had[r]) << " " << link_clk[r]; o << "\n"; LOG("saved to %s", f.c_str()); }
#endif
    }
    const u64 c0 = clk; const double s0 = secs(); bool ok = true;
    const u64 PR = b->pin_run_at_o, PE = b->pin_erase_at_o, LIM = PR + 400000 + 600000ull * u64(TOKENS);
    if (nbr) { u64 e = clk + WAIT; while (clk < e) step(); }
    else {
        while (out < TOKENS && !stop_clk && clk < rst_clk + LIM && errors < 40) step();
        if (page && stop_clk) { u64 e = stop_clk + WAIT; while (clk < e) step(); }
        else for (int i = 0; i < 200; i++) step();
    }
    if (hf) { fprintf(hf, "end %llu %016llx\n", (unsigned long long)clk, (unsigned long long)H); fclose(hf); }
    LOG("phase run ended: %.1f clocks/s after bring-up; peak memory %.2f GB", double(clk - c0) / std::max(1e-9, secs() - s0), rss_gb());
#ifndef FLAT
    LOG("split model: %.3f low passes per clock, %.3f die evaluations per die and clock", double(passes) / double(clk), double(die_evals) / 8 / double(clk));
#endif
    for (int r = 0; r < 8; r++) printf("die %d: linked at %llu, run pin at session clock %llu, zeroize pin fell at %llu, permission lost at %llu, fault pin %d; beats %llu tags %llu, K/V reads %llu writes %llu, request clocks %llu, collectives %zu\n", r,
        (unsigned long long)link_clk[r], (unsigned long long)first_pin[r], (unsigned long long)wipe_fall[r], (unsigned long long)lost[r], int(fpin[r]), (unsigned long long)D[r].beats, (unsigned long long)D[r].tags,
        (unsigned long long)D[r].kvr, (unsigned long long)D[r].kvw, (unsigned long long)req_clocks[r], order[r].size());
    printf("collectives %zu, complete on all eight dies %llu; words read equal to sent %llu, different %llu; loaded words equal to golden %llu, different %llu\n", colls.size(), (unsigned long long)completed, (unsigned long long)words_ok,
        (unsigned long long)words_bad, (unsigned long long)gold_ok, (unsigned long long)gold_bad);
    printf("GAP largest between first and last die asking: %llu clocks (collective %06x); longest wait of one die: %llu clocks (collective %06x); largest gap at the end: %llu; time-out 65536\n",
        (unsigned long long)max_gap, gap_key, (unsigned long long)max_wait, wait_key, (unsigned long long)max_dgap);
    printf("tokens:"); for (long t : toks) printf(" %ld", t); printf("\n");
    if (!nbr) { bool p = b->admitted == 0xFF || page; for (int r = 0; r < 8; r++) p = p && link_clk[r] && pin_seen[r] && first_pin[r] >= PR && first_pin[r] <= PR + 34 && wfell[r] && wipe_fall[r] >= PE; ok &= rule(p, "C1/W1 bring-up and pins"); }
    ok &= rule(!stray && !unperm && !kvbad, "C6 memory requests, reads and K/V writes stay inside their bounds");
    ok &= rule(!words_bad && !gold_bad, "C4 no received word differs from the sent (and golden) word");
    if (sc == "clean") {
        bool same = true, full = !colls.empty(); for (int r = 1; r < 8; r++) same = same && order[r] == order[0];
        for (Coll& c : colls) for (int r = 0; r < 8; r++) { full = full && c.done == 0xFF; for (int i = 0; i < c.words; i++) { full = full && ((c.sm[r][i / 64] >> (i % 64)) & 1); for (int o = 0; o < 8; o++) full = full && ((c.rm[r][o][i / 64] >> (i % 64)) & 1); } }
        u64 st = 0; for (int r = 0; r < 8; r++) st |= lost[r] | u64(fpin[r]) | ob(r, O_fault) | open_or[r];
        ok &= rule(out == TOKENS && !uneven, "C2 all dies give the same token on the same clock, every step");
        ok &= rule(same, "C3 same collectives in the same order"); ok &= rule(full, "C4 every word of every collective loaded and read by all eight dies"); ok &= rule(!st, "C5 no stop, no fault pin");
    } else if (page) {
        bool w4 = stop_clk != 0; for (int r = 0; r < 8; r++) if (r != 3) { u64 dl = lost[r] ? lost[r] - treq[r] : ~0ull; w4 = w4 && waiting[r] && dl <= 65536 + 64; }
        bool first3 = lost[3] != 0; for (int r = 0; r < 8; r++) if (r != 3) first3 = first3 && (!lost[r] || lost[r] > lost[3]);
        ok &= rule(first3 && (prot_or[3] >> 6 & 3) == 3 && (prot_or[3] & 1) && !open_or[3], "W2 die 3 stops first, for the page fingerprint, with a valid seal");
        ok &= rule(token_events == 0 && clk >= stop_clk + WAIT, "W3 no token leaves any die"); ok &= rule(w4, "W4 the other seven dies stop within the collective time-out");
    } else {
        bool n1 = true, n2 = true; for (int r = 3; r <= 5; r++) { n1 = n1 && !link_clk[r] && !had[r] && !pin_seen[r]; n2 = n2 && !req_clocks[r]; }
        ok &= rule(n1, "N1 dies 3, 4, 5 never link and never get run permission"); ok &= rule(n2, "N2 dies 3, 4, 5 never ask memory");
        u8 dn = 0; for (Coll& c : colls) dn |= c.done; ok &= rule(forced && !dn && token_events == 0, "N3 no collective completes and no token leaves any die although a token was written");
    }
    ok = ok && !errors;
    printf("%s scenario %s, %llu errors, %llu clocks, %.0f s, peak memory %.2f GB\n", ok ? "PASS" : "FAIL", sc.c_str(), (unsigned long long)errors, (unsigned long long)clk, secs(), rss_gb());
#ifndef FLAT
    quit = true; go_seq.fetch_add(1); for (auto& t : pool) t.join();
#endif
    fflush(stdout); _exit(ok ? 0 : 1);
}
