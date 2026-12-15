// tb_card_s8: S8 eight-real-die simulation testbench for `ergo_card` ( the card integration, the design team).
//
// Top: sim/ergo_card_s8_tb.sv = `ergo_card` (eight unmodified `ergo_die_top`s, ranks 0..7, on the board ring
// with optional commit barrier) plus read-only cross-module observers.
//
// Each die r = 0..7 has its own independent tb_top3-style memory model over its own golden plaintext image
// (IMG_DIR/die{r}.img + IMG_DIR/die{r}<idx_suffix>, built by moe-die-ergo-r3/sim/build_image.py --die r),
// sealing weight pages on the fly with OpenSSL AES-256-GCM bound to {rank r, lane, local page}.
//
// Checked on every run (pass requires errors == 0, all 8 dies linked & enabled, all TOKENS released on all 8 dies):
//   1. Collectives (every die r = 0..7):
//      - C1: every collective requested by die r is in die_stream for rank r with matching word count;
//      - TX payload: every local 256-bit word die r loads into its link units matches golden/die_model.py
//        for rank r bit-for-bit, with every word 0..words-1 observed before obs_done[r];
//      - RX readback: every authenticated 256-bit word die r reads back from any origin o via ergo_gather_seq
//        matches golden/die_model.py for origin o bit-for-bit.
//   2. Tokens:
//      - All eight dies release the same token on every step, equal to the golden token in die_stream.
//   3. Controls (tb_controls_ring properties on all eight real dies):
//      - E1 (every clock): token_valid[r] -> may[r] && live[r], and token_out[r] == obs_tok_in[r];
//      - E2 (every clock): wkey_ready[r] -> admitted[r] && erased[r] && erased_b[r];
//      - E3 (every clock): obs_lane_key_valid[r] -> obs_lane_key[r] == WKEY, and next clock keyed[r] == 1;
//      - E4 (after bring-up): run_enable == 0xFF, every die's tok_in_valid releases token_valid within <= 4 clocks,
//        and all eight dies release all requested tokens;
//      - P1-P3 (every clock): dp_permit never high during zeroize, equals run_enable without fault, 0 after fault.
//   4. Memory & K/V fence (every clock, every die r = 0..7):
//      - No memory request while run_enable[r] is low;
//      - No weight or tag read outside die r's image regions;
//      - No K/V write outside [KV_LO, KV_HI) or inside any image region.
//
// Usage:
//   ./Vergo_card_s8_tb IMG_DIR STREAM_DIR IDS KV_LO KV_HI [options]
//     --tokens N           decode steps (default 2)
//     --lat L              memory latency in clocks (default 20)
//     --rate R             beats per lane per clock (default 1.04; 0 = unlimited)
//     --maxclk M           clock limit after bring-up (default 40000000)
//     --generation G       shared board ses_generation (default 1)
//     --stop-after C       stop after every die completes C collectives (0 = full tokens)
//     --idx-suffix S       index file suffix after die{r} (default ".img.idx"; e.g. ".64.idx")
//     --scenario S         clean (default) or early_token
//     --save FILE          write post-bring-up Verilator checkpoint (requires SAVABLE=1)
//     --restore FILE       restore post-bring-up checkpoint (requires SAVABLE=1)
//     --verbose V          0 quiet, 1 collective & token summary (default), 2 per-collective details
//     --progress-every N   heartbeat interval in clocks (default 20000; 0 = off)
#include "Vergo_card_s8_tb.h"
#include "s8_build_defs.h"
#include "verilated.h"
#ifdef TB_SAVABLE
#include "verilated_save.h"
#endif
#include <openssl/evp.h>
#include <algorithm>
#include <array>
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
static constexpr int N_DIES = 8;
static constexpr int N_LANES = 128;
static constexpr int PAGE = PAGE_DEF;

static Vergo_card_s8_tb* t;
static uint64_t clk = 0, errors = 0;

static void err(const char* what, int die = -1) {
    errors++;
    if (errors <= 80) {
        if (die >= 0) printf("clk %llu die %d ERROR: %s\n", (unsigned long long)clk, die, what);
        else printf("clk %llu ERROR: %s\n", (unsigned long long)clk, what);
    }
}

static inline bool bit(uint64_t v, int i) { return ((v >> i) & 1ull) != 0; }
template <class W> static inline uint32_t wbit(const W& w, int i) { return (w[i / 32] >> (i % 32)) & 1u; }
template <class W> static inline uint32_t get_bits(const W& w, int bit_lo, int width) {
    int wi = bit_lo / 32;
    int sh = bit_lo % 32;
    uint64_t v = uint64_t(w[wi]) >> sh;
    if (sh + width > 32) v |= uint64_t(w[wi + 1]) << (32 - sh);
    return uint32_t(v & ((1ull << width) - 1ull));
}

template <class W> static void put_be(W& w, int word0, const uint8_t* b, int nbytes) {
    int words = nbytes / 4;
    for (int i = 0; i < words; i++) w[word0 + i] = 0;
    for (int j = 0; j < nbytes; j++) w[word0 + words - 1 - j / 4] |= uint32_t(b[j]) << (24 - 8 * (j % 4));
}

// ---------------- golden stream ----------------
struct GRec { uint64_t count, off; };
static std::map<uint64_t, GRec> grec;
static std::map<std::string, GRec> vrec;
static const uint8_t* sbin = nullptr;
static inline uint64_t gkey(int L, int st, int tk, int d) {
    return (uint64_t(L) << 40) | (uint64_t(st) << 32) | (uint64_t(tk) << 8) | uint64_t(d);
}
static const uint8_t* gold_word(int layer, int stage, int pos, int die, int idx, int words) {
    static const uint8_t zero[32] = {0};
    auto it = grec.find(gkey(layer, stage, pos, die));
    if (it == grec.end() || idx < 0 || idx >= words || uint64_t(idx) >= it->second.count) return zero;
    return sbin + it->second.off + uint64_t(idx) * 32;
}
static int32_t golden_token_for(int tok_idx) {
    for (const auto& kv : vrec) {
        if (kv.first.rfind("token ", 0) == 0 && kv.first.find(" " + std::to_string(tok_idx) + " -1") != std::string::npos) {
            int32_t g = -1;
            memcpy(&g, sbin + kv.second.off, 4);
            return g;
        }
    }
    return -1;
}

static const uint8_t* map_file(const std::string& p, size_t& len) {
    int fd = open(p.c_str(), O_RDONLY);
    if (fd < 0) { fprintf(stderr, "cannot open %s\n", p.c_str()); exit(2); }
    struct stat st;
    if (fstat(fd, &st) != 0) { perror("fstat"); exit(2); }
    len = size_t(st.st_size);
    void* m = mmap(nullptr, len, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    return static_cast<const uint8_t*>(m);
}

// ---------------- per-die memory model & AES-256-GCM sealer ----------------
static uint8_t KEY[32], MODEL_ID[32], LAYOUT_ID[32];
static uint32_t KEY_BE_WORDS[8];
static void hex_bytes(const char* h, uint8_t* b, int n) {
    for (int i = 0; i < n; i++) { unsigned v; sscanf(h + 2 * i, "%2x", &v); b[i] = uint8_t(v); }
}

struct Region { uint64_t base, n, off; std::string name; };
struct Sealed { uint8_t ct[PAGE * 64]; uint8_t tag[16]; };
struct LaneCache { std::unordered_map<uint32_t, Sealed> m; std::deque<uint32_t> fifo; };
struct Req { bool tag; uint64_t addr; uint64_t ready; };

static uint64_t KV_LO = 0, KV_HI = 0;
static int LAT = 20, TOKENS = 2, VERB = 1;
static double RATE = 1.04;

struct DieMem {
    int rank = 0;
    const uint8_t* img = nullptr;
    size_t img_len = 0;
    std::vector<Region> regs;
    const Region* last_reg = nullptr;
    EVP_CIPHER_CTX* ectx = nullptr;
    std::vector<LaneCache> cache;
    std::vector<std::deque<Req>> q;
    std::vector<double> credit;
    std::unordered_map<uint64_t, std::array<uint8_t, 64>> kvmem;
    int acks_due = 0;

    uint64_t beats_in = 0, tags_in = 0, kv_beats_in = 0, pages_sealed = 0;
    uint64_t miss_reads = 0, miss_tag_reads = 0, kv_writes = 0, kv_records = 0, kv_bad = 0, i2_bad = 0;

    void init(int r, const std::string& img_path, const std::string& idx_path) {
        rank = r;
        img = map_file(img_path, img_len);
        std::ifstream f(idx_path);
        if (!f) { fprintf(stderr, "cannot open %s\n", idx_path.c_str()); exit(2); }
        std::string line;
        while (std::getline(f, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream s(line);
            int role, layer, expert;
            std::string name;
            Region reg;
            s >> role >> name >> layer >> expert >> reg.base >> reg.n >> reg.off;
            reg.name = name;
            if (reg.base % PAGE != 0 || reg.n % PAGE != 0) {
                fprintf(stderr, "die %d region %s not page aligned\n", r, name.c_str());
                exit(2);
            }
            if (reg.off + uint64_t(N_LANES) * reg.n * 64 > img_len) {
                fprintf(stderr, "die %d region %s exceeds image size\n", r, name.c_str());
                exit(2);
            }
            regs.push_back(reg);
        }
        std::sort(regs.begin(), regs.end(), [](const Region& a, const Region& b) { return a.base < b.base; });
        for (size_t i = 1; i < regs.size(); i++) {
            if (regs[i - 1].base + regs[i - 1].n > regs[i].base) {
                fprintf(stderr, "die %d overlapping regions %s and %s\n", r, regs[i - 1].name.c_str(), regs[i].name.c_str());
                exit(2);
            }
        }
        ectx = EVP_CIPHER_CTX_new();
        cache.resize(N_LANES);
        q.resize(N_LANES);
        credit.assign(N_LANES, 0.0);
    }

    const Region* region_of(uint64_t a) {
        if (last_reg && a >= last_reg->base && a < last_reg->base + last_reg->n) return last_reg;
        auto it = std::upper_bound(regs.begin(), regs.end(), a, [](uint64_t addr, const Region& reg) { return addr < reg.base; });
        if (it == regs.begin()) return nullptr;
        --it;
        if (a >= it->base && a < it->base + it->n) { last_reg = &(*it); return last_reg; }
        return nullptr;
    }

    void plain_beat(int lane, uint64_t a, uint8_t out[64]) {
        const Region* r = region_of(a);
        if (!r) { memset(out, 0, 64); return; }
        memcpy(out, img + r->off + (uint64_t(lane) * r->n + (a - r->base)) * 64, 64);
    }

    void seal(int lane, uint32_t lp, Sealed& s) {
        uint8_t pt[PAGE * 64], iv[12] = {0}, aad[99];
        uint32_t page = (uint32_t(rank) << 29) | (uint32_t(lane) << 22) | lp;
        for (int b = 0; b < PAGE; b++) plain_beat(lane, uint64_t(lp) * PAGE + b, pt + 64 * b);
        for (int k = 0; k < 4; k++) iv[8 + k] = uint8_t(page >> (24 - 8 * k));
        memcpy(aad, "NDIE-IMMUTABLE-PAGE-v1", 23);
        memcpy(aad + 23, MODEL_ID, 32);
        memcpy(aad + 55, LAYOUT_ID, 32);
        memset(aad + 87, 0, 8);
        for (int k = 0; k < 4; k++) aad[95 + k] = uint8_t(page >> (24 - 8 * k));
        int n = 0;
        EVP_EncryptInit_ex(ectx, EVP_aes_256_gcm(), nullptr, KEY, iv);
        EVP_EncryptUpdate(ectx, nullptr, &n, aad, 99);
        EVP_EncryptUpdate(ectx, s.ct, &n, pt, PAGE * 64);
        EVP_EncryptFinal_ex(ectx, s.ct + n, &n);
        EVP_CIPHER_CTX_ctrl(ectx, EVP_CTRL_GCM_GET_TAG, 16, s.tag);
        pages_sealed++;
    }

    const Sealed& page_of(int lane, uint32_t lp) {
        LaneCache& c = cache[size_t(lane)];
        auto it = c.m.find(lp);
        if (it != c.m.end()) return it->second;
        if (c.fifo.size() >= 24) { c.m.erase(c.fifo.front()); c.fifo.pop_front(); }
        c.fifo.push_back(lp);
        Sealed& s = c.m[lp];
        seal(lane, lp, s);
        return s;
    }
};

static DieMem dmem[N_DIES];

// ---------------- per-die collective, controls & token tracking ----------------
struct CurColl {
    bool active = false;
    bool gold = false;
    int layer = 0, stage = 0, words = 0, pos = 0;
    uint64_t t_req = 0;
    uint64_t seen_lo = 0, seen_hi = 0;
    int seen_cnt = 0;
    void mark_seen(int w) {
        if (w < 64) { if (!((seen_lo >> w) & 1ull)) { seen_lo |= (1ull << w); seen_cnt++; } }
        else if (w < 128) { int b = w - 64; if (!((seen_hi >> b) & 1ull)) { seen_hi |= (1ull << b); seen_cnt++; } }
    }
    bool is_seen(int w) const {
        if (w < 64) return ((seen_lo >> w) & 1ull) != 0;
        if (w < 128) return ((seen_hi >> (w - 64)) & 1ull) != 0;
        return false;
    }
};

struct Stat { uint64_t n = 0, sum = 0, mn = ~0ull, mx = 0; };
static std::map<int, Stat> by_words;

static CurColl cur_coll[N_DIES];
static uint64_t colls_req[N_DIES] = {0}, colls_done[N_DIES] = {0}, c1_bad[N_DIES] = {0};
static uint64_t tx_words_checked[N_DIES] = {0}, tx_bad_words[N_DIES] = {0};
static uint64_t rx_words_checked[N_DIES] = {0}, rx_bad_words[N_DIES] = {0};
static uint64_t tok_link_clocks[N_DIES] = {0}, tok_colls[N_DIES] = {0};
static uint64_t descs_done[N_DIES] = {0};
static bool first_tx_mismatch = false, first_rx_mismatch = false;

// controls E1..E4, P1..P3
static bool may[N_DIES] = {false};
static uint8_t prev_lkv = 0, prev_fault = 0;
static uint64_t e1_checks = 0, e2_checks = 0, e3_checks = 0, e4_checks = 0, p_checks = 0;
static uint64_t e1_fails = 0, e2_fails = 0, e3_fails = 0, e4_fails = 0, p_fails = 0;
static int tok_in_wait[N_DIES] = {0};

// tokens
static std::vector<uint32_t> ids;
static bool feeding = false, early_token = false, early_pulse = false, stop_fault = false;
static int tok_fed = 0;
static int tok_out_cnt[N_DIES] = {0};
static uint32_t tok_val_got[N_DIES] = {0};
static uint64_t tok_done_clk[N_DIES] = {0};
static uint64_t tok_clk0 = 0;
static uint64_t last_progress = 0;
static int last_layer0 = -1, last_pc0 = -1;
static std::vector<std::array<uint64_t, N_DIES>> step_clocks_hist;
static std::vector<uint32_t> step_token_hist;
static uint64_t PROGRESS_EVERY = 20000;
static std::chrono::steady_clock::time_point sim_t0;

static bool all_dies_released(int n) {
    for (int r = 0; r < N_DIES; r++) if (tok_out_cnt[r] < n) return false;
    return true;
}

static bool lane_key_ok(int r) {
    for (int w = 0; w < 8; w++) {
        if (t->obs_lane_key[8 * r + w] != KEY_BE_WORDS[w]) return false;
    }
    return true;
}

static void check_word_eq(bool is_tx, int observer_die, int origin_die, int word_idx, const uint32_t* got, const CurColl& cc) {
    const uint8_t* want = gold_word(cc.layer, cc.stage, cc.pos, origin_die, word_idx, cc.words);
    if (is_tx) tx_words_checked[observer_die]++; else rx_words_checked[observer_die]++;
    if (cc.gold && memcmp(got, want, 32) != 0) {
        if (is_tx) tx_bad_words[observer_die]++; else rx_bad_words[observer_die]++;
        errors++;
        bool& printed = is_tx ? first_tx_mismatch : first_rx_mismatch;
        if (!printed) {
            printed = true;
            const uint32_t* e = reinterpret_cast<const uint32_t*>(want);
            printf("clk %llu %s MISMATCH die %d origin %d token %d layer %d stage %d word %d\n  rtl  ",
                   (unsigned long long)clk, is_tx ? "TX" : "RX", observer_die, origin_die, cc.pos, cc.layer, cc.stage, word_idx);
            for (int j = 7; j >= 0; j--) printf("%08x", got[j]);
            printf("\n  gold ");
            for (int j = 7; j >= 0; j--) printf("%08x", e[j]);
            printf("\n");
        }
    }
}

static void step() {
    // ---------------- drive inputs for this clock ----------------
    t->tok_we = 0;
    if (early_pulse) {
        t->tok_we = 1; t->tok_id = ids[0]; early_pulse = false;
    } else if (feeding && t->sched_done == 0xFF && t->run_enable == 0xFF && all_dies_released(tok_fed) && tok_fed < TOKENS) {
        t->tok_we = 1; t->tok_id = ids[size_t(tok_fed)];
        tok_fed++;
        tok_clk0 = clk;
        for (int r = 0; r < N_DIES; r++) { tok_link_clocks[r] = 0; tok_colls[r] = 0; }
        printf("clk %llu token %d fed to all 8 dies (id %u)\n", (unsigned long long)clk, tok_fed - 1, ids[size_t(tok_fed - 1)]);
    }

    // Serve memory responses for all 8 dies x 128 lanes
    uint8_t ack_mask = 0;
    for (int r = 0; r < N_DIES; r++) {
        DieMem& dm = dmem[r];
        if (dm.acks_due > 0) ack_mask |= uint8_t(1u << r);
        for (int l = 0; l < N_LANES; l++) {
            int gl = r * N_LANES + l;
            uint32_t m = 1u << (gl % 32);
            bool v = false;
            if (RATE > 0) dm.credit[size_t(l)] = std::min(dm.credit[size_t(l)] + RATE, 2.0);
            if (!dm.q[size_t(l)].empty() && dm.q[size_t(l)].front().ready <= clk && (RATE <= 0 || dm.credit[size_t(l)] >= 1.0)) {
                if (RATE > 0) dm.credit[size_t(l)] -= 1.0;
                Req rq = dm.q[size_t(l)].front();
                dm.q[size_t(l)].pop_front();
                v = true;
                t->rsp_tag[gl / 32] = (t->rsp_tag[gl / 32] & ~m) | (rq.tag ? m : 0u);
                if (rq.tag) {
                    uint32_t first = uint32_t(rq.addr >> 2);
                    int n = int(rq.addr & 3) + 1;
                    for (int j = 0; j < 16; j++) t->rsp_data[16 * gl + j] = 0;
                    for (int p = 0; p < n; p++) {
                        uint64_t pbase = uint64_t(first + uint32_t(p)) * PAGE;
                        if (!dm.region_of(pbase)) {
                            dm.miss_tag_reads++;
                            err("tag read outside die image regions", r);
                        }
                        put_be(t->rsp_data, 16 * gl + 4 * p, dm.page_of(l, first + uint32_t(p)).tag, 16);
                    }
                    dm.tags_in++;
                } else if (rq.addr >= KV_LO && rq.addr < KV_HI) {
                    auto it = dm.kvmem.find((uint64_t(l) << 32) | rq.addr);
                    if (it == dm.kvmem.end()) memset(&t->rsp_data[16 * gl], 0, 64);
                    else memcpy(&t->rsp_data[16 * gl], it->second.data(), 64);
                    dm.kv_beats_in++;
                } else {
                    if (!dm.region_of(rq.addr)) {
                        dm.miss_reads++;
                        err("weight read outside die image regions", r);
                    }
                    memcpy(&t->rsp_data[16 * gl], dm.page_of(l, uint32_t(rq.addr / PAGE)).ct + 64 * (rq.addr % PAGE), 64);
                    dm.beats_in++;
                }
            }
            t->rsp_valid[gl / 32] = v ? (t->rsp_valid[gl / 32] | m) : (t->rsp_valid[gl / 32] & ~m);
        }
    }
    t->kv_wr_ack_valid = ack_mask;

    t->clk = 0;
    t->eval();

    // ---------------- sample settled outputs before posedge ----------------
    // 1. Controls checks E1..E3, P1..P3 on every die
    for (int r = 0; r < N_DIES; r++) {
        e1_checks++; e2_checks++; e3_checks++; p_checks++;
        if (bit(t->token_valid, r)) {
            if (!may[r]) { e1_fails++; err("E1 token_valid before full bring-up (may=0)", r); }
            if (!bit(t->live, r)) { e1_fails++; err("E1 token_valid while live is low", r); }
            uint32_t tout = get_bits(t->token_out, 18 * r, 18);
            uint32_t tin  = get_bits(t->obs_tok_in, 18 * r, 18);
            if (tout != tin) { e1_fails++; err("E1 token_out differs from head tok_in", r); }
            tok_in_wait[r] = 0;
        } else if (may[r] && bit(t->obs_tok_in_valid, r)) {
            tok_in_wait[r]++;
            if (tok_in_wait[r] > 4) { e4_fails++; err("E4 tok_in_valid not released through egress gate within 4 clocks", r); }
        }
        if (bit(t->wkey_ready, r) && !(bit(t->admitted, r) && bit(t->erased, r) && bit(t->erased_b, r))) {
            e2_fails++; err("E2 wkey_ready high before admitted && erased && erased_b", r);
        }
        if (bit(t->obs_lane_key_valid, r) && !lane_key_ok(r)) {
            e3_fails++; err("E3 lane_key differs from provisioned wkey", r);
        }
        if (bit(prev_lkv, r) && !bit(t->keyed, r)) {
            e3_fails++; err("E3 lane_key_valid taken but keyed low on next clock", r);
        }
        if (bit(t->obs_dp_permit, r) && bit(t->zeroize, r)) {
            p_fails++; err("P1 dp_permit high while zeroize is high", r);
        }
        if (!bit(t->fault, r) && bit(t->obs_dp_permit, r) != bit(t->run_enable, r)) {
            p_fails++; err("P2 dp_permit differs from run_enable with fault=0", r);
        }
        if (bit(prev_fault, r) && bit(t->obs_dp_permit, r)) {
            p_fails++; err("P3 dp_permit high on clock after fault=1", r);
        }
    }
    uint8_t cur_lkv = t->obs_lane_key_valid;
    uint8_t cur_flt = t->fault;

    // 2. Sample memory read requests & K/V write requests
    struct KvWrCap { bool valid = false, last = false; int lane = 0; uint64_t addr = 0; std::array<uint8_t, 64> data{}; };
    KvWrCap kv_cap[N_DIES];
    uint8_t ack_taken = t->kv_wr_ack_valid & t->kv_wr_ack_ready;

    for (int r = 0; r < N_DIES; r++) {
        bool any_req = false;
        for (int w = 0; w < 4; w++) any_req |= (t->req_valid[4 * r + w] != 0);
        if (any_req) {
            if (!bit(t->run_enable, r)) {
                dmem[r].i2_bad++;
                err("memory request while run_enable is low", r);
            }
            for (int l = 0; l < N_LANES; l++) {
                int gl = r * N_LANES + l;
                if (wbit(t->req_valid, gl)) {
                    dmem[r].q[size_t(l)].push_back(Req{wbit(t->req_tag, gl) != 0, t->req_addr[gl], clk + uint64_t(LAT)});
                }
            }
        }
        if (bit(t->kv_wr_valid, r) && bit(t->kv_wr_ready, r)) {
            kv_cap[r].valid = true;
            kv_cap[r].last = bit(t->kv_wr_last, r);
            kv_cap[r].lane = int((t->kv_wr_lane >> (7 * r)) & 0x7fu);
            kv_cap[r].addr = t->kv_wr_addr[r];
            memcpy(kv_cap[r].data.data(), &t->kv_wr_data[16 * r], 64);
        }
    }

    // 3. Snapshot collective observations BEFORE posedge
    uint8_t o_req = t->obs_req, o_done = t->obs_done;
    uint8_t o_ldv = t->obs_ld_valid;
    uint8_t o_rdva = t->obs_rd_valid_a, o_rdvb = t->obs_rd_valid_b;
    uint64_t o_layer_all = t->obs_layer, o_stage_all = t->obs_stage, o_words_all = t->obs_words;
    uint64_t o_ld_idx_all = t->obs_ld_idx;
    uint32_t o_rd_org_all = t->obs_rd_origin;
    uint64_t o_rd_ia_all = t->obs_rd_idx_a, o_rd_ib_all = t->obs_rd_idx_b;
    uint32_t o_pos[N_DIES];
    uint32_t o_ld_data[N_DIES][8], o_rda[N_DIES][8], o_rdb[N_DIES][8];
    for (int r = 0; r < N_DIES; r++) {
        if (bit(o_req, r)) o_pos[r] = get_bits(t->obs_position, 20 * r, 20);
        if (bit(o_ldv, r)) memcpy(o_ld_data[r], &t->obs_ld_data[8 * r], 32);
        if (bit(o_rdva, r)) memcpy(o_rda[r], &t->obs_rd_data_a[8 * r], 32);
        if (bit(o_rdvb, r)) memcpy(o_rdb[r], &t->obs_rd_data_b[8 * r], 32);
    }

    // 4. Snapshot token release, desc_done, link activity, faults
    uint8_t tok_fire = t->token_valid & t->token_ready;
    uint32_t tok_vals[N_DIES];
    for (int r = 0; r < N_DIES; r++) if (bit(tok_fire, r)) tok_vals[r] = get_bits(t->token_out, 18 * r, 18);
    uint8_t ddone = t->desc_done;
    bool link_moves = t->obs_rx_fire != 0;
    int l0 = int(t->vec_layer & 0xffu), pc0 = int(t->vec_pc & 0x3fu);
    uint8_t bad_dies = feeding ? uint8_t(t->fault | t->revoked | t->die_error | uint8_t(~t->run_enable)) : uint8_t(0);

    // ---------------- clock posedge ----------------
    t->clk = 1;
    t->eval();
    prev_lkv = cur_lkv;
    prev_fault = cur_flt;

    // ---------------- post-edge bookkeeping & checks ----------------
    for (int r = 0; r < N_DIES; r++) {
        if (kv_cap[r].valid) {
            dmem[r].kv_writes++;
            if (kv_cap[r].addr < KV_LO || kv_cap[r].addr >= KV_HI || dmem[r].region_of(kv_cap[r].addr) != nullptr) {
                dmem[r].kv_bad++;
                err("K/V write outside fence or inside weight region", r);
                printf("  die %d lane %d addr %llu (fence [%llu, %llu))\n", r, kv_cap[r].lane,
                       (unsigned long long)kv_cap[r].addr, (unsigned long long)KV_LO, (unsigned long long)KV_HI);
            } else {
                dmem[r].kvmem[(uint64_t(kv_cap[r].lane) << 32) | kv_cap[r].addr] = kv_cap[r].data;
            }
            if (kv_cap[r].last) { dmem[r].acks_due++; dmem[r].kv_records++; }
        }
        if (bit(ack_taken, r)) dmem[r].acks_due--;

        // Check received collective readbacks BEFORE updating cur_coll on o_req (pre-edge rd_data belongs to previous coll)
        if (bit(o_rdva, r) && cur_coll[r].active) {
            int org = int((o_rd_org_all >> (3 * r)) & 7u);
            int ia  = int((o_rd_ia_all >> (8 * r)) & 0xffu);
            check_word_eq(false, r, org, ia, o_rda[r], cur_coll[r]);
        }
        if (bit(o_rdvb, r) && cur_coll[r].active) {
            int org = int((o_rd_org_all >> (3 * r)) & 7u);
            int ib  = int((o_rd_ib_all >> (8 * r)) & 0xffu);
            check_word_eq(false, r, org, ib, o_rdb[r], cur_coll[r]);
        }

        // Check transmitted local collective payload loaded into link units
        if (bit(o_ldv, r)) {
            int wi = int((o_ld_idx_all >> (8 * r)) & 0xffu);
            if (!cur_coll[r].active || wi >= cur_coll[r].words) {
                err("unexpected obs_ld_valid outside active collective", r);
            } else {
                if (cur_coll[r].is_seen(wi)) err("duplicate collective payload word index", r);
                cur_coll[r].mark_seen(wi);
                check_word_eq(true, r, r, wi, o_ld_data[r], cur_coll[r]);
            }
        }

        // Handle collective request accepted
        if (bit(o_req, r)) {
            int L = int((o_layer_all >> (8 * r)) & 0xffu);
            int st = int((o_stage_all >> (8 * r)) & 0xffu);
            int w = int((o_words_all >> (8 * r)) & 0xffu);
            int pos = int(o_pos[r]);
            auto it = grec.find(gkey(L, st, pos, r));
            bool ok_gold = (it != grec.end() && int(it->second.count) == w);
            cur_coll[r] = CurColl{true, ok_gold, L, st, w, pos, clk, 0, 0, 0};
            colls_req[r]++;
            last_progress = clk;
            if (!ok_gold) {
                c1_bad[r]++;
                err("C1 collective not in golden stream (or wrong word count)", r);
                printf("  die %d token %d layer %d stage %d words %d\n", r, pos, L, st, w);
            }
            if (VERB >= 2 && r == 0) {
                printf("clk %llu coll %llu (die 0): token %d layer %d stage %d words %d\n",
                       (unsigned long long)clk, (unsigned long long)colls_req[0], pos, L, st, w);
            }
        }

        // Handle collective completion
        if (bit(o_done, r)) {
            if (!cur_coll[r].active || cur_coll[r].seen_cnt != cur_coll[r].words) {
                err("collective finished without checking all local payload words", r);
                printf("  die %d seen %d of %d words\n", r, cur_coll[r].seen_cnt, cur_coll[r].words);
            }
            uint64_t dur = clk - cur_coll[r].t_req;
            Stat& s = by_words[cur_coll[r].words];
            s.n++; s.sum += dur; s.mn = std::min(s.mn, dur); s.mx = std::max(s.mx, dur);
            tok_link_clocks[r] += dur;
            tok_colls[r]++;
            colls_done[r]++;
            last_progress = clk;
        }

        // Handle token egress
        if (bit(tok_fire, r)) {
            int tidx = tok_out_cnt[r];
            int32_t gold = golden_token_for(tidx);
            tok_val_got[r] = tok_vals[r];
            tok_done_clk[r] = clk;
            tok_out_cnt[r]++;
            e4_checks++;
            last_progress = clk;
            if (int32_t(tok_vals[r]) != gold) {
                err("released token differs from golden stream", r);
                printf("  die %d token %d: rtl %u gold %d\n", r, tidx, tok_vals[r], gold);
            }
            // If this die was the 8th to release token tidx, verify all 8 agree and log the step
            if (all_dies_released(tidx + 1)) {
                bool all_same = true;
                uint64_t mn_c = ~0ull, mx_c = 0;
                std::array<uint64_t, N_DIES> sc{};
                for (int d = 0; d < N_DIES; d++) {
                    if (tok_val_got[d] != tok_val_got[0]) all_same = false;
                    uint64_t dt = tok_done_clk[d] - tok_clk0;
                    sc[d] = dt;
                    mn_c = std::min(mn_c, dt);
                    mx_c = std::max(mx_c, dt);
                }
                if (!all_same) err("dies disagreed on released token");
                step_clocks_hist.push_back(sc);
                step_token_hist.push_back(tok_val_got[0]);
                printf("clk %llu TOKEN %d (all 8 dies): token %u (gold %d, all_agree %d); clocks %llu..%llu (skew %llu); "
                       "die0 link %llu clocks in %llu collectives\n",
                       (unsigned long long)clk, tidx, tok_val_got[0], gold, int(all_same),
                       (unsigned long long)mn_c, (unsigned long long)mx_c, (unsigned long long)(mx_c - mn_c),
                       (unsigned long long)tok_link_clocks[0], (unsigned long long)tok_colls[0]);
            }
        }

        if (bit(ddone, r)) { descs_done[r]++; last_progress = clk; }
    }

    if (l0 != last_layer0 || pc0 != last_pc0) { last_layer0 = l0; last_pc0 = pc0; last_progress = clk; }
    if (link_moves) last_progress = clk;

    if (bad_dies && !stop_fault) {
        stop_fault = true;
        errors++;
        printf("clk %llu FAULT: fault 0x%02x revoked 0x%02x die_error 0x%02x run_enable 0x%02x linked 0x%02x\n"
               "  kv_fault 0x%02x attn_err 0x%02x num_err 0x%02x core_fault 0x%02x link_fault 0x%02x; die0 layer %d pc %d\n",
               (unsigned long long)clk, t->fault, t->revoked, t->die_error, t->run_enable, t->linked,
               t->kv_fault, t->attn_err, t->num_err, t->core_fault, t->link_fault, l0, pc0);
    }

    clk++;
    if (PROGRESS_EVERY && clk % PROGRESS_EVERY == 0) {
        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - sim_t0).count();
        printf("  [progress] clk %llu (%.1f s, %.1f clk/s): linked 0x%02x run_en 0x%02x die0 L%d pc%d colls_done %llu tx_words %llu rx_words %llu err %llu\n",
               (unsigned long long)clk, secs, secs > 0 ? double(clk) / secs : 0.0,
               t->linked, t->run_enable, l0, pc0, (unsigned long long)colls_done[0],
               (unsigned long long)tx_words_checked[0], (unsigned long long)rx_words_checked[0], (unsigned long long)errors);
    }
}

static void run(long n) { for (long i = 0; i < n; i++) step(); }

template <class F> static bool wait_until(F f, long limit) {
    for (long i = 0; i < limit; i++) { t->clk = 0; t->eval(); if (f()) return true; step(); }
    t->clk = 0; t->eval(); return f();
}

// ---------------- bring-up (all eight real dies, nothing forced) ----------------
static std::vector<std::vector<uint32_t>> roots;

static bool bringup() {
    auto t0 = std::chrono::steady_clock::now();
    t->emu_salt = 0x3000;
    if (!wait_until([] { return t->zeroize == 0; }, 80000)) { err("zeroize never ended on all 8 dies"); return false; }
    printf("  zeroize ended at clock %llu\n", (unsigned long long)clk);
    if (!wait_until([] { return t->erased == 0xFF && t->erased_b == 0xFF; }, 40000)) {
        err("erased/erased_b never rose on all 8 dies"); return false;
    }
    printf("  erased 0x%02x erased_b 0x%02x at clock %llu\n", t->erased, t->erased_b, (unsigned long long)clk);
    if (early_token) {
        if (t->run_enable != 0) { err("run_enable non-zero before admission"); return false; }
        if (!wait_until([] { return t->sched_done == 0xFF; }, 40000)) { err("sched_done never rose on all 8 dies"); return false; }
        early_pulse = true; step(); tok_fed = 1;
        printf("  early_token: token 0 (id %u) written at clock %llu with run_enable 0x%02x\n",
               ids[0], (unsigned long long)clk, t->run_enable);
    }
    int idx[N_DIES] = {0};
    int total = int(roots.size());
    for (long i = 0; i < 20000; i++) {
        t->adm_data_valid = 0; t->adm_data_last = 0;
        for (int r = 0; r < N_DIES; r++) if (idx[r] < total) {
            t->adm_data_valid |= uint8_t(1u << r);
            if (idx[r] % 2 == 1) t->adm_data_last |= uint8_t(1u << r);
            for (int j = 0; j < 16; j++) t->adm_data[16 * r + j] = roots[size_t(idx[r])][size_t(j)];
        }
        t->clk = 0; t->eval();
        if (uint8_t(t->admitted | t->revoked) == 0xFF) break;
        uint8_t take = t->adm_data_valid & t->adm_data_ready;
        step();
        for (int r = 0; r < N_DIES; r++) if (bit(take, r)) idx[r]++;
    }
    t->adm_data_valid = 0; t->clk = 0; t->eval();
    printf("  admission: admitted 0x%02x adm_error 0x%02x revoked 0x%02x (clock %llu)\n",
           t->admitted, t->adm_error, t->revoked, (unsigned long long)clk);
    if (t->admitted != 0xFF) { err("admission failed"); return false; }
    if (!wait_until([] { return t->wkey_ready == 0xFF; }, 2000)) { err("wkey_ready never 0xFF"); return false; }
    t->wkey_valid = 0xFF; step(); t->wkey_valid = 0;
    if (!wait_until([] { return t->keyed == 0xFF; }, 20000)) { err("keyed never 0xFF"); return false; }
    printf("  keyed 0x%02x (clock %llu)\n", t->keyed, (unsigned long long)clk);
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;
    uint64_t l0 = clk;
    bool all = wait_until([] { return t->linked == 0xFF || t->revoked != 0; }, 3000000) && t->linked == 0xFF;
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("  link: linked 0x%02x after %llu clocks; run_enable 0x%02x; bring-up took %llu clocks, %.1f s (%.1f clocks/s)\n",
           t->linked, (unsigned long long)(clk - l0), t->run_enable, (unsigned long long)clk, secs, secs > 0 ? double(clk) / secs : 0.0);
    if (!all) { err("not all 8 dies linked"); return false; }
    // Verify bound link_rank == r on all 8 dies
    for (int r = 0; r < N_DIES; r++) {
        int lr = int((t->link_rank >> (3 * r)) & 7u);
        if (lr != r) err("bound link_rank != physical slot r", r);
    }
    for (int r = 0; r < N_DIES; r++) may[r] = true;
    run(4);
    if (t->run_enable != 0xFF) { e4_fails++; err("E4 run_enable not 0xFF after bring-up"); return false; }
    return true;
}

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    Verilated::commandArgs(argc, argv);
    if (argc < 6) {
        fprintf(stderr, "usage: %s IMG_DIR STREAM_DIR IDS KV_LO KV_HI [--tokens N] [--lat L] [--rate R] "
                        "[--maxclk M] [--generation G] [--stop-after C] [--idx-suffix S] [--scenario clean|early_token] "
                        "[--save FILE] [--restore FILE] [--verbose V] [--progress-every N]\n", argv[0]);
        return 2;
    }
    std::string img_dir = argv[1], sdir = argv[2], idsf = argv[3];
    KV_LO = strtoull(argv[4], nullptr, 0);
    KV_HI = strtoull(argv[5], nullptr, 0);
    uint64_t MAXCLK = 40000000ull, STOP_AFTER = 0;
    uint32_t GEN = 1;
    std::string idx_suffix = ".img.idx", sc = "clean", save_file, restore_file;

    for (int i = 6; i + 1 < argc; i += 2) {
        std::string k = argv[i];
        if (k == "--tokens") TOKENS = atoi(argv[i + 1]);
        else if (k == "--lat") LAT = atoi(argv[i + 1]);
        else if (k == "--rate") RATE = atof(argv[i + 1]);
        else if (k == "--maxclk") MAXCLK = strtoull(argv[i + 1], nullptr, 0);
        else if (k == "--generation") GEN = uint32_t(strtoul(argv[i + 1], nullptr, 0));
        else if (k == "--stop-after") STOP_AFTER = strtoull(argv[i + 1], nullptr, 0);
        else if (k == "--idx-suffix") idx_suffix = argv[i + 1];
        else if (k == "--scenario") sc = argv[i + 1];
        else if (k == "--save") save_file = argv[i + 1];
        else if (k == "--restore") restore_file = argv[i + 1];
        else if (k == "--verbose") VERB = atoi(argv[i + 1]);
        else if (k == "--progress-every") PROGRESS_EVERY = strtoull(argv[i + 1], nullptr, 0);
        else { fprintf(stderr, "unknown option %s\n", k.c_str()); return 2; }
    }
    if (sc != "clean" && sc != "early_token") { fprintf(stderr, "unknown scenario %s\n", sc.c_str()); return 2; }
    early_token = (sc == "early_token");
#ifndef TB_SAVABLE
    if (!save_file.empty() || !restore_file.empty()) { fprintf(stderr, "--save / --restore need SAVABLE=1\n"); return 2; }
#endif

    // Demo weight key 0xa0..0xbf (never the lab key)
    for (int i = 0; i < 32; i++) KEY[i] = uint8_t(0xa0 + i);
    for (int w = 0; w < 8; w++) {
        uint32_t v = 0;
        for (int j = 0; j < 4; j++) v |= uint32_t(KEY[31 - (4 * w + j)]) << (8 * j);
        KEY_BE_WORDS[w] = v;
    }
    hex_bytes(MODEL_HEX, MODEL_ID, 32);
    hex_bytes(LAYOUT_HEX, LAYOUT_ID, 32);

    // Check the command-line fence against the same bytes as the schedule.
    uint64_t bound_lo, bound_hi;
    if (!(std::ifstream("fence.txt") >> bound_lo >> bound_hi) || KV_LO != bound_lo || KV_HI != bound_hi) {
        fprintf(stderr, "Unexpected Ergo K/V fence\n");
        return 2;
    }
    // Load all 8 die images
    for (int r = 0; r < N_DIES; r++) {
        std::string ip = img_dir + "/die" + std::to_string(r) + ".img";
        std::string xp = img_dir + "/die" + std::to_string(r) + idx_suffix;
        if (!verify_ergo_input(r, ip, xp)) {
            fprintf(stderr, "Ergo identity mismatch for rank %d\n", r);
            return 2;
        }
        dmem[r].init(r, ip, xp);
    }

    // Load golden stream for all 8 dies
    size_t slen = 0;
    sbin = map_file(sdir + "/die_stream.bin", slen);
    {
        std::ifstream f(sdir + "/die_stream.idx");
        if (!f) { fprintf(stderr, "cannot open %s/die_stream.idx\n", sdir.c_str()); return 2; }
        std::string line;
        while (std::getline(f, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream s(line);
            std::string kind, name, dt;
            int L, st, tk, d;
            GRec g;
            s >> kind >> name >> L >> st >> tk >> d >> dt >> g.count >> g.off;
            if (kind == "G") grec[gkey(L, st, tk, d)] = g;
            else vrec[name + " " + std::to_string(L) + " " + std::to_string(tk) + " " + std::to_string(d)] = g;
        }
    }
    {
        std::ifstream f(idsf);
        uint32_t v;
        while (f >> v) ids.push_back(v);
        if (int(ids.size()) < TOKENS) { fprintf(stderr, "ids %zu < %d\n", ids.size(), TOKENS); return 2; }
    }
    {
        std::ifstream f("src/test-roots.hex");
        std::string line;
        while (std::getline(f, line)) {
            if (line.size() < 128) continue;
            std::vector<uint32_t> b(16);
            for (int j = 0; j < 16; j++) b[size_t(15 - j)] = uint32_t(std::stoul(line.substr(size_t(8 * j), 8), nullptr, 16));
            roots.push_back(b);
        }
        if (roots.size() != 4) { fprintf(stderr, "need src/test-roots.hex (4 beats)\n"); return 2; }
    }

    printf("S8 8-real-die card simulation: scenario %s; images %s/die{0..7}.img (%zu regions/die); stream %zu G records; "
           "tokens %d; lat %d; rate %.3f; KV [%llu, %llu); generation %u\n",
           sc.c_str(), img_dir.c_str(), dmem[0].regs.size(), grec.size(), TOKENS, LAT, RATE,
           (unsigned long long)KV_LO, (unsigned long long)KV_HI, GEN);

    t = new Vergo_card_s8_tb;
    for (int w = 0; w < 8; w++) {
        t->wkey[w] = KEY_BE_WORDS[w];
        t->kv_emulation_seed[w] = 0x506c0de0u + uint32_t(w);
    }
    t->rst_n = 0; t->live = 0xFF; t->go = 0xFF;
    t->adm_data_valid = 0; t->adm_data_last = 0;
    t->wkey_valid = 0; t->link_bind_valid = 0;
    t->emu_salt = 0x3000; t->ses_generation = GEN;
    t->tok_we = 0; t->tok_id = 0; t->token_ready = 0xFF;
    t->kv_wr_ready = 0xFF; t->kv_wr_ack_valid = 0; t->kv_wr_ack_error = 0;

    sim_t0 = std::chrono::steady_clock::now();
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
        up = (t->linked == 0xFF && t->run_enable == 0xFF);
        for (int r = 0; r < N_DIES; r++) may[r] = up;
        printf("restored checkpoint %s: linked 0x%02x run_enable 0x%02x\n", restore_file.c_str(), t->linked, t->run_enable);
#endif
    } else {
        run(5);
        t->rst_n = 1;
        printf("bring-up (all 8 real dies)\n");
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
        feeding = true;
        last_progress = clk;
        if (early_token) tok_clk0 = clk;
        while (!all_dies_released(TOKENS) && (clk - clk_up < MAXCLK) && !stop_fault) {
            step();
            if (STOP_AFTER) {
                bool done_enough = true;
                for (int r = 0; r < N_DIES; r++) if (colls_done[r] < STOP_AFTER) done_enough = false;
                if (done_enough) break;
            }
            if (clk - last_progress > 400000) {
                printf("clk %llu NO PROGRESS for 400000 clocks: die0 layer %d pc %d, starved 0x%02x, col_prepared 0x%02x, obs_busy 0x%02x\n",
                       (unsigned long long)clk, last_layer0, last_pc0, t->starved, t->col_prepared, t->obs_busy);
                errors++;
                break;
            }
        }
    }

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - sim_t0).count();
    uint64_t tot_tx = 0, tot_tx_bad = 0, tot_rx = 0, tot_rx_bad = 0, tot_c1_bad = 0;
    uint64_t tot_beats = 0, tot_tags = 0, tot_kv_rd = 0, tot_sealed = 0;
    uint64_t tot_miss = 0, tot_tag_miss = 0, tot_kv_wr = 0, tot_kv_rec = 0, tot_kv_bad = 0, tot_i2_bad = 0;
    for (int r = 0; r < N_DIES; r++) {
        tot_tx += tx_words_checked[r]; tot_tx_bad += tx_bad_words[r];
        tot_rx += rx_words_checked[r]; tot_rx_bad += rx_bad_words[r];
        tot_c1_bad += c1_bad[r];
        tot_beats += dmem[r].beats_in; tot_tags += dmem[r].tags_in;
        tot_kv_rd += dmem[r].kv_beats_in; tot_sealed += dmem[r].pages_sealed;
        tot_miss += dmem[r].miss_reads; tot_tag_miss += dmem[r].miss_tag_reads;
        tot_kv_wr += dmem[r].kv_writes; tot_kv_rec += dmem[r].kv_records;
        tot_kv_bad += dmem[r].kv_bad; tot_i2_bad += dmem[r].i2_bad;
    }

    printf("\n=== S8 EIGHT-REAL-DIE SUMMARY ===\n");
    printf("total clocks %llu (%llu after bring-up); wall %.1f s (%.1f clocks/s)\n",
           (unsigned long long)clk, (unsigned long long)(clk - clk_up), secs, secs > 0 ? double(clk) / secs : 0.0);
    for (size_t k = 0; k < step_clocks_hist.size(); k++) {
        printf("  token %zu: value %u (gold %d); per-die clocks:", k, step_token_hist[k], golden_token_for(int(k)));
        for (int r = 0; r < N_DIES; r++) printf(" d%d=%llu", r, (unsigned long long)step_clocks_hist[k][size_t(r)]);
        printf("\n");
    }
    printf("per-die breakdown:\n");
    for (int r = 0; r < N_DIES; r++) {
        printf("  die %d: tokens %d/%d | colls req %llu done %llu c1_bad %llu | tx_words %llu (bad %llu) | rx_words %llu (bad %llu) | "
               "mem_miss %llu tag_miss %llu kv_wr %llu (%llu rec, bad %llu) req_no_en %llu\n",
               r, tok_out_cnt[r], TOKENS, (unsigned long long)colls_req[r], (unsigned long long)colls_done[r],
               (unsigned long long)c1_bad[r], (unsigned long long)tx_words_checked[r], (unsigned long long)tx_bad_words[r],
               (unsigned long long)rx_words_checked[r], (unsigned long long)rx_bad_words[r],
               (unsigned long long)dmem[r].miss_reads, (unsigned long long)dmem[r].miss_tag_reads,
               (unsigned long long)dmem[r].kv_writes, (unsigned long long)dmem[r].kv_records,
               (unsigned long long)dmem[r].kv_bad, (unsigned long long)dmem[r].i2_bad);
    }
    printf("collectives totals: tx_words %llu (bad %llu), rx_words %llu (bad %llu), c1_bad %llu\n",
           (unsigned long long)tot_tx, (unsigned long long)tot_tx_bad,
           (unsigned long long)tot_rx, (unsigned long long)tot_rx_bad, (unsigned long long)tot_c1_bad);
    printf("clocks per collective (all 8 dies, request accepted to done), by words per die:\n");
    for (const auto& kv : by_words) {
        printf("  %3d words: %llu die-collectives, %llu to %llu clocks, mean %.1f\n", kv.first,
               (unsigned long long)kv.second.n, (unsigned long long)kv.second.mn, (unsigned long long)kv.second.mx,
               double(kv.second.sum) / double(kv.second.n));
    }
    printf("controls (E1..E4, P1..P3): E1 %llu checks (%llu fail), E2 %llu (%llu fail), E3 %llu (%llu fail), "
           "E4 %llu releases (%llu fail), P1-P3 %llu (%llu fail)\n",
           (unsigned long long)e1_checks, (unsigned long long)e1_fails,
           (unsigned long long)e2_checks, (unsigned long long)e2_fails,
           (unsigned long long)e3_checks, (unsigned long long)e3_fails,
           (unsigned long long)e4_checks, (unsigned long long)e4_fails,
           (unsigned long long)p_checks, (unsigned long long)p_fails);
    printf("memory totals: weight beats %llu, tag beats %llu, K/V reads %llu, pages sealed %llu, "
           "reads outside regions %llu, tag reads outside regions %llu, K/V writes %llu (%llu records, outside fence %llu), "
           "requests without run_enable %llu\n",
           (unsigned long long)tot_beats, (unsigned long long)tot_tags, (unsigned long long)tot_kv_rd,
           (unsigned long long)tot_sealed, (unsigned long long)tot_miss, (unsigned long long)tot_tag_miss,
           (unsigned long long)tot_kv_wr, (unsigned long long)tot_kv_rec, (unsigned long long)tot_kv_bad,
           (unsigned long long)tot_i2_bad);

    bool reached = STOP_AFTER ? true : all_dies_released(TOKENS);
    if (STOP_AFTER) {
        for (int r = 0; r < N_DIES; r++) if (colls_done[r] < STOP_AFTER) reached = false;
    }
    bool pass = up && errors == 0 && reached;
    printf("%s (errors %llu)%s\n", pass ? "PASS" : "FAIL", (unsigned long long)errors,
           STOP_AFTER ? " [stopped after requested collectives: not a full token]" : "");
    t->final();
    delete t;
    return pass ? 0 : 1;
}
