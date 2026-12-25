// tb_hide: core-level bench for EXPERT_HIDE of rtl/ergo_die.sv.
//
// Top: ergo_die with OPENER = 0 (fold lanes) at N_LANES lanes. NOT in this bench: ergo_vec, ergo_kv_path, the page
// openers, the die link. This bench is everything outside the core:
//   memory     in-order reads per lane, latency --lat clocks, at most --rate beats (or tag beats) per lane and clock
//              (a credit of R per clock, at most 2 banked, as sim/tb_top3.cpp; 0 = no limit). The plaintext of a beat
//              is the pure function plain_beat(lane, addr): 32 finite BF16 values. A tag request is answered with
//              the fold of each of its pages (what ergo_stream_lane checks).
//   schedule   the words of sim/sched_rom.py (sched.hex), written through cfg_we.
//   vector path  a MODEL with the same dependence between regions as ergo_vec's program (rtl/ergo_vec.sv, function
//              `prog` and `vec_ok`), each computation replaced by a fixed number of clocks: the flags f_xn, f_o, f_x,
//              f_dd, f_sd, f_ed[slot], f_hd, the row and data events that the program waits for (last row of a
//              region, with the slot for expert regions; the const pages), the expert loops over k = 0..7 in order,
//              and the route sent --t-score clocks after the router region. The clock counts are options (--te and
//              so on); the defaults are read from ergo_vec.sv with VW = 16 and the 16-unit
//              link. Activation codes are a pure function of (position, layer, role, slot, beat), given one
//              clock after the core asks, as the code store's read register does.
//   K/V path   always ready (kv_ok, kv_beat_ready, reg_ready, kv_wr_idle = 1); qk_last from the model.
//   routes     ROUTES file: one line "token layer e0 .. e7" (ascending) per MoE layer of each token.
//
// What it records:
//   trace      every request (clock, lane, tag flag, address) goes into hashes: of the whole run (clocks from go), of
//              each token (clocks from the token's first embedding request) and of each MoE layer's expert requests
//              (those whose address is in the layer's expert area or expert const area; clocks from the first of
//              them). Each has a second hash without the clocks (per lane, in order). --dump FILE writes lane
//              --dump-lane's requests as text.
//   rows/data  --rows PREFIX writes PREFIX.rows (every row: token, layer, role, kind, slot, index, last, hash of the
//              128 sums and LSBs) and PREFIX.data (every data beat: token, layer, role, slot, sel, beat, hash of all
//              lanes' beats). No clocks in them: two builds with the same function give the same files.
//   dummy use  (reads the core's internal mac, c and table writes, exposed by sim/hide.vlt) a clock with mac or
//              data_valid while the region at the consumer's head is an expert region of an expert not in the
//              bench's route is an error.
//   cost       clocks, consumed beats and lane-0 requests per layer and per token.
// Exit: 0 pass; 1 a check failed or the run did not finish; 3 the core raised hide_fault (expected by --expect-fault).
//
// HIDE_OPEN (sim/build_hide.sh with OPEN=1): the core is built with OPENER = 1 and
// ROOT_CHECK = 1, so the page openers and ergo_page_check are in it, together with EXPERT_HIDE. The memory then
// serves every weight page sealed with AES-256-GCM (OpenSSL, as sim/tb_page_check.cpp: page number {rank 0, lane,
// page index}, MODEL and LAYOUT in the AAD) over the same plaintext plain_beat(lane, addr); K/V record regions are
// served as plaintext (the openers pass them through). Before go the bench computes the admitted root table of
// every page index of the layout's weight regions (two runs: below the expert area, and the expert area) with the
// definitions of sim/page_roots.py (checked against it with --roots-check FILE), loads it through root_load_* with
// one verdict (root_block_ok) per block of ROOTS_PER_BLOCK roots, raises root_admitted and gives the lane key.
// Every page then passes its tag and its slice root before a lane releases it. A root_fault is a failure; the run
// prints the page check's slices granted. --tamper-page LANE PAGE serves that page resealed over other plaintext
// (the control: it must fault with the check, cause bit 0).
//
//   ./Vergo_die run.cfg sched.hex ROUTES [--tokens 2] [--rate 1.04] [--lat 20] [--rows PREFIX] [--dump FILE]
//       [--dump-lane 0] [--te 926] [--tc 1006] [--tgqe 740] [--t-score 1390] [--expect-fault CAUSEBIT] [--maxclk M]
//       [--route-delay N]    the route reaches the core N clocks later than the model sends it (the model does not wait:
//                            a case the real vector path cannot produce; it exercises hide_cause[0])
//       [--stop-layer L]     end the run (as a pass, if nothing failed) when token 0 reaches layer L's const region
//       [--rail MODE --rail-at C]   (a core with go_n, GO_RAILS; the page check, the go pair at its point of use) one single
//                            fault on one rail of the run pair, from clock C on (0 = from reset), and the board's decision:
//                              off-t1  decision off (go 0, go_n 1) all run; go stuck at 1
//                              off-f0  decision off all run; go_n stuck at 0
//                              drop-t1 decision on until C, then off (the board withdraws go); go stuck at 1 from C
//                              on-t0   decision on; go stuck at 0 from C
//                              on-f1   decision on; go_n stuck at 1 from C
//                              on-none decision on, no fault (the control of the window: requests go on, no fault)
//                            Pass (exit 4, RAIL_TEST_PASS): the core's fault rises within 2 clocks of the fault (go_rail_bad)
//                            and no lane makes a request from clock C + 2 on (a lane's requests are gated by go, so this is
//                            the pair's AND at work; the fault itself only stops the consumer); for on-none: no fault and
//                            requests after C + 2. The run ends at C + 20,000.
//       [--allow-unsorted 1] accept a ROUTES line that is not ascending (exercises hide_cause[3])
//       [--vec-trace 1]      print the vector-path model's step changes (VEC lines)
#include "Vergo_die.h"
#include "Vergo_die___024root.h"
#include "Vergo_die_ergo_die.h"
#include "verilated.h"
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <type_traits>
#include <vector>

#ifndef N_LANES
#define N_LANES 128
#endif
#ifdef HIDE_OPEN
#include <openssl/evp.h>
#endif
#ifndef ACC
#define ACC 48
#endif
static const int N = N_LANES;
static int PAGE = 68;

static inline uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
// The plaintext of the beat at (lane, addr): 32 finite BF16 values, |x| in [2^-7, 2^4). A pure function, so that a
// sealing layer can be put on top of it later.
static void plain_beat(int lane, uint64_t addr, uint64_t w[8]) {
    for (int j = 0; j < 8; j++) {
        uint64_t z = mix((uint64_t(lane) << 48) ^ (addr << 4) ^ uint64_t(j) ^ 0xbf16), v = 0;
        for (int h = 0; h < 4; h++) {
            uint64_t s = (z >> (16 * h)) & 0xFFFF;
            uint64_t e = 120 + (s >> 8) % 11;
            v |= (((s & 0x8000) | (e << 7) | (s & 0x7F)) & 0xFFFF) << (16 * h);
        }
        w[j] = v;
    }
}
#ifdef HIDE_OPEN
// ---------------- sealing and page roots (HIDE_OPEN) ----------------
static uint8_t KEY[32], MODEL_ID[32], LAYOUT_ID[32];
static long TAMPER_LANE = -1, TAMPER_PAGE = -1;
static EVP_CIPHER_CTX* ectx;
struct Sealed { std::vector<uint8_t> ct; uint8_t tag[16]; };
static void page_plain(int lane, uint64_t lp, uint8_t* pt, bool served) {   // served: the memory's copy (with --tamper-page)
    uint64_t w[8];
    for (int b = 0; b < PAGE; b++) {
        plain_beat(lane, lp * uint64_t(PAGE) + uint64_t(b), w);
        if (served && lane == TAMPER_LANE && long(lp) == TAMPER_PAGE) w[3] ^= 0x0001000100010001ULL;   // other weights, same shape
        memcpy(pt + 64 * b, w, 64);
    }
}
static std::map<uint64_t, Sealed> seal_cache;      // a few pages per lane (requests are in order per lane)
static const Sealed& seal(int lane, uint64_t lp) {
    uint64_t key = (uint64_t(lane) << 32) | lp;
    auto it = seal_cache.find(key);
    if (it != seal_cache.end()) return it->second;
    if (seal_cache.size() > size_t(64 * N)) seal_cache.clear();
    Sealed s; s.ct.resize(size_t(PAGE) * 64);
    std::vector<uint8_t> pt(size_t(PAGE) * 64); uint8_t iv[12] = {0}, aad[99];
    page_plain(lane, lp, pt.data(), true);
    uint32_t pid = (0u << 29) | (uint32_t(lane) << 22) | uint32_t(lp);
    for (int k = 0; k < 4; k++) iv[8 + k] = uint8_t(pid >> (24 - 8 * k));
    memcpy(aad, "NDIE-IMMUTABLE-PAGE-v1", 23); memcpy(aad + 23, MODEL_ID, 32); memcpy(aad + 55, LAYOUT_ID, 32);
    memset(aad + 87, 0, 8); for (int k = 0; k < 4; k++) aad[95 + k] = uint8_t(pid >> (24 - 8 * k));
    int n = 0;
    EVP_EncryptInit_ex(ectx, EVP_aes_256_gcm(), nullptr, KEY, iv);
    EVP_EncryptUpdate(ectx, nullptr, &n, aad, 99);
    EVP_EncryptUpdate(ectx, s.ct.data(), &n, pt.data(), PAGE * 64);
    EVP_EncryptFinal_ex(ectx, s.ct.data() + n, &n);
    EVP_CIPHER_CTX_ctrl(ectx, EVP_CTRL_GCM_GET_TAG, 16, s.tag);
    return seal_cache[key] = s;
}
// SHA-256 compression (FIPS 180-4), state and block as 32-bit words
static const uint32_t SK[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
static const uint32_t SIV[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
static inline uint32_t ror(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static void compress(uint32_t st[8], const uint32_t blk[16]) {
    uint32_t w[64]; memcpy(w, blk, 64);
    for (int t = 16; t < 64; t++) w[t] = w[t - 16] + (ror(w[t - 15], 7) ^ ror(w[t - 15], 18) ^ (w[t - 15] >> 3)) + w[t - 7] + (ror(w[t - 2], 17) ^ ror(w[t - 2], 19) ^ (w[t - 2] >> 10));
    uint32_t a = st[0], b = st[1], c = st[2], d = st[3], e = st[4], f = st[5], g = st[6], h = st[7];
    for (int t = 0; t < 64; t++) {
        uint32_t t1 = h + (ror(e, 6) ^ ror(e, 11) ^ ror(e, 25)) + ((e & f) ^ (~e & g)) + SK[t] + w[t];
        uint32_t t2 = (ror(a, 2) ^ ror(a, 13) ^ ror(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    st[0] += a; st[1] += b; st[2] += c; st[3] += d; st[4] += e; st[5] += f; st[6] += g; st[7] += h;
}
// sim/page_roots.py: a beat as a block is its 64 bytes in reverse order, read as big-endian words
static void beat_block(const uint8_t* beat, uint32_t blk[16]) {
    for (int i = 0; i < 16; i++) { const uint8_t* m = beat + 63 - 4 * i; blk[i] = uint32_t(m[0]) << 24 | uint32_t(m[-1]) << 16 | uint32_t(m[-2]) << 8 | uint32_t(m[-3]); }
}
static void page_root(int lane, uint64_t lp, uint32_t out[8]) {
    std::vector<uint8_t> pt(size_t(PAGE) * 64); page_plain(lane, lp, pt.data(), false);   // the admitted roots: the honest image
    uint32_t dig[8][8], blk[16];
    for (int j = 0; j < 8; j++) {
        memcpy(dig[j], SIV, 32);
        for (int i = j * PAGE / 8; i < (j + 1) * PAGE / 8; i++) { beat_block(pt.data() + 64 * i, blk); compress(dig[j], blk); }
    }
    uint32_t h[16] = {0x4552474f, 0x2d504147, 0x452d524f, 0x4f542d31, uint32_t(PAGE), (0u << 29) | (uint32_t(lane) << 22) | uint32_t(lp), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    memcpy(out, SIV, 32); compress(out, h);
    for (int m = 0; m < 8; m += 2) { memcpy(blk, dig[m], 32); memcpy(blk + 8, dig[m + 1], 32); compress(out, blk); }
}
static void slice_root(uint64_t p, uint32_t out[8]) {
    const int lv = N > 1 ? N / 2 : 1, ss = lv >= 16 ? lv / 8 : 1;
    std::vector<uint32_t> r(size_t(2 * lv) * 8, 0);
    for (int l = 0; l < N; l++) page_root(l, p, &r[size_t(l) * 8]);
    std::vector<uint32_t> dig(size_t(ss + (ss % 2)) * 8, 0);
    for (int j = 0; j < ss; j++) {
        uint32_t* d = &dig[size_t(j) * 8]; memcpy(d, SIV, 32);
        for (int m = j * lv / ss; m < (j + 1) * lv / ss; m++) compress(d, &r[size_t(m) * 16]);
    }
    uint32_t h[16] = {0x4552474f, 0x2d534c49, 0x43452d52, 0x4f4f5431, uint32_t(N), uint32_t(p), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, blk[16];
    memcpy(out, SIV, 32); compress(out, h);
    for (size_t m = 0; m < dig.size() / 8; m += 2) { memcpy(blk, &dig[m * 8], 32); memcpy(blk + 8, &dig[(m + 1) * 8], 32); compress(out, blk); }
}
#endif
struct Hash {   // a chained 128-bit mix (not cryptographic; two different traces collide with chance about 2^-64 per half)
    uint64_t a = 0x243f6a8885a308d3ULL, b = 0x13198a2e03707344ULL, n = 0;
    void add(uint64_t x) { a = mix(a ^ x); b = mix(b + (x * 0x9e3779b97f4a7c15ULL) + n); n++; }
    std::string hex() const { char s[40]; snprintf(s, sizeof s, "%016llx%016llx", (unsigned long long)a, (unsigned long long)b); return s; }
};

// ---------------- layout (run.cfg of sim/token_shapes.py) ----------------
struct Role { uint64_t off = 0, beats = 0, rows = 0, rb = 0, rep = 0, sb = 0, kind = 0; int cmw = 0; };
static std::map<int, Role> roles;
static std::map<std::string, uint64_t> K;
static int LAYERS, DENSE;

struct Cls { int area; int layer; int expert; };   // area: 0 dense/moe weights, 1 head, 2 emb, 3 lconst, 4 econst, 5 expert, 6 kv, 7 other
static Cls classify(uint64_t a) {
    if (a >= K["kv_base"]) return {6, int((a - K["kv_base"]) / std::max<uint64_t>(K["kv_s"], 1)), -1};
    if (a >= K["ebase"]) { uint64_t o = a - K["ebase"]; return {5, int(o / K["estride"]), int((o % K["estride"]) / K["eregion"])}; }
    if (a >= K["econst_base"]) return {4, int((a - K["econst_base"]) / K["econst_stride"]), -1};
    if (a >= K["lconst_base"]) return {3, int((a - K["lconst_base"]) / roles[16].beats), -1};
    if (a >= K["emb_base"]) return {2, 0, -1};
    if (a >= K["head_base"]) return {1, LAYERS, -1};
    if (a >= K["moe_base"] && K["layer_stride"]) return {0, DENSE + int((a - K["moe_base"]) / K["layer_stride"]), -1};
    return {0, K["l0_stride"] ? int((a - K["l0_base"]) / K["l0_stride"]) : 0, -1};
}

// ---------------- the vector path model ----------------
struct VecModel {
    // clocks of each computation (defaults: ergo_vec.sv with VW = 16, NC = 64; link 583 / 933 / 1,484 clocks for 1 / 64 /
    // 128 words with 16 units and about 600 for 16 or 32 words)
    long T_SSQ = 852, T_NMUL = 72, T_GATE = 75, T_COMB = 78, T_GQ64 = 1200, T_GQ128 = 2004, T_GQE = 740, T_SCORE = 1390;
    long T_QK = 700, T_AO = 300, T_ROPE = 12032, T_HEAD = 620;
    long T_E = -1, T_C = -1;                                // per-expert tail and the layer's tail (derived unless given)
    int n_layers = 0, dense = 0;
    // state
    int pc = 0, k = 0, layer = 0; long dly = 0; bool dly_on = false;
    bool emb_loaded = false, lc_loaded = false, rtr_done = false, rope_ok = false;
    bool f_xn = false, f_o = false, f_x = false, f_dd = false, f_sd = false, f_hd = false;
    bool rd_qkv = false, rd_o = false, rd_dup = false, rd_ddn = false, rd_sup = false, rd_sdn = false, rd_head = false;
    uint8_t f_ed = 0, rd_eup = 0, rd_edn = 0, ec_loaded = 0;
    long rope_at = -1;
    std::multimap<uint64_t, int> ev;                        // clock -> event code (delayed flag sets)
    // outputs of this clock
    bool qk_last = false, route_go = false, tok_done = false;
    void init() { if (T_E < 0) T_E = T_SSQ + T_NMUL + 2; if (T_C < 0) T_C = T_COMB + T_SSQ + T_GATE + 1; }
    bool vec_ok(int role, int slot) const {
        switch (role) {
            case 14: return pc == 0 && !emb_loaded;
            case 16: return pc == 1 && !lc_loaded;
            case 0: return f_xn;
            case 3: return f_o;
            case 4: case 5: case 11: return f_x;
            case 12: return f_dd;
            case 6: case 7: case 17: return f_sd;
            case 8: return (f_ed >> (slot & 7)) & 1;
            case 13: return f_hd;
            default: return false;
        }
    }
    void clear_flags() {
        f_xn = f_o = f_x = f_dd = f_sd = f_hd = false; f_ed = 0;
        rd_qkv = rd_o = rd_dup = rd_ddn = rd_sup = rd_sdn = rd_head = false; rd_eup = rd_edn = 0; rtr_done = false; ec_loaded = 0;
    }
    bool wait(long n) {                                     // true when n clocks have passed in this step
        if (!dly_on) { dly_on = true; dly = n; }
        if (dly > 0) { dly--; return false; }
        dly_on = false; return true;
    }
    // one clock: the events sampled before this edge have been applied by the caller
    void step(uint64_t clk) {
        qk_last = route_go = tok_done = false;
        for (auto it = ev.begin(); it != ev.end() && it->first <= clk; it = ev.erase(it)) {
            int c = it->second;
            if (c == 0) rd_qkv = true; else if (c == 3) rd_o = true; else if (c == 12) rd_ddn = true; else if (c == 6) rd_sdn = true;
            else if (c == 11) rd_dup = true; else if (c == 5) rd_sup = true; else if (c == 13) rd_head = true;
            else if (c == 4) rtr_done = true;
            else if (c >= 100 && c < 108) rd_eup |= uint8_t(1u << (c - 100));
            else if (c >= 200 && c < 208) rd_edn |= uint8_t(1u << (c - 200));
        }
        if (rope_at >= 0 && long(clk) >= rope_at) { rope_ok = true; rope_at = -1; }
        const bool is_dense = layer < dense;
        switch (pc) {
            case 0: if (emb_loaded) { emb_loaded = false; layer = 0; pc = 1; } break;
            case 1: if (lc_loaded) { lc_loaded = false; pc = (layer == n_layers) ? 40 : 2; } break;
            case 2: if (wait(T_SSQ + T_NMUL + T_GQ64)) { f_xn = true; pc = 3; } break;
            case 3: if (rd_qkv) pc = 4; break;
            case 4: if (rope_ok && wait(T_QK)) { qk_last = layer + 1 == n_layers; pc = 5; } break;
            case 5: if (wait(T_AO + T_GQ64)) { f_o = true; pc = 6; } break;
            case 6: if (rd_o) pc = 7; break;
            case 7: if (wait(T_SSQ + T_GATE + T_SSQ + T_NMUL + T_GQ64)) { f_x = true; pc = is_dense ? 10 : 20; } break;
            case 10: if (rd_dup) pc = 11; break;
            case 11: if (wait(2 * T_GQ128)) { f_dd = true; pc = 12; } break;
            case 12: if (rd_ddn) pc = 13; break;
            case 13: if (wait(T_SSQ + T_GATE + 1)) pc = 30; break;
            case 20: if (rtr_done) pc = 21; break;
            case 21: if (wait(T_SCORE)) { route_go = true; pc = 22; } break;
            case 22: if (wait(8)) pc = 23; break;                    // the eight route_we clocks
            case 23: if (rd_sup) pc = 24; break;
            case 24: if (wait(T_GQ64)) { f_sd = true; pc = 25; } break;
            case 25: if (rd_sdn) pc = 26; break;
            case 26: if (wait(T_SSQ + T_NMUL)) { k = 0; pc = 27; } break;
            case 27: if ((rd_eup >> k) & 1) pc = 28; break;
            case 28: if (wait(T_GQE)) { f_ed |= uint8_t(1u << k); if (k == 7) { k = 0; pc = 31; } else { k++; pc = 27; } } break;
            case 31: if (((rd_edn >> k) & 1) && ((ec_loaded >> k) & 1)) pc = 32; break;
            case 32: if (wait(T_E)) { if (k == 7) { k = 0; pc = 33; } else { k++; pc = 31; } } break;
            case 33: if (wait(T_C)) pc = 30; break;
            case 30: clear_flags(); layer++; pc = 1; break;          // O_NEXT
            case 40: if (wait(T_SSQ + T_NMUL + T_GQ64)) { f_hd = true; pc = 41; } break;
            case 41: if (rd_head) pc = 42; break;
            case 42: if (wait(T_HEAD)) { tok_done = true; clear_flags(); pc = 0; } break;
        }
    }
};

struct Req { bool tag; uint32_t addr; uint64_t ready; };
struct Seg { bool open = false; uint64_t c0 = 0, last = 0, reqs = 0, beats0 = 0, tags0 = 0; Hash ht; std::vector<Hash> ha; std::bitset<256> ex; };
// a port of N or more bits is a VlWide at 128 lanes and an integer at 8 lanes
template <std::size_t W> static inline uint32_t& word(VlWide<W>& x, int i) { return x[i]; }
template <class T, typename std::enable_if<std::is_integral<T>::value, int>::type = 0> static inline T& word(T& x, int) { return x; }
template <class P> static inline bool pbit(P& x, int i) { return (uint32_t(word(x, i >> 5)) >> (i & 31)) & 1; }
template <class P> static inline void pset(P& x, int i, bool v) { uint32_t m = 1u << (i & 31); word(x, i >> 5) = (uint32_t(word(x, i >> 5)) & ~m) | (v ? m : 0); }

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    Verilated::commandArgs(argc, argv);
    if (argc < 4) { fprintf(stderr, "usage: %s run.cfg sched.hex ROUTES [options]\n", argv[0]); return 2; }
    bool VEC_TRACE = false;
    std::string RAIL; uint64_t RAIL_AT = 0;
#ifdef HIDE_OPEN
    std::string roots_check;
#endif
    int TOKENS = 2, LAT = 20, DUMP_LANE = 0, EXPECT_FAULT = -1; long ROUTE_DELAY = 0; bool UNSORTED = false, stopped = false; int STOP_LAYER = -1; double RATE = 1.04; uint64_t MAXCLK = 20000000ull;
    std::string rows_prefix, dump_file;
    VecModel vm; int vec_tok = 0;
    for (int i = 4; i + 1 < argc; i += 2) {
        std::string k = argv[i]; const char* v = argv[i + 1];
        if (k == "--tokens") TOKENS = atoi(v);
        else if (k == "--rate") RATE = atof(v);
        else if (k == "--lat") LAT = atoi(v);
        else if (k == "--rows") rows_prefix = v;
        else if (k == "--dump") dump_file = v;
        else if (k == "--dump-lane") DUMP_LANE = atoi(v);
        else if (k == "--te") vm.T_E = atol(v);
        else if (k == "--tc") vm.T_C = atol(v);
        else if (k == "--tgqe") vm.T_GQE = atol(v);
        else if (k == "--t-score") vm.T_SCORE = atol(v);
        else if (k == "--expect-fault") EXPECT_FAULT = atoi(v);
        else if (k == "--route-delay") ROUTE_DELAY = atol(v);
        else if (k == "--stop-layer") STOP_LAYER = atoi(v);
        else if (k == "--allow-unsorted") UNSORTED = atoi(v) != 0;
        else if (k == "--maxclk") MAXCLK = strtoull(v, nullptr, 0);
        else if (k == "--vec-trace") VEC_TRACE = atoi(v) != 0;
        else if (k == "--rail") RAIL = v;
        else if (k == "--rail-at") RAIL_AT = strtoull(v, nullptr, 0);
#ifdef HIDE_OPEN
        else if (k == "--roots-check") roots_check = v;
        else if (k == "--tamper-page") { TAMPER_LANE = atol(v); if (i + 2 < argc) { TAMPER_PAGE = atol(argv[i + 2]); i++; } }
#endif
        else { fprintf(stderr, "unknown option %s\n", k.c_str()); return 2; }
    }
    {   // layout
        std::ifstream f(argv[1]); std::string line;
        if (!f) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }
        while (std::getline(f, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream s(line); std::string k; s >> k;
            if (k == "param") { std::string a; std::string b; s >> a >> b; if (a == "layers") LAYERS = atoi(b.c_str()); if (a == "lanes" && atoi(b.c_str()) != N) { fprintf(stderr, "layout lanes %s != build %d\n", b.c_str(), N); return 2; } }
            else if (k == "role") { int id; std::string nm; Role r; s >> id >> nm >> r.off >> r.beats >> r.rows >> r.rb >> r.rep >> r.sb >> r.kind >> r.cmw; roles[id] = r; }
            else { uint64_t v; if (s >> v) K[k] = v; }
        }
        DENSE = int(K["dense_layers"]); PAGE = int(K["page"]);
    }
    std::vector<uint64_t> sched;
    { std::ifstream f(argv[2]); std::string line; while (std::getline(f, line)) if (!line.empty()) sched.push_back(strtoull(line.c_str(), nullptr, 16)); }
    std::map<std::pair<int, int>, std::array<int, 8>> routes;
    {
        std::ifstream f(argv[3]); std::string line;
        if (!f) { fprintf(stderr, "cannot read %s\n", argv[3]); return 2; }
        while (std::getline(f, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream s(line); int t, L; std::array<int, 8> e; s >> t >> L; for (int j = 0; j < 8; j++) s >> e[j];
            for (int j = 1; j < 8 && !UNSORTED; j++) if (e[j] <= e[j - 1]) { fprintf(stderr, "route not ascending: %s\n", line.c_str()); return 2; }
            routes[{t, L}] = e;
        }
    }
    vm.n_layers = LAYERS; vm.dense = DENSE; vm.init();
    printf("bench: lanes %d layers %d (dense %d) tokens %d rate %.4f lat %d; vec model T_E %ld T_C %ld T_GQE %ld T_SCORE %ld T_SSQ %ld T_GQ64 %ld\n",
           N, LAYERS, DENSE, TOKENS, RATE, LAT, vm.T_E, vm.T_C, vm.T_GQE, vm.T_SCORE, vm.T_SSQ, vm.T_GQ64);

    Vergo_die* top = new Vergo_die;
    auto* R = top->rootp->__PVT__ergo_die;      // the core's own scope (built with -fno-inline); signals of sim/hide.vlt
    top->clk = 0; top->rst_n = 0; top->go = 0;
#ifdef GO_RAILS
    top->go_n = 1;
#endif
    top->cfg_we = 0; top->route_we = 0; top->route_last = 0; top->route_expert = 0; top->route_tok = 0;
    top->tok_we = 0; top->tok_id = 0; top->qk_last = 0; top->kv_wr_idle = 1; top->lane_session_n = 1; top->lane_key_valid = 0;
    top->link_rank = 0; top->wipe = 0; top->vec_ok = 0; top->kv_ok = 1; top->kv_beat_ready = 1; top->reg_ready = 1;
    top->wq_layer = 0; top->wq_user = 0; top->wq_kind = 0; top->act_xe = 0; top->act_xetok = 0; top->bf_lsb = 0;
    auto tick = [&]() { top->clk = 0; top->eval(); top->clk = 1; top->eval(); };
    for (int i = 0; i < 8; i++) tick();
    top->rst_n = 1;
    for (uint64_t w : sched) {
        top->cfg_we = 1; top->cfg_field = (w >> 37) & 31; top->cfg_role = (w >> 32) & 31; top->cfg_data = uint32_t(w); tick();
    }
    top->cfg_we = 0; tick();
#ifdef HIDE_OPEN
    // ---- the admitted root table, the verdicts, admission, the lane key ----
    uint64_t root_split = 0, root_hi = 0, root_pages = 0;
    {
        const uint64_t nmoe = uint64_t(LAYERS - DENSE);
        // the sequencer steps the expert and expert-const bases at every layer (rtl/ergo_die.sv, eb and ec): MoE layer
        // L's experts are at ebase + L * estride, so the expert run starts at layer DENSE
        const uint64_t low_end = K["econst_base"] + uint64_t(LAYERS) * K["econst_stride"];
        root_split = (low_end + uint64_t(PAGE) - 1) / uint64_t(PAGE);
        if (K["ebase"] % uint64_t(PAGE) || K["estride"] % uint64_t(PAGE)) { fprintf(stderr, "expert area not page aligned\n"); return 2; }
        root_hi = (K["ebase"] + uint64_t(DENSE) * K["estride"]) / uint64_t(PAGE); root_pages = root_split + nmoe * K["estride"] / uint64_t(PAGE);
        if (root_split != uint64_t(ROOT_SPLIT_DEF) || root_hi != uint64_t(ROOT_HI_BASE_DEF) || root_pages != uint64_t(ROOT_PAGES_DEF)) {
            fprintf(stderr, "table geometry %llu/%llu/%llu differs from the build's %d/%d/%d\n", (unsigned long long)root_split,
                    (unsigned long long)root_hi, (unsigned long long)root_pages, ROOT_SPLIT_DEF, ROOT_HI_BASE_DEF, ROOT_PAGES_DEF);
            return 2;
        }
    }
    for (int i = 0; i < 32; i++) {
        unsigned m, y; sscanf(MODEL_HEX + 2 * i, "%2x", &m); sscanf(LAYOUT_HEX + 2 * i, "%2x", &y);
        KEY[i] = uint8_t(0xa0 + i); MODEL_ID[i] = uint8_t(m); LAYOUT_ID[i] = uint8_t(y);
    }
    ectx = EVP_CIPHER_CTX_new();
    const int RPB = ROOTS_PER_BLOCK_DEF, RB = int((root_pages + uint64_t(RPB) - 1) / uint64_t(RPB));
    std::vector<uint32_t> tab(size_t(RB) * size_t(RPB) * 8, 0);
    {
        auto c0 = std::chrono::steady_clock::now();
        for (uint64_t t = 0; t < root_pages; t++) slice_root(t < root_split ? t : root_hi + (t - root_split), &tab[size_t(t) * 8]);
        printf("root table: %llu entries (pages 0..%llu and %llu..%llu), %d blocks of %d, computed in %.1f s\n", (unsigned long long)root_pages,
               (unsigned long long)root_split - 1, (unsigned long long)root_hi, (unsigned long long)(root_hi + root_pages - root_split - 1), RB, RPB,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - c0).count());
        if (!roots_check.empty()) {          // compare the first entries with sim/page_roots.py's slice-roots.bin
            FILE* f = fopen(roots_check.c_str(), "rb"); if (!f) { fprintf(stderr, "no %s\n", roots_check.c_str()); return 2; }
            uint8_t b[32]; size_t n = 0, bad = 0;
            while (n < root_pages && fread(b, 1, 32, f) == 32) {
                for (int w = 0; w < 8; w++) if (tab[n * 8 + size_t(w)] != (uint32_t(b[4*w]) << 24 | uint32_t(b[4*w+1]) << 16 | uint32_t(b[4*w+2]) << 8 | b[4*w+3])) { bad++; break; }
                n++;
            }
            fclose(f);
            printf("ROOTS_CHECK %zu entries against %s: %zu differ\n", n, roots_check.c_str(), bad);
            if (bad || n == 0) { printf("TB_HIDE_FAIL\n"); return 1; }
            return 0;
        }
    }
    top->lane_session_n = 1;
    for (int b = 0; b < RB; b++) {
        for (int k = 0; k < RPB / 2; k++) {
            const uint32_t* e = &tab[(size_t(b) * size_t(RPB) + size_t(2 * k)) * 8];
            for (int w = 0; w < 8; w++) { top->root_load_data[15 - w] = e[w]; top->root_load_data[7 - w] = e[8 + w]; }
            top->root_load_valid = 1; tick();
        }
        top->root_load_valid = 0; tick();
        top->root_block_ok = 1; tick(); top->root_block_ok = 0; tick();          // the verifier's verdict on block b
    }
    top->root_admitted = 1; tick(); tick();
    auto all_ready = [&]() { for (int l = 0; l < N; l++) if (!pbit(top->lane_key_ready, l)) return false; return true; };
    for (int i = 0; i < 200 && !all_ready(); i++) tick();
    if (!all_ready()) { printf("lane_key_ready did not rise\nTB_HIDE_FAIL\n"); return 1; }
    for (int i = 0; i < 8; i++) top->lane_key[i] = uint32_t(KEY[31 - 4*i]) | uint32_t(KEY[30 - 4*i]) << 8 | uint32_t(KEY[29 - 4*i]) << 16 | uint32_t(KEY[28 - 4*i]) << 24;
    top->lane_key_valid = 1; tick(); top->lane_key_valid = 0;
    for (int i = 0; i < 40; i++) tick();
    printf("admission stand-in: table_ok %d root_fault %d cause 0x%02x\n", int(top->root_table_ok), int(top->root_fault), unsigned(top->root_cause));
    if (!top->root_table_ok || top->root_fault) { printf("TB_HIDE_FAIL\n"); return 1; }
#endif

    std::vector<std::deque<Req>> q(N);
    std::vector<double> credit(N, 0.0);
    uint64_t clk = 0, errors = 0, beats_in = 0, tags_in = 0;
#ifdef HIDE_OPEN
    uint64_t root_fault_clk = 0, tamper_served_clk = 0;
#endif
    // trace
    Hash run_t; std::vector<Hash> run_a(N);
    struct Tok { uint64_t c0 = 0, beats0 = 0, tags0 = 0; Hash ht; std::vector<Hash> ha; bool open = false; };
    std::vector<Tok> toks; std::map<std::pair<int, int>, Seg> segs;
    std::map<std::pair<int, int>, std::array<uint64_t, 2>> lane0_layer;   // (token, layer) -> lane-0 beat and tag requests (all areas)
    int req_tok = -1; bool last0_emb = false;
    FILE* dump = dump_file.empty() ? nullptr : fopen(dump_file.c_str(), "w");
    FILE* frows = rows_prefix.empty() ? nullptr : fopen((rows_prefix + ".rows").c_str(), "w");
    FILE* fdata = rows_prefix.empty() ? nullptr : fopen((rows_prefix + ".data").c_str(), "w");
    // consumer-side accounting
    int cur_tok = -1; std::vector<uint64_t> tok_start;                    // clock of each embedding region's start
    struct LSpan { int tok, layer; uint64_t c0, c1 = 0, cons = 0; };
    std::vector<LSpan> lspans; int n16 = 0;
    // table mirror for the dummy check
    struct Ent { int role, layer, expert; };
    std::map<uint32_t, Ent> table;
    uint64_t mac_real = 0, data_real = 0, dummy_used = 0, dummy_regions = 0, real_regions = 0;
    // the registered activation codes
    uint32_t act_next[64]; uint32_t xe_next = 0; uint8_t xetok_next = 0; int16_t bf_next = 0;
    memset(act_next, 0, sizeof act_next);
    // token ids, route feed
    auto tok_id_of = [](int t) { return uint32_t(mix(0x70c0 + uint64_t(t)) % 262144); };
    std::deque<uint32_t> tok_q; tok_q.push_back(tok_id_of(0));
    int fed = 1, route_i = -1; long route_at = -1; std::array<int, 8> route_cur{};
    bool hide_fault_seen = false; int hide_cause = 0; uint64_t hide_clk = 0, stop_at = 0;
    auto t0 = std::chrono::steady_clock::now();
    uint64_t wbuf[8];
    top->go = 1;
#ifdef GO_RAILS
    top->go_n = 0;
    if (!RAIL.empty()) {
        if (RAIL != "off-t1" && RAIL != "off-f0" && RAIL != "drop-t1" && RAIL != "on-t0" && RAIL != "on-f1" && RAIL != "on-none") { fprintf(stderr, "unknown --rail %s\n", RAIL.c_str()); return 2; }
        MAXCLK = RAIL_AT + 20000;
    }
#else
    if (!RAIL.empty()) { fprintf(stderr, "--rail needs a core with go_n\n"); return 2; }
#endif
    uint64_t rail_fault_clk = 0, rail_reqs = 0, rail_late_reqs = 0;
    while (clk < MAXCLK) {
#ifdef GO_RAILS
        if (!RAIL.empty()) {                     // the board's decision, then the one faulty rail
            bool on = RAIL[1] == 'n' || (RAIL == "drop-t1" && clk < RAIL_AT);
            bool t = on, f = !on;
            if (clk >= RAIL_AT) {
                if (RAIL == "off-t1" || RAIL == "drop-t1") t = true;
                if (RAIL == "off-f0") f = false;
                if (RAIL == "on-t0") t = false;
                if (RAIL == "on-f1") f = true;
            }
            top->go = t; top->go_n = f;
        }
#endif
        // ---- inputs of this clock ----
        top->route_we = 0; top->route_last = 0; top->tok_we = 0; top->qk_last = vm.qk_last;
        if (vm.route_go) {
            auto it = routes.find({cur_tok, vm.layer});
            if (it == routes.end()) { fprintf(stderr, "no route for token %d layer %d\n", cur_tok, vm.layer); return 2; }
            route_cur = it->second; route_at = long(clk) + ROUTE_DELAY;
        }
        if (route_at >= 0 && long(clk) >= route_at) { route_i = 0; route_at = -1; }
        if (route_i >= 0) {
            top->route_we = 1; top->route_expert = uint8_t(route_cur[size_t(route_i)]); top->route_tok = 0; top->route_last = route_i == 7;
            if (++route_i == 8) route_i = -1;
        } else if (!tok_q.empty()) { top->tok_we = 1; top->tok_id = tok_q.front(); tok_q.pop_front(); }
        if (vm.tok_done && fed <= TOKENS) { tok_q.push_back(tok_id_of(fed)); fed++; }
        memcpy(&top->act[0], act_next, sizeof act_next); top->act_xe = xe_next; top->act_xetok = xetok_next; top->bf_lsb = uint16_t(bf_next) & 0x7ff;
        for (int l = 0; l < N; l++) {
            bool v = false;
            if (RATE > 0) credit[size_t(l)] = std::min(credit[size_t(l)] + RATE, 2.0);
            if (!q[size_t(l)].empty() && q[size_t(l)].front().ready <= clk && (RATE <= 0 || credit[size_t(l)] >= 1.0)) {
                if (RATE > 0) credit[size_t(l)] -= 1.0;
                Req r = q[size_t(l)].front(); q[size_t(l)].pop_front(); v = true;
                pset(top->rsp_tag, l, r.tag);
#ifdef HIDE_OPEN
                if (r.tag) {
                    uint64_t pg = r.addr >> 2; int n = int(r.addr & 3) + 1;
                    for (int j = 0; j < 16; j++) top->rsp_data[16 * l + j] = 0;
                    for (int p2 = 0; p2 < n; p2++) {
                        const uint8_t* tg = seal(l, pg + uint64_t(p2)).tag;
                        for (int j = 0; j < 16; j++) top->rsp_data[16 * l + 4 * p2 + 3 - j / 4] |= uint32_t(tg[j]) << (24 - 8 * (j % 4));
                    }
                    tags_in++;
                } else if (classify(r.addr).area == 6) {          // K/V record regions: the openers pass them through
                    plain_beat(l, r.addr, wbuf); beats_in++;
                    memcpy(&top->rsp_data[16 * l], wbuf, 64);
                } else {
                    const Sealed& sp = seal(l, r.addr / uint64_t(PAGE)); beats_in++;
                    if (l == TAMPER_LANE && long(r.addr / uint64_t(PAGE)) == TAMPER_PAGE && !tamper_served_clk) tamper_served_clk = clk;
                    memcpy(&top->rsp_data[16 * l], sp.ct.data() + 64 * (r.addr % uint64_t(PAGE)), 64);
                }
#else
                if (r.tag) {
                    uint64_t pg = r.addr >> 2; int n = int(r.addr & 3) + 1;
                    for (int p = 0; p < 4; p++) {
                        uint64_t f[2] = {0, 0};
                        if (p < n) for (int bb = 0; bb < PAGE; bb++) {
                            plain_beat(l, (pg + uint64_t(p)) * uint64_t(PAGE) + uint64_t(bb), wbuf);
                            f[0] ^= wbuf[0] ^ wbuf[2] ^ wbuf[4] ^ wbuf[6]; f[1] ^= wbuf[1] ^ wbuf[3] ^ wbuf[5] ^ wbuf[7];
                        }
                        memcpy(&top->rsp_data[16 * l + 4 * p], f, 16);
                    }
                    tags_in++;
                } else {
                    plain_beat(l, r.addr, wbuf); beats_in++;
                    memcpy(&top->rsp_data[16 * l], wbuf, 64);
                }
#endif
            }
            pset(top->rsp_valid, l, v);
        }
        top->clk = 0; top->eval();
        // the vector path's ready for the region at the head (a function of its flags and the head's role and slot)
        top->vec_ok = vm.vec_ok(top->q_role, top->q_slot);
        top->eval();
        // ---- what the core shows in this clock ----
        for (int l = 0; l < N; l++) if (pbit(top->req_valid, l)) {
            rail_reqs++; if (clk >= RAIL_AT + 2) rail_late_reqs++;
            bool tag = pbit(top->req_tag, l); uint32_t addr = top->req_addr[l];
            q[size_t(l)].push_back(Req{tag, addr, clk + uint64_t(LAT)});
            uint64_t ba = tag ? uint64_t(addr >> 2) * uint64_t(PAGE) : uint64_t(addr);
            Cls cl = classify(ba);
            if (l == 0) {
                bool emb = cl.area == 2;
                if (emb && !last0_emb) {                         // a token's first embedding request
                    req_tok++; toks.emplace_back(); toks.back().c0 = clk; toks.back().open = true; toks.back().ha.assign(size_t(N), Hash());
                }
                last0_emb = emb;
            }
            uint64_t key = (uint64_t(l) << 33) | (uint64_t(tag) << 32) | addr;
            run_t.add(clk); run_t.add(key); run_a[size_t(l)].add(key);
            if (req_tok >= 0) {
                Tok& T = toks[size_t(req_tok)];
                T.ht.add(clk - T.c0); T.ht.add(key); T.ha[size_t(l)].add(key);
                if (l == 0) { if (tag) T.tags0++; else T.beats0++; }
                if (l == 0 && cl.area != 1 && cl.area != 2) { auto& x = lane0_layer[{req_tok, cl.layer}]; x[tag ? 1 : 0]++; }
                if (cl.area == 4 || cl.area == 5) {
                    Seg& S = segs[{req_tok, cl.layer}];
                    if (!S.open) { S.open = true; S.c0 = clk; S.ha.assign(size_t(N), Hash()); }
                    S.ht.add(clk - S.c0); S.ht.add(key); S.ha[size_t(l)].add(key); S.reqs++; S.last = clk;
                    if (l == 0) { if (tag) S.tags0++; else S.beats0++; }
                    if (cl.area == 5 && cl.expert >= 0 && cl.expert < 256) S.ex.set(size_t(cl.expert));
                }
            }
            if (dump && l == DUMP_LANE) fprintf(dump, "%llu %d %u\n", (unsigned long long)clk, int(tag), addr);
        }
        const bool reg_start = top->reg_start; const int q_role = top->q_role, q_layer = top->q_layer;
        const bool data_valid = top->data_valid; const int d_role = top->data_role, d_slot = top->data_slot, d_sel = top->data_sel, d_beat = top->data_beat, d_layer = top->data_layer;
        const bool row_valid = top->row_valid; const int r_role = top->row_role, r_slot = top->row_slot, r_idx = top->row_index, r_kind = top->row_kind, r_layer = top->row_layer; const bool r_last = top->row_last;
        const bool consuming = top->consuming;
        // the values of this clock (read before the edge): all lanes' row sums and LSBs, all lanes' head beats
        Hash row_h, data_h;
        if (row_valid && frows) {
            for (int i = 0; i < (N * ACC + 31) / 32; i++) row_h.add(top->row_sums[i]);
            for (int i = 0; i < (N * 10 + 31) / 32; i++) row_h.add(top->row_lsb8s[i]);
        }
        if (data_valid && fdata) for (int i = 0; i < N * 16; i++) data_h.add(top->beats[i]);
        // internals (sim/hide.vlt): the consumer's mac strobe and region index, the sequencer's table writes
        const bool mac = R->mac; const uint32_t c_idx = R->c;
        if (R->d_we) table[R->d_idx] = Ent{int(R->d_role), int(R->d_layer), int(R->d_expert)};
        // the code store's read register: the codes of (position, layer, role, slot, beat asked for in this clock)
        {
            uint64_t kk = mix((uint64_t(top->q_pos) << 40) ^ (uint64_t(top->q_layer) << 32) ^ (uint64_t(top->act_role) << 24) ^ (uint64_t(top->act_slot) << 16) ^ uint64_t(top->act_beat_next));
            for (int j = 0; j < 32; j++) { uint64_t z = mix(kk + uint64_t(j)); act_next[2 * j] = uint32_t(z); act_next[2 * j + 1] = uint32_t(z >> 32); }
            uint64_t z = mix(kk ^ 0xe0e0); xe_next = 0;
            for (int b = 0; b < 4; b++) xe_next |= uint32_t(100 + ((z >> (8 * b)) & 0xff) % 28) << (8 * b);
            xetok_next = 127; bf_next = int16_t(-40 - int(top->act_role % 5));
        }
#ifdef HAS_HIDE
        const bool hf = top->hide_fault; const int hc = top->hide_cause;
#else
        const bool hf = false; const int hc = 0;
#endif
        const bool core_fault = top->fault;
        top->clk = 1; top->eval();
        // ---- after the edge: checks, the model's events ----
#ifdef HIDE_OPEN
        if (top->root_fault && !root_fault_clk) {
            root_fault_clk = clk;
            printf("clk %llu ROOT_FAULT cause 0x%02x (slices granted so far: see PAGECHECK)\n", (unsigned long long)clk, unsigned(top->root_cause));
            if (TAMPER_LANE < 0) errors++;
            break;
        }
#endif
        if (!RAIL.empty()) {                    // the rail tests: the fault is the expected outcome; keep running to watch the AND
            if (core_fault && !rail_fault_clk) { rail_fault_clk = clk; printf("clk %llu core fault (rail test %s from clk %llu)\n", (unsigned long long)clk, RAIL.c_str(), (unsigned long long)RAIL_AT); }
        } else
        if (core_fault) { printf("clk %llu LANE FAULT\n", (unsigned long long)clk); errors++; break; }
        if (reg_start) {
            if (q_role == 14) { cur_tok++; tok_start.push_back(clk); if (cur_tok == TOKENS) { clk++; break; } }
            if (q_role == 14) n16 = 0;
            if (q_role == 16) {                              // a layer's const region; the one after the last layer is the final norm's
                if (!lspans.empty() && lspans.back().c1 == 0) lspans.back().c1 = clk;
                if (cur_tok == 0 && n16 == STOP_LAYER) { stopped = true; clk++; break; }
                lspans.push_back(LSpan{cur_tok, n16++, clk});
            }
            if (q_role == 14 && !lspans.empty() && lspans.back().c1 == 0) lspans.back().c1 = clk;
            auto it = table.find(c_idx);
            if (it != table.end() && (it->second.role == 7 || it->second.role == 8 || it->second.role == 17)) {
                auto rt = routes.find({cur_tok, it->second.layer});
                bool real = rt != routes.end() && std::find(rt->second.begin(), rt->second.end(), it->second.expert) != rt->second.end();
                if (real) real_regions++; else dummy_regions++;
            }
        }
        if (consuming && !lspans.empty() && lspans.back().c1 == 0) lspans.back().cons++;
        if (mac || data_valid) {
            auto it = table.find(c_idx);
            if (it == table.end()) { if (errors < 10) printf("clk %llu region %u not in the table mirror\n", (unsigned long long)clk, c_idx); errors++; }
            else if (it->second.role == 7 || it->second.role == 8 || it->second.role == 17) {
                auto rt = routes.find({cur_tok, it->second.layer});
                bool real = rt != routes.end() && std::find(rt->second.begin(), rt->second.end(), it->second.expert) != rt->second.end();
                if (!real) {
                    if (dummy_used < 5) printf("clk %llu DUMMY USED: %s on a beat of expert %d (role %d, layer %d, token %d), not in the route\n",
                                               (unsigned long long)clk, mac ? "mac" : "data_valid", it->second.expert, it->second.role, it->second.layer, cur_tok);
                    dummy_used++; errors++;
                } else if (mac) mac_real++; else data_real++;
            }
        }
        if (data_valid) {
            if (fdata) fprintf(fdata, "D %d %d %d %d %d %d %s\n", cur_tok, d_layer, d_role, d_slot, d_sel, d_beat, data_h.hex().c_str());
            if (d_role == 14 && d_beat == (d_sel >> 1)) { vm.emb_loaded = true; vm.rope_ok = false; vm.rope_at = long(clk) + vm.T_ROPE; }
            if (d_role == 16 && d_beat == 33) vm.lc_loaded = true;
            if (d_role == 17 && d_beat == d_sel) vm.ec_loaded |= uint8_t(1u << (d_slot & 7));
            if (d_role == 4 && d_beat == 63) vm.ev.insert({clk + 9, 4});
        }
        if (row_valid) {
            if (frows) fprintf(frows, "R %d %d %d %d %d %d %d %s\n", cur_tok, r_layer, r_role, r_kind, r_slot, r_idx, int(r_last), row_h.hex().c_str());
            if (r_last) {
                const bool up = r_role == 5 || r_role == 7 || r_role == 11;
                int code = r_role == 7 ? 100 + (r_slot & 7) : r_role == 8 ? 200 + (r_slot & 7) : r_role;
                vm.ev.insert({clk + (up ? 7 : r_role == 13 ? 8 : 5), code});
            }
        }
        clk++;
        const int vpc0 = vm.pc, vk0 = vm.k, vl0 = vm.layer;
        vm.step(clk);
        // --vec-trace 1: every step change of the vector-path model, "VEC token layer k
        // from->to clock". A step that waits a computation starts it; steps 28 (GQ_E) and 32 (the SSQ tail) are the
        // per-expert die-link collectives of ergo_vec (its program steps 37 and 42).
        if (VEC_TRACE && vm.pc != vpc0) printf("VEC %d %d %d %d->%d %llu\n", vec_tok, vl0, vk0, vpc0, vm.pc, (unsigned long long)clk);
        if (vm.tok_done) vec_tok++;
        if (hf && !hide_fault_seen) {
            hide_fault_seen = true; hide_cause = hc; hide_clk = clk; stop_at = clk + 6000;
            printf("clk %llu HIDE_FAULT cause 0x%02x; consumer at region %u (role %d layer %d token %d); vec model pc %d k %d\n", (unsigned long long)clk, hc,
                   c_idx, table.count(c_idx) ? table[c_idx].role : -1, table.count(c_idx) ? table[c_idx].layer : -1, cur_tok, vm.pc, vm.k);
        }
        if (hide_fault_seen) {
            hide_cause |= hc;
            if (consuming && clk > hide_clk + 4000) { printf("clk %llu the core still consumes 4,000 clocks after hide_fault\n", (unsigned long long)clk); errors++; }
            if (clk >= stop_at) break;
        }
        if ((clk % 200000) == 0) {
            double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("  .. clk %llu token %d layer %d pc %d (%.0f s, %.0f clk/s)\n", (unsigned long long)clk, cur_tok, vm.layer, vm.pc, s, double(clk) / s);
        }
    }
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    bool finished = cur_tok == TOKENS || stopped;
    // ---- report ----
    auto comb = [&](const std::vector<Hash>& v) { Hash h; for (size_t l = 0; l < v.size(); l++) { h.add(v[l].a); h.add(v[l].b); h.add(v[l].n); } return h.hex(); };
    for (auto& kv : segs) {
        const Seg& S = kv.second;
        if (kv.first.first >= TOKENS) continue;
        printf("SEG token %d layer %d first_clk %llu span %llu reqs %llu lane0_beats %llu lane0_tags %llu experts %zu hash_time %s hash_addr %s",
               kv.first.first, kv.first.second, (unsigned long long)S.c0, (unsigned long long)(S.last - S.c0), (unsigned long long)S.reqs,
               (unsigned long long)S.beats0, (unsigned long long)S.tags0, S.ex.count(), S.ht.hex().c_str(), comb(S.ha).c_str());
        if (S.ex.count() <= 16) { printf(" list"); for (int e = 0; e < 256; e++) if (S.ex[size_t(e)]) printf(" %d", e); }
        printf("\n");
    }
    for (auto& L : lspans) if (L.c1 && L.tok < TOKENS) {
        if (L.layer >= LAYERS) { printf("LAYER token %d final_and_head clocks %llu consumed_beats %llu\n", L.tok, (unsigned long long)(L.c1 - L.c0), (unsigned long long)L.cons); continue; }
        auto& x = lane0_layer[{L.tok, L.layer}];
        printf("LAYER token %d layer %d %s clocks %llu consumed_beats %llu lane0_beats %llu lane0_tags %llu\n", L.tok, L.layer, L.layer < DENSE ? "dense" : "moe",
               (unsigned long long)(L.c1 - L.c0), (unsigned long long)L.cons, (unsigned long long)x[0], (unsigned long long)x[1]);
    }
    for (int t = 0; t < TOKENS && size_t(t) + 1 < tok_start.size(); t++) {
        const Tok& T = toks[size_t(t)];
        printf("TOKEN %d clocks %llu lane0_beats %llu lane0_tags %llu bytes_per_die %llu hash_time %s hash_addr %s\n", t,
               (unsigned long long)(tok_start[size_t(t) + 1] - tok_start[size_t(t)]), (unsigned long long)T.beats0, (unsigned long long)T.tags0,
               (unsigned long long)((T.beats0 + T.tags0) * 64 * uint64_t(N)), T.ht.hex().c_str(), comb(T.ha).c_str());
    }
    printf("RUN clocks %llu hash_time %s hash_addr %s payload_beats %llu tag_beats %llu\n", (unsigned long long)clk, run_t.hex().c_str(), comb(run_a).c_str(),
           (unsigned long long)beats_in, (unsigned long long)tags_in);
    printf("USE expert regions started: chosen %llu, dummy %llu; mac beats on chosen experts %llu, data beats %llu; DUMMY beats used %llu\n",
           (unsigned long long)real_regions, (unsigned long long)dummy_regions, (unsigned long long)mac_real, (unsigned long long)data_real, (unsigned long long)dummy_used);
#ifdef HIDE_OPEN
    printf("PAGECHECK root_fault %d cause 0x%02x table_ok %d at clk %llu; first sealed page served at clk %llu\n", int(top->root_fault),
           unsigned(top->root_cause), int(top->root_table_ok), (unsigned long long)root_fault_clk, (unsigned long long)tamper_served_clk);
    if (TAMPER_LANE >= 0) {      // the control: the resealed page must stop the die by its root (cause bit 0) before the run ends
        bool ok = root_fault_clk && (top->root_cause & 1) && errors == 0;
        printf("%s\n", ok ? "ROOT_FAULT_AS_EXPECTED" : "NO_ROOT_FAULT (one was expected)");
        delete top; return ok ? 3 : 1;
    }
#endif
    printf("sim %.0f s, %.0f clk/s; errors %llu; hide_fault %d cause 0x%02x at clk %llu\n", secs, double(clk) / std::max(secs, 1e-9), (unsigned long long)errors,
           int(hide_fault_seen), hide_cause, (unsigned long long)hide_clk);
    if (dump) fclose(dump);
    if (frows) fclose(frows);
    if (fdata) fclose(fdata);
    int rc;
    if (!RAIL.empty()) {
        bool fault_ok = rail_fault_clk && rail_fault_clk >= RAIL_AT && rail_fault_clk <= RAIL_AT + 2;
        bool ok = RAIL == "on-none" ? (!rail_fault_clk && rail_late_reqs > 0) : (fault_ok && rail_late_reqs == 0);
        printf("RAIL %s at clk %llu: core fault at clk %llu (%s); requests %llu, of them from clk %llu on: %llu\n%s\n", RAIL.c_str(),
               (unsigned long long)RAIL_AT, (unsigned long long)rail_fault_clk, rail_fault_clk ? (fault_ok ? "within 2 clocks" : "NOT within 2 clocks") : "none",
               (unsigned long long)rail_reqs, (unsigned long long)(RAIL_AT + 2), (unsigned long long)rail_late_reqs, ok ? "RAIL_TEST_PASS" : "RAIL_TEST_FAIL");
        delete top; return ok ? 4 : 1;
    }
    if (hide_fault_seen) {
        bool expected = EXPECT_FAULT >= 0 && ((hide_cause >> EXPECT_FAULT) & 1) && errors == 0;
        printf("%s\n", expected ? "HIDE_FAULT_AS_EXPECTED" : "HIDE_FAULT_UNEXPECTED");
        rc = 3;
    } else if (EXPECT_FAULT >= 0) { printf("NO_HIDE_FAULT (one was expected)\n"); rc = 1; }
    else { rc = (finished && errors == 0) ? 0 : 1; printf("%s\n", rc == 0 ? "TB_HIDE_PASS" : "TB_HIDE_FAIL"); }
    delete top;
    return rc;
}
