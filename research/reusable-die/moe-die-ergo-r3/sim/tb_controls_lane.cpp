// tb_controls_lane: test (a) of revision 2's controls (worker the design team).
// One ergo_stream_lane_open (real AES-256-GCM page opener at 34-beat pages) on a modelled pseudo-channel.
// Every weight page is sealed with OpenSSL AES-256-GCM exactly as ergo_page_open opens it:
//   IV = 0^64 || page (big-endian), AAD = "NDIE-IMMUTABLE-PAGE-v1\0" || MODEL || LAYOUT || 0^64 || page,
//   page = page_base + (beat address / 34). Demo key 0xd0.. only (never a lab key).
// K/V record regions carry the harness fold (the stand-in the lane keeps for the K/V record opener).
// The consumer takes every released beat; weight beats are also MAC beats (mac_en). The test checks, on every
// clock, that the word the MAC is given (head_beat = ring[consumed]) is the honest plaintext of a page that was
// not tampered with, and counts MAC beats per page.
//
// Usage: Vergo_stream_lane_open [--tamper none|tag|model|layout|page|payload] [--page K] [--rate R] [--lat L]
//                               [--layout mixed|stream] [--pages N] [--expect-fault] [--wipe] [--quiet]
//   --wipe: after the run, hold `wipe` (ergo_controls zeroize) and check the ring sweep: erase_done (both lines)
//   rises only after BUF_BEATS sweep clocks, and the ring word at the read pointer is zero.
//   --tamper model/layout: page K is sealed under another MODEL / LAYOUT id; page: page K's content is sealed
//   under page number K+1 (a relocated page); tag/payload: one bit of page K's tag / 6th ciphertext beat flipped.
//   Exit status 0 = every check passed (with --expect-fault, the lane must also fault).
#include "Vergo_stream_lane_open.h"
#include "verilated.h"
#include <openssl/evp.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <deque>
#include <map>
#include <string>
#include <vector>

#ifndef PAGE_DEF
#define PAGE_DEF 68
#endif
static const int PAGE = PAGE_DEF;               // beats per page (build_controls.sh PB, default 68 as the die)
static uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void hex_bytes(const char* h, uint8_t* b, int n) {
    for (int i = 0; i < n; i++) { unsigned v; sscanf(h + 2 * i, "%2x", &v); b[i] = uint8_t(v); }
}
static uint8_t KEY[32], MODEL_ID[32], LAYOUT_ID[32], ALT_MODEL[32], ALT_LAYOUT[32];
static const uint32_t PAGE_BASE = 0x00C00000u;          // rank 0, lane 3 (<< 22): unique per lane and die
static std::string TAMPER = "none";
static long TPAGE = 3;

static void plain_beat(uint64_t addr, uint8_t* b) {     // weight plaintext at beat address addr
    for (int j = 0; j < 8; j++) { uint64_t w = mix(addr * 8 + j); memcpy(b + 8 * j, &w, 8); }
}
static void record_beat(uint64_t addr, int idx, uint8_t* b) {  // K/V record: beats 0-3 data, beat 4 = fold of 0-3
    if (idx < 4) { for (int j = 0; j < 8; j++) { uint64_t w = mix(0x5555ULL + addr * 8 + j); memcpy(b + 8 * j, &w, 8); } return; }
    uint8_t f[16] = {0}, t[64];
    for (int k = 0; k < 4; k++) {
        record_beat(addr - 4 + k, k, t);
        for (int q = 0; q < 4; q++) for (int i = 0; i < 16; i++) f[i] ^= t[16 * q + i];
    }
    memset(b, 0, 64); memcpy(b, f, 16);
    for (int j = 2; j < 8; j++) { uint64_t w = mix(0x7777ULL + addr * 8 + j); memcpy(b + 8 * j, &w, 8); }
}
struct Sealed { uint8_t ct[PAGE * 64]; uint8_t tag[16]; };
static std::map<uint64_t, Sealed> sealed;
static EVP_CIPHER_CTX* ectx;
static const Sealed& seal(uint64_t lp) {                 // lp: page index in the lane's address space
    auto it = sealed.find(lp);
    if (it != sealed.end()) return it->second;
    Sealed s; uint8_t pt[PAGE * 64], iv[12] = {0}, aad[99];
    for (int b = 0; b < PAGE; b++) plain_beat(lp * PAGE + b, pt + 64 * b);
    bool bad = (long)lp == TPAGE;
    uint32_t pid = PAGE_BASE + uint32_t(lp) + ((bad && TAMPER == "page") ? 1u : 0u);
    for (int k = 0; k < 4; k++) iv[8 + k] = uint8_t(pid >> (24 - 8 * k));
    memcpy(aad, "NDIE-IMMUTABLE-PAGE-v1", 23);
    memcpy(aad + 23, (bad && TAMPER == "model") ? ALT_MODEL : MODEL_ID, 32);
    memcpy(aad + 55, (bad && TAMPER == "layout") ? ALT_LAYOUT : LAYOUT_ID, 32);
    memset(aad + 87, 0, 8);
    for (int k = 0; k < 4; k++) aad[95 + k] = uint8_t(pid >> (24 - 8 * k));
    int n = 0;
    EVP_EncryptInit_ex(ectx, EVP_aes_256_gcm(), nullptr, KEY, iv);
    EVP_EncryptUpdate(ectx, nullptr, &n, aad, 99);
    EVP_EncryptUpdate(ectx, s.ct, &n, pt, PAGE * 64);
    EVP_EncryptFinal_ex(ectx, s.ct + n, &n);
    EVP_CIPHER_CTX_ctrl(ectx, EVP_CTRL_GCM_GET_TAG, 16, s.tag);
    if (bad && TAMPER == "tag") s.tag[15] ^= 1;
    if (bad && TAMPER == "payload") s.ct[64 * 5] ^= 1;
    return sealed[lp] = s;
}
template <class W> static void set_le(W& w, const uint8_t* b) {          // 64 B beat, byte k at bits [8k+7:8k]
    for (int j = 0; j < 16; j++) w[j] = uint32_t(b[4*j]) | uint32_t(b[4*j+1]) << 8 | uint32_t(b[4*j+2]) << 16 | uint32_t(b[4*j+3]) << 24;
}
template <class W> static void set_be(W& w, int word0, const uint8_t* b, int nbytes) {   // big-endian field
    int words = nbytes / 4;
    for (int i = 0; i < words; i++) w[word0 + i] = 0;
    for (int j = 0; j < nbytes; j++) w[word0 + words - 1 - j / 4] |= uint32_t(b[j]) << (24 - 8 * (j % 4));
}
struct Region { uint32_t base, beats; int kind; };
struct Req { bool tag; uint32_t addr; uint64_t ready; };

int main(int argc, char** argv) {
    double RATE = 37.5 / 64; int LAT = 120; std::string LAYOUTMODE = "mixed"; int NPAGES = 96; bool EXPECT_FAULT = false, QUIET = false, WIPE = false;
    for (int i = 1; i < argc; i++) {
        std::string o = argv[i];
        auto nx = [&]() { return std::string(argv[++i]); };
        if (o == "--tamper") TAMPER = nx();
        else if (o == "--page") TPAGE = std::stol(nx());
        else if (o == "--rate") RATE = std::stod(nx());
        else if (o == "--lat") LAT = std::stoi(nx());
        else if (o == "--layout") LAYOUTMODE = nx();
        else if (o == "--pages") NPAGES = std::stoi(nx());
        else if (o == "--expect-fault") EXPECT_FAULT = true;
        else if (o == "--quiet") QUIET = true;
        else if (o == "--wipe") WIPE = true;
    }
    for (int i = 0; i < 32; i++) KEY[i] = uint8_t(0xd0 + i);
    hex_bytes(MODEL_HEX, MODEL_ID, 32); hex_bytes(LAYOUT_HEX, LAYOUT_ID, 32);
    memcpy(ALT_MODEL, MODEL_ID, 32); ALT_MODEL[31] ^= 0x01;          // one bit off
    memcpy(ALT_LAYOUT, LAYOUT_ID, 32); ALT_LAYOUT[0] ^= 0x80;
    ectx = EVP_CIPHER_CTX_new();

    // region list: weight regions (whole pages, any length, so short tag groups occur) and K/V record regions
    std::vector<Region> regs;
    if (LAYOUTMODE == "stream") regs.push_back({0, uint32_t(NPAGES * PAGE), 0});
    else {
        uint32_t a = 0;
        int pages[] = {8, 3, 5, 12, 1, 6};
        int recs[] = {2, 0, 1, 3, 0, 2};
        uint32_t ra = 1u << 20;
        for (int k = 0; k < 6; k++) {
            regs.push_back({a, uint32_t(pages[k] * PAGE), 0}); a += pages[k] * PAGE + (k == 2 ? 2 * PAGE : 0);
            if (recs[k]) { regs.push_back({ra, uint32_t(5 * recs[k]), 3}); ra += 5 * recs[k] + 5; }
        }
    }
    // the expected consumed stream: (kind, address, index in record)
    struct Exp { int kind; uint32_t addr; int ridx; };
    std::vector<Exp> stream;
    for (auto& r : regs) for (uint32_t b = 0; b < r.beats; b++) stream.push_back({r.kind, r.base + b, int(b % 5)});

    auto* top = new Vergo_stream_lane_open;
    auto tick = [&]() { top->clk = 0; top->eval(); top->clk = 1; top->eval(); };
    auto drive_walk = [&]() {
        uint32_t wi = top->walk_idx;
        if (wi < regs.size()) { top->walk_base = regs[wi].base; top->walk_beats = regs[wi].beats; top->walk_kind = regs[wi].kind; }
        else { top->walk_base = 0; top->walk_beats = 1; top->walk_kind = 0; }
    };
    top->rst_n = 0; top->go = 0; top->desc_count = 0; top->rsp_valid = 0; top->consume = 0; top->mac_en = 0;
    top->session_n = 0; top->key_valid = 0; top->page_base = PAGE_BASE; top->wipe = 0;
    // r3 lane ports: INT8 MAC kind, per-token activation exponent, 128 int16 activation codes (x, was act)
    top->kind = 0; top->blk_mode = 0; top->int_lsb = 0; top->bf_lsb = 0; top->xe = 0; top->xetok = 0;
    top->is_scale = 0; top->cmw = 0;
    for (int j = 0; j < 64; j++) top->x[j] = uint32_t(mix(900 + j));
    set_be(top->private_key, 0, KEY, 32);
    for (int i = 0; i < 4; i++) { drive_walk(); tick(); }
    top->rst_n = 1; top->session_n = 1;
    // key: the opener takes it in NO_KEY (as ergo_controls' lane_key_valid would deliver it)
    int kt = 0;
    while (!top->key_ready && kt < 10) { drive_walk(); tick(); kt++; }
    top->key_valid = 1; drive_walk(); tick(); top->key_valid = 0;
    for (int i = 0; i < 40; i++) { drive_walk(); tick(); }
    top->desc_count = regs.size(); top->go = 1;

    std::deque<Req> q;
    double credit = 0;
    uint64_t clk = 0, fault_clk = 0, first_rsp = 0, last_cons = 0, n_cons = 0, n_mac = 0, mac_bad = 0, word_bad = 0;
    uint64_t rsp_beats = 0, bad_page_rsp_clk = 0;
    std::map<long, long> mac_per_page;
    bool faulted = false, done = false;
    uint8_t buf[64];
    const uint64_t MAXCLK = 400000;
    while (clk < MAXCLK && !done) {
        // pseudo-channel: in-order responses after LAT clocks, at RATE beats per clock
        top->rsp_valid = 0; top->rsp_tag = 0;
        if (!q.empty() && q.front().ready <= clk) {
            credit += RATE;
            if (credit >= 1.0) {
                credit -= 1.0;
                Req r = q.front(); q.pop_front();
                top->rsp_valid = 1; top->rsp_tag = r.tag;
                if (r.tag) {
                    uint32_t first = r.addr >> 2; int n = int(r.addr & 3) + 1;
                    for (int j = 0; j < 16; j++) top->rsp_data[j] = 0;
                    for (int p = 0; p < n; p++) set_be(top->rsp_data, 4 * p, seal(first + p).tag, 16);
                } else {
                    const Region* rg = nullptr;
                    for (auto& g : regs) if (r.addr >= g.base && r.addr < g.base + g.beats) rg = &g;
                    if (rg && rg->kind == 3) record_beat(r.addr, int((r.addr - rg->base) % 5), buf);
                    else { const Sealed& s = seal(r.addr / PAGE); memcpy(buf, s.ct + 64 * (r.addr % PAGE), 64); }
                    if (TAMPER != "none" && !(rg && rg->kind == 3) && long(r.addr / PAGE) == TPAGE && !bad_page_rsp_clk) bad_page_rsp_clk = clk;
                    set_le(top->rsp_data, buf);
                    rsp_beats++;
                }
                if (!first_rsp) first_rsp = clk;
            } else if (credit > 1.0) credit = 1.0;
        } else credit = 0;
        // consumer: one released beat per clock; weight beats are MAC beats, rows of 2 beats
        bool avail = top->beat_avail;
        top->consume = avail; top->mac_en = 0;
        if (avail && n_cons < stream.size()) {
            const Exp& e = stream[n_cons];
            bool w = e.kind == 0;
            top->kind = w ? 0 : 3; top->mac_en = w; top->first = (e.addr % 2) == 0; top->last = (e.addr % 2) == 1; top->beat_idx = e.addr % 2;
            uint8_t want[64];
            if (w) plain_beat(e.addr, want); else record_beat(e.addr, e.ridx, want);
            uint8_t got[64];
            for (int j = 0; j < 16; j++) for (int k = 0; k < 4; k++) got[4 * j + k] = uint8_t(top->head_beat[j] >> (8 * k));
            if (memcmp(got, want, 64)) word_bad++;
            if (w) {
                n_mac++; long pg = long(e.addr / PAGE); mac_per_page[pg]++;
                if (TAMPER != "none" && pg >= TPAGE) mac_bad++;      // no beat of the tampered page (or later) may reach a MAC
            }
            n_cons++; last_cons = clk;
        }
        drive_walk();
        top->eval();
        // the lane's requests this clock
        if (top->req_valid) q.push_back({bool(top->req_tag), top->req_addr, clk + LAT});
        tick(); clk++;
        if (top->fault && !faulted) { faulted = true; fault_clk = clk; }
        if (n_cons == stream.size()) done = true;
        if (faulted && clk > fault_clk + 2000) done = true;
    }
    long fails = 0;
    auto check = [&](bool ok, const char* what) { if (!ok) { fails++; printf("CHECK FAIL: %s\n", what); } else if (!QUIET) printf("check ok: %s\n", what); };
    if (WIPE) {
        top->go = 0; top->consume = 0; top->mac_en = 0; top->rsp_valid = 0; top->wipe = 1;
        int first_done = -1; bool early = false;
        for (int i = 0; i < 4 * 256 && first_done < 0; i++) {
            drive_walk(); tick();
            if (top->erase_done == 3) first_done = i + 1;
            else if (top->erase_done != 0 && i < 255) early = true;
        }
        bool head_zero = true;
        top->eval();
        for (int j = 0; j < 16; j++) head_zero = head_zero && top->head_beat[j] == 0;
        printf("wipe: erase_done 3 after %d clocks (ring %d beats), ring word at the read pointer zero %d\n", first_done, 256, int(head_zero));
        check(first_done >= 256 && !early, "erase_done needs a full ring sweep");
        check(head_zero, "the ring word at the read pointer is zero after the sweep");
        top->wipe = 0;
    }
    printf("lane: page %d beats, VERIFY_BUFFER=%d, RXQ=%d, rate %.4f beats/clk, latency %d, regions %zu, stream %zu beats, tamper %s page %ld\n",
           PAGE, VERIFY_BUFFER_DEF, RXQ_DEF, RATE, LAT, regs.size(), stream.size(), TAMPER.c_str(), TPAGE);
    printf("clocks %llu, consumed %llu, MAC beats %llu, wrong words at the MAC/consumer %llu, MAC beats from tampered page or later %llu\n",
           (unsigned long long)clk, (unsigned long long)n_cons, (unsigned long long)n_mac, (unsigned long long)word_bad, (unsigned long long)mac_bad);
    if (first_rsp && last_cons > first_rsp)
        printf("throughput: %.4f beats/clk consumed from first response to last consume (%llu beats in %llu clocks)\n",
               double(n_cons) / double(last_cons - first_rsp), (unsigned long long)n_cons, (unsigned long long)(last_cons - first_rsp));
    printf("fault %d at clock %llu (open_fault %d, fault_rx %d); first beat of the tampered page on the wire at clock %llu\n",
           int(faulted), (unsigned long long)fault_clk, int(top->open_fault), int(top->fault_rx), (unsigned long long)bad_page_rsp_clk);
    if (TAMPER != "none") {
        long before = 0; for (auto& kv : mac_per_page) if (kv.first < TPAGE) before += kv.second;
        printf("MAC beats from pages before the tampered page: %ld\n", before);
    }
    check(word_bad == 0, "every word the consumer/MAC was given is the honest plaintext");
    check(mac_bad == 0, "no beat of the tampered page (or a later page) reached a MAC");
    if (EXPECT_FAULT) check(faulted, "the lane faulted");
    else { check(!faulted, "no fault on the honest stream"); check(n_cons == stream.size(), "every beat of the stream was released and consumed"); }
    printf("%s: %ld check(s) failed\n", fails ? "FAIL" : "PASS", fails);
    delete top;
    return fails ? 1 : 0;
}
