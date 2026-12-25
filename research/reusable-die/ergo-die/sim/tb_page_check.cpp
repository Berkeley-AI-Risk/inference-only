// tb_page_check: every weight page against the admitted roots.
// NL ergo_stream_lane_open lanes (real AES-256-GCM openers) and ergo_page_check (sim/page_check_top.sv), each
// lane on its own modelled memory channel (in-order answers, latency LAT + 7 x lane, RATE beats per clock).
// Pages are sealed with OpenSSL exactly as ergo_page_open opens them (as sim/tb_controls_lane.cpp does), page
// number = {rank, lane, page index}. The honest plaintext of beat `addr` on lane `l` is plain_beat(l, addr).
// The root table is NOT computed here: --dump-image writes the plaintext image (sim/build_image.py's format;
// with --tamper reseal the image of the OTHER weights, for the table their owner would need admitted), sim/page_roots.py derives the table from it, and --roots feeds its root-block beats to the check's
// load port, then raises `admitted` (ergo_controls' admission is not in this bench).
//
//   --tamper none|reseal|tag|payload|model|layout|page|count-from   page --page K of lane --lane L.  reseal: OTHER plaintext,
//           sealed correctly under the same key, page number, MODEL and LAYOUT (what the sealing key's holder can
//           make): every tag check passes.  count-from changes nothing: it only counts MAC beats from page K on (for a
//           run whose TABLE differs at page K).  The others are tb_controls_lane's.
//   --table ok|short|flip|late|noverdict   noverdict: every beat of the table, but the verifier's verdict on the last
//           block is withheld (a block counts only on its verdict; the check must fault
//           and grant nothing). The bench stands in for awic_root_block_verifier: after each block's ROOTS_PER_BLOCK
//           / 2 beats it raises load_ok for one clock (its `verified`).
//           short: one table beat less than verified (count check); flip: one root of the
//           table differs (an honest page must then fault); late: after `admitted` the bench offers the beat again
//           with the resealed page's slice root in it (must be ignored).  --late-root HEX gives that root.
//   --expect fault|pass|wrong    wrong: no fault and the consumer was given words that are not the honest plaintext
//           (the control without the check).
//   --layout mixed|stream|hole --pages N --rate R --lat L --wipe --quiet
//   --layout kv --kv-beats R: 4 groups of 16 weight pages, each followed by a K/V record region of R beats (R = 0: none)
// The consumer takes a beat when every lane has one (as ergo_die does) and checks every lane's word.
#include "Vpage_check_top.h"
#include "verilated.h"
#include <openssl/evp.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <deque>
#include <map>
#include <string>
#include <vector>

static const int PAGE = PAGE_DEF, NL = NL_DEF;
static const size_t RPB_PAIRS = 2;      // sim/build_page_check.sh builds with ROOTS_PER_BLOCK = 4: two beats per block
static uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL; z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void hex_bytes(const char* h, uint8_t* b, int n) { for (int i = 0; i < n; i++) { unsigned v; sscanf(h + 2 * i, "%2x", &v); b[i] = uint8_t(v); } }
static uint8_t KEY[32], MODEL_ID[32], LAYOUT_ID[32], ALT_MODEL[32], ALT_LAYOUT[32];
static const uint32_t RANK = 3;
static std::string TAMPER = "none";
static long TPAGE = 3, TLANE = 1;
static void plain_beat(int lane, uint64_t addr, uint8_t* b, bool other = false) {
    for (int j = 0; j < 8; j++) { uint64_t w = mix((uint64_t(lane) << 40) + addr * 8 + j + (other ? (1ULL << 60) : 0)); memcpy(b + 8 * j, &w, 8); }
}
static void record_beat(int lane, uint64_t addr, uint8_t* b) {
    for (int j = 0; j < 8; j++) { uint64_t w = mix(0x5555ULL + (uint64_t(lane) << 40) + addr * 8 + j); memcpy(b + 8 * j, &w, 8); }
}
struct Sealed { uint8_t ct[PAGE * 64]; uint8_t tag[16]; };
static std::map<uint64_t, Sealed> sealed;
static EVP_CIPHER_CTX* ectx;
static const Sealed& seal(int lane, uint64_t lp) {
    uint64_t key = (uint64_t(lane) << 32) | lp;
    auto it = sealed.find(key);
    if (it != sealed.end()) return it->second;
    Sealed s; uint8_t pt[PAGE * 64], iv[12] = {0}, aad[99];
    bool bad = (long)lp == TPAGE && lane == TLANE;
    for (int b = 0; b < PAGE; b++) plain_beat(lane, lp * PAGE + b, pt + 64 * b, bad && TAMPER == "reseal");
    uint32_t pid = (RANK << 29) | (uint32_t(lane) << 22) | (uint32_t(lp) + ((bad && TAMPER == "page") ? 1u : 0u));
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
    return sealed[key] = s;
}
template <class W> static void set_le(W& w, int word0, const uint8_t* b) {
    for (int j = 0; j < 16; j++) w[word0 + j] = uint32_t(b[4*j]) | uint32_t(b[4*j+1]) << 8 | uint32_t(b[4*j+2]) << 16 | uint32_t(b[4*j+3]) << 24;
}
template <class W> static void set_be(W& w, int word0, const uint8_t* b, int nbytes) {
    int words = nbytes / 4;
    for (int i = 0; i < words; i++) w[word0 + i] = 0;
    for (int j = 0; j < nbytes; j++) w[word0 + words - 1 - j / 4] |= uint32_t(b[j]) << (24 - 8 * (j % 4));
}
struct Region { uint32_t base, beats; int kind; };
struct Req { bool tag; uint32_t addr; uint64_t ready; };

int main(int argc, char** argv) {
    double RATE = 1.04; int LAT = 120; std::string LAYOUTMODE = "mixed", ROOTS, DUMP, EXPECT = "pass", TABLE = "ok", LATE_ROOT; int NPAGES = 96; int KVB = 340;
    bool QUIET = false, WIPE = false;
    for (int i = 1; i < argc; i++) {
        std::string o = argv[i];
        auto nx = [&]() { return std::string(argv[++i]); };
        if (o == "--tamper") TAMPER = nx(); else if (o == "--page") TPAGE = std::stol(nx()); else if (o == "--lane") TLANE = std::stol(nx());
        else if (o == "--rate") RATE = std::stod(nx()); else if (o == "--lat") LAT = std::stoi(nx());
        else if (o == "--layout") LAYOUTMODE = nx(); else if (o == "--pages") NPAGES = std::stoi(nx());
        else if (o == "--kv-beats") KVB = std::stoi(nx());
        else if (o == "--expect") EXPECT = nx(); else if (o == "--quiet") QUIET = true; else if (o == "--wipe") WIPE = true;
        else if (o == "--roots") ROOTS = nx(); else if (o == "--dump-image") DUMP = nx(); else if (o == "--table") TABLE = nx();
        else if (o == "--late-root") LATE_ROOT = nx();
        else { fprintf(stderr, "unknown option %s\n", o.c_str()); return 2; }
    }
    for (int i = 0; i < 32; i++) KEY[i] = uint8_t(0xd0 + i);
    hex_bytes(MODEL_HEX, MODEL_ID, 32); hex_bytes(LAYOUT_HEX, LAYOUT_ID, 32);
    memcpy(ALT_MODEL, MODEL_ID, 32); ALT_MODEL[31] ^= 0x01; memcpy(ALT_LAYOUT, LAYOUT_ID, 32); ALT_LAYOUT[0] ^= 0x80;
    ectx = EVP_CIPHER_CTX_new();
    std::vector<Region> regs;
    if (LAYOUTMODE == "stream") regs.push_back({0, uint32_t(NPAGES * PAGE), 0});
    else if (LAYOUTMODE == "hole") {          // two runs of page indexes with a large hole, as the die's layout has
        regs.push_back({0, uint32_t(20 * PAGE), 0}); regs.push_back({uint32_t(300000 * PAGE), uint32_t(30 * PAGE), 0});
        regs.push_back({uint32_t(7 * PAGE), uint32_t(3 * PAGE), 0});
    } else if (LAYOUTMODE == "kv") {          // long K/V record regions between weight regions
        uint32_t a = 0, ra = 1u << 20;
        for (int k = 0; k < 4; k++) {
            regs.push_back({a, uint32_t(16 * PAGE), 0}); a += 16 * PAGE;
            if (KVB > 0) { regs.push_back({ra, uint32_t(KVB), 3}); ra += uint32_t(KVB) + 5; }
        }
    } else {
        uint32_t a = 0, ra = 1u << 20;
        int pages[] = {8, 3, 5, 12, 1, 6}, recs[] = {2, 0, 1, 3, 0, 2};
        for (int k = 0; k < 6; k++) {
            regs.push_back({a, uint32_t(pages[k] * PAGE), 0}); a += pages[k] * PAGE + (k == 2 ? 2 * PAGE : 0);
            if (recs[k]) { regs.push_back({ra, uint32_t(5 * recs[k]), 3}); ra += 5 * recs[k] + 5; }
        }
    }
    if (!DUMP.empty()) {          // the honest plaintext image, sim/build_image.py's format, NL lanes
        FILE* f = fopen(DUMP.c_str(), "wb"); FILE* x = fopen((DUMP + ".idx").c_str(), "w");
        uint64_t off = 0; uint8_t b[64]; int n = 0;
        for (auto& r : regs) if (r.kind != 3) {
            fprintf(x, "0 reg%d 0 -1 %u %u %llu\n", n++, r.base, r.beats, (unsigned long long)off);
            for (int l = 0; l < NL; l++) for (uint32_t k = 0; k < r.beats; k++) {
                plain_beat(l, r.base + k, b, TAMPER == "reseal" && l == TLANE && long((r.base + k) / PAGE) == TPAGE); fwrite(b, 1, 64, f); }
            off += uint64_t(NL) * r.beats * 64;
        }
        fclose(f); fclose(x); printf("image written: %s (%llu bytes)\n", DUMP.c_str(), (unsigned long long)off); return 0;
    }
    struct Exp { int kind; uint32_t addr; };
    std::vector<Exp> stream;
    for (auto& r : regs) for (uint32_t b = 0; b < r.beats; b++) stream.push_back({r.kind, r.base + b});

    size_t bad_from = stream.size();
    for (size_t i = 0; i < stream.size(); i++) if (stream[i].kind == 0 && long(stream[i].addr / PAGE) == TPAGE) { bad_from = i; break; }
    auto* top = new Vpage_check_top;
    auto tick = [&]() { top->clk = 0; top->eval(); top->clk = 1; top->eval(); };
    auto drive_walk = [&]() {
        for (int l = 0; l < NL; l++) {
            uint32_t wi = top->walk_idx[l];
            Region r = wi < regs.size() ? regs[wi] : Region{0, 1, 0};
            top->walk_base[l] = r.base; top->walk_beats[l] = r.beats;
            int word = (3 * l) / 32, sh = (3 * l) % 32;         // NL <= 10: one word
            (void)word; top->walk_kind = (top->walk_kind & ~(7u << sh)) | (uint32_t(r.kind) << sh);
        }
    };
    top->rst_n = 0; top->go = 0; top->desc_count = 0; top->rsp_valid = 0; top->consume = 0; top->mac_en = 0; top->walk_kind = 0;
    top->session_n = 0; top->key_valid = 0; top->wipe = 0; top->rank = RANK; top->load_valid = 0; top->admitted = 0; top->kind = 0;
    set_be(top->private_key, 0, KEY, 32);
    for (int i = 0; i < 4; i++) { drive_walk(); tick(); }
    top->rst_n = 1; top->session_n = 1;
    // admission stand-in: the table's beats, then `admitted`
    std::vector<std::vector<uint8_t>> tbeats;
    if (!ROOTS.empty()) {
        FILE* f = fopen(ROOTS.c_str(), "r"); char line[200];
        if (!f) { fprintf(stderr, "no %s\n", ROOTS.c_str()); return 2; }
        while (fgets(line, sizeof line, f)) if (strlen(line) >= 128) { std::vector<uint8_t> b(64); hex_bytes(line, b.data(), 64); tbeats.push_back(b); }
        fclose(f);
    }
    if (TABLE == "flip" && !tbeats.empty()) tbeats[0][5] ^= 0x10;            // root 0 of the table
    size_t nload = tbeats.size() - (TABLE == "short" ? 1 : 0);
    top->load_ok = 0;
    for (size_t i = 0; i < nload; i++) {
        set_be(top->load_data, 0, tbeats[i].data(), 64); top->load_valid = 1; drive_walk(); tick();
        if ((i + 1) % RPB_PAIRS == 0 || i + 1 == nload) {          // the block is in: the verifier's verdict, one clock
            const bool last = i + 1 == nload;
            top->load_valid = 0; drive_walk(); tick();
            if (!(last && TABLE == "noverdict")) { top->load_ok = 1; drive_walk(); tick(); top->load_ok = 0; }
        }
    }
    top->load_valid = 0; drive_walk(); tick();
    top->admitted = 1; drive_walk(); tick(); tick();
    if (TABLE == "late") {       // after admission: the beat holding the tampered page's slice root, with the attacker's root
        std::vector<uint8_t> b = tbeats[TPAGE / 2]; uint8_t r[32]; hex_bytes(LATE_ROOT.c_str(), r, 32);
        memcpy(b.data() + 32 * (TPAGE % 2), r, 32);
        // the load port has no address: the bench can only offer beats; offer the whole table again with the changed beat
        for (size_t i = 0; i < tbeats.size(); i++) { set_be(top->load_data, 0, (long)i == TPAGE / 2 ? b.data() : tbeats[i].data(), 64); top->load_valid = 1; drive_walk(); tick(); }
        top->load_valid = 0;
    }
    int kt = 0;
    while (!top->key_ready && kt < 10) { drive_walk(); tick(); kt++; }
    top->key_valid = 1; drive_walk(); tick(); top->key_valid = 0;
    for (int i = 0; i < 40; i++) { drive_walk(); tick(); }
    top->desc_count = regs.size(); top->go = 1;

    std::vector<std::deque<Req>> q(NL);
    std::vector<double> credit(NL, 0);
    uint64_t clk = 0, fault_clk = 0, first_rsp = 0, first_cons = 0, last_cons = 0, n_cons = 0, word_bad = 0, mac_bad = 0, bad_rsp_clk = 0;
    bool faulted = false, done = false;
    uint8_t buf[64], want[64], got[64];
    const uint64_t MAXCLK = 3000000;
    while (clk < MAXCLK && !done) {
        top->rsp_valid = 0; top->rsp_tag = 0;
        for (int l = 0; l < NL; l++) {
            if (!q[l].empty() && q[l].front().ready <= clk) {
                credit[l] += RATE;
                if (credit[l] >= 1.0) {
                    credit[l] -= 1.0;
                    Req r = q[l].front(); q[l].pop_front();
                    top->rsp_valid |= 1u << l; if (r.tag) top->rsp_tag |= 1u << l;
                    if (r.tag) {
                        uint32_t first = r.addr >> 2; int n = int(r.addr & 3) + 1;
                        for (int j = 0; j < 16; j++) top->rsp_data[16 * l + j] = 0;
                        for (int p = 0; p < n; p++) set_be(top->rsp_data, 16 * l + 4 * p, seal(l, first + p).tag, 16);
                    } else {
                        const Region* rg = nullptr;
                        for (auto& g : regs) if (r.addr >= g.base && r.addr < g.base + g.beats) rg = &g;
                        if (rg && rg->kind == 3) record_beat(l, r.addr, buf);
                        else { const Sealed& s = seal(l, r.addr / PAGE); memcpy(buf, s.ct + 64 * (r.addr % PAGE), 64); }
                        if (TAMPER != "none" && !(rg && rg->kind == 3) && long(r.addr / PAGE) == TPAGE && l == TLANE && !bad_rsp_clk) bad_rsp_clk = clk;
                        set_le(top->rsp_data, 16 * l, buf);
                    }
                    if (!first_rsp) first_rsp = clk;
                } else if (credit[l] > 1.0) credit[l] = 1.0;
            } else credit[l] = 0;
        }
        bool avail = top->beat_avail == ((1u << NL) - 1);
        top->consume = avail && n_cons < stream.size(); top->mac_en = 0;
        if (top->consume) {
            const Exp& e = stream[n_cons];
            bool w = e.kind == 0;
            top->kind = w ? 0 : 3; top->mac_en = w; top->first = (e.addr % 2) == 0; top->last = (e.addr % 2) == 1; top->beat_idx = e.addr % 2;
            for (int l = 0; l < NL; l++) {
                if (w) plain_beat(l, e.addr, want); else record_beat(l, e.addr, want);
                for (int j = 0; j < 16; j++) for (int k = 0; k < 4; k++) got[4 * j + k] = uint8_t(top->head_beat[16 * l + j] >> (8 * k));
                if (memcmp(got, want, 64)) word_bad++;
            }
            if (w && TAMPER != "none" && n_cons >= bad_from) mac_bad++;   // page K of ANY lane, or anything after it in the stream
            if (!first_cons) first_cons = clk;
            n_cons++; last_cons = clk;
        }
        drive_walk();
        top->eval();
        for (int l = 0; l < NL; l++) if ((top->req_valid >> l) & 1) q[l].push_back({bool((top->req_tag >> l) & 1), top->req_addr[l], clk + LAT + 7 * l});
        tick(); clk++;
        if ((top->lane_fault || top->check_fault) && !faulted) { faulted = true; fault_clk = clk; }
        if (n_cons == stream.size()) done = true;
        if (faulted && clk > fault_clk + 3000) done = true;
        if (!faulted && clk > last_cons + 200000 && clk > 200000) done = true;      // stuck
    }
    long fails = 0;
    auto check = [&](bool ok, const char* what) { if (!ok) { fails++; printf("CHECK FAIL: %s\n", what); } else if (!QUIET) printf("check ok: %s\n", what); };
    printf("page check bench: %d lanes, ROOT_CHECK=%d, HASH_SHARE=%d, page %d beats, memory rate %.4f, latency %d, layout %s (%zu beats per lane), tamper %s lane %ld page %ld, table %s\n",
           NL, RC_DEF, SHARE_DEF, PAGE, RATE, LAT, LAYOUTMODE.c_str(), stream.size(), TAMPER.c_str(), TLANE, TPAGE, TABLE.c_str());
    printf("clocks %llu, beats consumed per lane %llu of %zu, wrong words given to the consumer %llu, MAC beats from the tampered page index or later %llu\n",
           (unsigned long long)clk, (unsigned long long)n_cons, stream.size(), (unsigned long long)word_bad, (unsigned long long)mac_bad);
    if (first_rsp && last_cons > first_rsp)
        printf("throughput: %.4f beats/clk per lane from the first response to the last consume (%llu beats in %llu clocks); first consume %llu clocks after the first response\n",
               double(n_cons) / double(last_cons - first_rsp), (unsigned long long)n_cons, (unsigned long long)(last_cons - first_rsp), (unsigned long long)(first_cons - first_rsp));
    printf("fault %d at clock %llu: lane_fault %x open_fault %x check_fault %d cause %x table_ok %d; slices granted %u; slots used at most: lane %u, slice %u; tampered page first on the wire at clock %llu\n",
           int(faulted), (unsigned long long)fault_clk, unsigned(top->lane_fault), unsigned(top->open_fault), int(top->check_fault), unsigned(top->cause), int(top->table_ok),
           unsigned(top->slices_granted), unsigned(top->lane_used_max), unsigned(top->slice_used_max), (unsigned long long)bad_rsp_clk);
    if (EXPECT == "fault") {
        check(faulted, "a fault was raised");
        check(word_bad == 0, "every word the consumer was given is the honest plaintext");
        check(mac_bad == 0, "no beat of the tampered page index (any lane) or of a later page reached a MAC");
        if (TABLE == "noverdict") check(top->slices_granted == 0 && n_cons == 0 && !top->table_ok, "no slice granted, no beat consumed, the table not trusted");
    } else if (EXPECT == "wrong") {
        check(!faulted, "no fault (the control: nothing checks the page against the roots)");
        check(word_bad > 0, "words that are not the honest plaintext reached the consumer");
    } else {
        check(!faulted, "no fault"); check(word_bad == 0, "every word the consumer was given is the honest plaintext");
        check(n_cons == stream.size(), "every beat of the stream was released and consumed");
    }
    if (WIPE) {
        top->go = 0; top->consume = 0; top->mac_en = 0; top->rsp_valid = 0; top->wipe = 1;
        int first_done = -1;
        for (int i = 0; i < 8200 && first_done < 0; i++) { drive_walk(); tick(); if (top->erase_done == 3) first_done = i + 1; }
        printf("wipe: erase_done 3 after %d clocks\n", first_done);
        check(first_done >= 1088, "erase_done needs the sweep of the largest store (2,048 ring beats; the leaf buffers are 1,088)");
        top->wipe = 0; top->admitted = 0; drive_walk(); tick(); top->eval();
        check(!top->table_ok, "after a wipe the table is not trusted until it is admitted again");
    }
    printf("%s: %ld check(s) failed\n", fails ? "FAIL" : "PASS", fails);
    delete top;
    return fails ? 1 : 0;
}
