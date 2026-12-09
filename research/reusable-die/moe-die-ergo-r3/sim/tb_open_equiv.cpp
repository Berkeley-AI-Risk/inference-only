// tb_open_equiv: ergo_page_open at PAGE_BEATS=1024 against the hardened qwen_weight_page_open (revision 2,
// the design team). Same inputs, every output compared on every clock: 4 pages (honest, honest, a flipped
// tag bit, then after a new session one honest page), random gaps on beat_valid and plain_ready.
// The hardened MODEL and LAYOUT defaults are used (both modules have the same defaults). Demo key only.
// revision 3: ergo_page_open expands the key one round key per clock, so after each key load it becomes page-ready
// KEY_LAG = 13 clocks after the hardened opener. The bench then holds page_valid until both are ready; in that window
// page_ready alone may differ (a ready, b not), every other output is compared as before, and the lag must be
// exactly KEY_LAG at every key load. From both ready on, the two have the same state and run in lockstep again.
#include "Vopen_equiv_top.h"
#include "verilated.h"
#include <openssl/evp.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <vector>
static uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL; z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void hex_bytes(const char* h, uint8_t* b, int n) { for (int i = 0; i < n; i++) { unsigned v; sscanf(h + 2 * i, "%2x", &v); b[i] = uint8_t(v); } }
template <class W> static void set_be(W& w, int word0, const uint8_t* b, int nbytes) {
    int words = nbytes / 4;
    for (int i = 0; i < words; i++) w[word0 + i] = 0;
    for (int j = 0; j < nbytes; j++) w[word0 + words - 1 - j / 4] |= uint32_t(b[j]) << (24 - 8 * (j % 4));
}
int main() {
    const int PB = 1024;
    uint8_t KEY[32], MODEL[32], LAYOUT[32];
    for (int i = 0; i < 32; i++) KEY[i] = uint8_t(0xd0 + i);
    hex_bytes("611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df", MODEL, 32);
    hex_bytes("47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a", LAYOUT, 32);
    EVP_CIPHER_CTX* ctx = EVP_CIPHER_CTX_new();
    struct P { uint32_t page; std::vector<uint8_t> ct; uint8_t tag[16]; bool newsession; };
    std::vector<P> pages;
    uint32_t pids[] = {17, 18, 4000, 23};
    for (int k = 0; k < 4; k++) {
        P p; p.page = pids[k]; p.ct.resize(PB * 64); p.newsession = k == 3;
        std::vector<uint8_t> pt(PB * 64);
        for (int i = 0; i < PB * 8; i++) { uint64_t w = mix(uint64_t(k) << 32 | i); memcpy(&pt[8 * i], &w, 8); }
        uint8_t iv[12] = {0}, aad[99];
        for (int b = 0; b < 4; b++) iv[8 + b] = uint8_t(p.page >> (24 - 8 * b));
        memcpy(aad, "NDIE-IMMUTABLE-PAGE-v1", 23); memcpy(aad + 23, MODEL, 32); memcpy(aad + 55, LAYOUT, 32);
        memset(aad + 87, 0, 8); for (int b = 0; b < 4; b++) aad[95 + b] = uint8_t(p.page >> (24 - 8 * b));
        int n;
        EVP_EncryptInit_ex(ctx, EVP_aes_256_gcm(), nullptr, KEY, iv);
        EVP_EncryptUpdate(ctx, nullptr, &n, aad, 99);
        EVP_EncryptUpdate(ctx, p.ct.data(), &n, pt.data(), PB * 64);
        EVP_EncryptFinal_ex(ctx, p.ct.data() + n, &n);
        EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_GCM_GET_TAG, 16, p.tag);
        if (k == 2) p.tag[3] ^= 0x10;
        pages.push_back(p);
    }
    auto* t = new Vopen_equiv_top;
    const uint64_t KEY_LAG = 13;
    uint64_t clk = 0, mism = 0, words_a = 0, faults = 0, key_loads = 0, bad_lags = 0; bool kwin = false; uint64_t lag = 0;
    auto tick = [&]() { t->clk = 0; t->eval(); t->clk = 1; t->eval(); clk++; };
    auto cmp = [&]() {
        t->eval();
        bool pr_lag = kwin && t->a_page_ready && !t->b_page_ready;   // the iterative expansion's lag (revision 3)
        if (pr_lag) lag++;
        bool d = t->a_key_ready != t->b_key_ready || (t->a_page_ready != t->b_page_ready && !pr_lag) || t->a_beat_ready != t->b_beat_ready ||
                 t->a_plain_valid != t->b_plain_valid || t->a_fault != t->b_fault || t->a_plain_page != t->b_plain_page ||
                 t->a_plain_index != t->b_plain_index;
        for (int j = 0; j < 16; j++) d = d || t->a_plaintext[j] != t->b_plaintext[j];
        if (d) { if (mism < 5) printf("MISMATCH at clock %llu\n", (unsigned long long)clk); mism++; }
        if (t->a_plain_valid && t->plain_ready) words_a++;
    };
    t->session_n = 0; t->key_valid = 0; t->page_valid = 0; t->beat_valid = 0; t->plain_ready = 1;
    set_be(t->private_key, 0, KEY, 32);
    for (int i = 0; i < 3; i++) { cmp(); tick(); }
    uint64_t rnd = 1;
    for (auto& p : pages) {
        if (p.newsession) { t->session_n = 0; for (int i = 0; i < 3; i++) { cmp(); tick(); } }
        t->session_n = 1;
        while (!t->a_key_ready && !t->a_page_ready) { cmp(); tick(); if (clk > 10000000) break; }
        if (t->a_key_ready) {
            t->key_valid = 1; cmp(); tick(); t->key_valid = 0;
            kwin = true; lag = 0; key_loads++;
            while (!(t->a_page_ready && t->b_page_ready) && !t->a_fault && !t->b_fault && clk < 10000000) {
                t->plain_ready = (mix(rnd++) % 4) != 0; cmp(); tick();
            }
            kwin = false;
            printf("key load %llu: ergo_page_open page-ready %llu clocks after the hardened opener\n", (unsigned long long)key_loads, (unsigned long long)lag);
            if (lag != KEY_LAG) bad_lags++;
        }
        while (!t->a_page_ready && !t->a_fault) { t->plain_ready = (mix(rnd++) % 4) != 0; cmp(); tick(); }
        if (t->a_fault) { faults++; continue; }
        t->page_valid = 1; t->requested_page = p.page; set_be(t->expected_tag, 0, p.tag, 16);
        cmp(); tick(); t->page_valid = 0;
        int b = 0;
        while (b < PB && !t->a_fault) {
            t->beat_valid = (mix(rnd++) % 5) != 0; t->plain_ready = (mix(rnd++) % 4) != 0;
            for (int j = 0; j < 16; j++) t->ciphertext[j] = uint32_t(p.ct[64 * b + 4 * j]) | uint32_t(p.ct[64 * b + 4 * j + 1]) << 8 |
                                                         uint32_t(p.ct[64 * b + 4 * j + 2]) << 16 | uint32_t(p.ct[64 * b + 4 * j + 3]) << 24;
            t->beat_last = b == PB - 1;
            t->eval();
            bool take = t->beat_valid && t->a_beat_ready;
            cmp(); tick();
            if (take) b++;
        }
        t->beat_valid = 0;
        for (int i = 0; i < 2000; i++) { t->plain_ready = (mix(rnd++) % 4) != 0; cmp(); tick(); }
        if (t->a_fault) faults++;
    }
    printf("open equivalence (PRIVATE_VERIFY_BUFFER=%d): %llu clocks, %llu plaintext words released, %llu fault page(s), %llu mismatching clocks, %llu key loads, %llu with a lag other than %llu\n",
           PVB_DEF, (unsigned long long)clk, (unsigned long long)words_a, (unsigned long long)faults, (unsigned long long)mism,
           (unsigned long long)key_loads, (unsigned long long)bad_lags, (unsigned long long)KEY_LAG);
    bool ok = mism == 0 && faults == 1 && words_a >= uint64_t(3 * PB) && key_loads == 2 && bad_lags == 0;
    printf("%s\n", ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}
