// tb_wkey_kdf: unit test of rtl/ergo_wkey_kdf.sv on sim/wkey_kdf_unit_top.sv.
//   ./Vwkey_kdf_unit_top KAT_FILE FOLD_EXPECT_HEX [--bypass-expected]
// KAT_FILE: lines "master model layout digest salt key [build]" (hex; sim/wkey_kdf.py kat: hmac == cryptography ==
// openssl CLI; build = the page check build word, 8 hex digits, 0 when absent).
// FOLD_EXPECT_HEX: SHA-256 of the build's digest ROM as sim/wkey_kdf.py derives it (admit_digest).
// Tests (each prints PASS/FAIL; the exit code is the number of failures):
//   A  KAT: the derived lane_key equals the vector's key, for every vector (ext digest); clocks take -> delivery
//   B  admit_digest: the fold over the ROM equals FOLD_EXPECT_HEX; the key derived from it equals OpenSSL EVP KBKDF;
//      B2 the same with the pipeline's request port not ready on every other clock
//   C  key separation: one bit of master, MODEL, LAYOUT, digest or salt changed -> a different key, each equal to EVP
//   D  gating: no take before the erase lines, admission (and the fold), all banks ready, a fresh valid; no delivery
//      while a bank is not ready or the erase lines are low; one take per session; lane_key zero outside the
//      delivery clock; master key and the HMAC's key copy zero after the take, the derived copy zero after delivery;
//      session end clears keyed and a new session derives the same key again; a zero master key or salt faults;
//      lka_hmac's whole residue (key copy, chaining, inner digest, words, SHA core state; LKA_TEST) is zero after
//      delivery and after an abort; a flush (erase line low) between the take and delivery aborts:
//      every copy zero, nothing delivered, no fault, for each of the two erase lines and admission
//   E the build word: the same inputs with build word 0, 1 (ROOT_CHECK off), 2 (LAYOUT_BIND off) and 3 give
//      four distinct keys, each == EVP; only 0 gives the key of the image sealed for the protective build
//   every clock: lane_key != 0 only with lane_key_valid; lane_key_valid and provision_ready only under their inputs
#include "Vwkey_kdf_unit_top.h"
#include "Vwkey_kdf_unit_top___024root.h"
#include "verilated.h"
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/core_names.h>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <array>
#include <algorithm>

typedef std::array<uint8_t, 32> B32;
static Vwkey_kdf_unit_top* t;
static uint64_t clk = 0;
static int fails = 0, checks_fail = 0, deliveries = 0;
static bool any_err = false;
#define ROOT (t->rootp)
static B32 hexb(const std::string& h) { B32 b{}; for (int i = 0; i < 32; i++) b[size_t(i)] = uint8_t(std::stoul(h.substr(size_t(2 * i), 2), nullptr, 16)); return b; }
static std::string hexs(const B32& b) { char s[65]; for (int i = 0; i < 32; i++) snprintf(s + 2 * i, 3, "%02x", b[size_t(i)]); return s; }
template <class W> static void put(W& w, const B32& b) { for (int i = 0; i < 8; i++) w[i] = 0; for (int j = 0; j < 32; j++) w[7 - j / 4] |= uint32_t(b[size_t(j)]) << (24 - 8 * (j % 4)); }
template <class W> static B32 get(const W& w) { B32 b{}; for (int j = 0; j < 32; j++) b[size_t(j)] = uint8_t(w[7 - j / 4] >> (24 - 8 * (j % 4))); return b; }
template <class W> static bool zero(const W& w) { for (int i = 0; i < 8; i++) if (w[i]) return false; return true; }

static B32 evp_kdf(const B32& master, const B32& model, const B32& layout, const B32& digest, const B32& salt, uint32_t build = 0) {
    uint8_t ctx[15 + 128 + 28] = {0};
    memcpy(ctx + 15, model.data(), 32); memcpy(ctx + 47, layout.data(), 32); memcpy(ctx + 79, digest.data(), 32);
    memcpy(ctx + 111, salt.data(), 32);
    for (int k = 0; k < 4; k++) ctx[143 + k] = uint8_t(build >> (24 - 8 * k));     // BUILD_4 after the salt
    EVP_KDF* k = EVP_KDF_fetch(nullptr, "KBKDF", nullptr);
    EVP_KDF_CTX* c = EVP_KDF_CTX_new(k);
    char mac[] = "HMAC", md[] = "SHA256"; uint8_t label[] = "ERGO-WKEY-v2";
    OSSL_PARAM p[] = {OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_MAC, mac, 0),
                      OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, md, 0),
                      OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, (void*)master.data(), 32),
                      OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, label, 12),
                      OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_INFO, ctx, sizeof ctx), OSSL_PARAM_construct_end()};
    B32 out{};
    if (EVP_KDF_derive(c, out.data(), 32, p) != 1) { printf("EVP_KDF_derive failed\n"); exit(2); }
    EVP_KDF_CTX_free(c); EVP_KDF_free(k);
    return out;
}

static void check(bool ok, const char* what) { if (!ok) { checks_fail++; any_err = true; if (checks_fail < 20) printf("  clk %llu CHECK FAILED: %s\n", (unsigned long long)clk, what); } }
static void step() {
    t->clk = 0; t->eval();
    // every-clock checks (inputs as driven for this clock)
    if (!t->lane_key_valid) check(zero(t->lane_key), "lane_key nonzero outside lane_key_valid");
    if (t->lane_key_valid) {
        check(t->erased && t->erased_b && t->admitted && t->all_banks_ready && t->session_n, "lane_key_valid without its inputs");
        deliveries++;
    }
    if (t->provision_ready)
        check(t->erased && t->erased_b && t->admitted && t->all_banks_ready && t->session_n && (t->use_ext || t->fold_valid),
              "provision_ready without its inputs");
    t->clk = 1; t->eval(); clk++;
}
static void run(int n) { for (int i = 0; i < n; i++) step(); }
template <class F> static bool wait_for(F f, int limit) { for (int i = 0; i < limit; i++) { t->clk = 0; t->eval(); if (f()) return true; step(); } t->clk = 0; t->eval(); return f(); }

static void new_session() {
    t->session_n = 0; t->rst_n = 0; t->fold_clear = 1; t->fold_start = 0; t->provision_valid = 0;
    t->erased = 0; t->erased_b = 0; t->admitted = 0; t->all_banks_ready = 1; run(3);
    t->rst_n = 1; t->session_n = 1; t->fold_clear = 0; run(2);
    deliveries = 0;
}
static void ready_inputs() { t->erased = 1; t->erased_b = 1; t->admitted = 1; t->all_banks_ready = 1; }
// provision `master` (inputs must allow it); returns the clocks from the take to delivery, -1 on timeout
static B32 SALT{};
static long provision(const B32& master, B32& got) {
    put(t->wkey, master); put(t->wkey_salt, SALT);
    if (!wait_for([] { return t->provision_ready != 0; }, 3000)) return -2;
    t->provision_valid = 1; step(); t->provision_valid = 0;
    B32 no; no.fill(0x3c); put(t->wkey, no); put(t->wkey_salt, no);     // the pins change after the take
    uint64_t c0 = clk;
    if (!wait_for([] { return t->lane_key_valid != 0; }, 3000)) return -1;
    got = get(t->lane_key);
    long d = long(clk - c0);
    step();
    return d;
}
static bool secrets_zero() {
    return zero(ROOT->wkey_kdf_unit_top__DOT__gate__DOT__master_q) && zero(ROOT->wkey_kdf_unit_top__DOT__gate__DOT__kdf_hmac__DOT__key_q) &&
           zero(ROOT->wkey_kdf_unit_top__DOT__gate__DOT__derived_q) && zero(ROOT->wkey_kdf_unit_top__DOT__gate__DOT__salt_q) &&
           !ROOT->wkey_kdf_unit_top__DOT__gate__DOT__kdf_hmac__DOT__residue;
}
static void result(const char* name, bool ok) { printf("%s %s\n", ok && !any_err ? "PASS" : "FAIL", name); if (!(ok && !any_err)) fails++; any_err = false; }

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc < 3) { fprintf(stderr, "usage: %s KAT_FILE FOLD_EXPECT_HEX\n", argv[0]); return 2; }
    std::vector<std::array<B32, 6>> kat; std::vector<uint32_t> kbw;
    { std::ifstream f(argv[1]); std::string l; while (std::getline(f, l)) { std::istringstream s(l); std::array<B32, 6> v; std::string h; int i = 0;
        while (i < 6 && s >> h) v[size_t(i++)] = hexb(h);
        if (i == 6) { kat.push_back(v); uint32_t b = 0; if (s >> h) b = uint32_t(strtoul(h.c_str(), nullptr, 16)); kbw.push_back(b); } } }
    B32 fold_exp = hexb(argv[2]);
    Verilated::commandArgs(argc, argv);
    t = new Vwkey_kdf_unit_top;
    t->use_ext = 1; t->eval();
    printf("tb_wkey_kdf: %zu KAT vectors\n", kat.size());

    // A: KAT
    { bool ok = true; long mn = 1 << 30, mx = 0;
      for (size_t i = 0; i < kat.size(); i++) {
        new_session(); t->use_ext = 1; put(t->model_id, kat[i][1]); put(t->layout_id, kat[i][2]); put(t->ext_digest, kat[i][3]); ready_inputs();
        SALT = kat[i][4]; t->build_word = kbw[i];
        B32 got{}; long d = provision(kat[i][0], got);
        bool e = d >= 0 && got == kat[i][5] && evp_kdf(kat[i][0], kat[i][1], kat[i][2], kat[i][3], kat[i][4], kbw[i]) == kat[i][5];
        if (d >= 0) { mn = std::min(mn, d); mx = std::max(mx, d); }
        run(2);
        if (!t->keyed) e = false;
        if (!secrets_zero()) { e = false; printf("  vector %zu: a secret register is not zero after delivery\n", i); }
        if (!e) { ok = false; printf("  vector %zu: d %ld got %s want %s\n", i, d, hexs(got).c_str(), hexs(kat[i][5]).c_str()); }
      }
      t->build_word = 0;
      printf("  A: %zu vectors (%ld with a nonzero build word); take -> lane_key_valid %ld..%ld clocks\n", kat.size(),
             long(std::count_if(kbw.begin(), kbw.end(), [](uint32_t b) { return b != 0; })), mn, mx);
      result("A KAT (RTL == OpenSSL CLI == cryptography == EVP KBKDF)", ok); }

    // B: the fold
    for (int stall = 0; stall < 2; stall++) { new_session(); t->use_ext = 0; ready_inputs(); t->admitted = 1;
      B32 model = kat[0][1], layout = kat[0][2], master = kat[0][0]; SALT = kat[0][4]; put(t->model_id, model); put(t->layout_id, layout);
      run(20); bool early = t->provision_ready;                       // fold not started: no take
      t->fold_start = 1; uint64_t c0 = clk;
      bool ok = true, seen = false;
      for (int i = 0; i < 40000 && !seen; i++) { t->stall = stall ? uint8_t(i & 1) : 0; t->clk = 0; t->eval(); seen = t->fold_valid; if (!seen) step(); }
      t->stall = 0; ok = seen && !t->fold_fault;
      long fc = long(clk - c0);
      B32 dig = get(t->fold_digest);
      ok = ok && dig == fold_exp && !early;
      B32 got{}; long d = provision(master, got); B32 want = evp_kdf(master, model, layout, fold_exp, SALT);
      ok = ok && d >= 0 && got == want;
      printf("  B%s: fold %ld clocks, digest %s (expected %s); key %s (EVP %s); early take %d\n", stall ? "2" : "", fc, hexs(dig).c_str(), hexs(fold_exp).c_str(),
             hexs(got).c_str(), hexs(want).c_str(), int(early));
      result(stall ? "B2 the same with the request port stalled every other clock" : "B admit_digest fold == SHA-256 of the ROM (wkey_kdf.py) and the key from it == EVP", ok); }

    // C: separation
    { bool ok = true; std::vector<B32> keys;
      const char* nm[6] = {"none  ", "master", "MODEL ", "LAYOUT", "digest", "salt  "};
      for (int which = 0; which < 6; which++) {
        std::array<B32, 5> v = {kat[1][0], kat[1][1], kat[1][2], kat[1][3], kat[1][4]};
        if (which > 0) v[size_t(which - 1)][31] ^= 1;                 // one bit of master, model, layout, digest, salt
        new_session(); t->use_ext = 1; put(t->model_id, v[1]); put(t->layout_id, v[2]); put(t->ext_digest, v[3]); ready_inputs();
        SALT = v[4];
        B32 got{}; long d = provision(v[0], got);
        if (d < 0 || got != evp_kdf(v[0], v[1], v[2], v[3], v[4])) ok = false;
        for (auto& k : keys) if (k == got) ok = false;
        keys.push_back(got);
        printf("  C: change %s -> %s\n", nm[which], hexs(got).c_str());
      }
      result("C key separation (6 distinct keys, each == EVP)", ok); }

    // E: the build word
    { bool ok = true; std::vector<B32> keys;
      for (uint32_t bw = 0; bw < 4; bw++) {
        new_session(); t->use_ext = 1; put(t->model_id, kat[1][1]); put(t->layout_id, kat[1][2]); put(t->ext_digest, kat[1][3]); ready_inputs();
        SALT = kat[1][4]; t->build_word = bw;
        B32 got{}; long d = provision(kat[1][0], got);
        if (d < 0 || got != evp_kdf(kat[1][0], kat[1][1], kat[1][2], kat[1][3], kat[1][4], bw)) ok = false;
        if (bw == 0 && got != evp_kdf(kat[1][0], kat[1][1], kat[1][2], kat[1][3], kat[1][4])) ok = false;
        for (auto& k : keys) if (k == got) ok = false;
        keys.push_back(got);
        printf("  E: build word %u -> %s\n", bw, hexs(got).c_str());
      }
      t->build_word = 0;
      result("E build word separation (4 distinct keys, each == EVP; word 0 = the protective build's key)", ok); }

    // D: gating
    { bool ok = true; B32 m = kat[2][0], got{}; SALT = kat[2][4];
      B32 want = evp_kdf(m, kat[2][1], kat[2][2], kat[2][3], kat[2][4]);
      new_session(); t->use_ext = 1; put(t->model_id, kat[2][1]); put(t->layout_id, kat[2][2]); put(t->ext_digest, kat[2][3]);
      put(t->wkey, m); put(t->wkey_salt, SALT);
      t->provision_valid = 1;                                           // offered from before the erase (stale valid)
      run(50); ok &= !t->provision_ready;                               // D1 no erase lines
      t->erased = 1; run(50); ok &= !t->provision_ready;                // one line only
      t->erased_b = 1; run(50); ok &= !t->provision_ready;              // D2 not admitted
      t->admitted = 1; t->all_banks_ready = 0; run(50); ok &= !t->provision_ready;   // D3 a bank not ready
      t->all_banks_ready = 1; run(50); ok &= !t->provision_ready && deliveries == 0;  // D4 stale valid: no take
      printf("  D1-D4: no take without erase lines, admission, banks ready, or with a stale valid: %s\n", ok ? "yes" : "NO");
      t->provision_valid = 0; step();
      ok &= wait_for([] { return t->provision_ready != 0; }, 10);
      t->provision_valid = 1; step(); t->provision_valid = 0;
      bool held = !zero(ROOT->wkey_kdf_unit_top__DOT__gate__DOT__master_q); // copied for one clock
      step(); bool wiped = zero(ROOT->wkey_kdf_unit_top__DOT__gate__DOT__master_q);
      t->all_banks_ready = 0;                                           // D5 a bank not ready after the KDF
      run(1500); ok &= deliveries == 0;
      bool hm_zero = !ROOT->wkey_kdf_unit_top__DOT__gate__DOT__kdf_hmac__DOT__residue;
      t->all_banks_ready = 1; run(3); ok &= deliveries == 1;
      printf("  D5: master copy held %d clock then zero %d; lka_hmac residue zero after the MAC %d; delivered only once every bank "
             "is ready: %s\n", int(held), int(wiped), int(hm_zero), deliveries == 1 ? "yes" : "NO");
      ok &= held && wiped && hm_zero && secrets_zero() && t->keyed;
      t->provision_valid = 0; run(5); t->provision_valid = 1; run(200); t->provision_valid = 0; run(5);
      ok &= deliveries == 1 && !t->provision_ready;                     // D7 one take per session
      printf("  D7: second offer in the same session not taken: %s\n", deliveries == 1 ? "yes" : "NO");
      t->session_n = 0; step(); ok &= !t->keyed; t->session_n = 1; run(3); ready_inputs();   // D8 session end
      long d = provision(m, got); ok &= d >= 0 && got == want && t->keyed;
      printf("  D8: session end clears keyed; the next session derives the same key: %s\n", d >= 0 && got == want ? "yes" : "NO");
      // D9 session end in the middle of the KDF: every copy zero (lka_hmac residue included), nothing delivered
      new_session(); t->use_ext = 1; ready_inputs(); put(t->wkey, m);
      ok &= wait_for([] { return t->provision_ready != 0; }, 100);
      t->provision_valid = 1; step(); t->provision_valid = 0; run(100);
      t->session_n = 0; step(); t->session_n = 1; run(2);
      ok &= secrets_zero() && deliveries == 0 && !t->keyed;
      printf("  D9: session end during the KDF: secrets zero %d, nothing delivered %d\n", int(secrets_zero()), int(deliveries == 0));
      // D10 zero master key; zero salt
      for (int zs = 0; zs < 2; zs++) {
        new_session(); t->use_ext = 1; ready_inputs(); B32 z{};
        put(t->wkey, zs ? m : z); put(t->wkey_salt, zs ? z : SALT);
        ok &= wait_for([] { return t->provision_ready != 0; }, 100);
        t->provision_valid = 1; step(); t->provision_valid = 0; run(500);
        ok &= t->gate_fault && deliveries == 0 && !t->keyed;
        printf("  D10: zero %s -> fault %d, nothing delivered %d\n", zs ? "salt" : "master key", int(t->gate_fault), int(deliveries == 0));
      }
      // D11 a flush (either erase line or admission low for 1 or 3 clocks) after the take: during the
      // KDF, and after it (key waiting for a bank)
      const char* ln[3] = {"erased", "erased_b", "admitted"};
      for (int c = 0; c < 12; c++) {
        int when = c & 1, line = (c >> 1) % 3, len = c < 6 ? 3 : 1;
        new_session(); t->use_ext = 1; ready_inputs(); put(t->wkey, m); put(t->wkey_salt, SALT);
        ok &= wait_for([] { return t->provision_ready != 0; }, 100);
        t->provision_valid = 1; step(); t->provision_valid = 0;
        if (when) { t->all_banks_ready = 0; run(1000); }
        else run(100);
        bool derived_before = !zero(ROOT->wkey_kdf_unit_top__DOT__gate__DOT__derived_q);
        (line == 0 ? t->erased : line == 1 ? t->erased_b : t->admitted) = 0; run(len);
        ready_inputs(); t->all_banks_ready = 0; run(3);
        bool z = secrets_zero(); t->all_banks_ready = 1; run(1000);
        bool e = z && secrets_zero() && deliveries == 0 && !t->keyed && !t->gate_fault && !t->provision_ready && (when == 0 || derived_before);
        ok &= e;
        printf("  D11: %s low %d clock(s) %s: derived key present before %d; every copy zero after %d; nothing delivered %d; "
               "no fault %d; gate stays closed %d\n", ln[line], len, when ? "after the KDF (bank not ready)" : "during the KDF",
               int(derived_before), int(z), int(deliveries == 0), int(!t->gate_fault), int(!t->provision_ready));
      }
      result("D gating, wipes, session end, abort", ok); }

    printf("every-clock check failures: %d\n", checks_fail);
    printf("%s: %d failing test(s), %llu clocks\n", fails ? "FAILED" : "ALL PASS", fails, (unsigned long long)clk);
    delete t;
    return fails;
}
