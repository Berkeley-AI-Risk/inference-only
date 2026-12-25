// tb_link_pqc: two ergo_link_pqc on a two-die ring (link_pqc_test_top.sv).
//   Vlink_pqc_test_top
// Good build: the power-on CAST (both dies; the start is given during it and held), then LKA2-EPH handshakes on both
// links whose eight directional masters must equal the values computed here with OpenSSL 3 (ML-KEM-1024 KeyGen from
// d || z, Encaps with IKME m, X25519, HMAC-SHA256, the key schedule) from the recorded draws, the identities
// and the transcript; then a flush and a second handshake (fresh draws, no new CAST); then tamper, downgrade and
// replay cases, each of which must fault and leave the link down; then a clean handshake again. Also:
// store-and-forward lanes (back-to-back flits), flushes in the middle of a handshake and during the
// CAST, a power-on reset during a handshake, and residue (ports, draws and every ML-KEM engine register) after each.
// -DERGO_HS_FAULT_STALL: the engines stall from their fifth operation; the port watchdog must fault the handshake.
// Fault-injected builds (-DERGO_CAST_FAULT_NTT / _EXP / _WIPE): the CAST must fail on both dies, `fault`
// must be high, no flit may ever be sent and `linked` must never rise (the negative controls).
#include "Vlink_pqc_test_top.h"
#include "verilated.h"
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/params.h>
#include <openssl/rand.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <functional>
#include <string>
#include <vector>

static int g_pass = 0, g_fail = 0;
#define CHECK(cond, ...) do { if (cond) { g_pass++; std::printf("[PASS] " __VA_ARGS__); } \
    else { g_fail++; std::printf("[FAIL] " __VA_ARGS__); } std::printf("\n"); std::fflush(stdout); } while (0)

struct W32 { uint8_t b[32]; };
static void to_wide(const uint8_t *b, uint32_t *w) { for (int i = 0; i < 8; i++) { int o = (7 - i) * 4; w[i] = (uint32_t(b[o]) << 24) | (uint32_t(b[o+1]) << 16) | (uint32_t(b[o+2]) << 8) | b[o+3]; } }
static void from_wide(const uint32_t *w, uint8_t *b) { for (int i = 0; i < 8; i++) { uint32_t v = w[7 - i]; b[4*i] = v >> 24; b[4*i+1] = v >> 16; b[4*i+2] = v >> 8; b[4*i+3] = v; } }
static void rev32(const uint8_t *a, uint8_t *b) { for (int i = 0; i < 32; i++) b[i] = a[31 - i]; }

// ---------------- OpenSSL reference ----------------
static void x25519(const uint8_t sk_le[32], const uint8_t *pk_le, uint8_t out_le[32]) {
    EVP_PKEY *s = EVP_PKEY_new_raw_private_key(EVP_PKEY_X25519, nullptr, sk_le, 32);
    if (!pk_le) { size_t l = 32; EVP_PKEY_get_raw_public_key(s, out_le, &l); EVP_PKEY_free(s); return; }
    EVP_PKEY *p = EVP_PKEY_new_raw_public_key(EVP_PKEY_X25519, nullptr, pk_le, 32);
    EVP_PKEY_CTX *c = EVP_PKEY_CTX_new(s, nullptr); EVP_PKEY_derive_init(c); EVP_PKEY_derive_set_peer(c, p);
    size_t l = 32; EVP_PKEY_derive(c, out_le, &l); EVP_PKEY_CTX_free(c); EVP_PKEY_free(p); EVP_PKEY_free(s);
}
static void hmac(const uint8_t key[32], const uint8_t *m, size_t n, uint8_t out[32]) { unsigned l = 32; HMAC(EVP_sha256(), key, 32, m, n, out, &l); }
static void sha3(const uint8_t *m, size_t n, uint8_t out[32]) { unsigned l = 32; EVP_Digest(m, n, out, &l, EVP_sha3_256(), nullptr); }
static void label(uint8_t o[32], const char *s) { std::memset(o, 0, 32); std::memcpy(o, s, std::strlen(s)); }
static void cnt_label(uint8_t o[32], const char *s) { std::memset(o, 0, 32); o[3] = 1; std::memcpy(o + 4, s, std::strlen(s)); }
static void ehdr(uint8_t role, uint8_t rank, uint64_t id, uint8_t o[32]) {
    std::memset(o, 0, 32); o[0] = 'L'; o[1] = 'K'; o[2] = 'A'; o[3] = 'E'; o[4] = 2; o[5] = 2; o[6] = role; o[7] = rank; o[8] = 2;
    for (int b = 0; b < 8; b++) o[9 + b] = uint8_t(id >> (56 - 8 * b));
}
struct Ident { uint64_t id; uint8_t sk_le[32], pk_le[32]; };
// wf: the F port's draws (nonce, e, d, z); wr: the R port's (nonce, e, m); 256-bit words as BE bytes
static void expect_link(const Ident &F, const Ident &Rr, uint8_t rankF, uint8_t rankR, const uint8_t psk[32],
                        const W32 *wf, const W32 *wr, uint8_t f2r[32], uint8_t r2f[32]) {
    uint8_t eF[32], eR[32], EF[32], ER[32];
    rev32(wf[1].b, eF); rev32(wr[1].b, eR);                 // an X25519 scalar is the word's integer: LE bytes
    x25519(eF, nullptr, EF); x25519(eR, nullptr, ER);
    uint8_t seed[64]; std::memcpy(seed, wf[2].b, 32); std::memcpy(seed + 32, wf[3].b, 32);
    EVP_PKEY_CTX *kc = EVP_PKEY_CTX_new_from_name(nullptr, "ML-KEM-1024", nullptr); EVP_PKEY_keygen_init(kc);
    OSSL_PARAM kp[2] = {OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_ML_KEM_SEED, seed, 64), OSSL_PARAM_construct_end()};
    EVP_PKEY_CTX_set_params(kc, kp); EVP_PKEY *pk = nullptr; EVP_PKEY_generate(kc, &pk); EVP_PKEY_CTX_free(kc);
    uint8_t ek[1568], ct[1568], K[32]; size_t l1 = 1568, l2 = 1568, l3 = 32;
    EVP_PKEY_get_octet_string_param(pk, OSSL_PKEY_PARAM_PUB_KEY, ek, l1, &l1);
    uint8_t m[32]; std::memcpy(m, wr[2].b, 32);
    EVP_PKEY_CTX *ec = EVP_PKEY_CTX_new_from_pkey(nullptr, pk, nullptr); EVP_PKEY_encapsulate_init(ec, nullptr);
    OSSL_PARAM ep[2] = {OSSL_PARAM_construct_octet_string(OSSL_KEM_PARAM_IKME, m, 32), OSSL_PARAM_construct_end()};
    EVP_PKEY_CTX_set_params(ec, ep); EVP_PKEY_encapsulate(ec, ct, &l2, K, &l3); EVP_PKEY_CTX_free(ec); EVP_PKEY_free(pk);
    uint8_t hek[32], hct[32]; sha3(ek, 1568, hek); sha3(ct, 1568, hct);
    uint8_t zee[32], zes[32], zse[32];
    x25519(eF, ER, zee); x25519(eF, Rr.pk_le, zes); x25519(F.sk_le, ER, zse);
    uint8_t tr[11 * 32], hF[32], hR[32];
    ehdr('F', rankF, F.id, hF); ehdr('R', rankR, Rr.id, hR);
    label(tr, "LKA2-EPH transcript v2");
    std::memcpy(tr + 32, hF, 32); std::memcpy(tr + 64, wf[0].b, 32); rev32(EF, tr + 96);
    std::memcpy(tr + 128, hR, 32); std::memcpy(tr + 160, wr[0].b, 32); rev32(ER, tr + 192);
    rev32(F.pk_le, tr + 224); rev32(Rr.pk_le, tr + 256); std::memcpy(tr + 288, hek, 32); std::memcpy(tr + 320, hct, 32);
    uint8_t zero[32] = {0}, ht[32], e[6 * 32], prk[32], x[64];
    hmac(zero, tr, sizeof tr, ht);
    label(e, "LKA2-EPH extract v2"); rev32(zee, e + 32); std::memcpy(e + 64, K, 32); rev32(zes, e + 96); rev32(zse, e + 128);
    std::memcpy(e + 160, ht, 32);
    hmac(psk, e, sizeof e, prk);
    std::memcpy(x + 32, ht, 32);
    cnt_label(x, "LKA2 F2R"); hmac(prk, x, 64, f2r);
    cnt_label(x, "LKA2 R2F"); hmac(prk, x, 64, r2f);
}

// ---------------- simulation ----------------
static Vlink_pqc_test_top *t;
static uint64_t clk = 0;
static Ident id[2];
static uint8_t psk_link[2][32];                // link L: die L's port 0 (F) with die 1-L's port 1 (R)
struct Ent { int due = -1; bool gen = false; std::vector<W32> words; } ent[2];
static long nflit[2][2];                       // flits taken per (die, tx lane) since the last flush
static std::function<void(int, int, long, uint8_t *)> tamper;
static std::vector<W32> recorded[2][2], replay_src[2][2];
static bool record = false, replay = false; static int replay_die = -1, replay_lane = -1;
static long flits_sent = 0;
// Store-and-forward interposer: each lane's flits are queued and handed to the receiver only after
// the sender has been quiet for STORE_QUIET clocks, then back to back (a flit offered in the clock after each take):
// the case for which kem_rx_ready also needs !kem_flit_we (ergo_lka2_eph).
static bool buffered = false;
static const uint64_t STORE_QUIET = 200;
static std::deque<W32> lane_q[2][2];
static uint64_t last_take[2][2];
static void set256(uint32_t *base, int slot, const uint8_t *b) { to_wide(b, base + 8 * slot); }
static void get256(const uint32_t *base, int slot, uint8_t *b) { from_wide(base + 8 * slot, b); }
static bool bitv(uint32_t v, int i) { return (v >> i) & 1; }

static void comb() {                           // die d lane l -> die 1-d lane l, through the interposer
    t->eval();
    uint32_t rv = 0, tr = 0;
    for (int d = 0; d < 2; d++) for (int l = 0; l < 2; l++) {
        int s = d * 2 + l, r = (1 - d) * 2 + l;
        if (buffered) {                                         // the sender is always taken; the receiver gets the queue
            uint8_t z[32] = {0};
            bool dv = !lane_q[d][l].empty() && clk - last_take[d][l] > STORE_QUIET;
            set256(t->rx_data.data(), r, dv ? lane_q[d][l].front().b : z);
            if (dv) rv |= 1u << r;
            tr |= 1u << s;
            continue;
        }
        uint8_t f[32]; get256(t->tx_data.data(), s, f);
        if (bitv(t->tx_valid, s)) {
            if (replay && d == replay_die && l == replay_lane && size_t(nflit[d][l]) < replay_src[d][l].size())
                std::memcpy(f, replay_src[d][l][size_t(nflit[d][l])].b, 32);
            if (tamper) tamper(d, l, nflit[d][l], f);
            rv |= 1u << r;
        }
        set256(t->rx_data.data(), r, f);
        if (bitv(t->rx_ready, r)) tr |= 1u << s;
    }
    t->rx_valid = rv; t->tx_ready = tr;
    t->eval();
}
static void step() {
    t->ent_ready = 3; t->ent_done = 0;          // entropy: a command is answered 3 clocks after it is taken
    for (int d = 0; d < 2; d++) if (ent[d].due == 0) {
        t->ent_done |= 1u << d;
        if (ent[d].gen) { W32 w; RAND_bytes(w.b, 32); ent[d].words.push_back(w); set256(t->ent_word.data(), d, w.b); }
        else { uint8_t z[32] = {0}; set256(t->ent_word.data(), d, z); }
    }
    comb();
    uint32_t take = t->tx_valid & t->tx_ready;
    if (buffered) {                                             // deliveries of this clock
        uint32_t got = t->rx_valid & t->rx_ready;
        for (int d = 0; d < 2; d++) for (int l = 0; l < 2; l++) if (bitv(got, (1 - d) * 2 + l)) lane_q[d][l].pop_front();
    }
    for (int d = 0; d < 2; d++) for (int l = 0; l < 2; l++) if (bitv(take, d * 2 + l)) {
        if (record) { W32 w; get256(t->tx_data.data(), d * 2 + l, w.b); recorded[d][l].push_back(w); }
        if (buffered) {
            W32 w; get256(t->tx_data.data(), d * 2 + l, w.b);
            if (tamper) tamper(d, l, nflit[d][l], w.b);
            lane_q[d][l].push_back(w); last_take[d][l] = clk;
        }
        nflit[d][l]++; flits_sent++;
    }
    for (int d = 0; d < 2; d++) {
        if (ent[d].due >= 0) ent[d].due--;
        if (bitv(t->ent_valid, d) && bitv(t->ent_ready, d)) { ent[d].due = 3; ent[d].gen = bitv(t->ent_gen, d); }
    }
    t->clk = 1; t->eval(); t->clk = 0; t->eval(); clk++;
}
static bool run_until(std::function<bool()> f, long max) { for (long i = 0; i < max; i++) { if (f()) return true; step(); } return f(); }
static void reset_lanes() {
    for (int d = 0; d < 2; d++) { ent[d].words.clear(); ent[d].due = -1; }
    std::memset(nflit, 0, sizeof nflit);
    for (int d = 0; d < 2; d++) for (int l = 0; l < 2; l++) lane_q[d][l].clear();
}
static uint32_t res_in_clear = 0, eng_in_clear = 0;          // residue in the last clock of the flush (clear still high)
static void flush_both(int clocks = 2000) {
    t->clear = 3; for (int i = 0; i < clocks; i++) step();
    res_in_clear = t->residue; eng_in_clear = t->eng_residue;
    t->clear = 0; step();
    reset_lanes();
}
static void power_on() { t->rst_n = 0; step(); step(); t->rst_n = 1; reset_lanes(); }
static void start_both() { t->start = 3; step(); t->start = 0; }

static bool masters_ok(const char *what) {
    if (ent[0].words.size() != 8 || ent[1].words.size() != 8) { std::printf("  %s: draws %zu %zu\n", what, ent[0].words.size(), ent[1].words.size()); return false; }
    bool ok = true;
    for (int L = 0; L < 2; L++) {                                  // link L: F = die L port 0, R = die 1-L port 1
        int f = L, r = 1 - L; uint8_t f2r[32], r2f[32];
        expect_link(id[f], id[r], uint8_t(f), uint8_t(r), psk_link[L], &ent[f].words[0], &ent[r].words[4], f2r, r2f);
        uint8_t a[32], b[32], c[32], dd[32];
        get256(t->tx_master.data(), f * 2 + 0, a);                 // F sends F2R on lane 0
        get256(t->rx_master.data(), f * 2 + 1, b);                 // F hears R2F on lane 1
        get256(t->tx_master.data(), r * 2 + 1, c);                 // R sends R2F on lane 1
        get256(t->rx_master.data(), r * 2 + 0, dd);                // R hears F2R on lane 0
        bool l = !std::memcmp(a, f2r, 32) && !std::memcmp(dd, f2r, 32) && !std::memcmp(b, r2f, 32) && !std::memcmp(c, r2f, 32);
        if (!l) std::printf("  %s: link %d masters differ from OpenSSL\n", what, L);
        ok &= l;
    }
    return ok;
}

int main(int argc, char **argv) {
    Verilated::commandArgs(argc, argv);
    t = new Vlink_pqc_test_top;
    std::printf("=== LKA2-EPH two-die ring (ergo_link_pqc x 2), %s ===\n", OpenSSL_version(OPENSSL_VERSION));
    for (int d = 0; d < 2; d++) {
        RAND_bytes(id[d].sk_le, 32); x25519(id[d].sk_le, nullptr, id[d].pk_le); id[d].id = 0xE760000000000000ull | uint64_t(0xA0 + d);
    }
    RAND_bytes(psk_link[0], 32); RAND_bytes(psk_link[1], 32);
    t->otp_min_version = 0x0202;
    t->die_id[0] = uint32_t(id[0].id); t->die_id[1] = uint32_t(id[0].id >> 32);
    t->die_id[2] = uint32_t(id[1].id); t->die_id[3] = uint32_t(id[1].id >> 32);
    for (int d = 0; d < 2; d++) {
        uint8_t be[32];
        rev32(id[d].sk_le, be); set256(t->static_sk.data(), d, be);
        rev32(id[d].pk_le, be); set256(t->static_pk.data(), d, be);
        for (int q = 0; q < 2; q++) {
            int peer = 1 - d;                                     // two-die ring: both ports face the other die
            uint64_t pid = id[peer].id;
            t->peer_id[(d * 2 + q) * 2] = uint32_t(pid); t->peer_id[(d * 2 + q) * 2 + 1] = uint32_t(pid >> 32);
            rev32(id[peer].pk_le, be); set256(t->peer_pk.data(), d * 2 + q, be);
            int L = q == 0 ? d : 1 - d;                            // port 0 is F of link d; port 1 is R of link 1-d
            set256(t->psk.data(), d * 2 + q, psk_link[L]);
        }
    }
    t->clear = 0; t->start = 0; t->ent_fault = 0;
    t->rst_n = 0; step(); step(); t->rst_n = 1;

    // ---------------- power-on CAST ----------------
    uint64_t c0 = clk;
    step(); step();
    bool cast_busy0 = t->cast_busy == 3 && t->linked == 0;
    start_both();                                                 // bind during the CAST: held until it passes
    bool done = run_until([] { return (t->cast_pass | t->cast_fail) == 3; }, 1500000);
    uint64_t cast_clk = clk - c0;
#if defined(ERGO_CAST_FAULT_NTT) || defined(ERGO_CAST_FAULT_EXP) || defined(ERGO_CAST_FAULT_WIPE)
  #if defined(ERGO_CAST_FAULT_NTT)
    const char *fi = "ERGO_CAST_FAULT_NTT (NTT zeta[1] 1729 -> 1728)";
  #elif defined(ERGO_CAST_FAULT_EXP)
    const char *fi = "ERGO_CAST_FAULT_EXP (one bit of the expected K)";
  #else
    const char *fi = "ERGO_CAST_FAULT_WIPE (the engines never report their power-on wipe: CAST C_WAIT stalls)";
  #endif
    std::printf("fault-injected build: %s\n", fi);
    CHECK(done && t->cast_fail == 3 && t->cast_pass == 0, "CAST fails on both dies (%llu clocks after reset)", (unsigned long long)cast_clk);
    run_until([] { return t->linked != 0; }, 1500000);
    CHECK(t->linked == 0 && t->fault == 3 && flits_sent == 0 && t->tok == 0x0000 && t->tokn == 0xFFFF,
          "with the CAST failed: linked never rises (1.5M more clocks), fault high on both, %ld flits sent, tokens 00/FF", flits_sent);
    flush_both(); start_both(); run_until([] { return t->linked != 0; }, 200000);
    CHECK(t->cast_fail == 3 && t->linked == 0 && flits_sent == 0, "a flush does not clear the failure (still failed, not linked, no flit)");
#elif defined(ERGO_HS_FAULT_STALL)
    std::printf("fault-injected build: ERGO_HS_FAULT_STALL (every engine stalls, busy for ever, from its 5th operation)\n");
    CHECK(done && t->cast_pass == 3, "CAST passes on both dies (its four operations per engine run) in %llu clocks", (unsigned long long)cast_clk);
    uint64_t s0 = clk;
    bool fl = run_until([] { return t->fault == 3 || t->linked != 0; }, 1500000);
    uint64_t sclk = clk - s0;
    uint32_t ever = t->linked;
    for (int i = 0; i < 5000; i++) { step(); ever |= t->linked; }
    CHECK(fl && t->fault == 3 && ever == 0 && sclk > (1u << 20),
          "the handshake's stalled KeyGen faults both dies by the port watchdog %llu clocks after the CAST (> 2^20), linked never rises",
          (unsigned long long)sclk);
    // the stalled F ports faulted; each die's R port still waits for its peer's ek (a peer wait): the die's flush
    // (ergo_controls flushes on `fault`) must leave nothing
    flush_both();
    CHECK(res_in_clear == 0 && eng_in_clear == 0 && t->residue == 0 && t->eng_residue == 0,
          "after the watchdog fault and the die flush: no residue (engines wiped, draws and port registers zero)");
#else
    (void)cast_busy0;
    CHECK(cast_busy0 && done && t->cast_pass == 3 && t->cast_fail == 0 && t->linked == 0 && flits_sent == 0,
          "CAST passes on both dies in %llu clocks after reset; no flit was sent and linked stayed low during it", (unsigned long long)cast_clk);
    // ---------------- handshake 1 (start given during the CAST) ----------------
    uint64_t h0 = clk;
    record = true;
    bool lk = run_until([] { return t->linked == 3 || t->fault != 0; }, 2000000);
    record = false;
    uint64_t hs1 = clk - h0;
    CHECK(lk && t->linked == 3 && t->fault == 0 && t->tok == 0x3C3C && t->tokn == 0xC3C3,
          "handshake 1: both dies linked %llu clocks after the CAST passed (tokens 3C/C3)", (unsigned long long)hs1);
    CHECK(masters_ok("handshake 1"), "handshake 1: all eight directional masters equal OpenSSL (ML-KEM-1024 + X25519 + PSK key schedule)");
    CHECK(t->residue == 0 && t->eng_residue == 0, "handshake 1: no residue (draws, HELLO copies, the ports' working registers; ML-KEM engines wiped, all their datapath registers zero)");
    CHECK(nflit[0][0] == 53 && nflit[0][1] == 53 && nflit[1][0] == 53 && nflit[1][1] == 53,
          "53 flits per lane and direction (3 HELLO + 49 ML-KEM + 1 CONFIRM)");
    uint8_t m1[32]; get256(t->tx_master.data(), 0, m1);
    for (int d = 0; d < 2; d++) for (int l = 0; l < 2; l++) replay_src[d][l] = recorded[d][l];
    // ---------------- flush, handshake 2 (no new CAST) ----------------
    flush_both();
    CHECK(t->linked == 0 && t->tx_master.data()[0] == 0 && t->cast_pass == 3, "a flush drops the link and the masters; the CAST stays passed");
    h0 = clk; start_both();
    lk = run_until([] { return t->linked == 3 || t->fault != 0; }, 2000000);
    uint64_t hs2 = clk - h0;
    uint8_t m2[32]; get256(t->tx_master.data(), 0, m2);
    CHECK(lk && t->linked == 3 && masters_ok("handshake 2") && std::memcmp(m1, m2, 32) != 0 && t->residue == 0,
          "handshake 2 after the flush (F's second KeyGen after a Decaps): linked in %llu clocks, masters equal OpenSSL, differ from handshake 1",
          (unsigned long long)hs2);
    // ---------------- store-and-forward lanes: back-to-back flits ----------------
    flush_both(); buffered = true;
    h0 = clk; start_both();
    lk = run_until([] { return t->linked == 3 || t->fault != 0; }, 3000000);
    CHECK(lk && t->linked == 3 && t->fault == 0 && masters_ok("store-and-forward") && t->residue == 0,
          "store-and-forward lanes (each burst delivered back to back after %llu quiet clocks): linked in %llu clocks, masters equal OpenSSL",
          (unsigned long long)STORE_QUIET, (unsigned long long)(clk - h0));
    buffered = false;
    // ---------------- flush in the middle of a handshake ----------------
    struct Abort { const char *name; std::function<bool()> at; long extra; };
    std::vector<Abort> aborts = {
        {"during F's KeyGen (5,000 clocks after the eighth draw)", [] { return ent[0].words.size() == 8 && ent[1].words.size() == 8; }, 5000},
        {"in the ek transfer (after 20 ek flits)", [] { return nflit[0][0] >= 3 + 20; }, 0},
        {"during F's Decaps (20,000 clocks after the last ct flit)", [] { return nflit[1][1] >= 3 + 49; }, 20000},
        {"after Decaps, in X25519 / KDF (100,000 clocks after the last ct flit)", [] { return nflit[1][1] >= 3 + 49; }, 100000},
    };
    for (auto &a : aborts) {
        flush_both(); start_both();
        bool at = run_until(a.at, 2000000);
        for (long i = 0; i < a.extra; i++) step();
        bool mid = at && t->linked == 0 && t->busy == 3 && t->fault == 0;
        flush_both();
        bool clean = t->residue == 0 && t->eng_residue == 0 && res_in_clear == 0 && eng_in_clear == 0 && t->linked == 0;
        start_both();
        lk = run_until([] { return t->linked == 3 || t->fault != 0; }, 2000000);
        CHECK(mid && clean && lk && t->linked == 3 && masters_ok("after abort") && t->residue == 0,
              "flush %s: no residue after the flush (engines and ports), then a new handshake links with OpenSSL-equal masters", a.name);
    }
    // ---------------- tamper, downgrade, replay ----------------
    struct Case { const char *name; std::function<void(int, int, long, uint8_t *)> f; uint16_t otp; bool rep; uint32_t victim = 0; };
    std::vector<Case> cases = {
        {"ek flit 10 (die 0 -> die 1, lane 0) one bit changed", [](int d, int l, long n, uint8_t *f) { if (d == 0 && l == 0 && n == 3 + 10) f[7] ^= 0x10; }, 0x0202, false},
        {"ct flit 30 (die 1 -> die 0, lane 1) one bit changed", [](int d, int l, long n, uint8_t *f) { if (d == 1 && l == 1 && n == 3 + 30) f[20] ^= 0x01; }, 0x0202, false},
        {"ek last flit (rho) one bit changed", [](int d, int l, long n, uint8_t *f) { if (d == 1 && l == 0 && n == 3 + 48) f[31] ^= 0x80; }, 0x0202, false},
        {"HELLO nonce changed", [](int d, int l, long n, uint8_t *f) { if (d == 0 && l == 0 && n == 1) f[0] ^= 0x01; }, 0x0202, false},
        {"HELLO ephemeral X25519 key changed", [](int d, int l, long n, uint8_t *f) { if (d == 1 && l == 1 && n == 2) f[5] ^= 0x04; }, 0x0202, false},
        // The last message of a key confirmation cannot be confirmed to its sender: die 0 sees die 1's correct
        // CONFIRMs and may link; die 1 (the receiver of the changed flit) must fault and never link. (Die 1's fault
        // flushes die 1; die 0's first collective then times out, as with any dead neighbour.)
        {"CONFIRM flit changed (die 0 -> die 1)", [](int d, int l, long n, uint8_t *f) { if (d == 0 && l == 1 && n == 52) f[0] ^= 0x01; }, 0x0202, false, 2},
        {"downgrade: HELLO header version 2 -> 1", [](int d, int l, long n, uint8_t *f) { if (d == 0 && l == 0 && n == 0) f[4] = 1; }, 0x0202, false},
        {"downgrade: an LKA1 HELLO header (\"LKA1\", version 1)", [](int d, int l, long n, uint8_t *f) {
            if (d == 1 && l == 1 && n == 0) { uint8_t h[32] = {0}; h[0] = 'L'; h[1] = 'K'; h[2] = 'A'; h[3] = '1'; h[4] = 1; h[5] = 'R'; h[6] = 1; h[7] = 2;
                for (int b = 0; b < 8; b++) h[8 + b] = f[9 + b]; std::memcpy(f, h, 32); } }, 0x0202, false},
        {"HELLO suite byte 2 -> 1", [](int d, int l, long n, uint8_t *f) { if (d == 1 && l == 0 && n == 0) f[5] = 1; }, 0x0202, false},
        {"otp_min_version 3 on die 0 (a floor above this die's version)", nullptr, 0x0203, false},
        {"replay of handshake 1's flits from die 1 on lane 1 (to die 0)", nullptr, 0x0202, true},
    };
    for (auto &c : cases) {
        flush_both();
        t->otp_min_version = c.otp; tamper = c.f; replay = c.rep; replay_die = 1; replay_lane = 1;
        start_both();
        uint32_t f = 0, ever = 0;
        for (long i = 0; i < 2000000 && !(f && i > 0 && (f | ever) == 3) && ever != 3; i++) { step(); f |= t->fault; ever |= t->linked; }
        for (int i = 0; i < 20000; i++) { step(); f |= t->fault; ever |= t->linked; }
        if (c.victim) CHECK((f & c.victim) == c.victim && (ever & c.victim) == 0,
                            "%s: the receiving die faults and never links (faulted mask %u, linked mask %u)", c.name, f, ever);
        else CHECK(f != 0 && ever == 0, "%s: faults (die mask %u), no die links", c.name, f);
        // residue: the faulted die is flushed by its controls (as ergo_controls does on `fault`); then the board flush
        t->clear = f; for (int i = 0; i < 2000; i++) step();
        uint32_t rf = (t->residue | t->eng_residue) & f;
        t->clear = 0; step();
        flush_both();
        CHECK(rf == 0 && t->residue == 0 && t->eng_residue == 0 && res_in_clear == 0,
              "%s: no residue on the faulted die after its flush, none on either die after the board flush", c.name);
        tamper = nullptr; replay = false; t->otp_min_version = 0x0202;
    }
    // ---------------- recovery ----------------
    flush_both(); start_both();
    lk = run_until([] { return t->linked == 3 || t->fault != 0; }, 2000000);
    CHECK(lk && t->linked == 3 && masters_ok("recovery") && t->residue == 0, "after the faults, a flush and a clean handshake link again with OpenSSL-equal masters");
    // ---------------- flush during the CAST; reset during a handshake ----------------
    power_on();
    for (int i = 0; i < 100000; i++) step();                     // in the CAST's Encaps
    bool in_cast = t->cast_busy == 3 && t->linked == 0;
    flush_both();
    uint64_t r0 = clk; start_both();
    done = run_until([] { return (t->cast_pass | t->cast_fail) == 3; }, 1500000);
    uint64_t rc = clk - r0;
    lk = run_until([] { return t->linked == 3 || t->fault != 0; }, 2000000);
    CHECK(in_cast && eng_in_clear == 0 && done && t->cast_pass == 3 && rc > 300000 && lk && t->linked == 3 && masters_ok("after CAST restart"),
          "flush during the CAST: engines zero in the flush, the CAST restarts from the beginning and passes (%llu clocks), then the handshake links",
          (unsigned long long)rc);
    flush_both(); start_both();
    run_until([] { return nflit[1][1] >= 3 + 49; }, 2000000);
    for (int i = 0; i < 20000; i++) step();                      // F's Decaps
    bool mid = t->busy == 3 && t->linked == 0;
    power_on();
    bool saw_zero = false;
    done = run_until([&saw_zero] { if (t->eng_residue == 0) saw_zero = true; return (t->cast_pass | t->cast_fail) == 3; }, 1500000);
    bool no_link = t->linked == 0;
    start_both();
    lk = run_until([] { return t->linked == 3 || t->fault != 0; }, 2000000);
    CHECK(mid && saw_zero && done && t->cast_pass == 3 && no_link && lk && t->linked == 3 && masters_ok("after reset") && t->residue == 0,
          "power-on reset during F's Decaps: the engines are wiped (zero) before the new CAST, which passes; a new handshake links");
#endif
    std::printf("=== LKA2-EPH two-die ring: %d PASSED, %d FAILED (%llu clocks simulated) ===\n", g_pass, g_fail, (unsigned long long)clk);
    delete t;
    return g_fail ? 1 : 0;
}
