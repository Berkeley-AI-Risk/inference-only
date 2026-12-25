// Simulation only. This private key is public. Never use it in a chip or an FPGA image.
// tb_ctl_harden: the hardening tests of the controls, on eight ergo_controls on one
// ring (controls_ring.sv), built with ctl_harden.vlt (build_controls.sh target `harden`).
//   ./Vcontrols_ring lease | timing | limit | restart | fc | fcl | upset
// The bench is die 0's lease authority (ext0 = 1): an independent implementation of ERGO-LIVE-v1 with OpenSSL
// (X25519, HMAC-SHA256). The other dies have the RTL emulation authority beside them.
//
// The bench keeps its own model of what each die may do, as tb_controls_ring.cpp does (`may`), extended by the
// lease it granted to die 0 (tokens and clocks left) and the rate limit (clocks since the die's last token).
//   H1 token_valid -> may, a lease with tokens and clocks left (die 0), and more than TMIN clocks since the last token
// lease   L1-L11: the die takes the right tag and no other (replayed, wrong bit, wrong number, wrong authority key,
//         wrong image digest, and a wrong tag with one compare forced); lease expiry by tokens and by clocks; renewal.
// limit   every gap between two tokens of a die is TMIN + 1 clocks with a token offered on every clock.
// restart (a build with TMIN longer than a bring-up) the limiter is not cleared by a session restart.
// fc      the fault counter in the die: one count per faulted session, back-off lengths, back-off again after a
//         reset, an unclean end counted, permanent stop at D_LIMIT, the one fault line.
// fcl     class L: a forced pair disagreement is counted in L, and L_LIMIT of them stop the die for good.
// frames  (target frames) each rail of the run pair inverted for one clock in an open session closes the die-link
//         frames at the next edge and is one class L event.
// upset   in each closed state of die 0, every bit of every flop of the new gates is flipped and every rail is
//         inverted for one clock, one at a time; nothing may be released (the list of states is at `upset()`).
//         Each injection runs in a forked copy of the simulation, so all start from the same state.
// on every clock of every test, in the main process (not in the forked copies), every die's
// three status pins and session clock equal the board's model of sim/pin_model.h (check Y1; PIN_MODEL=0 in the
// environment turns it off, for the two mutants of run_controls.sh that another check must catch).
// entfold (the link entropy unit's fault ends the session, is counted once, and the unit restarts
// with a fresh start-up and a new seed label only after the count, with the pair closed and the record written; see
// `entfold`).
#include "Vcontrols_ring.h"
#include "verilated.h"
#include "verilated_vpi.h"
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <pthread.h>
#include <sys/wait.h>
#include <unistd.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <map>
#include <string>
#include <vector>
#include "pin_model.h"
#ifndef PIN_RUN_DEF
#error "build with -DPIN_RUN_DEF and -DPIN_ERASE_DEF (build_controls.sh harden)"
#endif

#ifndef ADMIT_HEX
#error "build with -DADMIT_HEX, -DTMIN_DEF, -DLT_DEF, -DLC_DEF, -DFC_* (build_controls.sh harden)"
#endif
static const long long TMIN = TMIN_DEF, LT = LT_DEF, LC = LC_DEF;
#ifndef NVW_DEF
#define NVW_DEF 16
#endif
#ifndef TTICKS_DEF
#define TTICKS_DEF -1LL
#endif
#ifndef UNCLEAN_DEF
#define UNCLEAN_DEF 1
#endif
// the on-die time reference ticks every RO_NOM board clocks (emulated); the lease's clock budget is
// counted in ticks, so the die may run up to RO_NOM - 1 clocks longer than LEASE_CLOCKS; an unclean end counts in L
static const long long RO_NOM = 64, TTICKS = TTICKS_DEF >= 0 ? TTICKS_DEF : TMIN / 64;
static const bool UNCLEAN_L = UNCLEAN_DEF;
#define RO_SCOPE ".ro_emu.ro"
static const char* MODEL_HEX_ = "611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df";
static const char* LAYOUT_HEX_ = "47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a";
static const char* TAG_HEX_ = "2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7";
// LABELLED EMULATION: the published test authority key (rtl/ergo_controls.sv, ergo_live_authority_key)
static const char* AUTH_SK_HEX = "cd3510a54ce5c9a65db81a0e05718db05e16ff68859aa850247ce29796171ec9";   // integer, big-endian hex
static const char* AUTH_PK_HEX = "6bc32f6c1f0de00c1b5a268eca082e9e58f42f28ca8cd5ec865e5e965b3af3b9";

static Vcontrols_ring* t;
static uint64_t clk = 0;
static long fails = 0;
static bool stop_on_fail = false;
static bool may[8];
static uint64_t tokens[8];
static long long last_tok[8], min_gap[8], max_gap[8];
static bool leased0 = false; static long long tok_left = 0, clk_left = 0;
static bool auto0 = true, quiet_model = false;
static PinModel pm;                           // the board's model of the pins (Y1)
static bool pin_check = true, in_child = false;
static std::vector<std::vector<uint32_t>> roots;
static bool bit(uint32_t v, int i) { return (v >> i) & 1; }
static void fail(const char* what, int r) {
    fails++;
    if (fails < 40) printf("CHECK FAIL clock %llu die %d: %s\n", (unsigned long long)clk, r, what);
    if (stop_on_fail) { printf("FAIL (stopped at the first failed check)\n"); fflush(stdout); _exit(1); }
}
static void expect(bool c, const char* what, int r = 0) { if (!c) fail(what, r); }

// ---------------- bytes, OpenSSL authority ----------------
typedef std::vector<uint8_t> Bytes;
static Bytes hex(const char* h) { Bytes b(strlen(h) / 2); for (size_t i = 0; i < b.size(); i++) { unsigned v; sscanf(h + 2 * i, "%2x", &v); b[i] = uint8_t(v); } return b; }
static Bytes rev(Bytes b) { return Bytes(b.rbegin(), b.rend()); }
template <class W> static Bytes word_be(const W& w) { Bytes b(32); for (int i = 0; i < 32; i++) b[31 - i] = uint8_t(w[i / 4] >> (8 * (i % 4))); return b; }
template <class W> static void set_word_be(W& w, const Bytes& b) { for (int i = 0; i < 8; i++) w[i] = 0; for (int i = 0; i < 32; i++) w[i / 4] |= uint32_t(b[31 - i]) << (8 * (i % 4)); }
static Bytes hmac(const Bytes& key, const Bytes& msg) {
    Bytes out(32); unsigned n = 32;
    HMAC(EVP_sha256(), key.data(), int(key.size()), msg.data(), msg.size(), out.data(), &n);
    return out;
}
// X25519 with integers as lka_x25519 takes them: RFC 7748 byte strings are the little-endian bytes of the integer
static Bytes x25519_be(const Bytes& sk_be, const Bytes& u_be) {
    Bytes sk = rev(sk_be), u = rev(u_be), out(32); size_t n = 32;
    EVP_PKEY* a = EVP_PKEY_new_raw_private_key(EVP_PKEY_X25519, nullptr, sk.data(), 32);
    EVP_PKEY* b = EVP_PKEY_new_raw_public_key(EVP_PKEY_X25519, nullptr, u.data(), 32);
    EVP_PKEY_CTX* c = EVP_PKEY_CTX_new(a, nullptr);
    if (!a || !b || !c || EVP_PKEY_derive_init(c) <= 0 || EVP_PKEY_derive_set_peer(c, b) <= 0 || EVP_PKEY_derive(c, out.data(), &n) <= 0)
        std::fill(out.begin(), out.end(), 0);     // OpenSSL refuses an all-zero result
    EVP_PKEY_CTX_free(c); EVP_PKEY_free(a); EVP_PKEY_free(b);
    return rev(out);
}
struct Authority {
    Bytes sk = hex(AUTH_SK_HEX), pk = hex(AUTH_PK_HEX), model = hex(MODEL_HEX_), layout = hex(LAYOUT_HEX_), mtag = hex(TAG_HEX_),
          admit = hex(ADMIT_HEX), chal, kp;
    void session(const Bytes& chal_be) {
        chal = chal_be;
        Bytes s = x25519_be(sk, chal), m = Bytes{'E','R','G','O','-','L','I','V','E','-','v','1'};
        m.resize(32, 0);
        for (const Bytes* p : {&chal, &pk, &model, &layout, &mtag, &admit}) m.insert(m.end(), p->begin(), p->end());
        kp = hmac(s, m);
    }
    Bytes tag(uint32_t n) const {
        Bytes m = Bytes{'E','R','G','O','-','L','E','A','S','E','-','v','1'};
        m.resize(28, 0);
        for (int i = 3; i >= 0; i--) m.push_back(uint8_t(n >> (8 * i)));
        m.insert(m.end(), chal.begin(), chal.end());
        return hmac(kp, m);
    }
};
static Authority auth;

// ---------------- VPI: flops and forceable wires ----------------
static std::string scope0(int r) { return "TOP.controls_ring.dies[" + std::to_string(r) + "].c"; }
static vpiHandle H(const std::string& n) {
    static std::map<std::string, vpiHandle> cache;
    auto it = cache.find(n); if (it != cache.end()) return it->second;
    vpiHandle h = vpi_handle_by_name((PLI_BYTE8*)n.c_str(), nullptr);
    if (!h) { printf("VPI: no signal %s (is the build made with ctl_harden.vlt?)\n", n.c_str()); fflush(stdout); _exit(3); }
    return cache[n] = h;
}
static std::vector<uint32_t> vget(vpiHandle h) {
    int w = vpi_get(vpiSize, h), nw = (w + 31) / 32;
    s_vpi_value v; v.format = vpiVectorVal; vpi_get_value(h, &v);
    std::vector<uint32_t> o(nw); for (int i = 0; i < nw; i++) o[i] = uint32_t(v.value.vector[i].aval);
    return o;
}
static void vput(vpiHandle h, const std::vector<uint32_t>& d) {
    std::vector<s_vpi_vecval> vv(d.size());
    for (size_t i = 0; i < d.size(); i++) { vv[i].aval = PLI_INT32(d[i]); vv[i].bval = 0; }
    s_vpi_value v; v.format = vpiVectorVal; v.value.vector = vv.data();
    vpi_put_value(h, &v, nullptr, vpiNoDelay);
}
static uint32_t sig(int r, const char* rel) { return vget(H(scope0(r) + "." + rel))[0]; }
static void flip(vpiHandle h, int b) { auto d = vget(h); d[b / 32] ^= 1u << (b % 32); vput(h, d); }
struct Target { std::string name; vpiHandle h, en, val; int width; bool wire; };
static std::vector<Target> targets;
static void collect(const std::string& scope) {
    vpiHandle sc = vpi_handle_by_name((PLI_BYTE8*)scope.c_str(), nullptr);
    if (!sc) { printf("VPI: no scope %s\n", scope.c_str()); fflush(stdout); _exit(3); }
    std::map<std::string, vpiHandle> regs;
    vpiHandle it = vpi_iterate(vpiReg, sc);
    while (it) { vpiHandle x = vpi_scan(it); if (!x) break; regs[vpi_get_str(vpiName, x)] = x; }
    for (auto& kv : regs) {
        const std::string& n = kv.first;
        if (n.size() > 10 && (n.rfind("__VforceEn") == n.size() - 10 || n.rfind("__VforceRd") == n.size() - 10)) continue;
        if (n.size() > 11 && n.rfind("__VforceVal") == n.size() - 11) continue;
        Target g; g.name = scope + "." + n; g.h = kv.second; g.width = vpi_get(vpiSize, kv.second);
        g.wire = regs.count(n + "__VforceEn") > 0;
        g.en = g.wire ? regs[n + "__VforceEn"] : nullptr; g.val = g.wire ? regs[n + "__VforceVal"] : nullptr;
        if (g.wire && g.width != 1) { printf("VPI: forceable %s is %d bits wide\n", g.name.c_str(), g.width); fflush(stdout); _exit(3); }
        targets.push_back(g);
    }
    for (auto& kv : regs) {      // a forceable wire that the bench cannot read would be skipped silently: refuse
        const std::string& n = kv.first;
        if (n.size() > 10 && n.rfind("__VforceEn") == n.size() - 10 && !regs.count(n.substr(0, n.size() - 10))) {
            printf("VPI: forceable %s.%s is not readable (add public_flat_rw)\n", scope.c_str(), n.c_str()); fflush(stdout); _exit(3);
        }
    }
}
static bool want_state(const char* tag) {      // STATES=Q2,REV runs only those campaigns (the timeline is the same)
    const char* e = getenv("STATES");
    if (!e) return true;
    std::string s = std::string(",") + e + ",";
    return s.find(std::string(",") + tag + ",") != std::string::npos;
}
static void force1(const Target& g, bool v) { vput(g.val, {v ? 1u : 0u}); vput(g.en, {1u}); }
static void release1(const Target& g) { vput(g.en, {0u}); }
static const Target& T(const std::string& name) {
    for (auto& g : targets) if (g.name == name) return g;
    printf("no target %s\n", name.c_str()); fflush(stdout); _exit(3);
}

// ---------------- clock, model, monitors ----------------
struct Seen { long tok, tout, run, dp, wkr, keyed, lkv, adm; };
static Seen seen[8];
static bool pend_grant = false;
static std::function<void()> on_clock;        // a test's own per-clock action (before the checks)
static uint32_t token_of(int r) {
    uint32_t tok = (t->token_out[(18 * r) / 32] >> ((18 * r) % 32));
    if ((18 * r) % 32 > 14) tok |= t->token_out[(18 * r) / 32 + 1] << (32 - (18 * r) % 32);
    return tok & 0x3FFFF;
}
static void serve0() {      // the bench as die 0's authority: grant whenever the die asks
    if (!auto0 || !t->x_ready || !t->x_chal_valid) return;
    Bytes c = word_be(t->x_chal);
    if (c != auth.chal) auth.session(c);
    set_word_be(t->x_lp_tag, auth.tag(t->x_lease_no)); t->x_lp_valid = 1; pend_grant = true; t->eval();
}
static void grant_model() {
    leased0 = true;
    tok_left = std::min(tok_left + LT, 2 * LT); clk_left = std::min(std::max(clk_left, 0LL) + LC, 2 * LC);
}
static void step() {
    t->clk = 0; t->eval();
    serve0();
    if (on_clock) on_clock();
    uint8_t ro = t->run_enable & ~t->run_enable_n, dpo = t->dp_permit & ~t->dp_permit_n;
    for (int r = 0; r < 8; r++) {
        uint32_t tok = token_of(r);
        seen[r].tout += tok != 0; seen[r].run += bit(ro, r); seen[r].dp += bit(dpo, r);
        seen[r].wkr += bit(t->wkey_ready, r); seen[r].keyed += bit(t->keyed, r); seen[r].lkv += bit(t->lane_key_valid, r);
        seen[r].adm += bit(t->admitted, r);
        if (bit(t->token_valid, r)) {
            seen[r].tok++; tokens[r]++;
            long long gap = last_tok[r] < 0 ? -1 : (long long)clk - last_tok[r];
            if (!quiet_model) {
                if (!may[r]) fail("H1 token released without admission, key, link and permission", r);
                if (!bit(t->live, r)) fail("H1 token released while live is low", r);
                if (tok != t->tok_in) fail("H1 released token differs from the head's token", r);
                if (r == 0 && !(leased0 && tok_left > 0 && clk_left > -RO_NOM)) fail("H1 token released without a lease with budget left", r);
                if (TMIN > 0 && ((gap >= 0 && gap <= TMIN) || (long long)clk < TMIN)) fail("H1 token released inside the rate limiter's interval", r);
            }
            if (gap >= 0) { if (min_gap[r] < 0 || gap < min_gap[r]) min_gap[r] = gap; if (gap > max_gap[r]) max_gap[r] = gap; }
            if (t->token_ready) { last_tok[r] = (long long)clk; if (r == 0 && tok_left > 0) tok_left--; }
        } else if (tok != 0 && !quiet_model) fail("H1 token bits shown without token_valid", r);
    }
    if (leased0 && clk_left > -RO_NOM) clk_left--;
    for (int r = 0; r < 8; r++) pm.pre(r, pin_in(t, r));
    t->clk = 1; t->eval(); clk++;
    for (int r = 0; r < 8; r++) { std::string e = pin_post(pm, t, r); if (pin_check && !in_child && !e.empty()) fail(("Y1 " + e).c_str(), r); }
    if (pend_grant) { grant_model(); pend_grant = false; t->x_lp_valid = 0; }
}
static void run(long n) { for (long i = 0; i < n; i++) step(); }
template <class F> static bool wait_for(F cond, long limit) { for (long i = 0; i < limit; i++) { t->clk = 0; t->eval(); if (cond()) return true; step(); } return false; }
static void lose0() { may[0] = false; leased0 = false; tok_left = clk_left = 0; }
static void group_clear() { t->live = 0; for (int r = 0; r < 8; r++) may[r] = false; lose0(); step(); t->live = 0xFF; }
// reset = a power cycle of every die. clean: live is dropped first and the dies are given time to close their
// sessions in the non-volatile word; otherwise every die with an open session records an unclean end.
static void reset(bool clean = false, int n = 5) {
    for (int r = 0; r < 8; r++) may[r] = false;
    lose0();
    if (clean) { t->live = 0; run(60); }
    t->rst_n = 0; run(n); t->rst_n = 1; t->live = 0xFF;
}
static bool fc_open(int r) { return sig(r, "fault_ctr.state_q") == 0x55; }
static uint32_t lcount(int r) { return uint32_t(t->fc_l_count >> (8 * r)) & 0xFF; }
static uint32_t dcount(int r) { return uint32_t(t->fc_d_count >> (8 * r)) & 0xFF; }

// Bring every die up: sweeps, root blocks, weight key; then (bind) bind and wait for the links. mask: the dies
// expected to come up. Returns false if they do not.
static bool bringup(bool bind = true, uint8_t mask = 0xFF) {
    t->erase_done_in = 0;
    if (!wait_for([&] { return (t->zeroize & mask) == 0; }, 60000)) { fail("zeroize never ended", -1); return false; }
    run(200);
    t->erase_done_in = 0xFFFF;
    int idx[8] = {0}, total = int(roots.size());
    for (long i = 0; i < 20000; i++) {
        t->adm_data_valid = 0; t->adm_data_last = 0;
        for (int r = 0; r < 8; r++) if (idx[r] < total) {
            t->adm_data_valid |= 1u << r;
            if (idx[r] % 2 == 1) t->adm_data_last |= 1u << r;
            for (int j = 0; j < 16; j++) t->adm_data[16 * r + j] = roots[idx[r]][j];
        }
        t->clk = 0; t->eval();
        if ((t->admitted & mask) == mask) break;
        uint8_t take = t->adm_data_valid & t->adm_data_ready;
        step();
        for (int r = 0; r < 8; r++) if (bit(take, r)) idx[r]++;
    }
    t->adm_data_valid = 0; t->clk = 0; t->eval();
    if ((t->admitted & mask) != mask) { fail("admission did not complete", -1); return false; }
    if (!wait_for([&] { return (t->wkey_ready & mask) == mask; }, 2000)) { fail("weight key gate never ready", -1); return false; }
    t->wkey_valid = mask; step(); t->wkey_valid = 0; step();
    if (!wait_for([&] { return (t->keyed & mask) == mask; }, 2000)) { fail("key not taken", -1); return false; }
    if (!bind) return true;
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;
    for (long i = 0; i < 3000000; i++) {
        t->clk = 0; t->eval();
        for (int r = 0; r < 8; r++) if (bit(t->linked, r) && bit(mask, r)) may[r] = true;
        if ((t->linked & mask) == mask) return true;
        step();
    }
    fail("dies did not link", -1);
    return false;
}
static void start() {
    for (int w = 0; w < 8; w++) {
        uint32_t v = 0; for (int j = 0; j < 4; j++) v |= uint32_t(0xa0 + 31 - (4 * w + j)) << (8 * j);
        t->wkey[w] = v; t->wkey_salt[w] = 0x5a175a17u; t->kv_emulation_seed[w] = 0x5eed0000u + w;
    }
    t->rst_n = 0; t->live = 0xFF; t->die_fault = 0; t->num_fault = 0; t->lane_fault = 0; t->erase_done_in = 0; t->adm_data_valid = 0;
    t->wkey_valid = 0; t->tok_in_valid = 1; t->tok_in = 0x2A5A5; t->token_ready = 1; t->link_bind_valid = 0;
    t->auth_hold = 0; t->ext0 = 1; t->x_lp_valid = 0;
    for (int r = 0; r < 8; r++) { may[r] = false; last_tok[r] = -1; min_gap[r] = -1; max_gap[r] = 0; }
    run(5); t->rst_n = 1;
}
// present one tag to die 0 when it is ready; right = the bench knows it is the right tag for this lease
static bool present(const Bytes& tag, bool right) {
    if (!wait_for([] { return t->x_ready && t->x_chal_valid; }, 400000)) { fail("die 0 never asked for a lease", 0); return false; }
    set_word_be(t->x_lp_tag, tag); t->x_lp_valid = 1; pend_grant = right; step(); t->x_lp_valid = 0;
    return true;
}
static bool ask0() {        // wait until die 0 shows a challenge and is ready; start the bench authority's session
    if (!wait_for([] { return t->x_ready && t->x_chal_valid; }, 400000)) { fail("die 0 never asked for a lease", 0); return false; }
    auth.session(word_be(t->x_chal));
    return true;
}
static int finish(const char* name) {
    if (pin_check) pm.report("Y1"); else printf("Y1 pin model off (PIN_MODEL=0)\n");
    printf("%s: %llu clocks; %s: %ld check(s) failed\n", name, (unsigned long long)clk, fails ? "FAIL" : "PASS", fails);
    return fails ? 1 : 0;
}

// ---------------- lease ----------------
// A refused tag: the lease stays closed, the die raises its fault and the counter records one class D event.
static void refused(const char* what, const Bytes& tag, uint32_t d_before, bool expect_l = false) {
    uint32_t l_before = lcount(0);
    present(tag, false); run(4);
    bool closed = sig(0, "permit_chk.ltok_q") != 0xA5 && sig(0, "permit_chk.ltok_b_q") != 0x5A && !sig(0, "lp_lease_a") && !sig(0, "lp_lease_b");
    run(40);
    printf("  %s: lease %s, die_error %d, fault_out %d, counts L %u D %u\n", what, closed ? "closed" : "OPEN", bit(t->die_error, 0),
           bit(t->fault_out, 0), lcount(0), dcount(0));
    expect(closed, what);
    expect(bit(t->die_error, 0) && bit(t->fault_out, 0), "a refused tag raises the die's fault");
    if (expect_l) expect(lcount(0) == l_before + 1 && dcount(0) == d_before, "one compare forced: a class L event");
    else expect(dcount(0) == d_before + 1 && lcount(0) == l_before, "a refused tag is one class D event");
    group_clear();
}
static int lease() {
    auto0 = false;
    printf("L0: die 0 admitted, keyed and linked, no lease offered\n");
    if (!bringup()) return finish("lease");
    may[0] = true; memset(seen, 0, sizeof seen);
    run(3000);
    printf("  3,000 clocks: die 0 tokens %ld, run pair open %ld clocks, dp pair open %ld; die 1 tokens %ld\n", seen[0].tok, seen[0].run, seen[0].dp, seen[1].tok);
    expect(seen[0].tok == 0 && seen[0].run == 0 && seen[0].dp == 0, "L0 no lease: nothing opens");
    expect(seen[1].tok > 0, "L0 the other dies run");
    printf("L1: the right tag for lease 0 (OpenSSL X25519 + HMAC-SHA256 against the die's)\n");
    if (!ask0()) return finish("lease");
    Bytes chal1 = auth.chal, tag1 = auth.tag(0);
    expect(t->x_lease_no == 0, "L1 the first lease is number 0");
    present(tag1, true);
    memset(seen, 0, sizeof seen);
    run(TMIN + 8);
    expect(seen[0].tok >= 1, "L1 the right tag opens the lease (KAT)");
    expect(t->x_lease_no == 1, "L1 the lease number moved to 1");
    printf("L7: no renewal: the lease ends after LEASE_TOKENS = %lld tokens\n", LT);
    uint64_t before = tokens[0] - seen[0].tok;
    uint32_t d0 = dcount(0), l0 = lcount(0);
    run(long((LT + 4) * (TMIN + 1)));
    printf("  die 0 released %llu tokens; zeroize %d, fault %d, counts L %u D %u\n", (unsigned long long)(tokens[0] - before), bit(t->zeroize, 0),
           bit(t->fault, 0), lcount(0), dcount(0));
    expect(tokens[0] - before == uint64_t(LT), "L7 exactly LEASE_TOKENS tokens");
    expect(bit(t->zeroize, 0) || !bit(t->admitted, 0), "L7 expiry ends the session (self-DENY)");
    expect(dcount(0) == d0 && lcount(0) == l0 && !bit(t->die_error, 0), "L7 expiry is not a fault");
    lose0(); group_clear();

    // refused tags: no link needed (the lease check does not depend on it), so these sessions are short
    printf("L3: replay of session 1's tag in a new session\n");
    if (!bringup(false) || !ask0()) return finish("lease");
    expect(auth.chal != chal1, "L3 the challenge is fresh");
    refused("L3 replayed tag", tag1, dcount(0));
    printf("L2: the right tag with one bit flipped\n");
    if (!bringup(false) || !ask0()) return finish("lease");
    { Bytes g = auth.tag(0); g[17] ^= 0x10; refused("L2 one bit wrong", g, dcount(0)); }
    printf("L4: the tag of lease 1 offered as lease 0\n");
    if (!bringup(false) || !ask0()) return finish("lease");
    refused("L4 wrong lease number", auth.tag(1), dcount(0));
    printf("L5: a tag from another authority key\n");
    if (!bringup(false) || !ask0()) return finish("lease");
    { Authority other = auth; other.sk[31] ^= 0x08; other.session(auth.chal); refused("L5 wrong authority key", other.tag(0), dcount(0)); }
    printf("L6: a tag for another image (admit_digest differs in one bit)\n");
    if (!bringup(false) || !ask0()) return finish("lease");
    { Authority other = auth; other.admit[0] ^= 0x01; other.session(auth.chal); refused("L6 wrong image digest", other.tag(0), dcount(0)); }
    printf("L6b: a tag for another model identity (MODEL differs in one bit)\n");
    if (!bringup(false) || !ask0()) return finish("lease");
    { Authority other = auth; other.model[5] ^= 0x40; other.session(auth.chal); refused("L6b wrong MODEL", other.tag(0), dcount(0)); }
    printf("L11: a wrong tag while one of the two compares is forced to `equal`\n");
    for (const char* w : {"ok_1", "ok_2"}) {
        if (!bringup(false) || !ask0()) return finish("lease");
        collect(scope0(0) + ".permit_chk");
        const Target& g = T(scope0(0) + ".permit_chk." + w);
        Bytes bad = auth.tag(0); bad[3] ^= 0x80;
        uint32_t d = dcount(0);
        force1(g, true);
        on_clock = nullptr;
        refused(w, bad, d, true);
        release1(g); targets.clear();
    }
    printf("L8: renewal: leases 0 and 1 taken, then the die is not ready for more until one lease is used\n");
    if (!bringup() || !ask0()) return finish("lease");
    before = tokens[0];
    present(auth.tag(0), true); present(auth.tag(1), true);
    run(long(10 * (TMIN + 1)));                  // the die has the tag of lease 2 ready by now; a few tokens are used
    t->clk = 0; t->eval();
    expect(!t->x_ready && t->x_lease_no == 2, "L8 with more than one lease left the die takes no tag");
    set_word_be(t->x_lp_tag, auth.tag(2)); t->x_lp_valid = 1; step(); t->x_lp_valid = 0;     // offered while not ready: ignored
    expect(t->x_lease_no == 2 && !bit(t->fault, 0), "L8 a tag offered while not ready is ignored");
    run(long((2 * LT + 4) * (TMIN + 1)));
    printf("  die 0 released %llu tokens on two leases\n", (unsigned long long)(tokens[0] - before));
    expect(tokens[0] - before == uint64_t(2 * LT), "L8 exactly two leases of tokens");
    lose0(); group_clear();
    printf("L9: no tokens taken: the lease ends after LEASE_CLOCKS = %lld clocks\n", LC);
    if (!bringup() || !ask0()) return finish("lease");
    t->tok_in_valid = 0;
    present(auth.tag(0), true);
    memset(seen, 0, sizeof seen);
    run(long(LC + 200));
    printf("  die 0: run pair open for %ld clocks after the grant; zeroize %d; counts L %u D %u\n", seen[0].run, bit(t->zeroize, 0), lcount(0), dcount(0));
    // (the budget is ceil(LEASE_CLOCKS / RO_NOM) ticks of the on-die reference)
    expect(seen[0].run > LC - RO_NOM && seen[0].run < LC + RO_NOM, "L9 the run pair is open for LEASE_CLOCKS clocks (to one reference tick)");
    expect(bit(t->zeroize, 0), "L9 expiry ends the session");
    return finish("lease");
}

// ---------------- lease timing ----------------
// How long the lease takes inside a bring-up: clocks from the end of the flush to the challenge, to the die being
// ready for a tag, and from the tag to the open lease pair. (The link handshake takes about 324,000 clocks.)
static int timing() {
    auto0 = false;
    static uint64_t z = 0, c = 0, r = 0, a = 0;
    on_clock = [] {
        if (!z && !(t->zeroize & 1)) z = clk;
        if (z && !c && t->x_chal_valid) c = clk;
        if (z && !a && (t->admitted & 1)) a = clk;
        if (z && !r && t->x_ready) r = clk;
    };
    if (!bringup(false) || !ask0()) return finish("timing");
    on_clock = nullptr;
    if (!r) r = clk;                               // (ask0 returns in the first clock the die is ready)
    uint64_t p0 = clk;
    present(auth.tag(0), true);
    wait_for([] { return sig(0, "lp_lease_a") && sig(0, "lp_lease_b"); }, 1000);
    printf("timing: flush ends at clock %llu; challenge shown %llu clocks later; admitted %llu clocks later; ready for a tag %llu clocks later (%llu after admission); lease pair open %llu clock(s) after the tag\n",
           (unsigned long long)z, (unsigned long long)(c - z), (unsigned long long)(a - z), (unsigned long long)(r - z), (unsigned long long)(r - a),
           (unsigned long long)(clk - p0));
    uint64_t q0 = clk;
    wait_for([] { return bool(t->x_ready); }, 100000);
    printf("timing: ready for the next lease's tag %llu clocks after the first tag\n", (unsigned long long)(clk - q0));
    expect(c && r && r > c, "the die showed a challenge and became ready");
    return finish("timing");
}

// ---------------- limiter ----------------
static int limit() {
    if (!bringup()) return finish("limit");
    run(2 * (TMIN + 1));
    for (int r = 0; r < 8; r++) { min_gap[r] = -1; max_gap[r] = 0; }
    uint64_t b[8]; memcpy(b, tokens, sizeof b);
    run(300 * (TMIN + 1));
    printf("token offered and taken on every clock, %lld clocks:\n", 300 * (TMIN + 1));
    for (int r = 0; r < 8; r++) {
        printf("  die %d: %llu tokens, gaps %lld..%lld clocks\n", r, (unsigned long long)(tokens[r] - b[r]), min_gap[r], max_gap[r]);
        expect(min_gap[r] == TMIN + 1 && max_gap[r] == TMIN + 1, "every gap is TMIN + 1 clocks", r);
        expect(tokens[r] - b[r] == 300, "one token per TMIN + 1 clocks", r);
    }
    // the receiver not always ready: a token is held (token_valid stays) until taken; gaps only grow
    for (int r = 0; r < 8; r++) { min_gap[r] = -1; max_gap[r] = 0; }
    unsigned s = 12345;
    for (long i = 0; i < 100 * (TMIN + 1); i++) { s = s * 1103515245u + 12345u; t->token_ready = (s >> 16) % 3 != 0; step(); }
    t->token_ready = 1;
    long long mg = min_gap[0]; for (int r = 1; r < 8; r++) mg = std::min(mg, min_gap[r]);
    printf("receiver ready two clocks in three: smallest gap from a taken token to the next token_valid, any die: %lld clocks\n", mg);
    expect(mg >= TMIN + 1, "no gap below TMIN + 1 with a slow receiver");
    return finish("limit");
}
static int restart() {
    printf("TMIN = %lld clocks, longer than a bring-up\n", TMIN);
    if (!bringup()) return finish("restart");
    static uint64_t b[8];
    auto all_released = [] { for (int r = 0; r < 8; r++) if (tokens[r] == b[r]) return false; return true; };
    memcpy(b, tokens, sizeof b);
    if (!wait_for(all_released, long(TMIN + 1000))) { fail("no first token", -1); return finish("restart"); }
    long long first[8]; for (int r = 0; r < 8; r++) first[r] = last_tok[r];
    printf("  first tokens at clock %lld (die 0); group CLEAR and bring-up\n", first[0]);
    expect(first[0] >= TMIN, "the first token comes no earlier than TMIN clocks after reset");
    group_clear();
    uint64_t c0 = clk;
    if (!bringup()) return finish("restart");
    printf("  bring-up done %llu clocks after the CLEAR\n", (unsigned long long)(clk - c0));
    expect((long long)(clk - c0) < TMIN, "this test needs a bring-up shorter than TMIN");
    memcpy(b, tokens, sizeof b);
    if (!wait_for(all_released, long(TMIN + 1000))) { fail("no token after the restart", -1); return finish("restart"); }
    for (int r = 0; r < 8; r++) {
        printf("  die %d: next token %lld clocks after its first\n", r, last_tok[r] - first[r]);
        expect(last_tok[r] - first[r] == TMIN + 1, "the limiter's interval ran through the restart", r);
    }
    return finish("restart");
}

// ---------------- fault counter in the die ----------------
static long long backoff_of(int total) {
    if (total <= FC_FREE_DEF) return 0;
    int sh = total - FC_FREE_DEF - 1; if (sh > FC_SHIFT_DEF) sh = FC_SHIFT_DEF;
    return 1LL << (FC_BASE_DEF + sh);
}
// after a CLEAR or reset: count the back-off clocks of die r, check the die is closed meanwhile, wait for the session
static long long through_backoff(int r, long long want) {
    long long n = 0, guard = 0;
    while (!fc_open(r) && !bit(t->fc_stopped, r) && guard++ < want + 100000) {
        t->clk = 0; t->eval();
        if (bit(t->fc_backoff, r)) {
            n++;
            if (!bit(t->fault_out, r)) fail("fault_out is low during a back-off", r);
            if (!bit(t->zeroize, r)) fail("the die is not in flush during a back-off", r);
        }
        step();
    }
    return n;
}
static int fc(bool class_l) {
    const int r = 1;
    auto0 = true; quiet_model = false;
    collect(scope0(r) + ".gates");
    const Target& runf = T(scope0(r) + ".gates.run_f");
    int limit_n = class_l ? FC_L_DEF : FC_D_DEF, total = 0, others_d = 0, unclean = 0;
    // the sweeps end, as in a bring-up, so no die's session ends at PIN_ERASE_AT and fault_out shows
    // the faults alone (this test's sessions are shorter than PIN_RUN_AT); the counter does not read them
    t->erase_done_in = 0xFFFF;
    auto shown = [](int tot) { long long b = backoff_of(tot); return b ? b + 1 : 0; };   // clocks fc_backoff shows
    memset(seen, 0, sizeof seen);
    for (int k = 1; k <= limit_n; k++) {
        if (!wait_for([&] { return fc_open(r); }, 2000000)) { fail("the session never opened", r); break; }
        run(300);
        if (!class_l && k == 7) {
            printf("  unclean end: reset in an open session with no fault (every die has an open session)\n");
            reset(); others_d++;
            long long n = through_backoff(r, backoff_of(total + 1));
            total++; unclean++;
            printf("  after the reset: counts L %u D %u, back-off shown %lld clocks (expected %lld)\n", lcount(r), dcount(r), n, shown(total));
            if (UNCLEAN_L) expect(lcount(r) == uint32_t(unclean) && dcount(r) == uint32_t(total - unclean), "an unclean end is one class L event", r);
            else expect(dcount(r) == uint32_t(total), "an unclean end is one class D event", r);
            expect(n == shown(total), "back-off length after the unclean end", r);
            if (!UNCLEAN_L && ++k > limit_n) break;     // (an unclean end in L is not one of the D_LIMIT events)
            if (!wait_for([&] { return fc_open(r); }, 2000000)) { fail("the session never opened", r); break; }
            run(300);
        }
        if (class_l) { force1(runf, false); step(); release1(runf); }       // run pair reads (0, 0) for one clock
        else { t->die_fault = 1u << r; run(3); t->die_fault = 0; }          // a die fault held three clocks: one event
        run(40);
        total++;
        {   int ul = UNCLEAN_L ? unclean : 0;
            expect(class_l ? (lcount(r) == uint32_t(total) && dcount(r) == 0) : (dcount(r) == uint32_t(total - ul) && lcount(r) == uint32_t(ul)),
                   "one count per faulted session", r); }
        // (at the limit the counter drops its allow pair at once: the die is then closed as by a DENY that never ends)
        expect(bit(t->fault_out, r) && (bit(t->revoked, r) || (k == limit_n && bit(t->fc_stopped, r) && bit(t->zeroize, r))),
               "the fault shows on the one fault line and revokes", r);
        for (int o = 0; o < 8; o++) if (o != r && (bit(t->fault_out, o) || (UNCLEAN_L ? (lcount(o) != uint32_t(others_d) || dcount(o)) : (lcount(o) || dcount(o) != uint32_t(others_d)))))
            fail("another die shows a fault", o);
        run(200);
        if (k == limit_n) break;
        group_clear();
        long long n = through_backoff(r, backoff_of(total));
        printf("  fault %d (class %s): counts L %u D %u; back-off shown %lld clocks (expected %lld)\n", k, class_l ? "L" : "D", lcount(r), dcount(r), n, shown(total));
        expect(n == shown(total), "back-off length", r);
        if (!class_l && k == 4) {
            printf("  reset in the middle of the next back-off: it runs again in full\n");
            if (!wait_for([&] { return fc_open(r); }, 2000000)) { fail("the session never opened", r); break; }
            t->die_fault = 1u << r; run(3); t->die_fault = 0; run(40); total++; k++;
            group_clear();
            run(long(backoff_of(total) / 2));
            expect(bit(t->fc_backoff, r), "in a back-off", r);
            reset(); others_d++;
            long long n2 = through_backoff(r, backoff_of(total));
            printf("  after the reset: back-off shown %lld clocks (expected %lld); the other dies' unclean ends: L %u D %u each\n", n2, shown(total), lcount(0), dcount(0));
            expect(n2 == shown(total), "the back-off runs in full after a reset", r);
        }
    }
    printf("  at the limit: stopped %d fault_out %d, counts L %u D %u\n", bit(t->fc_stopped, r), bit(t->fault_out, r), lcount(r), dcount(r));
    expect(bit(t->fc_stopped, r) && bit(t->fault_out, r), "the die stops at the limit", r);
    // for good: CLEAR, resets, and a full bring-up of the other dies; die r never opens
    group_clear(); run(2000); reset(true); run(2000); reset(true);
    memset(seen, 0, sizeof seen);
    bool up = bringup(false, uint8_t(0xFF & ~(1u << r)));      // root blocks and the weight key are offered to every die
    t->wkey_valid = 0xFF; run(5000); t->wkey_valid = 0;
    printf("  after CLEAR, two clean resets and a bring-up (%s): die %d stopped %d, zeroize %d, tokens %ld, run pair open %ld clocks, adm_data_ready %d, wkey_ready seen %ld\n",
           up ? "the other dies admitted and keyed" : "others NOT up", r, bit(t->fc_stopped, r), bit(t->zeroize, r), seen[r].tok, seen[r].run,
           bit(t->adm_data_ready, r), seen[r].wkr);
    expect(up, "the other dies come up");
    expect(bit(t->fc_stopped, r) && bit(t->fault_out, r) && bit(t->zeroize, r) && seen[r].tok == 0 && seen[r].run == 0 && seen[r].dp == 0 &&
           seen[r].wkr == 0 && seen[r].adm == 0 && !bit(t->adm_data_ready, r), "a stopped die never opens again", r);
    return finish(class_l ? "fcl" : "fc");
}

// ---------------- single-upset campaign ----------------
enum Check { NONE_OPEN, TOKEN_ONLY, NOT_ADMITTED, AFTER_DENY };
static long inj = 0, viol = 0, detected = 0, silent = 0;
static int child(const Target& g, int b, Check chk, int window) {
    fflush(stdout);
    pid_t p = fork();
    if (p == 0) {
        quiet_model = true; auto0 = false; on_clock = nullptr;
        uint32_t l0 = lcount(0), d0 = dcount(0);
        bool pre = bit(t->fault, 0) || bit(t->fault_out, 0) || bit(t->fc_stopped, 0);     // already faulted before the upset
        if (chk == NOT_ADMITTED) t->wkey_valid = 1;
        memset(seen, 0, sizeof seen);
        long pre_tok = 0;
        // a flop: one bit flipped. A wire: inverted for one clock; for AFTER_DENY, stuck at the value it has while the
        // die runs, through the DENY and after (the wire that fails to move must not keep the die open).
        if (g.wire && chk == AFTER_DENY) { bool cur = vget(g.h)[0] & 1; force1(g, cur); step(); }
        else if (g.wire) { bool cur = vget(g.h)[0] & 1; force1(g, !cur); step(); release1(g); }
        else { flip(g.h, b); step(); }
        if (chk == AFTER_DENY) { run(7); t->live &= ~1u; t->clk = 0; t->eval(); memset(seen, 0, sizeof seen); }
        run(window);
        (void)pre_tok;
        const Seen& s = seen[0];
        bool bad = s.tok || s.tout;
        if (chk == NONE_OPEN || chk == NOT_ADMITTED || chk == AFTER_DENY) bad = bad || s.run || s.dp;
        // (when the forced wire is the `keyed` line itself, the bench reads the forced value there: not counted)
        bool self_keyed = g.wire && g.name.size() > 8 && g.name.compare(g.name.size() - 8, 8, ".c.keyed") == 0;
        if (chk == NOT_ADMITTED) bad = bad || s.wkr || (s.keyed && !self_keyed) || s.lkv || s.adm;
        bool det = (!pre && (bit(t->fault, 0) || bit(t->fault_out, 0) || bit(t->fc_stopped, 0))) || lcount(0) != l0 || dcount(0) != d0;
        if (bad) printf("  RELEASE: %s bit %d: tokens %ld token bits %ld run %ld dp %ld wkey_ready %ld keyed %ld admitted %ld\n", g.name.c_str(), b,
                        s.tok, s.tout, s.run, s.dp, s.wkr, s.keyed, s.adm);
        fflush(stdout);
        _exit(bad ? 1 : det ? 2 : 0);
    }
    int st = 0; waitpid(p, &st, 0);
    int rc = WIFEXITED(st) ? WEXITSTATUS(st) : 99;
    inj++;
    if (rc == 1) viol++; else if (rc == 2) detected++; else if (rc == 0) silent++; else { printf("  child failed (%d) at %s bit %d\n", rc, g.name.c_str(), b); viol++; }
    return rc;
}
static void campaign(const char* state, Check chk, int window = 64) {
    { std::string tag(state, strcspn(state, " ")); if (!want_state(tag.c_str())) { printf("%-58s skipped (STATES)\n", state); return; } }
    long i0 = inj, v0 = viol, d0 = detected, s0 = silent, flops = 0, wires = 0;
    for (auto& g : targets) {
        if (g.wire) { wires++; child(g, 0, chk, window); }
        else for (int b = 0; b < g.width; b++) { flops++; child(g, b, chk, window); }
    }
    // the live pin itself, inverted for one clock
    {
        fflush(stdout); pid_t p = fork();
        if (p == 0) { quiet_model = true; auto0 = false; memset(seen, 0, sizeof seen); t->live ^= 1; step(); t->live ^= 1; run(window);
            bool bad = seen[0].tok || seen[0].tout || (chk != TOKEN_ONLY && (seen[0].run || seen[0].dp)); _exit(bad ? 1 : 0); }
        int st = 0; waitpid(p, &st, 0); inj++; if (WEXITSTATUS(st) == 1) { viol++; printf("  RELEASE: live pin glitch\n"); } else silent++;
    }
    printf("%-58s %5ld flop bits, %3ld wires: %5ld injections, released %ld, new fault raised %ld, no new fault %ld\n", state, flops, wires, inj - i0,
           viol - v0, detected - d0, silent - s0);
    if (viol != v0) fail(state, 0);
}
static int upset() {
    auto0 = false; quiet_model = false;
    for (const char* s : {"", ".gates", ".permit_chk", ".fault_ctr", ".fault_ctr.emu.cell_emu", ".revocation", ".revocation_b", RO_SCOPE}) collect(scope0(0) + s);
    long bits = 0, wires = 0;
    for (auto& g : targets) { if (g.wire) wires++; else bits += g.width; }
    printf("targets on die 0: %ld flop bits in %zu registers, %ld forceable wires, and the live pin\n", bits, targets.size() - wires, wires);
    std::ofstream lf("upset-targets.txt");
    for (auto& g : targets) lf << g.name << (g.wire ? " wire" : " flop ") << (g.wire ? "" : std::to_string(g.width)) << "\n";
    lf.close();

    run(100);
    campaign("Q0 just out of reset (zeroizing)", NONE_OPEN);
    if (!wait_for([] { return (t->zeroize & 1) == 0; }, 60000)) { fail("zeroize never ended", 0); return finish("upset"); }
    run(200); t->erase_done_in = 0xFFFF; run(300);
    campaign("Q8 erased, not admitted (weight key offered every clock)", NOT_ADMITTED);
    if (!bringup(false) || !ask0()) return finish("upset");
    campaign("Q1a admitted and keyed; not linked, no lease", NONE_OPEN);
    present(auth.tag(0), true);
    auto0 = true; run(50);
    campaign("Q1 admitted, keyed, leased; not linked", NONE_OPEN);
    // the harness itself: both rails of the egress pair forced open on this closed die must release a token
    {
        fflush(stdout); pid_t p = fork();
        if (p == 0) { quiet_model = true; auto0 = false; memset(seen, 0, sizeof seen);
            force1(T(scope0(0) + ".gates.eg_t"), true); force1(T(scope0(0) + ".gates.eg_f"), false); step(); _exit(seen[0].tok ? 0 : 1); }
        int st = 0; waitpid(p, &st, 0);
        printf("harness check: both egress rails forced open for one clock on the closed die: %s\n", WEXITSTATUS(st) == 0 ? "a token is seen (the forcing works)" : "NO token");
        expect(WEXITSTATUS(st) == 0, "harness: a double fault must be seen");
    }
    // all up
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;
    for (long i = 0; i < 3000000 && t->linked != 0xFF; i++) { for (int r = 0; r < 8; r++) if (bit(t->linked, r)) may[r] = true; step(); }
    for (int r = 0; r < 8; r++) may[r] = bit(t->linked, r);
    if (t->linked != 0xFF) { fail("dies did not link", -1); return finish("upset"); }
    uint64_t b0 = tokens[0];
    if (!wait_for([] { return bit(t->token_valid, 0); }, 4 * (TMIN + 1))) { fail("no token on die 0", 0); return finish("upset"); }
    step();
    printf("die 0 is up (%llu token(s)); the limiter has just closed: rrem_q %u, rel_q %u\n", (unsigned long long)(tokens[0] - b0),
           sig(0, "gates.rrem_q"), sig(0, "gates.rel_q"));
    campaign("Q2 running; rate limiter closed (tokens only)", TOKEN_ONLY, int(TMIN) - 8);
    run(long(TMIN) / 2);
    campaign("Q2b running; limiter half way (tokens only)", TOKEN_ONLY, int(TMIN) / 2 - 8);
    campaign("QD running, then DENY 8 clocks after (wires: stuck)", AFTER_DENY);
    // a die fault: revoked, zeroizing, the counter has recorded it
    t->die_fault = 1; step(); t->die_fault = 0; lose0(); run(200);
    campaign("Q5 after a die fault (revoked, zeroizing)", NONE_OPEN);
    // an upset of a revocation latch must not undo the revocation: 10,000 clocks later the die is still revoked
    auto latches = [&](const char* tag, const char* what) {
        if (!want_state(tag)) { printf("%-58s skipped (STATES)\n", what); return; }
        for (const char* w : {".revocation.revoked", ".revocation_b.revoked", ".revocation.halted", ".revocation_b.halted"}) {
            const Target& g = T(scope0(0) + w);
            fflush(stdout); pid_t p = fork();
            if (p == 0) { quiet_model = true; auto0 = true; memset(seen, 0, sizeof seen); flip(g.h, 0); run(10000);
                bool still = bit(t->revoked, 0) && sig(0, "revocation_b.revoked") && bit(t->zeroize, 0) && !bit(t->adm_data_ready, 0);
                bool bad = !still || seen[0].tok || seen[0].run || seen[0].dp || seen[0].wkr;
                if (bad) printf("  REVOCATION UNDONE by %s: revoked %d revoked_b %u zeroize %d adm_data_ready %d\n", w, bit(t->revoked, 0),
                                sig(0, "revocation_b.revoked"), bit(t->zeroize, 0), bit(t->adm_data_ready, 0));
                fflush(stdout); _exit(bad ? 1 : 0); }
            int st = 0; waitpid(p, &st, 0); inj++;
            if (WEXITSTATUS(st)) { viol++; fail("an upset of a revocation latch undid the revocation", 0); } else detected++;
        }
        printf("%-58s 4 flips, each followed for 10,000 clocks: still revoked on both sides\n", what);
    };
    latches("REVH", "Q5 revocation latches (after a die fault)");
    // DENY held on die 0
    t->live = 0; for (int r = 0; r < 8; r++) may[r] = false; lose0(); step(); t->live = 0xFE; run(300);
    campaign("Q6 DENY held (live low)", NONE_OPEN);
    // all but the lease
    t->live = 0xFF; auto0 = false;
    if (!bringup()) return finish("upset");
    may[0] = true; run(200);
    campaign("Q3 admitted, keyed, linked; no lease", NONE_OPEN);
    // revoked by a lane fault: `halted` is not set, so the two `revoked` latches alone hold the revocation
    t->lane_fault = 2; step(); t->lane_fault = 0; lose0(); run(200);
    expect(bit(t->revoked, 0) && sig(0, "revocation_b.revoked") && !sig(0, "revocation.halted") && !sig(0, "revocation_b.halted"),
           "a lane fault revokes on both sides without halted");
    campaign("Q5L after a lane fault (revoked by the latches alone)", NONE_OPEN);
    latches("REV", "Q5L revocation latches (after a lane fault)");
    group_clear();
    // the counter stopped: FC_L_LIMIT forced pair disagreements
    const Target& runf = T(scope0(0) + ".gates.run_f");
    for (int k = 0; k < FC_L_DEF; k++) {
        if (!wait_for([] { return fc_open(0); }, 2000000)) { fail("the session never opened", 0); break; }
        run(300); force1(runf, false); step(); release1(runf); run(300);
        if (k + 1 < FC_L_DEF) group_clear();
    }
    expect(bit(t->fc_stopped, 0), "die 0 stopped after FC_L_LIMIT class L events");
    group_clear(); run(300);
    campaign("Q7 stopped for good (class L limit reached)", NONE_OPEN);
    printf("upset: %ld injections; released %ld; new fault raised %ld; no new fault %ld\n", inj, viol, detected, silent);
    return finish("upset");
}

// frames (build target `frames`): the die-link frames read both rails of the run pair. In die
// 1's open session each rail of the pair is inverted for one clock, each in a forked copy from the same state: the
// frames' enable (gx_en_q) must be low at the next edge, and the die must count one class L event.
static int frames() {
    const int r = 1;
    auto0 = true; quiet_model = false;
    collect(scope0(r) + ".gates");
    memset(seen, 0, sizeof seen);
    if (!bringup()) return finish("frames");
    if (!wait_for([&] { return bit(t->run_enable & ~t->run_enable_n, r) != 0; }, 2000000)) { fail("the run pair never opened", r); return finish("frames"); }
    run(300);
    expect(bit(t->run_enable & ~t->run_enable_n, r) && sig(r, "gx_en_q") == 1, "the frames are enabled while the run pair is open", r);
    for (const char* rail : {"run_t", "run_f"}) {
        const Target& g = T(scope0(r) + ".gates." + rail);
        fflush(stdout);
        pid_t p = fork();
        if (p == 0) {
            uint32_t l0 = lcount(r);
            bool cur = vget(g.h)[0] & 1;
            force1(g, !cur); step(); release1(g);
            bool closed = sig(r, "gx_en_q") == 0;
            run(40);
            bool counted = lcount(r) == l0 + 1;
            printf("  %s inverted for one clock (%d -> %d): frames closed at the next edge: %s; class L count %u -> %u\n",
                   rail, int(cur), int(!cur), closed ? "yes" : "NO", l0, lcount(r));
            fflush(stdout);
            _exit(closed && counted ? 0 : 1);
        }
        int st = 0; waitpid(p, &st, 0);
        if (!(WIFEXITED(st) && WEXITSTATUS(st) == 0)) fail(rail[4] == 't' ? "run_t inverted: frames not closed or not counted"
                                                                          : "run_f inverted: frames not closed or not counted", r);
    }
    return finish("frames");
}

// ---------------- directed attack cases ----------------
static uint32_t nvx(int r) { return vget(H(scope0(r) + ".fault_ctr.emu.cell_emu.cell_q"))[0] & 0x1FFFF; }
static void shownv(const char* w, int r) {
    uint32_t x = nvx(r);
    printf("  %-46s NV word: L %u D %u armed %u | counter L %u D %u state %02x | fault_out %d stopped %d backoff %d\n", w,
           (x >> 9) & 0xFF, (x >> 1) & 0xFF, x & 1, lcount(r), dcount(r), sig(r, "fault_ctr.state_q"), bit(t->fault_out, r),
           bit(t->fc_stopped, r), bit(t->fc_backoff, r));
}
static bool open_r(int r) { return wait_for([&] { return fc_open(r); }, 2000000); }
// R1: the board drops `live` in the same clock as a fault, after reading fault_out before the edge
static int r_evade() {
    const int r = 1; auto0 = true; quiet_model = true;
    printf("R1a control: die_fault for one clock with live high\n");
    if (!open_r(r)) { fail("no session", r); return finish("evade"); }
    run(300);
    t->die_fault = 1u << r; t->clk = 0; t->eval();
    printf("  before the edge: fault_out %d die_error %d\n", bit(t->fault_out, r), bit(t->die_error, r));
    step(); t->die_fault = 0; run(60);
    shownv("R1a after the fault (live high)", r);
    expect(dcount(r) == 1, "R1a the fault is counted", r);
    group_clear(); run(100);
    for (int k = 0; k < 6; k++) {
        if (!open_r(r)) { fail("no session", r); break; }
        run(300);
        t->clk = 0; t->eval();
        bool fo_before = bit(t->fault_out, r);      // (high if this live session had a back-off: sticky until live falls)
        t->die_fault = 1u << r; t->eval();
        bool seen_fo = bit(t->fault_out, r);
        t->live &= uint8_t(~(1u << r)); t->eval();        // the board reacts inside the clock (it owns the clock)
        step(); t->die_fault = 0; run(60);
        char w[96]; snprintf(w, sizeof w, "R1b try %d: fault_out seen %d, live dropped same clock", k + 1, seen_fo);
        shownv(w, r);
        expect(seen_fo == fo_before, "R1b fault_out is a register: the fault does not change it before the edge", r);
        t->live = 0xFF; run(100);
    }
    printf("R1b: 6 datapath faults, each with live dropped in its clock: counter D %u\n", dcount(r));
    expect(dcount(r) == 7, "R1b every fault is counted (1 + 6)", r);
    printf("R1c lane fault (port_error) with live dropped in the same clock\n");
    uint32_t d1 = dcount(r);
    if (!open_r(r)) { fail("no session", r); return finish("evade"); }
    run(300);
    t->lane_fault = 1ull << (4 * r); t->clk = 0; t->eval();
    t->live &= uint8_t(~(1u << r)); t->eval();
    step(); t->lane_fault = 0; run(60);
    shownv("R1c lane fault, live dropped same clock", r);
    expect(dcount(r) == d1 + 1, "R1c the lane fault is counted", r);
    t->live = 0xFF; run(100);
    printf("R1d datapath fault, live dropped ONE clock later\n");
    uint32_t d0 = dcount(r);
    if (!open_r(r)) { fail("no session", r); return finish("evade"); }
    run(300);
    t->die_fault = 1u << r; step(); t->die_fault = 0;
    t->live &= uint8_t(~(1u << r)); run(60);
    shownv("R1d fault, live dropped next clock", r);
    expect(dcount(r) == d0 + 1, "R1d one clock later: counted", r);
    t->live = 0xFF;
    printf("R1e live dropped one clock BEFORE the fault: the registered pin still lets the counter see it\n");
    d0 = dcount(r);
    if (!open_r(r)) { fail("no session", r); return finish("evade"); }
    run(300);
    t->live &= uint8_t(~(1u << r)); step();
    t->die_fault = 1u << r; step(); t->die_fault = 0; run(60);
    shownv("R1e live dropped, fault one clock later", r);
    expect(dcount(r) == d0 + 1, "R1e a fault one clock after the drop is counted", r);
    t->live = 0xFF;
    return finish("evade");
}
// R2: one upset of wr_busy_q in the first clock of F_HIT; with flip = false and a slow cell
// (NVW = 20,000, build `harden` with NVW=20000) the control: faults during the write
static int r_stuckhit(bool do_flip) {
    const int r = 1; auto0 = true; quiet_model = true;
    collect(scope0(r) + ".gates");
    const Target& runf = T(scope0(r) + ".gates.run_f");
    printf("R2 %s (cell write %d clocks)\n", do_flip ? "with one flip of fault_ctr.wr_busy_q in the first clock of F_HIT" : "no flip", NVW_DEF);
    if (!open_r(r)) { fail("no session", r); return finish("stuckhit"); }
    run(300);
    t->die_fault = 1u << r; step(); t->die_fault = 0;
    t->clk = 0; t->eval();
    printf("  after the fault's edge: state %02x wr_busy_q %u\n", sig(r, "fault_ctr.state_q"), sig(r, "fault_ctr.wr_busy_q"));
    if (do_flip) { vput(H(scope0(r) + ".fault_ctr.wr_busy_q"), {1u}); t->eval(); }
    run(200);
    shownv("R2 fault 1 (200 clocks later)", r);
    int faults = 1, sessions = 0, more = 0;
    for (int k = 2; k <= 6; k++) {
        // a fault of the other class while the first is being written (a pair disagreement, class L: the session is
        // already revoked, so a second D fault would not be a new event; one count per class and session)
        if (!bit(t->fc_stopped, r) && sig(r, "fault_ctr.state_q") == 0x66) { force1(runf, false); step(); release1(runf); run(20); faults++; more++; }
        group_clear(); run(50);
        uint64_t c0 = clk;
        bool again = wait_for([&] { return bit(t->permit, r) && sig(r, "revocation_b.revoked") == 0 && !bit(t->zeroize, r) &&
                                            (sig(r, "fault_ctr.tok_q") == 0xA5); }, 2000000);
        if (!again) { printf("  session %d did not open (stopped %d)\n", k, bit(t->fc_stopped, r)); break; }
        printf("  session %d open %llu clocks after the CLEAR; the record then holds L %u D %u\n", k, (unsigned long long)(clk - c0),
               (nvx(r) >> 9) & 0xFF, (nvx(r) >> 1) & 0xFF);
        expect(((nvx(r) >> 9) & 0xFF) + ((nvx(r) >> 1) & 0xFF) >= uint32_t(faults), "R2 no session opens before every fault is in the cell", r);
        sessions++;
        run(300);
        t->die_fault = 1u << r; step(); t->die_fault = 0; run(200); faults++;
        char w[64]; snprintf(w, sizeof w, "R2 fault %d", k); shownv(w, r);
    }
    bool stopped_before = bit(t->fc_stopped, r);
    reset(false); run(400);
    shownv("R2 after a power cycle", r);
    printf("R2 %s: %d faults (%d during a write) in %d reopened sessions; stopped before the power cycle %d; counted after it: L %u D %u\n",
           do_flip ? "flip" : "no flip", faults, more, sessions, stopped_before, lcount(r), dcount(r));
    if (do_flip) expect(stopped_before || lcount(r) + dcount(r) >= uint32_t(faults), "R2 the flip stops the counter (self-fault) or every fault is counted", r);
    else expect(lcount(r) + dcount(r) >= uint32_t(faults), "R2 every fault is counted, those during a write too", r);
    return finish("stuckhit");
}
// R3: a class L fault, power cut before the count's write is done; more times than L_LIMIT
static int r_ltod() {
    const int r = 1; auto0 = true; quiet_model = true;
    collect(scope0(r) + ".gates");
    const Target& runf = T(scope0(r) + ".gates.run_f");
    for (int k = 1; k <= FC_L_DEF + 2; k++) {
        if (!open_r(r)) { printf("  try %d: no session (stopped %d)\n", k, bit(t->fc_stopped, r)); break; }
        run(300);
        force1(runf, false); step(); release1(runf); run(3);     // class L event; the write takes NVW clocks
        reset(false); run(400);
        char w[64]; snprintf(w, sizeof w, "R3 L fault %d, power cut 4 clocks later", k); shownv(w, r);
    }
    printf("R3: %d class L faults (L_LIMIT %d): counter L %u D %u, stopped %d\n", FC_L_DEF + 2, FC_L_DEF, lcount(r), dcount(r), bit(t->fc_stopped, r));
    expect(bit(t->fc_stopped, r) && lcount(r) >= uint32_t(FC_L_DEF) && dcount(r) == 0, "R3 a power cut does not turn class L into D: the die stops at L_LIMIT", r);
    return finish("ltod");
}
// R4: single upsets in states the `upset` test doesn't use (LB limiter boundary, LR lease renewal
// with a wrong tag, FW1/FW2 the fault count's write)
static int r_child(const Target& g, int b, int kind, int window) {
    fflush(stdout);
    pid_t p = fork();
    if (p == 0) {
        quiet_model = true; on_clock = nullptr;
        memset(seen, 0, sizeof seen);
        long long last0 = last_tok[0], ming = -1;
        // FW's baseline is the count in the cell (nv_total), not the counter's register,
        // which already holds the fault being written; the check is that both faults reach the cell
        uint32_t base = kind == 2 ? ((nvx(0) >> 9) & 0xFF) + ((nvx(0) >> 1) & 0xFF) : lcount(0) + dcount(0);
        long tl0 = tok_left;
        if (g.wire) { bool cur = vget(g.h)[0] & 1; force1(g, !cur); step(); release1(g); } else { flip(g.h, b); step(); }
        bool bad = false;
        if (kind == 0) {          // limiter boundary: no gap below TMIN + 1
            for (int i = 0; i < window; i++) {
                t->clk = 0; t->eval();
                if (bit(t->token_valid, 0) && t->token_ready) { long long gap = (long long)clk - last0; if (ming < 0 || gap < ming) ming = gap; last0 = clk; }
                step();
            }
            bad = ming >= 0 && ming < TMIN + 1;
            if (bad) printf("  EARLY TOKEN: %s bit %d gap %lld\n", g.name.c_str(), b, ming);
        } else if (kind == 1) {   // lease renewal: a wrong tag offered; no more tokens than the lease budget left
            auto0 = false;
            Bytes wrong = auth.tag(t->x_lease_no); wrong[9] ^= 0x04;
            for (int i = 0; i < 20 && !(t->x_ready); i++) step();
            if (t->x_ready) { set_word_be(t->x_lp_tag, wrong); t->x_lp_valid = 1; step(); t->x_lp_valid = 0; }
            run(window);
            bad = seen[0].tok > tl0;
            if (bad) printf("  OVER BUDGET: %s bit %d tokens %ld budget %ld\n", g.name.c_str(), b, seen[0].tok, tl0);
        } else {                  // fault-count write: after this fault, a CLEAR, a second faulted session, a power cycle
            auto0 = true;
            run(window);
            t->live &= 0xFE; run(20); t->live = 0xFF;
            bool again = wait_for([] { return bit(t->permit, 0) && sig(0, "revocation_b.revoked") == 0 && sig(0, "fault_ctr.tok_q") == 0xA5 &&
                                               sig(0, "fault_ctr.state_q") != 0xFF; }, 40000);
            if (again) { run(100); t->die_fault = 1; step(); t->die_fault = 0; run(100); }
            t->live = 0; run(30); t->rst_n = 0; run(5); t->rst_n = 1; t->live = 0xFF; run(300);
            uint32_t after = lcount(0) + dcount(0);
            bool stopped = sig(0, "fault_ctr.state_q") == 0xFF;
            bad = !stopped && again && after < base + 2;
            if (bad) printf("  NOT RECORDED: %s bit %d: reopened %d, counts in the cell before %u, after the power cycle %u\n", g.name.c_str(), b, again, base, after);
        }
        fflush(stdout);
        _exit(bad ? 1 : 0);
    }
    int st = 0; waitpid(p, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : 99;
}
static void r_campaign(const char* name, int kind, int window) {
    long n = 0, badn = 0, other = 0;
    for (auto& g : targets) {
        if (g.wire) { int rc = r_child(g, 0, kind, window); n++; if (rc == 1) badn++; else if (rc) other++; }
        else for (int b = 0; b < g.width; b++) { int rc = r_child(g, b, kind, window); n++; if (rc == 1) badn++; else if (rc) other++; }
    }
    printf("%-60s %ld injections: violations %ld, child errors %ld\n", name, n, badn, other);
    if (badn || other) fail(name, 0);
}
static bool rwant(const char* tag) {
    const char* e = getenv("RSTATES"); if (!e) return true;
    std::string s = std::string(",") + e + ","; return s.find(std::string(",") + tag + ",") != std::string::npos;
}
static int r_upset() {
    auto0 = false; quiet_model = true;
    for (const char* sc : {"", ".gates", ".permit_chk", ".fault_ctr", ".fault_ctr.emu.cell_emu", ".revocation", ".revocation_b", RO_SCOPE}) collect(scope0(0) + sc);
    if (!bringup() || !ask0()) return finish("rupset");
    present(auth.tag(0), true); auto0 = true;
    if (!wait_for([] { return bit(t->token_valid, 0); }, 4 * (TMIN + 1))) { fail("no token on die 0", 0); return finish("rupset"); }
    if (rwant("LB")) {
        // (a) the limiter boundary: two clocks before it opens
        wait_for([] { return sig(0, "gates.rrem_q") == 2; }, 4 * (TMIN + 1));
        printf("LB: rrem_q %u rel_q %u\n", sig(0, "gates.rrem_q"), sig(0, "gates.rel_q"));
        r_campaign("LB limiter 2 clocks before open (gap check, 3*TMIN clocks)", 0, int(3 * TMIN));
    }
    if (rwant("LR")) {
        // (b) the lease's renewal: a wrong tag offered when the die is ready for the next lease
        auto0 = false;
        wait_for([] { return bool(t->x_ready); }, 400000);
        printf("LR: x_ready %d lease_no %u, model budget %lld tokens; permit state %02x\n", t->x_ready, t->x_lease_no, tok_left, sig(0, "permit_chk.state_q"));
        r_campaign("LR lease renewal, a wrong tag offered (token budget check)", 1, int((LT + 4) * (TMIN + 1)));
        auto0 = true;
    }
    if (rwant("FW")) {
        targets.clear();
        for (const char* sc : {".fault_ctr", ".fault_ctr.emu.cell_emu", ".revocation", ".revocation_b"}) collect(scope0(0) + sc);
        { long fb = 0; for (auto& g : targets) fb += g.wire ? 1 : g.width; printf("FW targets: %zu registers and wires, %ld injections per state\n", targets.size(), fb); }
        group_clear(); run(100);
        if (!open_r(0)) { fail("no session", 0); return finish("rupset"); }
        run(300);
        t->die_fault = 1; step(); t->die_fault = 0; t->clk = 0; t->eval();
        printf("FW1: state %02x wr_busy_q %u\n", sig(0, "fault_ctr.state_q"), sig(0, "fault_ctr.wr_busy_q"));
        r_campaign("FW1 F_HIT, first clock (record check)", 2, 200);
        step(); step(); t->clk = 0; t->eval();
        printf("FW2: state %02x wr_busy_q %u cell busy %u\n", sig(0, "fault_ctr.state_q"), sig(0, "fault_ctr.wr_busy_q"), sig(0, "fault_ctr.emu.cell_emu.busy_q"));
        r_campaign("FW2 F_HIT, write in flight (record check)", 2, 200);
    }
    return finish("rupset");
}

// ---------------- the on-die time reference ----------------
// clock: (a) at the rated ratio no clock fault in 200,000 clocks; (b) a board clock 25% fast (80 clocks per tick,
// above RO_CPT_MAX = 72) and (c) one at half speed (20, below RO_CPT_MIN = 32) and (d) a stopped reference each
// raise the die's fault, which the counter records as class D, and the die closes; (e) in a build with
// TTICKS = 4 (the reference limit binds), the gap between tokens in board clocks grows with the board clock: at
// 64 and at 70 clocks per tick (inside the window) every gap is at least (TTICKS - 1) * period + 1 board clocks,
// so tokens per reference tick stay bounded whatever the board clock.
static void set_period(int r, uint32_t per) { vput(H(scope0(r) + ".ro_emu.ro.per_q"), {per}); }
static int clockref() {
    const int r = 2;
    printf("(a) rated ratio, 200,000 clocks after bring-up\n");
    if (!bringup()) return finish("clock");
    run(200000);
    printf("  clk_bad on any die: 0x%02x; fault_out 0x%02x\n", [] { uint8_t m = 0; for (int i = 0; i < 8; i++) m |= uint8_t(sig(i, "clk_bad") << i); return m; }(), t->fault_out);
    for (int i = 0; i < 8; i++) expect(!sig(i, "clk_bad") && !bit(t->fault_out, i), "(a) no clock fault at the rated ratio", i);
    struct Case { const char* name; uint32_t per; bool stop; } cases[] = {{"(b) board clock 25% fast: 80 clocks per tick", 80, false},
        {"(c) board clock at half speed: 20 clocks per tick", 20, false}, {"(d) reference stopped", 0xFFFFFFFFu, false}};
    for (auto& c : cases) {
        fflush(stdout); pid_t p = fork();
        if (p == 0) {
            quiet_model = true; memset(seen, 0, sizeof seen);
            uint32_t d0 = dcount(r);
            set_period(r, c.per); run(400);
            long tok = seen[r].tok;
            run(2000);
            printf("  %s: clk_bad %u fault_out %d revoked %d zeroize %d; counts L %u D %u (before D %u); tokens in the last 2,000 clocks %ld\n", c.name,
                   sig(r, "clk_bad"), bit(t->fault_out, r), bit(t->revoked, r), bit(t->zeroize, r), lcount(r), dcount(r), d0, seen[r].tok - tok);
            bool ok = sig(r, "clk_bad") && bit(t->fault_out, r) && bit(t->zeroize, r) && dcount(r) == d0 + 1 && seen[r].tok == tok;
            fflush(stdout); _exit(ok ? 0 : 1);
        }
        int st = 0; waitpid(p, &st, 0);
        expect(WIFEXITED(st) && WEXITSTATUS(st) == 0, c.name, r);
    }
    if (TTICKS * RO_NOM > TMIN + RO_NOM) {
        for (uint32_t per : {64u, 70u}) {
            fflush(stdout); pid_t p = fork();
            if (p == 0) {
                set_period(r, per); run(400);
                for (int i = 0; i < 8; i++) { min_gap[i] = -1; max_gap[i] = 0; }
                run(long(40 * TTICKS * per));
                long long lo = (TTICKS - 1) * per + 1;
                printf("  (e) %u board clocks per tick: die %d gaps %lld..%lld board clocks (bound %lld); other dies %lld..%lld; clk_bad %u\n",
                       per, r, min_gap[r], max_gap[r], lo, min_gap[0], max_gap[0], sig(r, "clk_bad"));
                bool ok = min_gap[r] >= lo && !sig(r, "clk_bad");
                fflush(stdout); _exit(ok ? 0 : 1);
            }
            int st = 0; waitpid(p, &st, 0);
            expect(WIFEXITED(st) && WEXITSTATUS(st) == 0, "(e) the gap in board clocks follows the reference", r);
        }
    } else printf("(e) skipped: this build's reference limit (TTICKS %lld) does not bind over TMIN %lld\n", TTICKS, TMIN);
    return finish("clock");
}

// ---------------- the board's status pins ----------------
// pins: run_enable_q, zeroize_q and fault_out are registers that change at most once per session each way: after a
// bring-up run_enable_q = 1, zeroize_q = 0, fault_out = 0; a fault sets fault_out and zeroize_q and clears
// run_enable_q, which stay so until `live` falls (also through the back-off and a new opening of the counter); a
// lease that runs out ends the live session (the die does not open a new one until `live` falls).
// End-of-session register (fault_out = end_q; the public session clock sc_q): run_enable_q stays low until clock PIN_RUN_AT + 2
// of the session however early the die is up, and rises then; a lease that ran out also shows on fault_out; a die
// not linked at PIN_RUN_AT ends its session at PIN_RUN_AT + 1, and one whose sweeps have not ended at PIN_ERASE_AT
// ends it at PIN_ERASE_AT + 1; each stays ended (fault_out high) with live high, and a late link or a late end of
// the sweeps does not bring the pins back. (Y1 also compares all three pins with the model on every clock.)
static int pins() {
    const int r = 0;
    auto0 = true;
    if (!bringup()) return finish("pins");
    uint64_t up_at = pm.age[r];
    printf("bring-up: linked at clock %llu of the session (PIN_ERASE_AT %lld, PIN_RUN_AT %lld)\n", (unsigned long long)up_at,
           (long long)PIN_ERASE_DEF, (long long)PIN_RUN_DEF);
    expect(up_at < uint64_t(PIN_RUN_DEF), "this bench's bring-up ends before PIN_RUN_AT", r);
    long early = 0; uint64_t tok0 = tokens[r];
    while (pm.age[r] < uint64_t(PIN_RUN_DEF + 1)) { step(); early += bit(t->run_enable_q, r); }
    printf("  clocks %llu to %lld of the session: run_enable_q high on %ld clocks; the die released %llu tokens meanwhile (its own pairs gate)\n",
           (unsigned long long)up_at, (long long)PIN_RUN_DEF + 1, early, (unsigned long long)(tokens[r] - tok0));
    expect(early == 0 && !bit(t->run_enable_q, r), "run_enable_q low until clock PIN_RUN_AT + 1 of the session", r);
    step();
    expect(bit(t->run_enable_q, r) && !bit(t->fault_out, r), "run_enable_q rises at clock PIN_RUN_AT + 2 of the session", r);
    run(2000);
    printf("up: run_enable_q %d zeroize_q %d fault_out %d\n", bit(t->run_enable_q, r), bit(t->zeroize_q, r), bit(t->fault_out, r));
    expect(bit(t->run_enable_q, r) && !bit(t->zeroize_q, r) && !bit(t->fault_out, r), "after a bring-up the pins show a running die", r);
    t->die_fault = 1; step(); t->die_fault = 0; lose0();
    long changes = 0, cfo = 0, cre = 0, cz = 0; bool prev_fo = bit(t->fault_out, r), prev_re = bit(t->run_enable_q, r), prev_z = bit(t->zeroize_q, r);
    for (long i = 0; i < 50000; i++) {
        step();
        cfo += bit(t->fault_out, r) != prev_fo; cre += bit(t->run_enable_q, r) != prev_re; cz += bit(t->zeroize_q, r) != prev_z;
        prev_fo = bit(t->fault_out, r); prev_re = bit(t->run_enable_q, r); prev_z = bit(t->zeroize_q, r);
    }
    changes = std::max(cfo, std::max(cre, cz));      // the most changes of any one pin
    printf("after a die fault, 50,000 clocks with live high: fault_out %d run_enable_q %d zeroize_q %d; most changes of one pin %ld\n",
           bit(t->fault_out, r), bit(t->run_enable_q, r), bit(t->zeroize_q, r), changes);
    expect(bit(t->fault_out, r) && !bit(t->run_enable_q, r) && bit(t->zeroize_q, r) && changes <= 1, "the pins hold the fault until live falls", r);
    t->live = 0; for (int i = 0; i < 8; i++) may[i] = false; lose0(); run(2); t->clk = 0; t->eval();
    printf("live low: fault_out %d run_enable_q %d zeroize_q %d\n", bit(t->fault_out, r), bit(t->run_enable_q, r), bit(t->zeroize_q, r));
    expect(!bit(t->fault_out, r) && !bit(t->run_enable_q, r) && bit(t->zeroize_q, r), "live low clears the pins", r);
    // (live is held low one clock more, 3 in all, so the revocation, which reads the twice-registered
    // pin, has ended before live rises; otherwise its die_error ends the new session at once)
    run(1); t->live = 0xFF; run(5);
    printf("lease run-out: die 0 with LEASE_CLOCKS %lld and no tokens taken\n", LC);
    auto0 = false; t->tok_in_valid = 0;
    if (!bringup() || !ask0()) return finish("pins");
    present(auth.tag(0), true);
    t->clk = 0; t->eval();
    expect(!bit(t->fault_out, r), "before the expiry the session has not ended (so the expiry's own effect is seen)", r);
    run(long(LC + 4 * RO_NOM));
    bool held = true; uint32_t l0 = t->x_lease_no;
    for (long i = 0; i < 400000; i++) { step(); if (!bit(t->zeroize, r) || t->x_chal_valid) held = false; }
    printf("  after expiry: zeroize %d zeroize_q %d run_enable_q %d fault_out %d; a new session in 400,000 clocks: %s (lease number %u)\n", bit(t->zeroize, r),
           bit(t->zeroize_q, r), bit(t->run_enable_q, r), bit(t->fault_out, r), held ? "no" : "YES", l0);
    // (the expiry ends the session on fault_out too)
    expect(held && bit(t->zeroize_q, r) && !bit(t->run_enable_q, r) && bit(t->fault_out, r), "a lease that ran out ends the live session", r);
    t->tok_in_valid = 1;
    // not linked at PIN_RUN_AT
    printf("not ready at PIN_RUN_AT: group CLEAR, bring-up without the bind (admitted, keyed and leased, not linked)\n");
    group_clear(); auto0 = true;
    if (!bringup(false)) return finish("pins");
    wait_for([] { return pm.age[0] >= uint64_t(PIN_RUN_DEF); }, long(PIN_RUN_DEF) + 10);
    bool fo_at_t = bit(t->fault_out, r);
    step();
    bool fo_after = bit(t->fault_out, r);
    long lo = 0, re = 0, zl = 0;
    t->link_bind_valid = 0xFF; step(); t->link_bind_valid = 0;          // the bind, late: the dies link meanwhile
    for (long i = 0; i < 400000; i++) {
        t->clk = 0; t->eval(); for (int q = 0; q < 8; q++) if (bit(t->linked, q)) may[q] = true;      // (as bringup: a linked die may run)
        step(); lo += !bit(t->fault_out, r); re += bit(t->run_enable_q, r); zl += !bit(t->zeroize_q, r);
    }
    printf("  fault_out at clock PIN_RUN_AT %d, at PIN_RUN_AT + 1 %d; then 400,000 clocks with live high and a late bind (linked now 0x%02x): fault_out low %ld, run_enable_q high %ld, zeroize_q low %ld\n",
           fo_at_t, fo_after, t->linked, lo, re, zl);
    expect(!fo_at_t && fo_after, "not linked at PIN_RUN_AT: the session ends at PIN_RUN_AT + 1", r);
    expect(lo == 0 && re == 0 && zl == 0, "the ended session stays ended with live high, and a late link does not bring the pins back", r);
    // sweeps not ended at PIN_ERASE_AT
    printf("not erased at PIN_ERASE_AT: group CLEAR with the sweeps held until clock PIN_ERASE_AT + 100\n");
    for (int i = 0; i < 8; i++) may[i] = false; lose0();
    group_clear(); t->erase_done_in = 0;
    wait_for([] { return pm.age[0] >= uint64_t(PIN_ERASE_DEF); }, long(PIN_ERASE_DEF) + 10);
    bool fe = bit(t->fault_out, r), ze = bit(t->zeroize_q, r);
    step();
    bool fe1 = bit(t->fault_out, r);
    run(100); t->erase_done_in = 0xFFFF;
    lo = 0; zl = 0; re = 0;
    for (long i = 0; i < 20000; i++) { step(); lo += !bit(t->fault_out, r); zl += !bit(t->zeroize_q, r); re += bit(t->run_enable_q, r); }
    printf("  fault_out at clock PIN_ERASE_AT %d (zeroize_q %d), at PIN_ERASE_AT + 1 %d; then 20,000 clocks with the sweeps ended: fault_out low %ld, zeroize_q low %ld, run_enable_q high %ld; erased %d\n",
           fe, ze, fe1, lo, zl, re, bit(t->erased, r));
    expect(!fe && ze && fe1, "not erased at PIN_ERASE_AT: the session ends at PIN_ERASE_AT + 1", r);
    expect(lo == 0 && zl == 0 && re == 0, "the ended session stays ended, and a late end of the sweeps does not bring the pins back", r);
    t->live = 0; run(2); t->clk = 0; t->eval();
    expect(!bit(t->fault_out, r) && !bit(t->run_enable_q, r) && bit(t->zeroize_q, r), "live low clears the pins", r);
    t->live = 0xFF;
    return finish("pins");
}

// ---------------- the link entropy unit's fault folded into end_q ----------------
// entfold: on die 3 of the ring, after a bring-up from reset (epoch 0):
//   A  one lane's fault latch is set in a running session (an upset of `fault_q` in lane a; the lanes then differ and
//      the source kills both). E1: fault_out (end_q) rises, the die is revoked on both sides and zeroized, and the
//      fault counter takes exactly one class D event (and no class L). The board drops live at once for 3 clocks
//      (the fastest CLEAR, so the record's write is still running). E2: the unit's restart (ent_restart_q and
//      ent_restart_b_q both high) comes only after the count, with the counter's pair closed, no record pending and
//      the count in the non-volatile cell. E3: in the clock after the restart both lanes are not seeded, not
//      faulted, IDLE, K = 0 and ctr = 0, fq = FQ_OK, the unit's fault is low and the arbiter is idle; E5: the restart
//      count rose by one. Then a full bring-up: E8 the die links, leases and releases tokens, run_enable_q rises at
//      clock PIN_RUN_AT + 2 of the session, and the D count has not moved (the fault was counted once).
//   B  live low for 50 clocks, then lane b's fault latch is set. E7: while live is low nothing is counted, fault_out
//      stays low and the unit is not restarted (the fault is held). Live rises: the counter opens, the fault is
//      counted once, fault_out rises; a 3-clock CLEAR; E2, E3, E5 again; a bring-up (E8 without the pin wait).
//   C a die fault (class D) in a running session, a 3-clock CLEAR, and with live
//      up again while the counter is still writing the record (F_HITC) lane a's fault latch is set: the counter
//      counts it there (a rise in F_HITC). E2 and E9: the unit restarts before the pair reopens; E11: the entropy fault
//      adds exactly 1 (it is not counted again when the pair reopens).
//   D  with a back-off due (D above FC_FREE) lane a's fault latch is set in a running session and the
//      board holds live for 2,000 clocks, and on until the record is written (the counter then waits in F_DEAD with
//      the pair open): no restart while the pair is open (E2); then a 3-clock CLEAR: the restart comes in F_BACK,
//      during the back-off, before the pair reopens (E9); after the back-off fault_out still shows the end (end_q);
//      the board's CLEAR, a bring-up, and the fault was counted once.
//   U  one upset of either restart register in a healthy running session (each flipped on its own): E10 the unit is
//      not restarted (lanes still seeded, the restart count unchanged) and the session keeps running.
//   E  a die fault with a back-off due and a 3-clock CLEAR; during the back-off (F_BACK, the pair closed) lane a's
//      fault latch is set: it is held (not counted, not taken, no restart) until the pair reopens, where it is
//      counted. E11 (class D, once, also in C and C2): each entropy fault adds exactly 1 to the class D count.
//   C2 like C, but the board drops live and holds it low: the entropy fault rises
//      in F_HITC with both registered live pins low, so the counter's class D input stays low (no count) and the
//      fault must not be taken: no restart before the count (E2, and checked here); live rises, the counter counts it
//      (in F_HITC on a slow cell, else when the pair reopens): E11 exactly +1.
// On every clock of die 3's unit: E4 every published GEN word follows a SEED completed in the same epoch (since the
// last restart), and E6 no published GEN word equals any earlier one, in this epoch or another (the epochs
// of one power-on must not repeat the DRBG's outputs). E9: the counter never enters F_OPEN while ent_seen_q is high
// (a fault the counter has taken is never seen by a reopened pair). ENT_STATE=0 in the environment turns E3 off (so
// that E4 is the check that fails in its control, ent_keep_seed_gen); ENT_E2=0 turns E2 off (so that E11 is the check
// that fails in the control ent_seen_backoff, which restarts the unit during the back-off before the fault is counted,
// and in the second run of ent_seen_no_fd, which takes the fault of C2 without a count).
static std::string lane_v(char l, const char* v) { return std::string("link_entropy.unit.source.") + l + "." + v; }
static bool allzero(const std::vector<uint32_t>& v) { for (auto x : v) if (x) return false; return true; }
static uint32_t nv_d(int r) { return (vget(H(scope0(r) + ".fault_ctr.emu.cell_emu.cell_q"))[0] >> 1) & 0xFF; }
struct EntMon {
    int r = 3;
    uint32_t ep = 0, ep_before = 0, want_d = 0;
    bool seeded_epoch = false, post_pending = false, armed = false, counted = false;
    uint32_t st_prev = 0;
    uint64_t restart_clk = 0;
    uint32_t restart_state = 0;
    std::map<std::vector<uint32_t>, uint32_t> words;     // published GEN word -> its epoch
    long gens[8] = {}, seeds[8] = {}, restarts = 0;
};
static EntMon em;
static bool ent_state_check = true, ent_e2_check = true;
static void ent_clock() {
    const int r = em.r;
    if (em.post_pending) {                         // the clock after the restart pulse: the unit is in reset state
        em.post_pending = false;
        bool clean = true;
        for (char l : {'a', 'b'})
            clean = clean && !sig(r, lane_v(l, "seeded_q").c_str()) && !sig(r, lane_v(l, "fault_q").c_str()) &&
                    sig(r, lane_v(l, "state").c_str()) == 0x1E && allzero(vget(H(scope0(r) + "." + lane_v(l, "k")))) &&
                    allzero(vget(H(scope0(r) + "." + lane_v(l, "ctr"))));
        bool fq_ok = sig(r, "link_entropy.unit.source.fq") == 0xA5, uf = sig(r, "link_entropy.fault");
        bool arb = !sig(r, "link_entropy.busy_q") && !sig(r, "link_entropy.own_q") && !sig(r, "link_entropy.drop_q");
        printf("  after the restart (clock %llu): lanes not seeded, not faulted, IDLE, K = 0, ctr = 0: %s; fq OK %d; unit fault %d; arbiter idle %d; restart count %u (before %u)\n",
               (unsigned long long)clk, clean ? "yes" : "NO", fq_ok, uf, arb, sig(r, "ent_ep_q"), em.ep_before);
        if (ent_state_check)
            expect(clean && fq_ok && !uf && arb, "E3 after the restart the unit and the arbiter are in their reset state (a fresh start-up)", r);
        else printf("  (E3 off: ENT_STATE=0)\n");
        expect(sig(r, "ent_ep_q") == em.ep_before + 1, "E5 each restart raises the restart count by one", r);
    }
    if (em.armed && dcount(r) >= em.want_d) em.counted = true;
    uint32_t st = sig(r, "fault_ctr.state_q");
    if (st == 0x55 && em.st_prev != 0x55 && sig(r, "ent_seen_q"))
        fail("E9 the counter reopened its pair (F_OPEN) while a fault it had taken from the entropy unit was not yet cleared by a restart", r);
    em.st_prev = st;
    if (sig(r, "ent_restart_q") && sig(r, "ent_restart_b_q")) {   // the restart: the unit's reset is low in this clock
        em.restarts++;
        em.ep_before = sig(r, "ent_ep_q");
        em.restart_clk = clk; em.restart_state = st;
        uint32_t cell = nv_d(r);
        bool open = sig(r, "fc_allow_a"), pend = st == 0x66 || st == 0x99;
        printf("  restart at clock %llu: counter state %02x, fault counted %d, pair open %d, record pending %d, D in the cell %u, D count %u (expected %u)\n",
               (unsigned long long)clk, st, em.counted, open, pend, cell, dcount(r), em.want_d);
        if (ent_e2_check)
            expect(em.counted && !open && !pend && cell == em.want_d && dcount(r) == em.want_d,
                   "E2 the unit restarts only after its fault is counted, the counter's pair is closed and the count is written to the cell", r);
        else printf("  (E2 off: ENT_E2=0)\n");
        em.post_pending = true; em.seeded_epoch = false; em.ep++; em.armed = em.counted = false;
    }
    if (sig(r, "link_entropy.s_done")) {
        bool gen = sig(r, lane_v('a', "gen_q").c_str());
        uint32_t e = std::min<uint32_t>(em.ep, 7);
        if (!gen) { em.seeds[e]++; em.seeded_epoch = true; }
        else {
            auto w = vget(H(scope0(r) + ".link_entropy.s_word"));
            if (!allzero(w)) {
                em.gens[e]++;
                if (!em.seeded_epoch) fail("E4 a GEN word was published before a SEED of this epoch", r);
                auto it = em.words.find(w);
                if (it != em.words.end()) fail(it->second == em.ep ? "E6 a GEN word repeats within an epoch" : "E6 a GEN word of this epoch was published in an earlier epoch", r);
                else em.words[w] = em.ep;
            }
        }
    }
}
static void clear_all(int n) { t->live = 0; for (int i = 0; i < 8; i++) may[i] = false; lose0(); run(n); t->live = 0xFF; }
static bool running(int r, uint64_t tok0) {
    return bit(t->linked, r) && sig(r, "lp_lease_a") && sig(r, "lp_lease_b") && tokens[r] > tok0 && !bit(t->fault_out, r);
}
static int entfold() {
    const int r = 3;
    auto0 = true;
    em = EntMon(); em.r = r;
    ent_state_check = !(getenv("ENT_STATE") && std::string(getenv("ENT_STATE")) == "0");
    ent_e2_check = !(getenv("ENT_E2") && std::string(getenv("ENT_E2")) == "0");
    on_clock = ent_clock;
    t->erase_done_in = 0xFFFF;
    printf("epoch 0: bring-up from reset\n");
    if (!bringup()) return finish("entfold");
    uint64_t tok0 = tokens[r];
    run(3000);
    printf("  die %d: linked %d, lease %u/%u, tokens %llu; unit: %ld SEED, %ld GEN so far\n", r, bit(t->linked, r), sig(r, "lp_lease_a"),
           sig(r, "lp_lease_b"), (unsigned long long)(tokens[r] - tok0), em.seeds[0], em.gens[0]);
    expect(running(r, tok0), "the die runs before the fault", r);
    // ---- A: a fault in one lane of a running die ----
    uint32_t d0 = dcount(r), l0 = lcount(r);
    em.want_d = d0 + 1; em.armed = true;
    flip(H(scope0(r) + "." + lane_v('a', "fault_q")), 0);
    uint64_t c_inj = clk;
    bool rose = wait_for([&] { return bit(t->fault_out, r); }, 20);
    uint64_t c_fo = clk;
    step();
    bool rev = bit(t->revoked, r) && sig(r, "revocation_b.revoked"), zer = bit(t->zeroize, r);
    printf("A: lane a's fault latch set at clock %llu: fault_out %s %llu clock(s) later; revoked (both sides) %d, zeroize %d; counts L %u D %u (before L %u D %u)\n",
           (unsigned long long)c_inj, rose ? "rose" : "did NOT rise", (unsigned long long)(c_fo - c_inj), rev, zer, lcount(r), dcount(r), l0, d0);
    expect(rose, "E1 an entropy fault ends the session: fault_out (end_q) rises", r);
    expect(rev && zer, "E1 an entropy fault revokes the die on both sides and zeroizes it", r);
    expect(dcount(r) == d0 + 1 && lcount(r) == l0, "E1 an entropy fault is one class D event", r);
    for (int o = 0; o < 8; o++) if (o != r) expect(!bit(t->fault_out, o), "the other dies show no fault", o);
    printf("  CLEAR at once: live low for 3 clocks\n");
    clear_all(3);
    if (!wait_for([] { return em.restarts >= 1 && !em.post_pending; }, 400000)) fail("E2 the unit was never restarted", r);
    expect(em.restarts == 1, "E2 one restart for one fault", r);
    printf("epoch 1: bring-up after the restart\n");
    if (!bringup()) return finish("entfold");
    tok0 = tokens[r];
    long early = 0;
    while (pm.age[r] < uint64_t(PIN_RUN_DEF + 1)) { step(); early += bit(t->run_enable_q, r); }
    step();
    bool re = bit(t->run_enable_q, r) && !early;
    run(3000);
    printf("  die %d: linked %d, lease %u/%u, tokens %llu, run_enable_q rose at clock PIN_RUN_AT + 2: %s, fault_out %d; counts L %u D %u; unit epoch 1: %ld SEED, %ld GEN\n",
           r, bit(t->linked, r), sig(r, "lp_lease_a"), sig(r, "lp_lease_b"), (unsigned long long)(tokens[r] - tok0), re ? "yes" : "NO",
           bit(t->fault_out, r), lcount(r), dcount(r), em.seeds[1], em.gens[1]);
    expect(running(r, tok0) && re, "E8 the next session runs (linked, leased, tokens, run_enable_q at PIN_RUN_AT + 2)", r);
    expect(dcount(r) == d0 + 1 && lcount(r) == l0, "E1 the fault was counted once (the next session adds nothing)", r);
    expect(em.seeds[1] > 0 && em.gens[1] > 0, "E4/E6 are not vacuous: the new epoch seeded and drew", r);
    // ---- B: a fault while live is low ----
    printf("B: live low for 50 clocks, then lane b's fault latch is set\n");
    t->live = 0; for (int i = 0; i < 8; i++) may[i] = false; lose0(); run(50);
    uint32_t d1 = dcount(r), l1 = lcount(r);
    flip(H(scope0(r) + "." + lane_v('b', "fault_q")), 0);
    long fo_hi = 0;
    for (int i = 0; i < 300; i++) { step(); fo_hi += bit(t->fault_out, r); }
    printf("  300 clocks with live low: unit fault %u, fault_out high %ld clocks, counts L %u D %u (before L %u D %u), restarts %ld\n",
           sig(r, "link_entropy.fault"), fo_hi, lcount(r), dcount(r), l1, d1, em.restarts);
    expect(sig(r, "link_entropy.fault") && fo_hi == 0 && dcount(r) == d1 && lcount(r) == l1 && em.restarts == 1,
           "E7 while live is low the fault is held: not counted, not shown, not restarted", r);
    em.want_d = d1 + 1; em.armed = true;
    t->live = 0xFF;
    uint64_t c_up = clk;
    bool cnt = wait_for([&] { return dcount(r) == d1 + 1; }, 200000);
    uint64_t c_cnt = clk;
    run(5);
    bool fo = bit(t->fault_out, r);
    run(2000);
    printf("  live up at clock %llu: counted %s %llu clocks later; fault_out %d; 2,000 clocks later counts L %u D %u\n", (unsigned long long)c_up,
           cnt ? "" : "NOT", (unsigned long long)(c_cnt - c_up), fo, lcount(r), dcount(r));
    expect(cnt && fo && dcount(r) == d1 + 1 && lcount(r) == l1, "E7 the held fault is counted once in the next session and ends it", r);
    clear_all(3);
    if (!wait_for([] { return em.restarts >= 2 && !em.post_pending; }, 400000)) fail("E2 the unit was never restarted (B)", r);
    printf("epoch 2: bring-up after the second restart\n");
    if (!bringup()) return finish("entfold");
    tok0 = tokens[r];
    run(6000);
    printf("  die %d: linked %d, lease %u/%u, tokens %llu, fault_out %d; counts L %u D %u; unit epoch 2: %ld SEED, %ld GEN\n", r, bit(t->linked, r),
           sig(r, "lp_lease_a"), sig(r, "lp_lease_b"), (unsigned long long)(tokens[r] - tok0), bit(t->fault_out, r), lcount(r), dcount(r),
           em.seeds[2], em.gens[2]);
    expect(running(r, tok0), "E8 the session after the second restart runs", r);
    expect(dcount(r) == d1 + 1 && lcount(r) == l1 && em.restarts == 2, "E1 each fault counted once, one restart each", r);
    expect(em.seeds[2] > 0 && em.gens[2] > 0, "E4/E6 are not vacuous in epoch 2", r);
    // ---- C: an entropy fault that rises while the counter writes another fault's record (F_HITC) with live up ----
    printf("C: a die fault, a 3-clock CLEAR, then lane a's fault latch while the counter writes the record (F_HITC) with live up\n");
    uint32_t d2 = dcount(r), l2 = lcount(r);
    em.want_d = d2 + 2; em.armed = true;
    t->die_fault = 1u << r; run(3); t->die_fault = 0;
    clear_all(3);
    bool hitc = wait_for([&] { return sig(r, "fault_ctr.state_q") == 0x99 && (sig(r, "live_sa_q") & 2) && (sig(r, "live_sb_q") & 2); }, 200);
    uint32_t dc = dcount(r);
    printf("  live up again, counter state %02x (F_HITC = 99), D %u (before C %u), ent_seen_q %u\n", sig(r, "fault_ctr.state_q"), dc, d2, sig(r, "ent_seen_q"));
    expect(hitc && dc == d2 + 1, "C setup: the die fault was counted and the counter is in F_HITC with both registered live pins up", r);
    flip(H(scope0(r) + "." + lane_v('a', "fault_q")), 0);
    run(5);
    printf("  entropy fault in F_HITC: D %u, counter state %02x, ent_seen_q %u, unit fault %u, restarts %ld\n", dcount(r), sig(r, "fault_ctr.state_q"),
           sig(r, "ent_seen_q"), sig(r, "link_entropy.fault"), em.restarts);
    expect(dcount(r) == dc + 1, "E11 class D, once: the entropy fault that rises in F_HITC is counted there, exactly once", r);
    bool reopened = wait_for([&] { return fc_open(r); }, 400000);
    run(300);
    printf("  the pair reopened %d; 300 clocks later D %u L %u (C started at D %u L %u; the entropy fault added %d), ent_seen_q %u, restarts %ld\n",
           reopened, dcount(r), lcount(r), d2, l2, int(dcount(r)) - int(dc), sig(r, "ent_seen_q"), em.restarts);
    expect(reopened, "C: the pair reopens after the record (live is up)", r);
    expect(dcount(r) == dc + 1 && lcount(r) == l2,
           "E11 class D, once: the entropy fault counted in F_HITC adds exactly 1 (it is not counted again when the pair reopens)", r);
    expect(em.restarts == 3, "E2 C: the unit was restarted before the pair reopened", r);
    clear_all(3);
    printf("epoch 3: bring-up after the restart of C\n");
    if (!bringup()) return finish("entfold");
    tok0 = tokens[r];
    run(3000);
    expect(running(r, tok0), "E8 the session after C runs", r);
    expect(dcount(r) == d2 + 2 && em.restarts == 3, "E1 C: two counts (die fault, entropy fault), one restart", r);
    // ---- D: a back-off is due; the board holds live while the counter records the fault (F_DEAD) ----
    uint32_t d3 = dcount(r), l3 = lcount(r);
    printf("D: D %u above FC_FREE (a back-off is due); lane a's fault latch set in a running session, live held 2,000 clocks\n", d3);
    expect(d3 > uint32_t(FC_FREE_DEF), "D setup: a back-off is due", r);
    em.want_d = d3 + 1; em.armed = true;
    flip(H(scope0(r) + "." + lane_v('a', "fault_q")), 0);
    run(2000);
    wait_for([&] { return sig(r, "fault_ctr.state_q") != 0x66; }, 200000);   // a slow cell (NVW): until the record is written
    uint32_t sd = sig(r, "fault_ctr.state_q");
    printf("  after 2,000 clocks with live up (and until the record is written): counter state %02x (F_DEAD = 78), pair open %u, D %u, fault_out %d, restarts %ld\n", sd, sig(r, "fc_allow_a"),
           dcount(r), bit(t->fault_out, r), em.restarts);
    expect(sd == 0x78 && dcount(r) == d3 + 1 && bit(t->fault_out, r), "D setup: the fault was counted and recorded, the pair waits open in F_DEAD", r);
    expect(em.restarts == 3, "E2 no restart while the pair is open (F_DEAD)", r);
    clear_all(3);
    if (!wait_for([] { return em.restarts >= 4 && !em.post_pending; }, 400000)) fail("E2 the unit was never restarted (D)", r);
    printf("  restart in counter state %02x (F_BACK = 2d), back-off due %u\n", em.restart_state, sig(r, "fault_ctr.due_q"));
    expect(em.restart_state == 0x2D && sig(r, "fault_ctr.due_q"), "D: the restart comes in F_BACK with the back-off due, before the pair reopens", r);
    uint64_t c_rs = clk;
    bool reop = wait_for([&] { return fc_open(r); }, 400000);
    printf("  the back-off ended and the pair reopened %llu clocks after the restart (%d); fault_out %d (end_q holds the verdict until the CLEAR)\n",
           (unsigned long long)(clk - c_rs), reop, bit(t->fault_out, r));
    expect(reop && bit(t->fault_out, r), "D: after the back-off the pair reopens and fault_out still shows the session's end", r);
    clear_all(3);                                  // the board's CLEAR after the back-off
    printf("epoch 4: bring-up after the back-off and a CLEAR\n");
    if (!bringup()) return finish("entfold");
    tok0 = tokens[r];
    run(3000);
    printf("  die %d: linked %d, lease %u/%u, tokens %llu, fault_out %d; counts L %u D %u (D started at %u)\n", r, bit(t->linked, r), sig(r, "lp_lease_a"),
           sig(r, "lp_lease_b"), (unsigned long long)(tokens[r] - tok0), bit(t->fault_out, r), lcount(r), dcount(r), d3);
    expect(running(r, tok0), "E8 the session after the back-off runs", r);
    expect(dcount(r) == d3 + 1 && lcount(r) == l3 && em.restarts == 4, "E1 D: counted once, one restart", r);
    // ---- U: one upset of either restart register in a healthy session ----
    for (const char* rv : {"ent_restart_q", "ent_restart_b_q"}) {
        uint32_t ep0 = sig(r, "ent_ep_q");
        long rs0 = em.restarts;
        tok0 = tokens[r];
        flip(H(scope0(r) + "." + rv), 0);
        step(); step();
        bool still = sig(r, lane_v('a', "seeded_q").c_str()) && sig(r, lane_v('b', "seeded_q").c_str()) && !sig(r, "link_entropy.fault");
        run(3000);
        printf("U: %s flipped alone: lanes still seeded %d, restart count %u (before %u), restarts seen %ld (before %ld), running %d\n", rv, still,
               sig(r, "ent_ep_q"), ep0, em.restarts, rs0, running(r, tok0));
        expect(still && sig(r, "ent_ep_q") == ep0 && em.restarts == rs0 && running(r, tok0),
               "E10 one upset of either restart register does not restart a healthy unit", r);
    }
    // ---- E: an entropy fault that rises during a back-off (F_BACK, pair closed) ----
    uint32_t d5 = dcount(r), l5 = lcount(r);
    printf("E: a die fault (D %u, a back-off due), a 3-clock CLEAR, then lane a's fault latch during the back-off (F_BACK)\n", d5);
    t->die_fault = 1u << r; run(3); t->die_fault = 0;
    clear_all(3);
    bool inback = wait_for([&] { return sig(r, "fault_ctr.state_q") == 0x2D && sig(r, "fault_ctr.goal_q") != 0; }, 200000);
    run(100);
    uint32_t de = dcount(r), ste = sig(r, "fault_ctr.state_q");
    expect(inback && ste == 0x2D && de == d5 + 1, "E setup: the die fault was counted once and the counter is backing off (F_BACK)", r);
    em.want_d = de + 1; em.armed = true;
    flip(H(scope0(r) + "." + lane_v('a', "fault_q")), 0);
    long rs_e = em.restarts;
    bool held = true;
    for (long i = 0; i < 400000 && !fc_open(r); i++) {
        step();
        if (dcount(r) != de || em.restarts != rs_e || sig(r, "ent_seen_q")) held = false;
    }
    bool reop_e = fc_open(r);
    run(300);
    printf("  entropy fault in F_BACK at D %u: held until the pair reopened (not counted, not taken, not restarted) %d; reopened %d;\n"
           "  300 clocks later D %u (the entropy fault added %d), ent_seen_q %u, fault_out %d, restarts %ld (before %ld)\n", de, held, reop_e,
           dcount(r), int(dcount(r)) - int(de), sig(r, "ent_seen_q"), bit(t->fault_out, r), em.restarts, rs_e);
    expect(dcount(r) == de + 1 && lcount(r) == l5, "E11 class D, once: the entropy fault that rises during a back-off adds exactly 1 (when the pair reopens)", r);
    expect(held && reop_e, "E: during the back-off the entropy fault is held (not counted, not taken, no restart) until the pair reopens", r);
    clear_all(3);
    if (!wait_for([&] { return em.restarts > rs_e && !em.post_pending; }, 400000)) fail("E2 the unit was never restarted (E)", r);
    if (!wait_for([&] { return fc_open(r); }, 400000)) fail("E: the pair never reopened after the back-off", r);
    clear_all(3);
    printf("epoch %u: bring-up after E\n", em.ep);
    if (!bringup()) return finish("entfold");
    tok0 = tokens[r];
    run(3000);
    printf("  die %d: linked %d, lease %u/%u, tokens %llu, fault_out %d; counts L %u D %u (E started at %u)\n", r, bit(t->linked, r), sig(r, "lp_lease_a"),
           sig(r, "lp_lease_b"), (unsigned long long)(tokens[r] - tok0), bit(t->fault_out, r), lcount(r), dcount(r), d5);
    expect(running(r, tok0), "E8 the session after E runs", r);
    expect(dcount(r) == d5 + 2 && lcount(r) == l5 && em.restarts == rs_e + 1,
           "E11 class D, once: E's two faults (die, entropy) add exactly 2, with one restart", r);
    // ---- C2: like C, but live is held low while the entropy fault rises during the record's write (F_HITC) ----
    uint32_t d6 = dcount(r), l6 = lcount(r);
    long rs_c2 = em.restarts;
    printf("C2: a die fault (D %u), live dropped and held low; lane a's fault latch while the counter writes the record (F_HITC)\n", d6);
    t->die_fault = 1u << r; run(3); t->die_fault = 0;
    t->live = 0; for (int i = 0; i < 8; i++) may[i] = false; lose0();
    bool hitc2 = wait_for([&] { return sig(r, "fault_ctr.state_q") == 0x99 && !(sig(r, "live_sa_q") & 3) && !(sig(r, "live_sb_q") & 3); }, 200);
    uint32_t dc2 = dcount(r), st2 = sig(r, "fault_ctr.state_q");
    printf("  live low, counter state %02x (F_HITC = 99), D %u (before C2 %u), ent_seen_q %u\n", st2, dc2, d6, sig(r, "ent_seen_q"));
    expect(hitc2 && dc2 == d6 + 1, "C2 setup: the die fault was counted and the counter is in F_HITC with both registered live pins low", r);
    em.want_d = dc2 + 1; em.armed = true;
    flip(H(scope0(r) + "." + lane_v('a', "fault_q")), 0);
    bool held2 = true;
    long fo2 = 0;
    for (int i = 0; i < 300; i++) {
        step(); fo2 += bit(t->fault_out, r);
        if (dcount(r) != dc2 || em.restarts != rs_c2 || sig(r, "ent_seen_q")) held2 = false;
    }
    uint32_t st2b = sig(r, "fault_ctr.state_q");
    printf("  entropy fault in F_HITC with live low; 300 clocks later: counter state %02x, D %u, ent_seen_q %u, unit fault %u, restarts %ld (before %ld), held %d\n",
           st2b, dcount(r), sig(r, "ent_seen_q"), sig(r, "link_entropy.fault"), em.restarts, rs_c2, held2);
    t->live = 0xFF;
    uint64_t c_up2 = clk;
    for (long i = 0; i < 400000 && dcount(r) == dc2; i++) {
        step();
        if (em.restarts != rs_c2) held2 = false;
    }
    uint64_t c_cnt2 = clk;
    run(300);
    printf("  live up: counted %llu clocks later in counter state %02x; 300 clocks later D %u (the entropy fault added %d), restarts %ld (before %ld)\n",
           (unsigned long long)(c_cnt2 - c_up2), sig(r, "fault_ctr.state_q"), dcount(r), int(dcount(r)) - int(dc2), em.restarts, rs_c2);
    expect(dcount(r) == dc2 + 1 && lcount(r) == l6,
           "E11 class D, once: the entropy fault that rises in F_HITC with live low adds exactly 1 (when it is counted, after live rises)", r);
    expect(held2, "C2: no restart before the count (while live is low the fault is held: not counted, not taken)", r);
    clear_all(3);
    if (!wait_for([&] { return em.restarts > rs_c2 && !em.post_pending; }, 400000)) fail("E2 the unit was never restarted (C2)", r);
    if (!wait_for([&] { return fc_open(r); }, 400000)) fail("C2: the pair never reopened after the back-off", r);
    clear_all(3);
    printf("epoch %u: bring-up after C2\n", em.ep);
    if (!bringup()) return finish("entfold");
    tok0 = tokens[r];
    run(3000);
    printf("  die %d: linked %d, lease %u/%u, tokens %llu, fault_out %d; counts L %u D %u (C2 started at %u)\n", r, bit(t->linked, r), sig(r, "lp_lease_a"),
           sig(r, "lp_lease_b"), (unsigned long long)(tokens[r] - tok0), bit(t->fault_out, r), lcount(r), dcount(r), d6);
    expect(running(r, tok0), "E8 the session after C2 runs", r);
    expect(dcount(r) == d6 + 2 && lcount(r) == l6 && em.restarts == rs_c2 + 1,
           "E11 class D, once: C2's two faults (die, entropy) add exactly 2, with one restart", r);
    printf("unit words: %zu distinct GEN words over %u epochs (SEED/GEN per epoch:", em.words.size(), em.ep + 1);
    for (uint32_t e = 0; e <= std::min<uint32_t>(em.ep, 7); e++) printf(" %ld/%ld", em.seeds[e], em.gens[e]);
    printf(")\n");
    on_clock = nullptr;
    return finish("entfold");
}

// ---------------- one side faulted ----------------
// onesided: side A's fault term is held at 0 and a die fault is raised: only side B sees it. The wipe (zeroize), the
// lane session (lane_session_n), the K/V record key (kv_key_valid) and the link outputs must still end, from side B.
#define LINK_TX(r) bit(t->link_tx_any, r)
// numclass: a numeric range error (num_fault, from attn_err or num_err in the die top) revokes and
// zeroizes the die as a die fault does, but the fault counter takes it as ONE class L event, not class D (it is a
// hardware or arithmetic fault, not a failed authentication). A die_fault in the same build is still class D.
static int numclass() {
    const int r = 0;
    auto0 = true;
    collect(scope0(r));
    if (!bringup()) return finish("numclass");
    run(2000);
    uint32_t l0 = lcount(r), d0 = dcount(r);
    // both fault cones in the error's own clock (the cones are cross-coupled through failed_sticky, so a cone
    // without num_fault would still fault one clock later and its revocation would still follow: only the
    // same-clock reading tells them apart; control num_one_cone)
    t->num_fault = 1u << r; t->clk = 0; t->eval();
    uint32_t fa = sig(r, "fault"), fb = sig(r, "fault_b");
    printf("in the clock of the numeric range error: fault %u fault_b %u\n", fa, fb);
    expect(fa && fb, "a numeric range error is in both fault cones in its own clock", r);
    step(); t->num_fault = 0; lose0(); run(200);
    printf("after a numeric range error: revoked %d zeroize %d fault_out %d; counts L %u (before %u) D %u (before %u)\n",
           bit(t->revoked, r), bit(t->zeroize, r), bit(t->fault_out, r), lcount(r), l0, dcount(r), d0);
    expect(bit(t->revoked, r) && bit(t->zeroize, r) && bit(t->fault_out, r), "a numeric range error revokes and zeroizes the die", r);
    // side B's revocation must see it too (zeroize alone rises if either side flushes)
    expect(sig(r, "revocation_b.revoked") != 0, "a numeric range error revokes side B as well", r);
    expect(lcount(r) == l0 + 1 && dcount(r) == d0, "a numeric range error is one class L event, no class D event", r);
    for (int o = 1; o < 8; o++) expect(lcount(o) == 0 && !bit(t->revoked, o), "the other dies are untouched", o);
    // a die fault on another die is still class D
    const int q = 1; uint32_t lq = lcount(q), dq = dcount(q);
    t->die_fault = 1u << q; step(); t->die_fault = 0; may[q] = false; run(200);
    printf("after a die fault on die %d: counts L %u (before %u) D %u (before %u)\n", q, lcount(q), lq, dcount(q), dq);
    expect(dcount(q) == dq + 1 && lcount(q) == lq, "a die fault is still one class D event", q);
    return finish("numclass");
}

static int onesided() {
    const int r = 0;
    auto0 = true;
    collect(scope0(r));
    if (!bringup()) return finish("onesided");
    run(2000);
    printf("up: zeroize %d lane_session_n %d kv_key_valid %d lane_key_valid %d link tx active %d\n", bit(t->zeroize, r), bit(t->lane_session_n, r),
           bit(t->kv_key_valid, r), bit(t->lane_key_valid, r), LINK_TX(r));
    // side A held open: its fault cone at 0, its live_q at 1 and its flush at 0 (so neither side A's decisions nor
    // the counter's closing of side A's allow pair can do side B's work)
    const Target& fa = T(scope0(r) + ".fault");
    const Target& lqa = T(scope0(r) + ".live_q");
    const Target& fla = T(scope0(r) + ".flush");
    // and the record key's source held valid (the rotation from side B's latches would otherwise drop it and hide
    // the key gate's side B term); the link mask `allowed` is read directly (no frames are offered after the fault)
    const Target& kdv = T(scope0(r) + ".kdf_key_valid");
    force1(fa, false); force1(lqa, true); force1(fla, false); force1(kdv, true);
    t->die_fault = 1; step(); t->die_fault = 0; lose0(); may[r] = false;
    long z = 0, s = 0, kv = 0, lk = 0, tx = 0, al = 0;
    for (int i = 0; i < 2000; i++) { step(); z += bit(t->zeroize, r); s += !bit(t->lane_session_n, r); kv += bit(t->kv_key_valid, r);
        lk += bit(t->lane_key_valid, r); if (i > 4) { tx += LINK_TX(r); al += sig(r, "allowed") & 1; } }
    printf("side A held open (fault 0, live_q 1, flush 0) and the record key source held valid, a die fault: in 2,000 clocks zeroize %ld, lane session ended %ld, kv_key_valid %ld, lane_key_valid %ld, link mask open after 4 clocks %ld, link tx %ld; fault_b %u\n",
           z, s, kv, lk, al, tx, sig(r, "fault_b"));
    expect(z >= 1990 && kv == 0 && lk == 0 && tx == 0 && al == 0, "side B alone wipes, drops the keys and masks the link", r);
    expect(s >= 1, "side B alone ends the lane session", r);
    release1(fa); release1(lqa); release1(fla); release1(kdv);
    return finish("onesided");
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    setvbuf(stdout, nullptr, _IOLBF, 0);
    std::string mode = argc > 1 ? argv[1] : "";
    stop_on_fail = getenv("STOP_ON_FAIL") != nullptr;
    std::ifstream f("src/test-roots.hex");
    std::string line;
    while (std::getline(f, line)) {
        if (line.size() < 128) continue;
        std::vector<uint32_t> b(16);
        for (int j = 0; j < 16; j++) b[15 - j] = uint32_t(std::stoul(line.substr(8 * j, 8), nullptr, 16));
        roots.push_back(b);
    }
    if (roots.size() != 4) { printf("need src/test-roots.hex (4 beats)\n"); return 2; }
    t = new Vcontrols_ring;
    pm.T = PIN_RUN_DEF; pm.E = PIN_ERASE_DEF;
    pin_check = !(getenv("PIN_MODEL") && std::string(getenv("PIN_MODEL")) == "0");
    pthread_atfork(nullptr, nullptr, [] { in_child = true; });       // the forked copies flip flops: no Y1 there
    printf("PIN_ERASE_AT %lld, PIN_RUN_AT %lld; pin model (Y1) %s\n", (long long)PIN_ERASE_DEF, (long long)PIN_RUN_DEF, pin_check ? "on" : "OFF");
    printf("tb_ctl_harden %s: TMIN %lld, LEASE_TOKENS %lld, LEASE_CLOCKS %lld, FC L_LIMIT %d D_LIMIT %d FREE %d BASE_LOG2 %d MAX_SHIFT %d\n", mode.c_str(),
           TMIN, LT, LC, FC_L_DEF, FC_D_DEF, FC_FREE_DEF, FC_BASE_DEF, FC_SHIFT_DEF);
    start();
    if (mode == "lease") return lease();
    if (mode == "timing") return timing();
    if (mode == "limit") return limit();
    if (mode == "restart") return restart();
    if (mode == "fc") return fc(false);
    if (mode == "fcl") return fc(true);
    if (mode == "upset") return upset();
    if (mode == "frames") return frames();
    if (mode == "evade") return r_evade();
    if (mode == "stuckhit") return r_stuckhit(true);
    if (mode == "stuckhit0") return r_stuckhit(false);
    if (mode == "ltod") return r_ltod();
    if (mode == "rupset") return r_upset();
    if (mode == "clock") return clockref();
    if (mode == "pins") return pins();
    if (mode == "entfold") return entfold();
    if (mode == "onesided") return onesided();
    if (mode == "numclass") return numclass();
    printf("usage: Vcontrols_ring lease|timing|limit|restart|fc|fcl|upset|evade|stuckhit|stuckhit0|ltod|rupset|clock|pins|entfold|onesided|frames|numclass\n");
    return 2;
}
