// pin_model.h: the board's model of the three status pins of ergo_controls for tb_controls_ring.cpp (check X4) and tb_ctl_harden.cpp (check Y1). Written apart from the
// RTL, from the rule the pins must follow:
//   sc      the session clock: 0 while rst_n or live is low, else +1 per clock, held once past PIN_RUN_AT (T)
//   end     the session has ended: set by a revocation error (die_error, die_error_b), the counter's stop or
//           self-fault, a lease that ran out (xh_a_q, xh_b_q), not admitted+keyed+linked+leased on both rails at
//           sc == T, not erased on both sides (ers_set_q) at sc == PIN_ERASE_AT (E), and by the counter's back_soon
//           whatever live does; cleared by rst_n low, or live low outside a back-off
//   fault_out = end;  run_enable_q <= rst_n && live && sc > T && !end;  zeroize_q <= !rst_n || !live || sc <= E || end
// pre() takes the values the flops see at the coming edge (call it after the last eval before the edge); post()
// compares the pins after the edge with the model and returns a description of the first difference ("" if none).
// The model is valid from the first edge with rst_n low.
#pragma once
#include <cstdint>
#include <cstdio>
#include <string>

struct PinModel {
    enum { W_FAULT = 1, W_BACKOFF = 2, W_EXPIRY = 4, W_NOT_READY_T = 8, W_NOT_ERASED_E = 16 };
    struct In { bool rst, live, de, deb, st, sf, soon, xa, xb, admt, admf, keyed, linked, lla, llb, ers; };
    long long T = 0, E = 0;
    bool known[8] = {}, end[8] = {}, rep[8] = {}, zp[8] = {};
    unsigned why[8] = {};                         // the causes that set `end` in this session (W_*)
    uint64_t sc[8] = {}, age[8] = {};             // age: clocks since the session began, not saturated (bench waits)
    // next state, between pre() and post()
    bool n_known[8] = {}, n_end[8] = {}, n_rep[8] = {}, n_zp[8] = {}, p_scle_t[8] = {}, p_end[8] = {};
    unsigned n_why[8] = {};
    unsigned n_c[8] = {};                         // the causes seen at the coming edge (W_*; back_soon as W_BACKOFF)
    uint64_t n_sc[8] = {}, n_age[8] = {};
    // events seen (so a report can show the checks were not vacuous)
    uint64_t ev_end[5] = {}, ev_run_rise = 0, ev_zq_fall = 0, checks = 0;
    void pre(int r, const In& i) {
        n_known[r] = known[r] || !i.rst;
        p_scle_t[r] = sc[r] <= uint64_t(T); p_end[r] = end[r];
        if (!i.rst) { n_sc[r] = 0; n_age[r] = 0; n_end[r] = false; n_rep[r] = false; n_zp[r] = true; n_why[r] = 0; n_c[r] = 0; return; }
        n_sc[r] = !i.live ? 0 : (sc[r] <= uint64_t(T) ? sc[r] + 1 : sc[r]);
        n_age[r] = !i.live ? 0 : age[r] + 1;
        bool ready = i.admt && !i.admf && i.keyed && i.linked && i.lla && i.llb;
        unsigned c = 0;
        if (i.de || i.deb || i.st || i.sf) c |= W_FAULT;
        if (i.xa || i.xb) c |= W_EXPIRY;
        if (sc[r] == uint64_t(T) && !ready) c |= W_NOT_READY_T;
        if (sc[r] == uint64_t(E) && !i.ers) c |= W_NOT_ERASED_E;
        n_c[r] = c | (i.soon ? unsigned(W_BACKOFF) : 0u);
        n_end[r] = i.soon || (i.live && (end[r] || c));
        n_why[r] = !n_end[r] ? 0 : (((i.live || i.soon) ? why[r] : 0) | (i.live ? c : 0) | (i.soon ? W_BACKOFF : 0));
        n_rep[r] = i.live && sc[r] > uint64_t(T) && !end[r];
        n_zp[r] = !i.live || sc[r] <= uint64_t(E) || end[r];
    }
    static std::string whys(unsigned w) {
        std::string s;
        const char* n[5] = {"fault", "back-off", "lease ran out", "not ready at PIN_RUN_AT", "not erased at PIN_ERASE_AT"};
        for (int b = 0; b < 5; b++) if (w & (1u << b)) { if (!s.empty()) s += ", "; s += n[b]; }
        return s.empty() ? "no cause" : s;
    }
    std::string post(int r, bool fo, bool req, bool zq, uint64_t sc_rtl) {
        std::string err;
        if (n_known[r] && known[r]) {
            checks++;
            if (sc_rtl != n_sc[r]) err = "sc_q " + std::to_string(sc_rtl) + " differs from the clocks since rst_n and live rose (" + std::to_string(n_sc[r]) + ")";
            else if (fo != n_end[r]) err = fo ? "fault_out high with no cause (the session has not ended)"
                                              : "fault_out low in an ended session (" + whys(n_why[r]) + ")";
            else if (req != n_rep[r]) err = req ? (p_scle_t[r] ? "run_enable_q rose before clock PIN_RUN_AT + 2 of the session"
                                                               : "run_enable_q high in an ended session (" + whys(why[r]) + ")")
                                                : "run_enable_q low after clock PIN_RUN_AT + 1 of a session that has not ended";
            else if (zq != n_zp[r]) err = zq ? "zeroize_q high after clock PIN_ERASE_AT + 1 of a session that has not ended"
                                             : "zeroize_q low before clock PIN_ERASE_AT + 2 or in an ended session";
            if (n_end[r] && !end[r]) for (int b = 0; b < 5; b++) if (n_why[r] & (1u << b)) ev_end[b]++;
            if (n_rep[r] && !rep[r]) ev_run_rise++;
            if (!n_zp[r] && zp[r]) ev_zq_fall++;
        }
        known[r] = n_known[r]; sc[r] = n_sc[r]; age[r] = n_age[r]; end[r] = n_end[r]; rep[r] = n_rep[r]; zp[r] = n_zp[r]; why[r] = n_why[r];
        return err;
    }
    void report(const char* tag) const {
        printf("%s pin model (PIN_ERASE_AT %lld, PIN_RUN_AT %lld): %llu die-clocks compared; sessions ended by a fault %llu, a back-off %llu, "
               "an expiry %llu, not ready at PIN_RUN_AT %llu, not erased at PIN_ERASE_AT %llu; run_enable_q rises %llu, zeroize_q falls %llu\n",
               tag, E, T, (unsigned long long)checks, (unsigned long long)ev_end[0], (unsigned long long)ev_end[1], (unsigned long long)ev_end[2],
               (unsigned long long)ev_end[3], (unsigned long long)ev_end[4], (unsigned long long)ev_run_rise, (unsigned long long)ev_zq_fall);
    }
};

// The model's inputs for die r of controls_ring (ports, and the o_* observation outputs of controls_ring.sv)
template <class V> static PinModel::In pin_in(const V* t, int r) {
    auto b = [r](uint32_t v) { return bool((v >> r) & 1); };
    PinModel::In i;
    i.rst = t->rst_n; i.live = b(t->live); i.de = b(t->die_error); i.deb = b(t->o_deb); i.st = b(t->fc_stopped); i.sf = b(t->o_sf);
    i.soon = b(t->o_soon); i.xa = b(t->o_xa); i.xb = b(t->o_xb); i.admt = b(t->o_admt); i.admf = b(t->o_admf); i.keyed = b(t->keyed);
    i.linked = b(t->linked); i.lla = b(t->o_lla); i.llb = b(t->o_llb); i.ers = b(t->o_ers);
    return i;
}
template <class V> static std::string pin_post(PinModel& m, const V* t, int r) {
    return m.post(r, (t->fault_out >> r) & 1, (t->run_enable_q >> r) & 1, (t->zeroize_q >> r) & 1, t->o_sc[r]);
}
