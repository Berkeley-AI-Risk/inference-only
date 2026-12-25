// ergo_link_pqc: the die-link key agreement of the Ergo die, LKA2-EPH, with the ML-KEM-1024 power-on self-test
// (CAST) and the otp_min_version floor.
//
// PORTS AND ROLES. Port 0 = UP: sends on lane 0, receives on lane 1, faces rank+1, role F of that link.
// Port 1 = DOWN: sends on lane 1, receives on lane 0, faces rank-1, role R of that link. Each port is one
// ergo_lka2_eph with its own ML-KEM-1024 engine, X25519 and HMAC:
//   F (port 0): ML-KEM KeyGen, sends ek (49 flits), receives ct (49 flits), Decaps.
//   R (port 1): receives ek, Encaps, sends ct.
// TWO ENGINE SETS, NOT ONE. The two ports' handshakes are NOT sequential: on a ring every die's F port waits for
// its UP neighbour's R port, so a die that finished one port before starting the other would deadlock the ring
// (each die's F would wait for an R its neighbour has not started). A shared engine would have to interleave F's
// KeyGen / Decaps with R's Encaps and keep F's dk (vec_s, vec_t, z, H(ek): ~25 kbit) resident across R's Encaps,
// i.e. a second dk store and an arbiter: not built. Each port also has its own X25519, HMAC and controller. The ports
// run in parallel (one link's handshake time, not two).
//
// WIRE FORMAT, per port and direction, 53 flits of 256 bits, in this order:
//   HELLO 3 flits: hdr ("LKAE", version 2, suite 2, role, rank, CARD_RANKS, die id, slot), nonce n, E = X25519(e, 9)
//   KEM  49 flits: F -> R: ek (1,568 B); R -> F: ct (1,568 B), byte 0 of each flit in its top byte
//   CONF  1 flit : the key confirmation of ergo_lka2_eph
// The deframer counts flits; a flit beyond the 53 is not taken (the lane then belongs to gather_rank after linked).
// ergo_lka2_eph checks the HELLO header exactly (and the otp_min_version floor), binds SHA3-256(ek) and
// SHA3-256(ct) into the transcript and checks CONFIRM: a changed or replayed flit of any kind faults the port
// (header) or fails confirmation.
//
// ENTROPY. Eight 256-bit draws from the die's existing link entropy source (link_entropy_die, unchanged: in the
// simulation build it is the LABELLED EMULATION generator keyed by host material and the die's seed label;
// in the ASIC its sample port is the TRNG macro placeholder, which stalls; neither is changed here): one SEED, then
//   port 0 (F): nonce, X25519 ephemeral, ML-KEM d, ML-KEM z;   port 1 (R): nonce, X25519 ephemeral, ML-KEM m, guard
// (the guard is ergo_lka2_eph's kem_seed_1 for R, a distinctness check only). Every word must be non-zero and
// different from every earlier word of the same handshake (checked as each is drawn), else the handshake faults. The words are copied into the ports at their start and then zeroed here.
//
// CAST (FIPS 140-3 / CMVP IG 10.3.A conditional algorithm self-test of ML-KEM at power-on). From reset, both
// ports' ML-KEM engines are taken from the handshake (ergo_lka2_eph tst_en) and run, in lockstep, on fixed public
// inputs (ergo_link_cast_kat.svh, generated with OpenSSL 3.6.3 by sim/gen_link_cast_kat.cpp):
//   KeyGen(d, z)          SHA3-256(ek)  = CAST_EXP_EK
//   Encaps(ek, m)         SHA3-256(ct)  = CAST_EXP_CT and K = CAST_EXP_K
//   Decaps(dk, ct)        K             = CAST_EXP_K
//   Decaps(dk, ct')       K             = CAST_EXP_KREJ   (ct' = ct with byte 0 ^ 0x01: implicit rejection J(z||ct'))
// then a clear of both engines (the engine's zero sweep of all four SRAMs, its registers, NTT banks and Keccak
// state) before either may be used. Each check is made on each engine separately. Any mismatch, engine fault or
// time-out (2^18 clocks for one operation) latches cast_fail: the token cast_tok goes to FAIL, `fault` is high
// whenever the die is live (so ergo_controls' fault, flush and revocation follow, die_error is visible), and no port
// can start, so `linked` never rises. A pass is latched as the token CAST_PASS. Both stay until rst_n (power-on);
// a die flush (`clear`) during the CAST restarts it from the beginning; a flush after it does not repeat it. Every
// CAST state is bounded (2^18 clocks per state, including the wait for the engines' power-on wipe).
// The handshake's start (bind) may come during the CAST: it is held (`pend`) and begins when the CAST passes.
// SIMULATION-ONLY fault injection for the negative controls: -DERGO_CAST_FAULT_EXP flips one bit of CAST_EXP_K
// here; -DERGO_CAST_FAULT_NTT changes one NTT constant (ergo_mlkem_ntt).
//
// OTP FLOOR. otp_min_version (8 bits) is an OTP field of the ASIC identity (set to 2 at enrollment of PQC dies);
// the FPGA/simulation emulation uses the constant 2 (ergo_controls). ergo_lka2_eph faults a start with a floor
// above 2 (this die speaks version 2 only) and a peer header below the floor; there is no in-band fallback to an older version.
//
// linked / tokens: linked needs both ports linked and the CAST passed. The token pair is the AND (token) / OR
// (complement) of the two ports' 3C/C3 pairs, so it is 3C/C3 only when both ports are, 00/FF when either is idle,
// and any other value (a partly set port token) is the `lka_token_bad` fault of ergo_controls.
module ergo_link_pqc #(parameter int CARD_RANKS = 8, parameter int DIGIT = 32) (
    input  logic clk, rst_n, clear,
    input  logic start,
    input  logic [$clog2(CARD_RANKS)-1:0] my_rank,
    input  logic [7:0] otp_min_version,
    input  logic [63:0] die_id,
    input  logic [255:0] static_sk, static_pk,
    input  logic [1:0][63:0] peer_id,
    input  logic [1:0][255:0] peer_pk, psk,
    output logic ent_valid, ent_gen,
    input  logic ent_ready, ent_done, ent_fault,
    input  logic [255:0] ent_word,
    output logic [1:0] tx_valid, input logic [1:0] tx_ready, output logic [1:0][255:0] tx_data,
    input  logic [1:0] rx_valid, output logic [1:0] rx_ready, input logic [1:0][255:0] rx_data,
    output logic linked, busy, fault,
    output logic [1:0][255:0] tx_master, rx_master,
    output logic [7:0] linked_token, linked_token_n,
    output logic cast_pass, cast_fail, cast_busy
);
`include "ergo_link_cast_kat.svh"
`ifdef ERGO_CAST_FAULT_EXP
    localparam logic [255:0] EXP_K = CAST_EXP_K ^ 256'h1;   // SIMULATION ONLY: wrong expected K (negative control)
`else
    localparam logic [255:0] EXP_K = CAST_EXP_K;
`endif
    localparam int KF = 49;                 // ML-KEM-1024 ek / ct flits
    localparam int NF = 3 + KF + 1;         // flits per port and direction
    wire live = rst_n && !clear;

    // ---------------- the two ports ----------------
    logic [1:0] p_start, p_hv, p_kv, p_kr, p_cv, p_cr, p_lk, p_busy, p_fault;
    /* verilator lint_off UNUSEDSIGNAL */
    logic [1:0] p_kl, p_res;                 // kem_tx_last (the deframer counts flits itself); residue (LKA_TEST only)
    /* verilator lint_on UNUSEDSIGNAL */
    logic [1:0][255:0] p_hdr, p_n, p_E, p_kflit, p_cflit, p_f2r, p_r2f;
    logic [1:0] q_hv, q_kv, q_kr, q_kl, q_cv, q_cr;   // peer side (deframer -> port)
    logic [1:0][255:0] q_hdr, q_n, q_E;
    logic [1:0][7:0] p_tok, p_tokn;
    logic [7:0][255:0] w;                    // the eight draws
    // CAST test port
    logic t_en, t_clear, t_start, t_we, t_re;
    logic [1:0] t_op;
    logic [1:0] t_busy, t_done, t_fault, t_wiped, t_rdone;
    logic [1:0][255:0] t_rdata, t_ss, t_ek, t_ct;
    for (genvar q = 0; q < 2; q++) begin: port
        ergo_lka2_eph #(.CARD_RANKS(CARD_RANKS), .DIGIT(DIGIT), .SLOT(1'b0)) hs (
            .clk, .rst_n, .clear, .start(p_start[q]), .my_rank,
            .otp_min_version, .die_id, .static_sk, .static_pk, .peer_id(peer_id[q]), .peer_pk(peer_pk[q]), .psk(psk[q]),
            .role_is_f(q == 0),
            .own_nonce(w[4*q]), .own_eph_x25519(w[4*q+1]), .kem_seed_0(w[4*q+2]), .kem_seed_1(w[4*q+3]),
            .own_hello_valid(p_hv[q]), .own_hdr_out(p_hdr[q]), .own_nonce_out(p_n[q]), .own_eph_pk_out(p_E[q]),
            .peer_hello_valid(q_hv[q]), .peer_hdr(q_hdr[q]), .peer_nonce(q_n[q]), .peer_eph_pk(q_E[q]),
            .kem_tx_valid(p_kv[q]), .kem_tx_ready(p_kr[q]), .kem_tx_flit(p_kflit[q]), .kem_tx_last(p_kl[q]),
            .kem_rx_valid(q_kv[q]), .kem_rx_ready(q_kr[q]), .kem_rx_flit(rx_data[1-q]), .kem_rx_last(q_kl[q]),
            .conf_tx_valid(p_cv[q]), .conf_tx_ready(p_cr[q]), .conf_tx_flit(p_cflit[q]),
            .conf_rx_valid(q_cv[q]), .conf_rx_ready(q_cr[q]), .conf_rx_flit(rx_data[1-q]),
            .linked(p_lk[q]), .busy(p_busy[q]), .fault(p_fault[q]), .master_f2r(p_f2r[q]), .master_r2f(p_r2f[q]),
            .linked_token(p_tok[q]), .linked_token_n(p_tokn[q]), .working_residue(p_res[q]),
            .tst_en(t_en), .tst_clear(t_clear), .tst_start(t_start), .tst_op(t_op),
            .tst_d(t_en ? CAST_D : '0), .tst_z(t_en ? CAST_Z : '0), .tst_m(t_en ? CAST_M : '0),
            .tst_we(t_we), .tst_re(t_re), .tst_addr(6'd0), .tst_wdata(t_we ? (t_rdata[q] ^ CAST_FLIP) : '0),
            .tst_busy(t_busy[q]), .tst_done(t_done[q]), .tst_fault(t_fault[q]), .tst_wiped(t_wiped[q]),
            .tst_rd_done(t_rdone[q]), .tst_rdata(t_rdata[q]), .tst_ss(t_ss[q]), .tst_ek_sha3(t_ek[q]), .tst_ct_sha3(t_ct[q]));
    end

    // ---------------- CAST ----------------
    typedef enum logic [3:0] {C_WAIT, C_KG, C_EN, C_DE, C_RD, C_WR, C_WRW, C_RJ, C_CLR, C_DONE, C_FAIL} cast_t;
    (* fsm_encoding = "none", keep = "true" *) cast_t cs;
    localparam logic [7:0] CAST_RUN = 8'h00, CAST_PASS = 8'hA5, CAST_FAILT = 8'h5A;
    (* keep = "true", dont_touch = "true" *) logic [7:0] cast_tok;
    logic [1:0] c_dn;                        // per engine: done seen for the operation in progress
    logic c_go;                              // the operation's start has been given
    logic [17:0] c_tmo;
    assign cast_pass = cast_tok == CAST_PASS;
    assign cast_fail = cast_tok != CAST_RUN && cast_tok != CAST_PASS;
    assign cast_busy = !cast_pass && !cast_fail;
    assign t_en = cs != C_DONE;              // the engines belong to the CAST until it passes (and after a failure)
    assign t_clear = cs == C_CLR || cs == C_FAIL;
    wire c_op = cs == C_KG || cs == C_EN || cs == C_DE || cs == C_RJ;
    assign t_start = c_op && !c_go && !(|t_busy);
    assign t_op = cs == C_KG ? 2'd0 : cs == C_EN ? 2'd1 : 2'd2;
    assign t_re = cs == C_RD && !c_go && !(|t_busy);
    assign t_we = cs == C_WR && !(|t_busy);
    wire [1:0] c_dn_now = c_dn | t_done;
    // per-engine checks of the operation that completes (each engine against the ROM, not against the other)
    logic [1:0] c_ok;
    always_comb for (int q = 0; q < 2; q++)
        case (cs)
            C_KG:    c_ok[q] = t_ek[q] == CAST_EXP_EK;
            C_EN:    c_ok[q] = t_ct[q] == CAST_EXP_CT && t_ss[q] == EXP_K;
            C_DE:    c_ok[q] = t_ct[q] == CAST_EXP_CT && t_ss[q] == EXP_K;
            C_RJ:    c_ok[q] = t_ss[q] == CAST_EXP_KREJ;
            default: c_ok[q] = 1'b0;
        endcase
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            cs <= C_WAIT; cast_tok <= CAST_RUN; c_dn <= '0; c_go <= 0; c_tmo <= '0;
        end else if (cs == C_FAIL || cast_fail) begin
            cs <= C_FAIL; cast_tok <= CAST_FAILT;                       // latched until power-on reset
        end else if (cs == C_DONE) begin
            if (!cast_pass) begin cs <= C_FAIL; cast_tok <= CAST_FAILT; end
        end else if (clear) begin
            cs <= C_WAIT; c_dn <= '0; c_go <= 0; c_tmo <= '0;             // a flush restarts an unfinished CAST
        end else if ((|t_fault) || (&c_tmo)) begin
            cs <= C_FAIL; cast_tok <= CAST_FAILT;
        end else begin
            c_tmo <= c_tmo + 1'b1;
            case (cs)
                // C_WAIT is bounded too (an engine that never reports its wipe, e.g. a stuck
                // Keccak residue, fails the CAST after 2^18 clocks instead of leaving the die looking busy)
                C_WAIT: if (&t_wiped) begin cs <= C_KG; c_tmo <= '0; end
                C_KG, C_EN, C_DE, C_RJ: begin
                    if (t_start) c_go <= 1;
                    c_dn <= c_dn_now;
                    if (c_go && (&c_dn_now)) begin
                        // both engines finished: the outputs are held until the next start
                        if (!(&c_ok)) begin cs <= C_FAIL; cast_tok <= CAST_FAILT; end
                        else begin
                            c_go <= 0; c_dn <= '0; c_tmo <= '0;
                            cs <= cs == C_KG ? C_EN : cs == C_EN ? C_DE : cs == C_DE ? C_RD : C_CLR;
                        end
                    end
                end
                C_RD: begin                                               // read ct flit 0 (both engines)
                    if (t_re) c_go <= 1;
                    c_dn <= c_dn | t_rdone;
                    if (c_go && (&(c_dn | t_rdone))) begin c_go <= 0; c_dn <= '0; c_tmo <= '0; cs <= C_WR; end
                end
                C_WR: if (t_we) cs <= C_WRW;                              // write it back with byte 0 ^ 0x01
                C_WRW: if (!(|t_busy) && c_go) begin c_go <= 0; c_tmo <= '0; cs <= C_RJ; end
                       else c_go <= 1;                                    // one clock for the engine to take the write
                C_CLR: if (&t_wiped) begin cs <= C_DONE; cast_tok <= CAST_PASS; end   // engines zeroed
                default: begin cs <= C_FAIL; cast_tok <= CAST_FAILT; end
            endcase
        end
    end

    // ---------------- draws and start ----------------
    typedef enum logic [2:0] {W_IDLE, W_PEND, W_SEED, W_DRAW, W_START, W_RUN} wst_t;
    wst_t ws;
    logic job;
    logic [2:0] draw;
    logic [1:0] p_started;
    logic draws_bad;
    always_comb begin
        draws_bad = ent_word == '0;
        for (int k = 0; k < 8; k++) if (k < int'(draw) && w[k] == ent_word) draws_bad = 1'b1;
    end
    assign ent_valid = (ws == W_SEED || ws == W_DRAW) && !job;
    assign ent_gen = ws == W_DRAW;
    logic hs_fault_q;
    // the draws and the start are local waits (the entropy source, a port leaving M_IDLE once
    // its engine is wiped); each step is bounded by 2^20 clocks, then the handshake faults. W_PEND waits for the CAST,
    // which is bounded itself (a failed CAST is a fault). A port that faults at its start (a bad draw, the OTP floor)
    // never shows busy or linked: the draws are zeroed at once on any port fault, not left in W_START.
    logic [19:0] w_tmo;
    logic [2:0]  w_tmo_draw;
    wst_t        w_tmo_ws;
    always_ff @(posedge clk) begin
        w_tmo_ws <= ws; w_tmo_draw <= draw;
        if (!live || !(ws == W_SEED || ws == W_DRAW || ws == W_START) || ws != w_tmo_ws || draw != w_tmo_draw) w_tmo <= '0;
        else if (!(&w_tmo)) w_tmo <= w_tmo + 20'd1;
    end
    always_ff @(posedge clk) begin
        p_start <= '0;
        if (!live) begin
            ws <= W_IDLE; job <= 0; draw <= '0; w <= '0; p_started <= '0; hs_fault_q <= 0;
        end else if (hs_fault_q || (busy && ent_fault) || (&w_tmo)) begin
            hs_fault_q <= 1; w <= '0; job <= 0;
        end else if (|p_fault) begin
            w <= '0; job <= 0;                                            // the port reports its own fault
        end else case (ws)
            W_IDLE:  if (start) ws <= W_PEND;
            W_PEND:  if (cast_pass) ws <= W_SEED;                         // held until the CAST has passed
            W_SEED:  if (!job && ent_ready) job <= 1;
                     else if (job && ent_done) begin job <= 0; draw <= '0; ws <= W_DRAW; end
            W_DRAW:  if (!job && ent_ready) job <= 1;
                     else if (job && ent_done) begin
                         job <= 0;
                         if (draws_bad) hs_fault_q <= 1;
                         else begin
                             w[draw] <= ent_word;
                             draw <= draw + 1'b1;
                             if (draw == 3'd7) ws <= W_START;
                         end
                     end
            W_START: begin
                         // hold each port's start until it has left M_IDLE (it needs its engine wiped)
                         for (int q = 0; q < 2; q++)
                             if (p_busy[q] || p_lk[q]) p_started[q] <= 1;
                             else if (!p_started[q]) p_start[q] <= 1;
                         if (&p_started) begin w <= '0; ws <= W_RUN; end   // the ports hold their own copies
                     end
            default: ;
        endcase
    end

    // ---------------- framing ----------------
    logic [1:0][5:0] txn, rxn;               // flits sent / received per port (0..NF)
    for (genvar q = 0; q < 2; q++) begin: frame
        // transmit on lane q
        wire in_hello = txn[q] < 6'd3, in_kem = txn[q] >= 6'd3 && txn[q] < 6'(3 + KF), in_conf = txn[q] == 6'(NF - 1);
        assign tx_valid[q] = live && ((in_hello && p_hv[q]) || (in_kem && p_kv[q]) || (in_conf && p_cv[q]));
        assign tx_data[q] = !tx_valid[q] ? '0 : in_hello ? (txn[q] == 6'd0 ? p_hdr[q] : txn[q] == 6'd1 ? p_n[q] : p_E[q]) :
                            in_kem ? p_kflit[q] : p_cflit[q];
        assign p_kr[q] = live && in_kem && tx_ready[q];
        assign p_cr[q] = live && in_conf && tx_ready[q];
        // receive on lane 1-q
        wire r_hello = rxn[q] < 6'd3, r_kem = rxn[q] >= 6'd3 && rxn[q] < 6'(3 + KF), r_conf = rxn[q] == 6'(NF - 1);
        assign q_kv[q] = live && r_kem && rx_valid[1-q];
        assign q_kl[q] = rxn[q] == 6'(3 + KF - 1);
        assign q_cv[q] = live && r_conf && rx_valid[1-q];
        assign rx_ready[1-q] = live && (r_hello || (r_kem && q_kr[q]) || (r_conf && q_cr[q]));
        assign q_hv[q] = live && rxn[q] == 6'd3;   // the peer HELLO, held until the first KEM flit is taken
        always_ff @(posedge clk) begin
            if (!live) begin txn[q] <= '0; rxn[q] <= '0; q_hdr[q] <= '0; q_n[q] <= '0; q_E[q] <= '0; end
            else if (fault) begin q_hdr[q] <= '0; q_n[q] <= '0; q_E[q] <= '0; end   // no copies kept after a fault
            else begin
                if (tx_valid[q] && tx_ready[q] && txn[q] != 6'(NF)) txn[q] <= txn[q] + 1'b1;
                if (rx_valid[1-q] && rx_ready[1-q]) begin
                    rxn[q] <= rxn[q] + 1'b1;
                    if (rxn[q] == 6'd0) q_hdr[q] <= rx_data[1-q];
                    if (rxn[q] == 6'd1) q_n[q] <= rx_data[1-q];
                    if (rxn[q] == 6'd2) q_E[q] <= rx_data[1-q];
                    if (rxn[q] == 6'd3) begin q_hdr[q] <= '0; q_n[q] <= '0; q_E[q] <= '0; end   // latched by the port
                end
            end
        end
    end

    // ---------------- outputs ----------------
    assign fault = (rst_n && cast_fail) || (live && (hs_fault_q || (|p_fault) || (busy && ent_fault)));
    assign busy = live && (ws != W_IDLE && !(ws == W_RUN && !(|p_busy)));
    assign linked = live && cast_pass && (&p_lk) && ws == W_RUN && !fault;
    assign linked_token = cast_pass ? (p_tok[0] & p_tok[1]) : 8'h00;
    assign linked_token_n = cast_pass ? (p_tokn[0] | p_tokn[1]) : 8'hFF;
    // lane 0 sends UP (port 0 F2R) and hears DOWN (port 1's F2R); lane 1 sends DOWN (port 1 R2F), hears UP (port 0 R2F)
    assign tx_master = linked ? {p_r2f[1], p_f2r[0]} : '0;
    assign rx_master = linked ? {p_r2f[0], p_f2r[1]} : '0;
`ifdef LKA_TEST
    wire residue = (|p_res) || (|w) || (|q_hdr) || (|q_n) || (|q_E);
    wire eng_residue = port[0].hs.eng_residue || port[1].hs.eng_residue;   // the two ML-KEM engines alone (also in the CAST)
`endif
endmodule

// Placeholder for the 8-bit otp_min_version field of the ASIC's OTP identity store (link_otp holds the other fields;
// it is a hardened module and is not changed). Enrollment of a PQC die programs 2; this placeholder returns that
// value. (An unprogrammed field would read 0: that removes only the floor, since ergo_lka2_eph still requires the
// peer's header to equal the expected "LKAE" version-2 header exactly, so an LKA1 peer is still refused.)
/* verilator lint_off DECLFILENAME */
module link_otp_floor (output logic [7:0] otp_min_version);
    assign otp_min_version = 8'd2;
endmodule
/* verilator lint_on DECLFILENAME */
