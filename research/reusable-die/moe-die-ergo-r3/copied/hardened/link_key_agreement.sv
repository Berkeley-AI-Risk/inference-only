// Issue 278. LKA1: per-handshake key agreement for one die's two ring links.
//
// Ports of a die (physical, fixed by card wiring):
//   port 0 = UP:   sends on lane 0, receives on lane 1; faces rank+1; this die is role F of that link.
//   port 1 = DOWN: sends on lane 1, receives on lane 0; faces rank-1; this die is role R of that link.
// Long-term inputs (OTP in the ASIC; published emulation constants on the FPGA): die_id, the static
// X25519 key pair, and per port the pinned peer die id, the pinned peer static public key and a
// pairwise PSK. Fresh inputs: a 256-bit nonce n and an X25519 ephemeral e per port, drawn from
// link_entropy_source after a SEED at every handshake.
//
// Per port, both sides at once (no initiator):
//   HELLO  = hdr(role, rank, CARD_RANKS, die_id), n, E = X25519(e, 9)        three flits
//   Zee = DH(e_F, E_R)   Zes = DH(e_F, S_R)   Zse = DH(s_F, E_R)   (any zero result faults)
//   T   = hdr_F, n_F, E_F, hdr_R, n_R, E_R, S_F, S_R
//   PRK = HMAC(psk, "LKA1 extract" || Zee || Zes || Zse || T)
//   K_F2R = HMAC(PRK, "LKA1 F2R"), K_R2F = HMAC(PRK, "LKA1 R2F"), Kc = HMAC(PRK, "LKA1 confirm")
//   CONFIRM_F = HMAC(Kc, "LKA1 confirm F"), CONFIRM_R = HMAC(Kc, "LKA1 confirm R")  one flit
// A received header must equal the expected one exactly (opposite role, rank +-1, CARD_RANKS,
// pinned peer id); a received CONFIRM must equal the expected one exactly. Anything else on a lane
// while this unit owns it, including a data frame before confirmation, faults. linked rises only
// when both ports have sent and checked a CONFIRM. The four directional masters are then the only
// state left: every ephemeral, DH result, PRK, Kc, nonce, public share and confirm value has been
// zeroed. clear, reset or a fault zero everything, masters included.
//
// Issue 344 (fault hardening, the design review): single-fault safety of `linked`. The protocol messages, their
// order and their timing are unchanged; in a fault-free run every frozen output is cycle-identical to the
// frozen k3-lka1-z2s module.
//   H-L1 state codes are the extended Hamming [8,4,4] codewords: every pair of states is at distance
//        >= 4 (M_IDLE 00 and M_LINKED FF at 8). Any other code is illegal and is a latched fault.
//   H-L2 `linked` needs, besides M_LINKED, three separately latched records of a completed run:
//        tok_kdf (8'hA5, written when the last KDF step completes), tok_conf (one nibble F per port,
//        written only when a second, complemented-operand comparator sees the CONFIRM match a
//        non-zero expected value) and mset (one bit per directional master, written by an HMAC
//        result). All four masters must also be non-zero. M_LINKED without all of these, or a token
//        that is neither 0 nor its value, or a token outside M_CONF/M_LINKED, is a fault.
//   H-L3 M_FAIL is absorbing: fault_q is a sticky copy, and M_FAIL, fault_q or an illegal code
//        keep wiping everything until reset or clear (the die's zeroize).
//   H-L4 engine results and keys are checked where they are used: a zero X25519 result in M_EPH as
//        well as M_DH, a zero HMAC result, an HMAC job started with a zero key (a skipped PRK or Kc
//        step), zero DH values at the PRK step (second check, a later clock than dh_zero), and zero
//        CONFIRM values in M_CONF all fault. None of these can occur in a fault-free run.
//   H-L5 a progress token `prog` gets one bit per completed phase (seed, the four draws, each
//        ephemeral, HELLO, DH and KDF of port 0, DH of port 1); M_CONF and M_LINKED need all eight,
//        so a jump ahead (a wrong next state) cannot skip a phase. The four drawn words must be
//        non-zero and pairwise different when the first ephemeral is computed (a skipped or repeated
//        draw would otherwise reuse a public nonce as an ephemeral secret).
//   H-L6 new outputs linked_token / linked_token_n for the die (port agreed on the design review with the design review):
//        3C/C3 while linked, 00/FF otherwise. Each of the four token bits needs link_ok and a
//        separately computed group of its conditions (state; tok_kdf and tok_conf; mset and prog;
//        masters non-zero and no fault); the complement uses a second link_ok on complemented
//        comparisons and negated comparators. No single register flip or net glitch produces 3C/C3
//        unless the derivation completed. The existing ports and `linked` are unchanged.
//   H-L7 an engine (X25519 in M_EPH/M_DH, HMAC in M_KDF) that is busy when a job is about to start
//        is a fault. A fault that makes an engine busy without a job of ours would otherwise let
//        its done answer our next job (the formal run found this with a done in the start clock).
//        Both engines are idle the clock after their done, so this never occurs fault-free.
//   H-L8 a second draws check (zero or repeated words), on complemented operands, in every clock of
//        the port-1 ephemeral and of HELLO, before any word is sent: an upset in the entropy source
//        that repeats a word, plus one glitch on either check, still faults.
module link_key_agreement #(parameter int CARD_RANKS = 8, parameter int DIGIT = 32) (
    input  logic clk, rst_n, clear,
    input  logic start,
    input  logic [$clog2(CARD_RANKS)-1:0] my_rank,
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
    // Issue 344 H-L6 (agreed with the design review for qwen_compute_die): linked as a token pair. Linked:
    // 8'h3C / 8'hC3. Not linked: 8'h00 / 8'hFF. Outputs added; no existing port changed.
    output logic [7:0] linked_token, linked_token_n
);
    localparam int RB = $clog2(CARD_RANKS);
    localparam logic [7:0] ROLE_F = 8'h46, ROLE_R = 8'h52;
    localparam logic [255:0] L_EXTRACT = {"LKA1 extract", 160'd0};
    localparam logic [255:0] L_F2R = {"LKA1 F2R", 192'd0};
    localparam logic [255:0] L_R2F = {"LKA1 R2F", 192'd0};
    localparam logic [255:0] L_CONFIRM = {"LKA1 confirm", 160'd0};
    localparam logic [255:0] L_CONF_F = {"LKA1 confirm F", 144'd0};
    localparam logic [255:0] L_CONF_R = {"LKA1 confirm R", 144'd0};
    if (CARD_RANKS < 2 || CARD_RANKS > 255 || (1 << RB) != CARD_RANKS) initial $fatal(1, "CARD_RANKS must be a power of two");

    function automatic logic [255:0] hdr(input logic [7:0] role, input logic [RB-1:0] rank, input logic [63:0] id);
        return {32'h4C4B4131, 8'd1, role, 8'(rank), 8'(CARD_RANKS), id, 128'd0};
    endfunction

    // H-L1: extended Hamming [8,4,4] codewords (pairwise distance >= 4).
    typedef enum logic [7:0] {M_IDLE = 8'h00, M_SEED = 8'h1E, M_DRAW = 8'h2D, M_EPH = 8'h33, M_HELLO = 8'h4B,
                              M_DH = 8'h55, M_KDF = 8'h66, M_CONF = 8'h78, M_LINKED = 8'hFF, M_FAIL = 8'h87} main_t;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) main_t state;   // H-L1: no FSM re-encoding, no merging (SYNTHESIS-CONSTRAINTS.md)
    localparam logic [7:0] TOK_KDF = 8'hA5;
    (* keep = "true", dont_touch = "true" *) logic [7:0] tok_kdf, tok_conf;   // H-L2 tokens
    (* keep = "true", dont_touch = "true" *) logic [3:0] mset;                // H-L2: {r2f[1], f2r[1], r2f[0], f2r[0]} written by an HMAC result
    (* keep = "true", dont_touch = "true" *) logic fault_q;                   // H-L3 sticky fault
    (* keep = "true", dont_touch = "true" *) logic [7:0] prog;                // H-L5 progress token
    logic [1:0] port;          // M_EPH, M_DH, M_KDF: the port being processed (0, 1)
    logic [1:0] draw;          // M_DRAW: 0 nU, 1 eU, 2 nD, 3 eD
    logic [1:0] dstep;         // M_DH: 0 Zee, 1 Zes/Zse own-ephemeral x peer static, 2 own static x peer ephemeral
    logic [2:0] kstep;         // M_KDF: 0 PRK, 1 F2R, 2 R2F, 3 Kc, 4 CONFIRM_F, 5 CONFIRM_R
    logic job;                 // an engine job is outstanding
    logic [1:0][255:0] n_own, e_own, E_own, n_peer, E_peer, conf_out, conf_in;
    logic [255:0] zee, z1, z2, prk, kc;
    logic [1:0][255:0] f2r, r2f;
    logic [1:0][1:0] tx_cnt, rx_cnt;    // HELLO flits sent / received per port
    logic [1:0] conf_sent, conf_seen;

    wire [RB-1:0] up_rank = my_rank + RB'(1);
    wire [RB-1:0] down_rank = my_rank - RB'(1);
    wire [1:0][255:0] hdr_own = {hdr(ROLE_R, my_rank, die_id), hdr(ROLE_F, my_rank, die_id)};
    wire [1:0][255:0] hdr_peer = {hdr(ROLE_F, down_rank, peer_id[1]), hdr(ROLE_R, up_rank, peer_id[0])};

    // Engines.
    logic x_start, x_busy, x_done, h_start, h_busy, h_done;
    logic [255:0] x_k, x_u, x_r, h_key, h_word, h_mac;
    logic [3:0] h_n, h_index;
    lka_x25519 #(.DIGIT(DIGIT)) xe(.clk,.rst_n,.clear(clear || state == M_FAIL),.start(x_start),.scalar(x_k),.u(x_u),
                                   .busy(x_busy),.done(x_done),.result(x_r));
    lka_hmac hm(.clk,.rst_n,.clear(clear || state == M_FAIL),.start(h_start),.key(h_key),.nwords(h_n),
                .word_index(h_index),.word(h_word),.busy(h_busy),.done(h_done),.mac(h_mac));
    wire p = port[0];
    always_comb begin
        x_k = '0; x_u = '0;
        if (state == M_EPH) begin x_k = e_own[p]; x_u = 256'd9; end
        else if (state == M_DH) case (dstep)
            2'd0: begin x_k = e_own[p]; x_u = E_peer[p]; end
            2'd1: begin x_k = e_own[p]; x_u = peer_pk[p]; end
            default: begin x_k = static_sk; x_u = E_peer[p]; end
        endcase
    end
    // Transcript order is by role: F's HELLO, R's HELLO, S_F, S_R. Port 0 is F, port 1 is R.
    wire [255:0] zes = p ? z2 : z1;
    wire [255:0] zse = p ? z1 : z2;
    wire [255:0] hF = p ? hdr_peer[1] : hdr_own[0];
    wire [255:0] nF = p ? n_peer[1] : n_own[0];
    wire [255:0] EF = p ? E_peer[1] : E_own[0];
    wire [255:0] hR = p ? hdr_own[1] : hdr_peer[0];
    wire [255:0] nR = p ? n_own[1] : n_peer[0];
    wire [255:0] ER = p ? E_own[1] : E_peer[0];
    wire [255:0] SF = p ? peer_pk[1] : static_pk;
    wire [255:0] SR = p ? static_pk : peer_pk[0];
    always_comb begin
        h_key = '0; h_n = 4'd1; h_word = '0;
        case (kstep)
            3'd0: begin
                h_key = psk[p]; h_n = 4'd12;
                case (h_index)
                    4'd0: h_word = L_EXTRACT; 4'd1: h_word = zee; 4'd2: h_word = zes; 4'd3: h_word = zse;
                    4'd4: h_word = hF; 4'd5: h_word = nF; 4'd6: h_word = EF;
                    4'd7: h_word = hR; 4'd8: h_word = nR; 4'd9: h_word = ER;
                    4'd10: h_word = SF; 4'd11: h_word = SR; default: h_word = '0;
                endcase
            end
            3'd1: begin h_key = prk; h_word = L_F2R; end
            3'd2: begin h_key = prk; h_word = L_R2F; end
            3'd3: begin h_key = prk; h_word = L_CONFIRM; end
            3'd4: begin h_key = kc; h_word = L_CONF_F; end
            default: begin h_key = kc; h_word = L_CONF_R; end
        endcase
        if (state != M_KDF) begin h_key = '0; h_word = '0; end
    end

    // Lanes: port q sends on lane q and receives on lane 1-q.
    wire hello_phase = state == M_SEED || state == M_DRAW || state == M_EPH || state == M_HELLO;
    for (genvar q = 0; q < 2; q++) begin: lanes
        assign tx_valid[q] = (state == M_HELLO && tx_cnt[q] != 2'd3) || (state == M_CONF && !conf_sent[q]);
        assign tx_data[q] = !tx_valid[q] ? '0 : state == M_CONF ? conf_out[q] :
                            tx_cnt[q] == 2'd0 ? hdr_own[q] : tx_cnt[q] == 2'd1 ? n_own[q] : E_own[q];
        // rx lane 1-q carries port q's peer traffic.
        assign rx_ready[1-q] = (hello_phase && rx_cnt[q] != 2'd3) || (state == M_CONF && !conf_seen[q]);
    end
    wire [1:0] rx_take = rx_valid & rx_ready;
    wire [1:0] tx_take = tx_valid & tx_ready;
    // A flit that is not exactly what the protocol expects on that lane faults the unit.
    logic [1:0] bad_flit;
    always_comb for (int q = 0; q < 2; q++) begin
        bad_flit[q] = 0;
        if (rx_take[1-q]) begin
            if (state == M_CONF) bad_flit[q] = rx_data[1-q] != conf_in[q];
            else if (rx_cnt[q] == 2'd0) bad_flit[q] = rx_data[1-q] != hdr_peer[q];
        end
    end
    wire dh_zero = x_done && state == M_DH && x_r == '0;
    wire live = rst_n && !clear;
    // H-L1
    wire state_legal = state == M_IDLE || state == M_SEED || state == M_DRAW || state == M_EPH || state == M_HELLO ||
                       state == M_DH || state == M_KDF || state == M_CONF || state == M_LINKED || state == M_FAIL;
    // H-L2: second CONFIRM comparator, on complemented operands, and only against a non-zero value.
    (* keep = "true", dont_touch = "true" *) logic [1:0] conf_match2;
    always_comb for (int q = 0; q < 2; q++) conf_match2[q] = (&(rx_data[1-q] ^ ~conf_in[q])) && (|conf_in[q]);
    wire masters_nz = (|f2r[0]) && (|f2r[1]) && (|r2f[0]) && (|r2f[1]);
    wire late = state == M_CONF || state == M_LINKED;
    (* keep = "true", dont_touch = "true" *) wire link_ok = state == M_LINKED && tok_kdf == TOK_KDF && tok_conf == 8'hFF && mset == 4'hF && prog == 8'hFF && masters_nz;
    wire link_bad = state == M_LINKED && !link_ok;
    wire tok_bad = (tok_kdf != 8'h00 && tok_kdf != TOK_KDF) ||
                   (tok_conf[3:0] != 4'h0 && tok_conf[3:0] != 4'hF) || (tok_conf[7:4] != 4'h0 && tok_conf[7:4] != 4'hF) ||
                   (tok_kdf != 8'h00 && !late) || (tok_conf != 8'h00 && !late) || (state == M_CONF && tok_kdf != TOK_KDF);
    // H-L4
    wire eph_zero = x_done && state == M_EPH && job && x_r == '0;
    wire mac_zero = h_done && state == M_KDF && job && h_mac == '0;
    wire hkey_zero = state == M_KDF && !job && h_key == '0;
    wire dh_zero2 = state == M_KDF && kstep == 3'd0 && (zee == '0 || z1 == '0 || z2 == '0);
    wire conf_zero = state == M_CONF && (conf_in[0] == '0 || conf_in[1] == '0 || conf_out[0] == '0 || conf_out[1] == '0);
    // H-L5
    wire prog_bad = late && prog != 8'hFF;
    wire draws_bad = state == M_EPH && !job && !port[0] &&
        (n_own[0] == '0 || n_own[1] == '0 || e_own[0] == '0 || e_own[1] == '0 || n_own[0] == n_own[1] || e_own[0] == e_own[1] ||
         e_own[0] == n_own[0] || e_own[0] == n_own[1] || e_own[1] == n_own[0] || e_own[1] == n_own[1]);
    // H-L8: a second draws check, on complemented operands, in every clock of the port-1 ephemeral and of
    // HELLO (before any word is sent). draws_bad is evaluated in one clock, so one glitch could mask it;
    // this one spans many clocks. A zero or repeated draw (e.g. an upset in the entropy source) faults
    // the unit even with one glitch on either check.
    (* keep = "true", dont_touch = "true" *) wire draws_dup2 =
        (&(~n_own[0])) || (&(~n_own[1])) || (&(~e_own[0])) || (&(~e_own[1])) ||
        (&(~n_own[0] ^ n_own[1])) || (&(~e_own[0] ^ e_own[1])) || (&(~e_own[0] ^ n_own[0])) ||
        (&(~e_own[0] ^ n_own[1])) || (&(~e_own[1] ^ n_own[0])) || (&(~e_own[1] ^ n_own[1]));
    (* keep = "true", dont_touch = "true" *) wire draws_bad2 = ((state == M_EPH && port[0]) || state == M_HELLO) && draws_dup2;
    // H-L7: an engine must be idle when a job is about to start. Otherwise its next done could answer
    // no job of ours (a fault put it busy), and that result would be taken as the job's.
    wire eng_busy_bad = ((state == M_EPH || state == M_DH) && !job && x_busy) || (state == M_KDF && !job && h_busy);
    wire hard_fault = !state_legal || link_bad || tok_bad || eph_zero || mac_zero || hkey_zero || dh_zero2 || conf_zero || prog_bad || draws_bad ||
                      eng_busy_bad || draws_bad2;
    assign fault = state == M_FAIL || fault_q || hard_fault;
    assign busy = state != M_IDLE && state != M_LINKED && state != M_FAIL;
    assign linked = link_ok;
    // H-L6: the die-facing token pair. Token bits 2..5 each need link_ok and one group of its
    // conditions, from comparators of their own; so with link_ok forced high by a glitch, a missing
    // condition still clears its bit, and with one condition net forced, link_ok (separate gates)
    // is still low. linked_token_n uses a second link_ok (lok_n, on complemented comparisons) and
    // negated comparators. In a fault-free run both are 00/FF until linked and 3C/C3 exactly while
    // linked (the same clocks as `linked`); any other pair is a fault for the die to latch.
    (* keep = "true", dont_touch = "true" *) wire lc0 = state == M_LINKED;
    (* keep = "true", dont_touch = "true" *) wire lc1 = tok_kdf == TOK_KDF && tok_conf == 8'hFF;
    (* keep = "true", dont_touch = "true" *) wire lc2 = mset == 4'hF && prog == 8'hFF;
    (* keep = "true", dont_touch = "true" *) wire lc3 = (|f2r[0]) && (|f2r[1]) && (|r2f[0]) && (|r2f[1]) && !fault_q && !hard_fault;
    (* keep = "true", dont_touch = "true" *) wire ln0 = |(state ^ M_LINKED);
    (* keep = "true", dont_touch = "true" *) wire ln1 = |(tok_kdf ^ TOK_KDF) || ~&tok_conf;
    (* keep = "true", dont_touch = "true" *) wire ln2 = ~&mset || ~&prog;
    (* keep = "true", dont_touch = "true" *) wire ln3 = !(|f2r[0]) || !(|f2r[1]) || !(|r2f[0]) || !(|r2f[1]) || fault_q || hard_fault;
    (* keep = "true", dont_touch = "true" *) wire lok_n = !(&(state ^ ~M_LINKED) && &(tok_kdf ^ ~TOK_KDF) && &tok_conf && &mset && &prog &&
                              !(~|f2r[0] || ~|f2r[1] || ~|r2f[0] || ~|r2f[1]));
    assign linked_token = {2'b00, link_ok && lc3, link_ok && lc2, link_ok && lc1, link_ok && lc0, 2'b00};
    assign linked_token_n = {2'b11, lok_n || ln3, lok_n || ln2, lok_n || ln1, lok_n || ln0, 2'b11};
    assign tx_master = linked ? {r2f[1], f2r[0]} : '0;   // lane 0 sends UP (F2R), lane 1 sends DOWN (R2F)
    assign rx_master = linked ? {r2f[0], f2r[1]} : '0;   // lane 0 hears DOWN (F2R), lane 1 hears UP (R2F)
    assign ent_valid = (state == M_SEED || state == M_DRAW) && !job;
    assign ent_gen = state == M_DRAW;

    // Session wipe. MASTERS=1 also zeroes the directional masters.
`define LKA_WIPE(MASTERS) \
        n_own <= '0; e_own <= '0; E_own <= '0; n_peer <= '0; E_peer <= '0; \
        conf_out <= '0; conf_in <= '0; tx_cnt <= '0; rx_cnt <= '0; \
        if (MASTERS) begin f2r <= '0; r2f <= '0; end \
        zee <= '0; z1 <= '0; z2 <= '0; prk <= '0; kc <= '0; \
        conf_sent <= 0; conf_seen <= 0; port <= 0; draw <= 0; dstep <= 0; kstep <= 0; job <= 0; \
        if (MASTERS) begin tok_kdf <= '0; tok_conf <= '0; mset <= '0; prog <= '0; end

    always_ff @(posedge clk) begin
        x_start <= 0; h_start <= 0;
        if (!live) begin
            state <= M_IDLE; fault_q <= 0; `LKA_WIPE(1)
        end else if (state == M_FAIL || fault_q || hard_fault) begin   // H-L3: absorbing
            state <= M_FAIL; fault_q <= 1; `LKA_WIPE(1)
        end else if ((|bad_flit) || dh_zero || (busy && ent_fault)) begin
            state <= M_FAIL; fault_q <= 1; `LKA_WIPE(1)
        end else begin
            // Receive HELLO flits (any time during the hello phase) and CONFIRM flits.
            for (int q = 0; q < 2; q++) if (rx_take[1-q]) begin
                if (state == M_CONF) begin
                    conf_seen[q] <= 1;
                    if (conf_match2[q]) tok_conf[4*q +: 4] <= 4'hF;   // H-L2
                end
                else begin
                    if (rx_cnt[q] == 2'd1) n_peer[q] <= rx_data[1-q];
                    if (rx_cnt[q] == 2'd2) E_peer[q] <= rx_data[1-q];
                    rx_cnt[q] <= rx_cnt[q] + 1'b1;
                end
            end
            for (int q = 0; q < 2; q++) if (tx_take[q]) begin
                if (state == M_CONF) conf_sent[q] <= 1; else tx_cnt[q] <= tx_cnt[q] + 1'b1;
            end
            case (state)
                M_IDLE: if (start) begin `LKA_WIPE(1) state <= M_SEED; end
                M_SEED: if (!job && ent_ready) job <= 1;
                        else if (job && ent_done) begin job <= 0; draw <= 0; state <= M_DRAW; prog[0] <= 1; end
                M_DRAW: if (!job && ent_ready) job <= 1;
                        else if (job && ent_done) begin
                            job <= 0;
                            case (draw)
                                2'd0: n_own[0] <= ent_word; 2'd1: e_own[0] <= ent_word;
                                2'd2: n_own[1] <= ent_word; default: e_own[1] <= ent_word;
                            endcase
                            if (draw == 2'd3) begin port <= 0; state <= M_EPH; prog[1] <= 1; end
                            draw <= draw + 1'b1;
                        end
                M_EPH: if (!job) begin x_start <= 1; job <= 1; end
                       else if (x_done) begin
                           E_own[p] <= x_r; job <= 0; prog[2 + p] <= 1;
                           if (p) state <= M_HELLO; port <= port + 1'b1;
                       end
                M_HELLO: if (tx_cnt[0] == 2'd3 && tx_cnt[1] == 2'd3 && rx_cnt[0] == 2'd3 && rx_cnt[1] == 2'd3) begin
                    port <= 0; dstep <= 0; state <= M_DH; prog[4] <= 1;
                end
                M_DH: if (!job) begin x_start <= 1; job <= 1; end
                      else if (x_done) begin
                          job <= 0;
                          case (dstep)
                              2'd0: zee <= x_r;
                              2'd1: begin z1 <= x_r; e_own[p] <= '0; end   // the last use of this ephemeral
                              default: z2 <= x_r;
                          endcase
                          if (dstep == 2'd2) begin kstep <= 0; state <= M_KDF; prog[5 + p] <= 1; end
                          dstep <= dstep + 1'b1;
                      end
                M_KDF: if (!job) begin h_start <= 1; job <= 1; end
                       else if (h_done) begin
                           job <= 0;
                           case (kstep)
                               3'd0: begin prk <= h_mac; zee <= '0; z1 <= '0; z2 <= '0; end
                               3'd1: begin f2r[p] <= h_mac; mset[2*p] <= 1; end
                               3'd2: begin r2f[p] <= h_mac; mset[2*p+1] <= 1; end
                               3'd3: begin kc <= h_mac; prk <= '0; end
                               3'd4: if (p) conf_in[p] <= h_mac; else conf_out[p] <= h_mac;
                               default: begin if (p) conf_out[p] <= h_mac; else conf_in[p] <= h_mac; kc <= '0; end
                           endcase
                           kstep <= kstep + 1'b1;
                           if (kstep == 3'd5) begin
                               if (p) begin state <= M_CONF; tok_kdf <= TOK_KDF; end   // H-L2
                               else begin port <= 1; dstep <= 0; state <= M_DH; prog[7] <= 1; end
                           end
                       end
                M_CONF: if (&(conf_sent | tx_take) && &(conf_seen | {rx_take[0], rx_take[1]})) begin
                    `LKA_WIPE(0) state <= M_LINKED;
                end
                default: ;
            endcase
        end
    end
`ifdef LKA_TEST
    // Handshake residue: everything except the masters and the engines' own state.
    wire residue = |{n_own, e_own, E_own, n_peer, E_peer, conf_out, conf_in, zee, z1, z2, prk, kc}
                   || xe.residue || hm.residue;
    wire master_residue = |{f2r, r2f};
`endif
`undef LKA_WIPE
endmodule
