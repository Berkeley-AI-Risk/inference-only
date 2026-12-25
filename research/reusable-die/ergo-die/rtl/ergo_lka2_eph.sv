// ergo_lka2_eph: project code, no outside source.
// LKA2-EPH: ephemeral ML-KEM-1024 with the LKA1 exchange:
// Adds one complete on-die ephemeral FIPS 203 ML-KEM-1024 exchange (ergo_mlkem1024_seq) to LKA1 (X25519 + 256b PSK),
// analogous to hybrid TLS (X25519MLKEM768 / CNSA 2.0 ML-KEM-1024):
//   - All ML-KEM-1024 KeyGen, Encaps (< 3329 check), and Decaps (re-encryption + implicit rejection J(z||c))
//     execute 100% on-die inside ergo_mlkem1024_seq (no off-die KEM inputs).
//   - Peer authentication uses OTP-pinned pairwise 256-bit PSK + static X25519 (+8 OTP bits for otp_min_version,
//     +0 OTP key/pin bits over LKA1).
//   - Recorded link traffic gains post-quantum forward secrecy (ML-KEM-1024 + ephemeral X25519) even if BOTH
//     X25519 is broken later AND long-term OTP secrets (PSK, static_sk) are later extracted.
//   - Hamming-[8,4,4] state codes, dual-rail 8'h3C/8'hC3 tokens from separate logic, busy checks,
//     and synchronous zeroization of all polynomial & scalar memories before linked=1 asserts.

module ergo_lka2_eph #(
    parameter int CARD_RANKS = 8,
    parameter int DIGIT      = 32,
    parameter bit SLOT       = 1'b0
)(
    input  logic         clk,
    input  logic         rst_n,
    input  logic         clear,
    input  logic         start,
    input  logic [$clog2(CARD_RANKS)-1:0] my_rank,

    // OTP identity & downgrade policy floor (+8 OTP bits over LKA1)
    input  logic [7:0]   otp_min_version,      // 2 in this design
    input  logic [63:0]  die_id,
    input  logic [255:0] static_sk,
    input  logic [255:0] static_pk,
    input  logic [63:0]  peer_id,
    input  logic [255:0] peer_pk,
    input  logic [255:0] psk,
    input  logic         role_is_f,            // 1 = 'F' (runs ML-KEM KeyGen + Decaps), 0 = 'R' (runs ML-KEM Encaps)

    // Fresh entropy inputs from on-die SP 800-90B/90A/90C DRBG
    input  logic [255:0] own_nonce,
    input  logic [255:0] own_eph_x25519,
    input  logic [255:0] kem_seed_0,           // 'F': KeyGen d; 'R': Encaps m
    input  logic [255:0] kem_seed_1,           // 'F': KeyGen z; 'R': distinctness guard

    // Own HELLO outputs & Peer HELLO inputs
    output logic         own_hello_valid,
    output logic [255:0] own_hdr_out,
    output logic [255:0] own_nonce_out,
    output logic [255:0] own_eph_pk_out,
    input  logic         peer_hello_valid,
    input  logic [255:0] peer_hdr,
    input  logic [255:0] peer_nonce,
    input  logic [255:0] peer_eph_pk,

    // 49-flit (1,568-byte) ML-KEM-1024 wire stream ('F' transmits ek_eph & receives ct_eph; 'R' receives ek_eph & transmits ct_eph)
    output logic         kem_tx_valid,
    input  logic         kem_tx_ready,
    output logic [255:0] kem_tx_flit,
    output logic         kem_tx_last,
    input  logic         kem_rx_valid,
    output logic         kem_rx_ready,
    input  logic [255:0] kem_rx_flit,
    input  logic         kem_rx_last,

    // Bilateral CONFIRM flit exchange
    output logic         conf_tx_valid,
    input  logic         conf_tx_ready,
    output logic [255:0] conf_tx_flit,
    input  logic         conf_rx_valid,
    output logic         conf_rx_ready,
    input  logic [255:0] conf_rx_flit,

    // Resulting directional session masters & hardened dual-rail link authorization tokens
    output logic         linked,
    output logic         busy,
    output logic         fault,
    output logic [255:0] master_f2r,
    output logic [255:0] master_r2f,
    output logic [7:0]   linked_token,
    output logic [7:0]   linked_token_n,
    output logic         working_residue,

    // engine test port for the die's power-on CAST (ergo_link_pqc). While tst_en is high the ML-KEM engine is
    // driven only from this port, the handshake cannot start (kem_wiped reads 0 to the FSM) and the engine's done,
    // fault and data are hidden from the FSM; the engine's outputs appear on tst_* only while tst_en is high.
    // tst_en must only be raised while the FSM is in M_IDLE (ergo_link_pqc raises it from reset until the CAST ends).
    input  logic         tst_en,
    input  logic         tst_clear,
    input  logic         tst_start,
    input  logic [1:0]   tst_op,
    input  logic [255:0] tst_d, tst_z, tst_m,
    input  logic         tst_we, tst_re,
    input  logic [5:0]   tst_addr,
    input  logic [255:0] tst_wdata,
    output logic         tst_busy, tst_done, tst_fault, tst_wiped, tst_rd_done,
    output logic [255:0] tst_rdata, tst_ss, tst_ek_sha3, tst_ct_sha3
);
    localparam int RB = $clog2(CARD_RANKS);
    localparam int KEM_FLITS = 49; // 1,568 B for both ek and ct in ML-KEM-1024

    // Extended Hamming [8,4,4] state encodings (pairwise distance >= 4)
    localparam logic [7:0]
        M_IDLE     = 8'h00,
        M_EPH_INIT = 8'h1E, // Launch X25519(e,9) (+ ML-KEM KeyGen on 'F')
        M_KEM_TX0  = 8'h2D, // 'F' streams 49-flit ek_eph (after reading each flit from ergo_mlkem1024_seq)
        M_KEM_RX   = 8'h33, // 'R' receives 49-flit ek_eph; 'F' receives 49-flit ct_eph
        M_KEM_RUN2 = 8'h4B, // 'R' runs OP_ENCAPS; 'F' runs OP_DECAPS
        M_KEM_TX1  = 8'h55, // 'R' streams 49-flit ct_eph
        M_HELLO_DH = 8'h66, // Check peer HELLO, wipe KEM engine, run 3 X25519 shared secrets (Zee, Zes, Zse)
        M_THASH    = 8'h78, // Canonical 11-word H_T
        M_KDF      = 8'h87, // SP 800-56C Rev. 2 extract + expand
        M_CONF     = 8'h96, // Bilateral CONFIRM + wait for KEM wipe complete
        M_LINKED   = 8'hFF,
        M_FAIL     = 8'h99;

    localparam logic [7:0] TOK_KEM = 8'hA5, TOK_KDF = 8'h5A, TOK_CONF = 8'h3C;

    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state;
    (* keep = "true", dont_touch = "true" *) logic [7:0] tok_kem, tok_kdf, tok_conf;
    (* keep = "true", dont_touch = "true" *) logic fault_q;

    wire [7:0] own_role  = role_is_f ? 8'h46 : 8'h52;
    wire [7:0] exp_role  = role_is_f ? 8'h52 : 8'h46;
    wire [RB-1:0] exp_peer_rank = role_is_f ? (my_rank + RB'(1)) : (my_rank - RB'(1));
    // Header magic "LKAE" (0x4C4B4145), version 2, suite 2 (ML-KEM-1024 ephemeral)
    wire [255:0] own_hdr = {32'h4C4B4145, 8'd2, 8'd2, own_role, 8'(my_rank), 8'(CARD_RANKS), die_id, 7'd0, SLOT, 112'd0};
    wire [255:0] exp_hdr = {32'h4C4B4145, 8'd2, 8'd2, exp_role, 8'(exp_peer_rank), 8'(CARD_RANKS), peer_id, 7'd0, SLOT, 112'd0};

    // On-die FIPS 203 ML-KEM-1024 hardware sequencer
    logic         kem_clear, kem_start, kem_flit_we, kem_flit_re, kem_flit_rdone, kem_busy, kem_done, kem_fault, kem_wiped;
    logic         tx_rd_req_q;
    logic [1:0]   kem_op;
    logic [5:0]   kem_faddr;
    logic [255:0] kem_fwdata, kem_frdata, kem_ss, kem_ek_sha3, kem_ct_sha3;
    logic [255:0] d_seed_q, z_seed_q;

    // the engine's own outputs (e_*) reach the handshake FSM only while tst_en is low, and the test port only
    // while it is high.
    logic         e_rdone, e_busy, e_done, e_fault, e_wiped;
    logic [255:0] e_rdata, e_ss, e_ek_sha3, e_ct_sha3;
    ergo_mlkem1024_seq u_mlkem (
        .clk(clk), .rst_n(rst_n),
        .clear(tst_en ? (clear || tst_clear) : (clear || kem_clear || ((state == M_FAIL || state == M_LINKED) && !kem_wiped))),
        .start(tst_en ? tst_start : kem_start), .op(tst_en ? tst_op : kem_op),
        .seed_d(tst_en ? tst_d : d_seed_q), .seed_z(tst_en ? tst_z : z_seed_q), .encap_m(tst_en ? tst_m : d_seed_q),
        .flit_wr_en(tst_en ? tst_we : kem_flit_we), .flit_rd_en(tst_en ? tst_re : kem_flit_re),
        .flit_addr(tst_en ? tst_addr : kem_faddr),
        .flit_wdata(tst_en ? tst_wdata : kem_fwdata), .flit_rdata(e_rdata), .flit_rd_done(e_rdone),
        .busy(e_busy), .done(e_done), .fault(e_fault), .wiped(e_wiped),
        .ss_out(e_ss), .ek_sha3_out(e_ek_sha3), .ct_sha3_out(e_ct_sha3)
    );
    assign kem_frdata     = tst_en ? '0 : e_rdata;
    assign kem_flit_rdone = !tst_en && e_rdone;
    assign kem_busy       = !tst_en && e_busy;
    assign kem_done       = !tst_en && e_done;
    assign kem_fault      = !tst_en && e_fault;
    assign kem_wiped      = !tst_en && e_wiped;
    assign kem_ss         = tst_en ? '0 : e_ss;
    assign kem_ek_sha3    = tst_en ? '0 : e_ek_sha3;
    assign kem_ct_sha3    = tst_en ? '0 : e_ct_sha3;
    assign tst_busy       = tst_en && e_busy;
    assign tst_done       = tst_en && e_done;
    assign tst_fault      = tst_en && e_fault;
    assign tst_wiped      = tst_en && e_wiped;
    assign tst_rd_done    = tst_en && e_rdone;
    assign tst_rdata      = tst_en ? e_rdata : '0;
    assign tst_ss         = tst_en ? e_ss : '0;
    assign tst_ek_sha3    = tst_en ? e_ek_sha3 : '0;
    assign tst_ct_sha3    = tst_en ? e_ct_sha3 : '0;

    // X25519 & HMAC-SHA256 engines
    logic         x_start, x_busy, x_done;
    logic [255:0] x_k, x_u, x_r;
    lka_x25519 #(.DIGIT(DIGIT)) u_x25519 (
        .clk(clk), .rst_n(rst_n), .clear(clear || state == M_FAIL),
        .start(x_start), .scalar(x_k), .u(x_u),
        .busy(x_busy), .done(x_done), .result(x_r)
    );

    logic         h_start, h_busy, h_done;
    logic [255:0] h_key, h_word, h_mac;
    logic [3:0]   h_nwords, h_widx;
    lka_hmac u_hmac (
        .clk(clk), .rst_n(rst_n), .clear(clear || state == M_FAIL),
        .start(h_start), .key(h_key), .nwords(h_nwords),
        .word_index(h_widx), .word(h_word),
        .busy(h_busy), .done(h_done), .mac(h_mac)
    );

    // Working registers
    logic [5:0]   flit_cnt;
    logic         tx_flit_rdy_q, x_done_seen, kem_done_seen, hello_ready_q;
    logic [255:0] e_own_q, E_own_q, n_own_q, hdr_peer_q, n_peer_q, E_peer_q;
    logic [255:0] ek_dig_q, ct_dig_q, k_kem_q, zee_q, zes_q, zse_q, ht_q;
    logic [255:0] prk_q, kc_q, conf_out_q, conf_in_q, f2r_q, r2f_q;
    logic [2:0]   dstep, kstep;
    logic         x_job, conf_sent, conf_seen, kem_fault_latched;
    logic         peer_seen_q;   // peer HELLO latched once (peer may drop HELLO before we reach M_HELLO_DH)
    wire          pre_dh_state = (state == M_EPH_INIT || state == M_KEM_TX0 || state == M_KEM_RX ||
                                  state == M_KEM_RUN2 || state == M_KEM_TX1 || state == M_HELLO_DH);

    assign own_hello_valid = hello_ready_q && !fault;
    assign own_hdr_out     = own_hello_valid ? own_hdr : '0;
    assign own_nonce_out   = own_hello_valid ? n_own_q : '0;
    assign own_eph_pk_out  = own_hello_valid ? E_own_q : '0;

    wire [255:0] hdr_F = role_is_f ? own_hdr : hdr_peer_q;
    wire [255:0] n_F   = role_is_f ? n_own_q : n_peer_q;
    wire [255:0] E_F   = role_is_f ? E_own_q : E_peer_q;
    wire [255:0] hdr_R = role_is_f ? hdr_peer_q : own_hdr;
    wire [255:0] n_R   = role_is_f ? n_peer_q : n_own_q;
    wire [255:0] E_R   = role_is_f ? E_peer_q : E_own_q;
    wire [255:0] S_F   = role_is_f ? static_pk : peer_pk;
    wire [255:0] S_R   = role_is_f ? peer_pk   : static_pk;

    always_comb begin
        if (state == M_EPH_INIT) begin x_k = e_own_q; x_u = 256'd9; end
        else case (dstep)
            3'd0:    begin x_k = e_own_q;   x_u = E_peer_q; end
            3'd1:    begin x_k = e_own_q;   x_u = peer_pk;  end
            default: begin x_k = static_sk; x_u = E_peer_q; end
        endcase
    end

    // Canonical 11-word H_T (symmetric on 'F' and 'R'!) + SP 800-56C Rev. 2 Extract/Expand
    always_comb begin
        h_key = '0; h_nwords = 4'd2; h_word = '0;
        if (state == M_THASH) begin
            h_key = 256'd0; h_nwords = 4'd11;
            case (h_widx)
                4'd0:  h_word = {176'h4c4b41322d455048207472616e736372697074207632, 80'd0}; // "LKA2-EPH transcript v2"
                4'd1:  h_word = hdr_F;    4'd2:  h_word = n_F;      4'd3: h_word = E_F;
                4'd4:  h_word = hdr_R;    4'd5:  h_word = n_R;      4'd6: h_word = E_R;
                4'd7:  h_word = S_F;      4'd8:  h_word = S_R;
                4'd9:  h_word = ek_dig_q;
                default: h_word = ct_dig_q;
            endcase
        end else begin
            case (kstep)
                3'd0: begin
                    h_key = psk; h_nwords = 4'd6;
                    case (h_widx)
                        4'd0:  h_word = {152'h4c4b41322d4550482065787472616374207632, 104'd0}; // "LKA2-EPH extract v2"
                        4'd1:  h_word = zee_q;
                        4'd2:  h_word = k_kem_q;
                        4'd3:  h_word = zes_q;
                        4'd4:  h_word = zse_q;
                        default: h_word = ht_q;
                    endcase
                end
                3'd1: begin h_key = prk_q; h_nwords = 4'd2; h_word = (h_widx == 4'd0) ? {32'd1, 64'h4c4b413220463252, 160'd0} : ht_q; end
                3'd2: begin h_key = prk_q; h_nwords = 4'd2; h_word = (h_widx == 4'd0) ? {32'd1, 64'h4c4b413220523246, 160'd0} : ht_q; end
                3'd3: begin h_key = prk_q; h_nwords = 4'd2; h_word = (h_widx == 4'd0) ? {32'd1, 96'h4c4b413220636f6e6669726d, 128'd0} : ht_q; end
                3'd4: begin h_key = kc_q;  h_nwords = 4'd2; h_word = (h_widx == 4'd0) ? {112'h4c4b413220636f6e6669726d2046, 144'd0} : ht_q; end
                default: begin h_key = kc_q; h_nwords = 4'd2; h_word = (h_widx == 4'd0) ? {112'h4c4b413220636f6e6669726d2052, 144'd0} : ht_q; end
            endcase
        end
    end

    wire state_legal = (state == M_IDLE || state == M_EPH_INIT || state == M_KEM_TX0 || state == M_KEM_RX ||
                        state == M_KEM_RUN2 || state == M_KEM_TX1 || state == M_HELLO_DH || state == M_THASH ||
                        state == M_KDF || state == M_CONF || state == M_LINKED || state == M_FAIL);
    wire conf_match1 = (conf_rx_flit == conf_in_q) && (conf_in_q != '0);
    (* keep = "true" *) wire conf_match2 = ((~conf_rx_flit) == (~conf_in_q)) && ((~conf_in_q) != '1);
    wire eng_busy_bad = (state == M_LINKED) && (kem_busy || x_busy || h_busy);
    wire any_kem_fault = kem_fault || kem_fault_latched;

    (* keep = "true" *) wire lc0 = rst_n && !clear && (state == M_LINKED) && (tok_kem == TOK_KEM) && kem_wiped && !fault_q && !any_kem_fault && !eng_busy_bad;
    (* keep = "true" *) wire lc1 = rst_n && !clear && (state == M_LINKED) && (tok_kdf == TOK_KDF) && (f2r_q != '0) && !fault_q && !any_kem_fault;
    (* keep = "true" *) wire lc2 = rst_n && !clear && (state == M_LINKED) && (tok_conf == TOK_CONF) && (r2f_q != '0) && !fault_q && !eng_busy_bad;
    (* keep = "true" *) wire lc3 = rst_n && !clear && (state == M_LINKED) && (tok_kem == TOK_KEM) && (tok_kdf == TOK_KDF) && (tok_conf == TOK_CONF) && !any_kem_fault;
    (* keep = "true" *) wire lcn0 = !(rst_n && !clear && ((~state) == (~M_LINKED)) && ((~tok_kem) == (~TOK_KEM)) && kem_wiped && !fault_q && !any_kem_fault && !eng_busy_bad);
    (* keep = "true" *) wire lcn1 = !(rst_n && !clear && ((~state) == (~M_LINKED)) && ((~tok_kdf) == (~TOK_KDF)) && (f2r_q != '0) && !fault_q && !any_kem_fault);
    (* keep = "true" *) wire lcn2 = !(rst_n && !clear && ((~state) == (~M_LINKED)) && ((~tok_conf) == (~TOK_CONF)) && (r2f_q != '0) && !fault_q && !eng_busy_bad);
    (* keep = "true" *) wire lcn3 = !(rst_n && !clear && ((~state) == (~M_LINKED)) && ((~tok_kem) == (~TOK_KEM)) && ((~tok_kdf) == (~TOK_KDF)) && ((~tok_conf) == (~TOK_CONF)) && !any_kem_fault);

    assign fault          = rst_n && !clear && (fault_q || state == M_FAIL || !state_legal || any_kem_fault || eng_busy_bad);
    assign linked         = !fault && lc0 && lc1 && lc2 && lc3;
    assign linked_token   = fault ? 8'h00 : {2'b00, lc3, lc2, lc1, lc0, 2'b00};
    assign linked_token_n = fault ? 8'hFF : {2'b11, lcn3, lcn2, lcn1, lcn0, 2'b11};
    assign busy           = (state != M_IDLE && state != M_LINKED && state != M_FAIL);
    assign master_f2r     = linked ? f2r_q : '0;
    assign master_r2f     = linked ? r2f_q : '0;

    assign kem_tx_valid = ((state == M_KEM_TX0) || (state == M_KEM_TX1)) && tx_flit_rdy_q && !kem_busy && !fault;
    assign kem_tx_flit  = kem_tx_valid ? kem_frdata : '0;
    assign kem_tx_last  = kem_tx_valid && (flit_cnt == 6'(KEM_FLITS - 1));
    // not while the last flit's write is still pending (kem_flit_we is registered, and the engine ignores a write
    // while it is busy with the previous one): a flit offered in the clock after a take (a link that buffers
    // flits can do that) would otherwise be taken and lost.
`ifdef ERGO_MUTANT_RX_READY
    assign kem_rx_ready = (state == M_KEM_RX) && !kem_busy && !fault;   // SIMULATION ONLY: this form loses a flit (a negative control)
`else
    assign kem_rx_ready = (state == M_KEM_RX) && !kem_busy && !kem_flit_we && !fault;
`endif

    assign conf_tx_valid = (state == M_CONF) && !conf_sent && !fault;
    assign conf_tx_flit  = conf_tx_valid ? conf_out_q : '0;
    assign conf_rx_ready = (state == M_CONF) && !conf_seen && !fault;

`ifdef LKA_TEST
    // SIMULATION ONLY: the engine's own registers, read through the hierarchy (zero once it is wiped)
    wire eng_residue = u_mlkem.dp_residue || !e_wiped;
`endif
    assign working_residue = (|{d_seed_q, z_seed_q, e_own_q, E_own_q, n_own_q, hdr_peer_q, n_peer_q, E_peer_q,
                                ek_dig_q, ct_dig_q, k_kem_q, zee_q, zes_q, zse_q, ht_q,
                                prk_q, kc_q, conf_out_q, conf_in_q, kem_fwdata}) || !kem_wiped
`ifdef LKA_TEST
                             || eng_residue
`endif
                             ;

    // WATCHDOG on the port's own work. Every wait of the FSM is either on this die (its
    // ML-KEM engine, X25519, HMAC, a flit read from the engine, the engine's wipe) or on the peer (its HELLO, KEM
    // flits, CONFIRM, the lane's ready). Peer waits stay unbounded (a neighbour may bind much later; the die shows
    // `busy`). A local wait that lasts 2^20 clocks in one state (the longest legitimate one, three X25519 in
    // M_HELLO_DH, is far below it) is a fault: an engine that stalls can't hold the port busy without a flag.
    wire wd_local = (state == M_EPH_INIT) || (state == M_KEM_RUN2) || (state == M_THASH) || (state == M_KDF) ||
                    ((state == M_KEM_TX0 || state == M_KEM_TX1) && !tx_flit_rdy_q) ||
                    (state == M_KEM_RX && (kem_busy || kem_flit_we)) ||
                    (state == M_HELLO_DH && (x_job || dstep != 3'd0 || peer_seen_q)) ||
                    (state == M_CONF && conf_sent && conf_seen && !kem_wiped);
    logic [19:0] wd_q;
    logic [7:0]  wd_state_q;
    always_ff @(posedge clk) begin
        wd_state_q <= state;
        if (!rst_n || clear || !wd_local || state != wd_state_q) wd_q <= '0;
        else if (!(&wd_q)) wd_q <= wd_q + 20'd1;
    end

    always_ff @(posedge clk) begin
        kem_start <= 1'b0; kem_flit_we <= 1'b0; kem_flit_re <= 1'b0; kem_clear <= 1'b0;
        x_start   <= 1'b0; h_start     <= 1'b0;

        if (!rst_n || clear) begin
            state <= M_IDLE; fault_q <= 1'b0; kem_fault_latched <= 1'b0;
            tok_kem <= 8'h00; tok_kdf <= 8'h00; tok_conf <= 8'h00;
            flit_cnt <= '0; kem_faddr <= '0; kem_fwdata <= '0; kem_op <= '0;
            tx_flit_rdy_q <= 1'b0; tx_rd_req_q <= 1'b0; x_done_seen <= 1'b0; kem_done_seen <= 1'b0; hello_ready_q <= 1'b0;
            d_seed_q <= '0; z_seed_q <= '0;
            e_own_q <= '0; E_own_q <= '0; n_own_q <= '0; hdr_peer_q <= '0; n_peer_q <= '0; E_peer_q <= '0;
            ek_dig_q <= '0; ct_dig_q <= '0; k_kem_q <= '0; zee_q <= '0; zes_q <= '0; zse_q <= '0; ht_q <= '0;
            prk_q <= '0; kc_q <= '0; conf_out_q <= '0; conf_in_q <= '0; f2r_q <= '0; r2f_q <= '0;
            dstep <= '0; kstep <= '0; x_job <= 1'b0; conf_sent <= 1'b0; conf_seen <= 1'b0; peer_seen_q <= 1'b0;
        end else if (fault) begin
            peer_seen_q <= 1'b0;
            if (kem_fault) kem_fault_latched <= 1'b1;
            state <= M_FAIL; fault_q <= 1'b1; hello_ready_q <= 1'b0;
            tok_kem <= 8'h00; tok_kdf <= 8'h00; tok_conf <= 8'h00;
            d_seed_q <= '0; z_seed_q <= '0;
            e_own_q <= '0; E_own_q <= '0; n_own_q <= '0; hdr_peer_q <= '0; n_peer_q <= '0; E_peer_q <= '0;
            ek_dig_q <= '0; ct_dig_q <= '0; k_kem_q <= '0; zee_q <= '0; zes_q <= '0; zse_q <= '0; ht_q <= '0;
            prk_q <= '0; kc_q <= '0; conf_out_q <= '0; conf_in_q <= '0; f2r_q <= '0; r2f_q <= '0;
            kem_fwdata <= '0;
        end else begin
            // Latch the peer HELLO exactly once, in any active pre-DH state (checked later in M_HELLO_DH)
            if (!peer_seen_q && peer_hello_valid && pre_dh_state) begin
                hdr_peer_q <= peer_hdr; n_peer_q <= peer_nonce; E_peer_q <= peer_eph_pk;
                peer_seen_q <= 1'b1;
            end
            case (state)
                M_IDLE: if (start && kem_wiped) begin
                    if (own_nonce == '0 || own_eph_x25519 == '0 || kem_seed_0 == '0 || kem_seed_1 == '0 ||
                        own_nonce == own_eph_x25519 || kem_seed_0 == kem_seed_1 || otp_min_version > 8'd2) begin
                        state <= M_FAIL; fault_q <= 1'b1;
                    end else begin
                        n_own_q  <= own_nonce;
                        e_own_q  <= own_eph_x25519;
                        d_seed_q <= kem_seed_0;
                        z_seed_q <= kem_seed_1;
                        tok_kem <= 8'h00; tok_kdf <= 8'h00; tok_conf <= 8'h00;
                        f2r_q <= '0; r2f_q <= '0; hello_ready_q <= 1'b0; peer_seen_q <= 1'b0;
                        x_start <= 1'b1; x_done_seen <= 1'b0;
                        if (role_is_f) begin
                            kem_op <= 2'd0; // OP_KEYGEN
                            kem_start <= 1'b1;
                            kem_done_seen <= 1'b0;
                        end else begin
                            kem_done_seen <= 1'b1;
                        end
                        state <= M_EPH_INIT;
                    end
                end

                M_EPH_INIT: begin
                    if (x_done) begin
                        if (x_r == '0) begin state <= M_FAIL; fault_q <= 1'b1; end
                        else begin E_own_q <= x_r; x_done_seen <= 1'b1; hello_ready_q <= 1'b1; end
                    end
                    if (role_is_f && kem_done) begin
                        ek_dig_q <= kem_ek_sha3;
                        d_seed_q <= '0; z_seed_q <= '0;
                        kem_done_seen <= 1'b1;
                    end
                    if ((x_done_seen || (x_done && x_r != '0)) && (kem_done_seen || kem_done)) begin
                        flit_cnt <= 6'd0; kem_faddr <= 6'd0; tx_flit_rdy_q <= 1'b0;
                        state <= role_is_f ? M_KEM_TX0 : M_KEM_RX;
                    end
                end

                // 'F' transmits 49-flit ek_eph read directly from ergo_mlkem1024_seq io_buf
                M_KEM_TX0: begin
                    if (!tx_flit_rdy_q) begin
                        if (!tx_rd_req_q && !kem_busy) begin
                            kem_flit_re <= 1'b1;
                            tx_rd_req_q <= 1'b1;
                        end else if (kem_flit_rdone) begin
                            tx_flit_rdy_q <= 1'b1;
                            tx_rd_req_q <= 1'b0;
                        end
                    end else if (kem_tx_valid && kem_tx_ready) begin
                        tx_flit_rdy_q <= 1'b0; tx_rd_req_q <= 1'b0;
                        if (flit_cnt == 6'(KEM_FLITS - 1)) begin
                            flit_cnt <= 6'd0; kem_faddr <= 6'd0;
                            state <= M_KEM_RX;
                        end else begin
                            flit_cnt <= flit_cnt + 6'd1;
                            kem_faddr <= flit_cnt + 6'd1;
                        end
                    end
                end

                // 'R' receives 49-flit ek_eph; 'F' receives 49-flit ct_eph
                M_KEM_RX: begin
                    if (kem_rx_valid && kem_rx_ready) begin
                        if (kem_rx_last != (flit_cnt == 6'(KEM_FLITS - 1))) begin
                            state <= M_FAIL; fault_q <= 1'b1;
                        end else begin
                            kem_flit_we <= 1'b1;
                            kem_faddr   <= flit_cnt;
                            kem_fwdata  <= kem_rx_flit;
                            if (flit_cnt == 6'(KEM_FLITS - 1)) begin
                                state <= M_KEM_RUN2;
                                kem_done_seen <= 1'b0;
                            end else flit_cnt <= flit_cnt + 6'd1;
                        end
                    end
                end

                // Wait for last flit write to finish, then launch OP_ENCAPS (on 'R') or OP_DECAPS (on 'F')!
                M_KEM_RUN2: begin
                    if (!kem_done_seen && !kem_busy && !kem_flit_we) begin
                        kem_op <= role_is_f ? 2'd2 : 2'd1;
                        kem_start <= 1'b1;
                        kem_done_seen <= 1'b1;
                    end else if (kem_done_seen && kem_done) begin
                        if (kem_ss == '0) begin state <= M_FAIL; fault_q <= 1'b1; end
                        else begin
                            k_kem_q  <= kem_ss;
                            ct_dig_q <= kem_ct_sha3;
                            kem_fwdata <= '0;   // the last received ek / ct flit (latched by the engine long ago)
                            if (!role_is_f) ek_dig_q <= kem_ek_sha3;
                            d_seed_q <= '0; z_seed_q <= '0;
                            tok_kem  <= TOK_KEM;
                            if (role_is_f) begin
                                kem_clear <= 1'b1; // 'F' is completely done with KEM -> trigger the full SRAM wipe
                                state <= M_HELLO_DH;
                                x_job <= 1'b0; dstep <= 3'd0;
                            end else begin
                                flit_cnt <= 6'd0; kem_faddr <= 6'd0; tx_flit_rdy_q <= 1'b0;
                                state <= M_KEM_TX1;
                            end
                        end
                    end
                end

                // 'R' transmits 49-flit ct_eph read directly from ergo_mlkem1024_seq io_buf, then wipes KEM!
                M_KEM_TX1: begin
                    if (!tx_flit_rdy_q) begin
                        if (!tx_rd_req_q && !kem_busy) begin
                            kem_flit_re <= 1'b1;
                            tx_rd_req_q <= 1'b1;
                        end else if (kem_flit_rdone) begin
                            tx_flit_rdy_q <= 1'b1;
                            tx_rd_req_q <= 1'b0;
                        end
                    end else if (kem_tx_valid && kem_tx_ready) begin
                        tx_flit_rdy_q <= 1'b0; tx_rd_req_q <= 1'b0;
                        if (flit_cnt == 6'(KEM_FLITS - 1)) begin
                            kem_clear <= 1'b1;
                            x_job <= 1'b0; dstep <= 3'd0;
                            state <= M_HELLO_DH;
                        end else begin
                            flit_cnt <= flit_cnt + 6'd1;
                            kem_faddr <= flit_cnt + 6'd1;
                        end
                    end
                end

                // Check peer HELLO (including downgrade floor!) & run 3 X25519 shared secrets while KEM SRAM wipes in parallel!
                M_HELLO_DH: begin
                    if (dstep == 3'd0 && !x_job) begin
                        if (peer_seen_q) begin
                            logic [7:0] peer_ver;
                            peer_ver = hdr_peer_q[223:216];
                            if (hdr_peer_q[255:224] != 32'h4C4B4145 || peer_ver < otp_min_version ||
                                hdr_peer_q != exp_hdr || n_peer_q == '0 || E_peer_q == '0) begin
                                state <= M_FAIL; fault_q <= 1'b1;
                            end else begin
                                x_start <= 1'b1; x_job <= 1'b1;
                            end
                        end
                    end else if (!x_job) begin
                        x_start <= 1'b1; x_job <= 1'b1;
                    end else if (x_done) begin
                        x_job <= 1'b0;
                        if (x_r == '0) begin state <= M_FAIL; fault_q <= 1'b1; end
                        else begin
                            case (dstep)
                                3'd0: zee_q <= x_r;
                                3'd1: begin
                                    if (role_is_f) zes_q <= x_r; else zse_q <= x_r;
                                    e_own_q <= '0;
                                end
                                default: if (role_is_f) zse_q <= x_r; else zes_q <= x_r;
                            endcase
                            if (dstep == 3'd2) begin
                                h_start <= 1'b1;
                                state <= M_THASH;
                            end else dstep <= dstep + 3'd1;
                        end
                    end
                end

                M_THASH: if (h_done) begin
                    ht_q <= h_mac;
                    hello_ready_q <= 1'b0;
                    n_own_q <= '0; E_own_q <= '0; hdr_peer_q <= '0; n_peer_q <= '0; E_peer_q <= '0;
                    ek_dig_q <= '0; ct_dig_q <= '0;
                    kstep <= 3'd0; h_start <= 1'b1;
                    state <= M_KDF;
                end

                M_KDF: if (h_done) begin
                    if (h_mac == '0) begin state <= M_FAIL; fault_q <= 1'b1; end
                    else begin
                        case (kstep)
                            3'd0: begin
                                prk_q <= h_mac;
                                zee_q <= '0; k_kem_q <= '0; zes_q <= '0; zse_q <= '0;
                            end
                            3'd1: f2r_q <= h_mac;
                            3'd2: r2f_q <= h_mac;
                            3'd3: begin kc_q <= h_mac; prk_q <= '0; end
                            3'd4: if (role_is_f) conf_out_q <= h_mac; else conf_in_q <= h_mac;
                            default: begin
                                if (role_is_f) conf_in_q <= h_mac; else conf_out_q <= h_mac;
                                kc_q <= '0; ht_q <= '0;
                            end
                        endcase
                        if (kstep == 3'd5) begin
                            tok_kdf <= TOK_KDF;
                            conf_sent <= 1'b0; conf_seen <= 1'b0;
                            state <= M_CONF;
                        end else begin
                            kstep <= kstep + 3'd1;
                            h_start <= 1'b1;
                        end
                    end
                end

                M_CONF: begin
                    if (conf_tx_valid && conf_tx_ready) conf_sent <= 1'b1;
                    if (conf_rx_valid && conf_rx_ready) begin
                        conf_seen <= 1'b1;
                        if (conf_match1 && conf_match2) tok_conf <= TOK_CONF;
                        else begin state <= M_FAIL; fault_q <= 1'b1; end
                    end
                    // Transition to M_LINKED only after bilateral CONFIRM AND full KEM SRAM zero-sweep finish!
                    if ((conf_sent || (conf_tx_valid && conf_tx_ready)) &&
                        (conf_seen || (conf_rx_valid && conf_rx_ready && conf_match1 && conf_match2)) &&
                        kem_wiped) begin
                        conf_out_q <= '0; conf_in_q <= '0;
                        state <= M_LINKED;
                    end
                end

                M_LINKED: ;
                default: begin state <= M_FAIL; fault_q <= 1'b1; end
            endcase
            if (&wd_q) begin state <= M_FAIL; fault_q <= 1'b1; end   // watchdog (above)
        end
    end
endmodule
