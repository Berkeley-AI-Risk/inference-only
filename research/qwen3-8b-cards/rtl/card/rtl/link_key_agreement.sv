// internal review. LKA1: per-handshake key agreement for one die's two ring links.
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
    output logic [1:0][255:0] tx_master, rx_master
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

    typedef enum logic [3:0] {M_IDLE, M_SEED, M_DRAW, M_EPH, M_HELLO, M_DH, M_KDF, M_CONF, M_LINKED, M_FAIL} main_t;
    main_t state;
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
    assign fault = state == M_FAIL;
    assign busy = state != M_IDLE && state != M_LINKED && state != M_FAIL;
    assign linked = state == M_LINKED;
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
        conf_sent <= 0; conf_seen <= 0; port <= 0; draw <= 0; dstep <= 0; kstep <= 0; job <= 0;

    always_ff @(posedge clk) begin
        x_start <= 0; h_start <= 0;
        if (!live) begin
            state <= M_IDLE; `LKA_WIPE(1)
        end else if (state == M_FAIL) begin
            `LKA_WIPE(1)
        end else if ((|bad_flit) || dh_zero || (busy && ent_fault)) begin
            state <= M_FAIL; `LKA_WIPE(1)
        end else begin
            // Receive HELLO flits (any time during the hello phase) and CONFIRM flits.
            for (int q = 0; q < 2; q++) if (rx_take[1-q]) begin
                if (state == M_CONF) conf_seen[q] <= 1;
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
                        else if (job && ent_done) begin job <= 0; draw <= 0; state <= M_DRAW; end
                M_DRAW: if (!job && ent_ready) job <= 1;
                        else if (job && ent_done) begin
                            job <= 0;
                            case (draw)
                                2'd0: n_own[0] <= ent_word; 2'd1: e_own[0] <= ent_word;
                                2'd2: n_own[1] <= ent_word; default: e_own[1] <= ent_word;
                            endcase
                            if (draw == 2'd3) begin port <= 0; state <= M_EPH; end
                            draw <= draw + 1'b1;
                        end
                M_EPH: if (!job) begin x_start <= 1; job <= 1; end
                       else if (x_done) begin
                           E_own[p] <= x_r; job <= 0;
                           if (p) state <= M_HELLO; port <= port + 1'b1;
                       end
                M_HELLO: if (tx_cnt[0] == 2'd3 && tx_cnt[1] == 2'd3 && rx_cnt[0] == 2'd3 && rx_cnt[1] == 2'd3) begin
                    port <= 0; dstep <= 0; state <= M_DH;
                end
                M_DH: if (!job) begin x_start <= 1; job <= 1; end
                      else if (x_done) begin
                          job <= 0;
                          case (dstep)
                              2'd0: zee <= x_r;
                              2'd1: begin z1 <= x_r; e_own[p] <= '0; end   // the last use of this ephemeral
                              default: z2 <= x_r;
                          endcase
                          if (dstep == 2'd2) begin kstep <= 0; state <= M_KDF; end
                          dstep <= dstep + 1'b1;
                      end
                M_KDF: if (!job) begin h_start <= 1; job <= 1; end
                       else if (h_done) begin
                           job <= 0;
                           case (kstep)
                               3'd0: begin prk <= h_mac; zee <= '0; z1 <= '0; z2 <= '0; end
                               3'd1: f2r[p] <= h_mac;
                               3'd2: r2f[p] <= h_mac;
                               3'd3: begin kc <= h_mac; prk <= '0; end
                               3'd4: if (p) conf_in[p] <= h_mac; else conf_out[p] <= h_mac;
                               default: begin if (p) conf_out[p] <= h_mac; else conf_in[p] <= h_mac; kc <= '0; end
                           endcase
                           kstep <= kstep + 1'b1;
                           if (kstep == 3'd5) begin
                               if (p) state <= M_CONF; else begin port <= 1; dstep <= 0; state <= M_DH; end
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
