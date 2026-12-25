// link_share_bind: binds every share of a die-link all-gather to its origin, end to end.
//
// WHY. The all-gather's frames are sealed per hop. A die relays the other dies' half-shares under its own link
// keys, with the origin as a field it fills in, so a party holding ONE die's link keys could replace every
// half-share that die relays. This unit makes every user of a share check it against a commitment made by the
// share's origin, before the collective's result is shown to anything.
//
// HOW. For each collective each die (origin o) hashes its own share (link_bind_hash.sv; sim/link_bind_model.py):
//     leaf(o, l) = H(LEAF;  header(LEAF, l, o), the `half` words of half l, zero fill)       l = 0, 1
//     root(o)    = H(ROOT;  header(ROOT, 0, o), chain, leaf(o, 0), leaf(o, 1))
// header(kind, lane, origin) = {"LINK-SHARE-BIND1", 32'b0, kind, lane, origin, words, stage, layer,
//                               position[15:0], generation[31:0]}  (256 bits; the same fields as the frame's
// descriptor and key derivation, so a root is bound to one (generation, position, layer, stage, words, origin)).
// `chain` is the die's transcript (below). The origin sends root(o) as ONE EXTRA WORD IN BOTH RING DIRECTIONS
// (the commit unit: one more hardened gather_rank endpoint with one word per lane, loaded with the same word on
// both lanes). After the seven phases every die holds two copies of every origin's root: one came round the ring
// one way, one the other way. With ONE compromised die on the ring, at most one of the two paths between an origin
// and a user passes through it. This unit then recomputes root(o) for every origin o (its own included) from the
// words it actually holds in scratch and requires
//     copy from lane 0 == copy from lane 1 == recomputed root(o)                               for o = 0..7.
// Any difference is a fault (sticky; the sequencer revokes the die) and v_done is never raised, so the sequencer
// never shows the collective's result. A relayed half-share that was replaced therefore needs a second preimage
// of the sponge (the honest path's copy is the true root); a replaced commitment disagrees with its other copy.
// What this does NOT stop: a die that lies about its OWN share (it commits to the lie, in both directions, and
// every die accepts it; the commitment only forces it to tell every die the same lie, and to choose it before it
// has seen any other die's share of that collective when the sequencer sends commitments first); denial of
// service; two compromised dies that sit on both paths.
//
// TRANSCRIPT (the digest every die compares). chain starts at zero when the link masters are made and then
//     chain <- H(TOKEN; chain, token)            when the first collective of a new position is requested, once
//                                                 for each token id the die's datapath took for that position
//                                                 (tok_valid / tok_data / tok_last, a queue of TOKQ; tok_last
//                                                 marks the position's last token; the oldest first)
//     chain <- H(CHAIN; root(0), .., root(7))    after every verified collective
// Every root contains the chain of the die that made it, and every die checks every root with its own chain. So
// two dies whose histories differ in any token, any share of any earlier collective, or the order of collectives
// fail each other's check at the next collective: a board cannot give two dies different tokens, and a check
// that an upset skipped on one die shows at the next collective on the others.
//
// TIMING. Words reach each leaf sponge at most one per clock; a block is four words and costs four clocks
// (RPC = 3), so the sponges never stall. A packer offers a block to its sponge in the clock after the block's
// fourth word (link_bind_hash.sv), so every leaf and transcript digest is one clock later than the words. Own share: hashed while the sequencer loads it (no added clock until the
// last word; then at most 3 fill words, 4 clocks for the last leaf block and 4 for the root). Verification:
// 4 * ceil((half + 1) / 4) clocks per origin, eight origins, plus about 16 clocks.
//
// PORTS
//   chain_clear      the link masters are gone (the sequencer's !linked): transcript to zero, fault cleared
//   tok_clear        the datapath's wipe: pending token writes dropped (the datapath drops its own the same way)
//   run              low: the collective in flight is dropped (the die is not enabled)
//   tok_valid, tok_data, tok_last   a token id the die's datapath uses for its next position, in the clock it reads
//                    it (the die top taps the token sequencer's embedding lookup, so what is bound is what is
//                    used, whatever the board wrote and when); tok_last: the position's last token (always high
//                    with one user). A position's tokens must all be given before its first col_start.
//   col_start        one clock, ctx_* and my_rank valid: a new collective. col_newpos: it is the first of a new
//                    position: the queued tokens up to and including the first tok_last are consumed (the queue
//                    running empty before a tok_last: fault). TOKQ must hold two positions' tokens.
//   own_valid, own_lane, own_word   this die's share while it is loaded: `ctx_half` words of lane 0, then
//                    `ctx_half` of lane 1, in index order (a word past the count as the zero that is loaded)
//   commit_valid, commit_word       root(my_rank), to be loaded into both lanes of the commit unit
//   v_start          one clock, after the seven phases: start the verification. The unit then drives v_rd, v_origin,
//                    v_idx; RD_LAT clocks after each v_rd the sequencer must present v_word_a (lane 0, word v_idx
//                    of that origin), v_word_b (lane 1, the word `half` further on, zero past the count) and the
//                    commit unit's two words of that origin (v_commit_a, v_commit_b)
//   v_done, v_tok    every origin verified and the transcript updated: v_done high with v_tok == 8'hA5 until the
//                    next col_start. The sequencer must require both.
//   fault            sticky until chain_clear: a root or copy mismatch, no token, token queue overflow, a sponge
//                    protocol error
//   chain            the transcript (observation; not a secret)
module link_share_bind import link_bind_pkg::*; #(
    parameter int RANK_BITS = 3,
    parameter int RPC = 3,
    parameter int RD_LAT = 2,
    parameter int TOKQ = 4
)(
    input  logic clk, rst_n,
    input  logic chain_clear, tok_clear, run,
    input  logic tok_valid, input logic [31:0] tok_data, input logic tok_last,
    input  logic col_start, col_newpos,
    input  logic [RANK_BITS-1:0] my_rank,
    input  logic [31:0] ctx_generation, input logic [15:0] ctx_position,
    input  logic [7:0] ctx_layer, ctx_stage, ctx_words, input logic [6:0] ctx_half,
    input  logic own_valid, own_lane, input logic [255:0] own_word,
    output logic commit_valid, output logic [255:0] commit_word,
    input  logic v_start,
    output logic v_rd, output logic [RANK_BITS-1:0] v_origin, output logic [6:0] v_idx,
    input  logic [255:0] v_word_a, v_word_b, v_commit_a, v_commit_b,
    output logic v_done, output logic [7:0] v_tok,
    output logic fault,
    output logic [255:0] chain
);
    localparam int NR = 1 << RANK_BITS;
    if (RANK_BITS != 3) begin: bad_ranks $fatal(1, "link_share_bind: eight ranks (the chain block holds eight roots)"); end
    if (RD_LAT < 1 || RD_LAT > 4) begin: bad_lat $fatal(1, "link_share_bind: RD_LAT 1..4"); end
    if (TOKQ < 2 || (TOKQ & (TOKQ - 1)) != 0) begin: bad_tokq $fatal(1, "link_share_bind: TOKQ a power of two >= 2"); end
    localparam logic [7:0] K_LEAF = 8'd1, K_ROOT = 8'd2, K_CHAIN = 8'd3, K_TOKEN = 8'd5;
    localparam logic [127:0] MAGIC = 128'h4c494e4b2d53484152452d42494e4431;   // "LINK-SHARE-BIND1"
    localparam logic [7:0] DONE_TOKEN = 8'hA5;

    // ---- context of the collective ----
    logic [31:0] gen_q; logic [15:0] pos_q; logic [7:0] layer_q, stage_q, words_q; logic [6:0] half_q;
    logic [RANK_BITS-1:0] rank_q;
    function automatic logic [255:0] header(input logic [7:0] kind, input logic lane, input logic [RANK_BITS-1:0] origin);
        header = {MAGIC, 32'd0, kind, 7'd0, lane, 8'(origin), words_q, stage_q, layer_q, pos_q, gen_q};
    endfunction
    // fill words after header + half words, to a multiple of four
    wire [1:0] n_mod = 2'(half_q[1:0] + 2'd1);               // (half + 1) mod 4
    wire [1:0] n_fill = 2'(2'd0 - n_mod);                    // 0..3

    logic bad;                                               // sticky
    assign fault = bad;
    logic [255:0] chain_q;
    assign chain = chain_q;

    // ---- token queue ----
    localparam int TQB = $clog2(TOKQ);
    logic [32:0] tq [0:TOKQ-1];                              // {last, id}
    logic [TQB:0] tq_n;
    logic [TQB-1:0] tq_rd, tq_wr;
    logic tq_pop;                                            // the token fold takes the head
    wire tq_empty = tq_n == '0;
    wire tq_full = tq_n == (TQB + 1)'(TOKQ);

    // ---- sponges: A and B (the two halves' leaves), R (roots), C (transcript) ----
    logic a_wv, a_wl, b_wv, b_wl, c_wv, c_wl;
    logic [255:0] a_wd, b_wd, c_wd;
    logic a_bv, a_br, a_bl, b_bv, b_br, b_bl, c_bv, c_br, c_bl, a_ovf, b_ovf, c_ovf;
    logic [3:0][255:0] a_bd, b_bd, c_bd;
    logic a_done, b_done, r_done, c_done, r_ready, r_bv;
    logic [255:0] a_dig, b_dig, r_dig, c_dig;
    logic [3:0][255:0] r_bd;
    logic [7:0] c_kind, a_bk, b_bk, c_bk;
    logic sp_clear;                                          // a new collective or a drop: leaves and root restart
    /* verilator lint_off PINCONNECTEMPTY */
    // (each packer registers its finished block, last flag and kind: the sponges A, B and C start from flops)
    link_bind_pack pa (.clk, .rst_n, .clear(sp_clear), .w_valid(a_wv), .w_last(a_wl), .w_data(a_wd), .w_kind(K_LEAF), .w_ready(),
                       .blk_valid(a_bv), .blk_ready(a_br), .blk_data(a_bd), .blk_last(a_bl), .blk_kind(a_bk), .ovf(a_ovf));
    link_bind_pack pb (.clk, .rst_n, .clear(sp_clear), .w_valid(b_wv), .w_last(b_wl), .w_data(b_wd), .w_kind(K_LEAF), .w_ready(),
                       .blk_valid(b_bv), .blk_ready(b_br), .blk_data(b_bd), .blk_last(b_bl), .blk_kind(b_bk), .ovf(b_ovf));
    link_bind_pack pc (.clk, .rst_n, .clear(!run), .w_valid(c_wv), .w_last(c_wl), .w_data(c_wd), .w_kind(c_kind), .w_ready(),
                       .blk_valid(c_bv), .blk_ready(c_br), .blk_data(c_bd), .blk_last(c_bl), .blk_kind(c_bk), .ovf(c_ovf));
    link_bind_sponge #(.RPC(RPC)) sa (.clk, .rst_n, .clear(sp_clear), .blk_valid(a_bv), .blk_ready(a_br), .blk_data(a_bd),
                                      .blk_last(a_bl), .blk_kind(a_bk), .busy(), .done(a_done), .digest(a_dig));
    link_bind_sponge #(.RPC(RPC)) sb (.clk, .rst_n, .clear(sp_clear), .blk_valid(b_bv), .blk_ready(b_br), .blk_data(b_bd),
                                      .blk_last(b_bl), .blk_kind(b_bk), .busy(), .done(b_done), .digest(b_dig));
    link_bind_sponge #(.RPC(RPC)) sr (.clk, .rst_n, .clear(sp_clear), .blk_valid(r_bv), .blk_ready(r_ready), .blk_data(r_bd),
                                      .blk_last(1'b1), .blk_kind(K_ROOT), .busy(), .done(r_done), .digest(r_dig));
    link_bind_sponge #(.RPC(RPC)) sc (.clk, .rst_n, .clear(!run), .blk_valid(c_bv), .blk_ready(c_br), .blk_data(c_bd),
                                      .blk_last(c_bl), .blk_kind(c_bk), .busy(), .done(c_done), .digest(c_dig));
    /* verilator lint_on PINCONNECTEMPTY */

    // ---- own share (from col_start to v_start) ----
    typedef enum logic [2:0] {M_IDLE, M_OWN, M_VERIFY, M_TAIL, M_DONE} mode_t;
    mode_t mode;
    logic own_hdr;                                           // the clock after col_start: both leaf headers
    logic [6:0] own_na, own_nb;                              // words of each half taken
    logic [1:0] own_fa, own_fb;                              // fill words still to give
    logic own_pa, own_pb;                                    // the half is complete, fill running
    logic own_da_v, own_db_v, own_root_sent;
    logic [255:0] own_da, own_db;
    // token fold into the transcript: four words (chain, token, 0, 0) through C
    logic fold_need;                                         // a token of this position is still to be taken
    logic fold_run; logic [1:0] fold_i; logic fold_wait, fold_last; logic [31:0] fold_tok;
    assign tq_pop = fold_need && !fold_run && !fold_wait && !tq_empty && run && !col_start;

    // ---- verification ----
    logic vi_run;                                            // the issuer is running
    logic [RANK_BITS-1:0] vi_o;
    logic [7:0] vi_k;                                        // slot in the origin's message: 0 header, 1..half data, then fill
    wire [7:0] v_period = {1'b0, half_q} + 8'd1 + {6'd0, n_fill};   // 4 * ceil((half + 1) / 4)
    wire vi_is_hdr = vi_k == 8'd0;
    wire vi_is_data = vi_k != 8'd0 && vi_k <= {1'b0, half_q};
    wire vi_last = vi_k == v_period - 8'd1;
    assign v_rd = vi_run && vi_is_data;
    assign v_origin = vi_o;
    assign v_idx = 7'(vi_k - 8'd1);
    // the issued slots, RD_LAT clocks later (aligned with the sequencer's data)
    typedef struct packed { logic v, hdr, data, first, last; logic [RANK_BITS-1:0] o; } slot_t;
    slot_t sl0, so;
    slot_t [RD_LAT-1:0] sld;
    always_comb sl0 = '{v: vi_run, hdr: vi_run && vi_is_hdr, data: vi_run && vi_is_data, first: vi_run && vi_k == 8'd1,
                        last: vi_run && vi_last, o: vi_o};
    always_ff @(posedge clk)
        if (!rst_n || !run || sp_clear) sld <= '0;
        else for (int i = 0; i < RD_LAT; i++) sld[i] <= i == 0 ? sl0 : sld[i-1];
    assign so = sld[RD_LAT-1];
    logic [1:0][255:0] cc_a, cc_b;                           // the commit copies of the origin, by origin parity
    logic [3:0] leaf_o;                                      // origins whose leaves are finished (0..8)
    logic s1_v, s2_v;                                        // root stage 1 (leaves ready), 2 (root running)
    logic [RANK_BITS-1:0] s1_o, s2_o;
    logic [255:0] s1_da, s1_db, s1_ca, s1_cb, s2_ca, s2_cb;
    logic [3:0] pass_n, root_n;                              // origins that passed; roots given to the transcript
    logic r_own;                                             // the root in R is this die's own commitment

    // ---- sponge inputs ----
    always_comb begin
        a_wv = 1'b0; a_wl = 1'b0; a_wd = '0; b_wv = 1'b0; b_wl = 1'b0; b_wd = '0;
        if (mode == M_OWN) begin
            if (own_hdr) begin
                a_wv = 1'b1; a_wd = header(K_LEAF, 1'b0, rank_q); b_wv = 1'b1; b_wd = header(K_LEAF, 1'b1, rank_q);
            end else begin
                if (own_valid && !own_lane && !own_pa) begin a_wv = 1'b1; a_wd = own_word; a_wl = own_na + 7'd1 == half_q && n_fill == 2'd0; end
                else if (own_pa && own_fa != 2'd0) begin a_wv = 1'b1; a_wl = own_fa == 2'd1; end
                if (own_valid && own_lane && !own_pb) begin b_wv = 1'b1; b_wd = own_word; b_wl = own_nb + 7'd1 == half_q && n_fill == 2'd0; end
                else if (own_pb && own_fb != 2'd0) begin b_wv = 1'b1; b_wl = own_fb == 2'd1; end
            end
        end else if (so.v) begin
            a_wv = 1'b1; b_wv = 1'b1; a_wl = so.last; b_wl = so.last;
            if (so.hdr) begin a_wd = header(K_LEAF, 1'b0, so.o); b_wd = header(K_LEAF, 1'b1, so.o); end
            else if (so.data) begin a_wd = v_word_a; b_wd = v_word_b; end
        end
    end
    // root block: own commitment, or the next origin's root in the verification
    wire own_root_go = mode == M_OWN && own_da_v && own_db_v && !own_root_sent && !fold_need && !fold_run && !fold_wait && r_ready;
    wire ver_root_go = (mode == M_VERIFY || mode == M_TAIL) && s1_v && r_ready;
    assign r_bv = own_root_go || ver_root_go;
    assign r_bd = own_root_go ? {own_db, own_da, chain_q, header(K_ROOT, 1'b0, rank_q)}
                              : {s1_db, s1_da, chain_q, header(K_ROOT, 1'b0, s1_o)};
    // transcript sponge: the token fold (before the own root) or the eight verified roots
    wire root_ok = r_done && !r_own && s2_v && r_dig == s2_ca && s2_ca == s2_cb;
    always_comb begin
        c_wv = 1'b0; c_wl = 1'b0; c_wd = '0; c_kind = K_CHAIN;
        if (fold_run) begin
            c_kind = K_TOKEN; c_wv = 1'b1; c_wl = fold_i == 2'd3;
            c_wd = fold_i == 2'd0 ? chain_q : fold_i == 2'd1 ? {224'd0, fold_tok} : '0;
        end else if (root_ok) begin c_wv = 1'b1; c_wd = r_dig; c_wl = root_n == 4'd7; end
    end
    assign sp_clear = !run || col_start;

    always_ff @(posedge clk) begin
        // token queue (its own clear: the datapath's wipe)
        if (!rst_n || tok_clear) begin tq_n <= '0; tq_rd <= '0; tq_wr <= '0; end
        else begin
            if (tok_valid && !tq_full) begin tq[tq_wr] <= {tok_last, tok_data}; tq_wr <= tq_wr + 1'b1; end
            if (tq_pop && !tq_empty) tq_rd <= tq_rd + 1'b1;
            tq_n <= tq_n + (TQB + 1)'(tok_valid && !tq_full) - (TQB + 1)'(tq_pop && !tq_empty);
        end
        if (tok_valid && tq_full && !tok_clear) bad <= 1'b1;
        if (fold_need && !fold_run && !fold_wait && tq_empty && run && !col_start) bad <= 1'b1;   // no token for the position
        if (a_ovf || b_ovf || c_ovf) bad <= 1'b1;
        if (!rst_n || !run) begin
            mode <= M_IDLE; own_hdr <= 1'b0; own_na <= '0; own_nb <= '0; own_fa <= '0; own_fb <= '0; own_pa <= 1'b0; own_pb <= 1'b0;
            own_da_v <= 1'b0; own_db_v <= 1'b0; own_root_sent <= 1'b0; own_da <= '0; own_db <= '0;
            fold_need <= 1'b0; fold_run <= 1'b0; fold_i <= '0; fold_wait <= 1'b0; fold_last <= 1'b0; fold_tok <= '0;
            vi_run <= 1'b0; vi_o <= '0; vi_k <= '0; leaf_o <= '0; s1_v <= 1'b0; s2_v <= 1'b0; pass_n <= '0; root_n <= '0;
            r_own <= 1'b0; commit_valid <= 1'b0; commit_word <= '0; v_done <= 1'b0; v_tok <= '0;
            cc_a <= '0; cc_b <= '0; s1_da <= '0; s1_db <= '0; s1_ca <= '0; s1_cb <= '0; s2_ca <= '0; s2_cb <= '0; s1_o <= '0; s2_o <= '0;
        end else if (col_start) begin
            gen_q <= ctx_generation; pos_q <= ctx_position; layer_q <= ctx_layer; stage_q <= ctx_stage; words_q <= ctx_words;
            half_q <= ctx_half; rank_q <= my_rank;
            mode <= M_OWN; own_hdr <= 1'b1; own_na <= '0; own_nb <= '0; own_fa <= '0; own_fb <= '0; own_pa <= 1'b0; own_pb <= 1'b0;
            own_da_v <= 1'b0; own_db_v <= 1'b0; own_root_sent <= 1'b0;
            fold_need <= col_newpos; fold_run <= 1'b0; fold_i <= '0; fold_wait <= 1'b0; fold_last <= 1'b0;
            vi_run <= 1'b0; vi_o <= '0; vi_k <= '0; leaf_o <= '0; s1_v <= 1'b0; s2_v <= 1'b0; pass_n <= '0; root_n <= '0;
            r_own <= 1'b0; commit_valid <= 1'b0; commit_word <= '0; v_done <= 1'b0; v_tok <= '0;
        end else begin
            // token fold: one token at a time, until the position's last
            if (tq_pop) begin fold_run <= 1'b1; fold_i <= '0; fold_tok <= tq[tq_rd][31:0]; fold_last <= tq[tq_rd][32]; end
            if (fold_run) begin fold_i <= fold_i + 2'd1; if (fold_i == 2'd3) begin fold_run <= 1'b0; fold_wait <= 1'b1; end end
            if (fold_wait && c_done) begin chain_q <= c_dig; fold_wait <= 1'b0; if (fold_last) fold_need <= 1'b0; end
            case (mode)
                M_OWN: begin
                    own_hdr <= 1'b0;
                    if (!own_hdr) begin
                        if (own_valid && !own_lane) begin
                            if (own_pa) bad <= 1'b1;                       // more than `half` words of lane 0
                            else begin own_na <= own_na + 7'd1; if (own_na + 7'd1 == half_q) begin own_pa <= 1'b1; own_fa <= n_fill; end end
                        end else if (own_pa && own_fa != 2'd0) own_fa <= own_fa - 2'd1;
                        if (own_valid && own_lane) begin
                            if (own_pb) bad <= 1'b1;
                            else begin own_nb <= own_nb + 7'd1; if (own_nb + 7'd1 == half_q) begin own_pb <= 1'b1; own_fb <= n_fill; end end
                        end else if (own_pb && own_fb != 2'd0) own_fb <= own_fb - 2'd1;
                    end
                    if (a_done) begin own_da <= a_dig; own_da_v <= 1'b1; end
                    if (b_done) begin own_db <= b_dig; own_db_v <= 1'b1; end
                    if (own_root_go) begin own_root_sent <= 1'b1; r_own <= 1'b1; end
                    if (r_done && r_own) begin commit_word <= r_dig; commit_valid <= 1'b1; r_own <= 1'b0; end
                    if (v_start) begin
                        if (!commit_valid) bad <= 1'b1;                    // the sequencer may not verify before it has committed
                        else begin mode <= M_VERIFY; vi_run <= 1'b1; vi_o <= '0; vi_k <= '0; end
                    end
                end
                M_VERIFY, M_TAIL: begin
                    // issuer
                    if (vi_run) begin
                        if (vi_last) begin
                            vi_k <= '0;
                            if (vi_o == RANK_BITS'(NR - 1)) begin vi_run <= 1'b0; mode <= M_TAIL; end else vi_o <= vi_o + 1'b1;
                        end else vi_k <= vi_k + 8'd1;
                    end
                    // the commit unit's two copies, taken with the origin's first data word
                    if (so.v && so.first) begin cc_a[so.o[0]] <= v_commit_a; cc_b[so.o[0]] <= v_commit_b; end
                    // leaves -> stage 1
                    if (a_done != b_done) bad <= 1'b1;
                    if (a_done && b_done) begin
                        if (s1_v && !ver_root_go) bad <= 1'b1;             // stage 1 still full: cannot happen at one block per 4 clocks
                        s1_v <= 1'b1; s1_o <= RANK_BITS'(leaf_o); s1_da <= a_dig; s1_db <= b_dig;
                        s1_ca <= cc_a[leaf_o[0]]; s1_cb <= cc_b[leaf_o[0]]; leaf_o <= leaf_o + 4'd1;
                    end else if (ver_root_go) s1_v <= 1'b0;
                    // stage 1 -> R -> stage 2
                    if (ver_root_go) begin s2_v <= 1'b1; s2_o <= s1_o; s2_ca <= s1_ca; s2_cb <= s1_cb; end
                    if (r_done) begin
                        if (root_ok) begin pass_n <= pass_n + 4'd1; root_n <= root_n + 4'd1; end
                        else bad <= 1'b1;                                  // a share or a commitment was changed on the way
                        if (!ver_root_go) s2_v <= 1'b0;
                    end
                    // the transcript: after the eighth verified root
                    if (c_done && !fold_wait) begin
                        if (mode == M_TAIL && pass_n == 4'd8 && root_n == 4'd8 && leaf_o == 4'd8 && !bad) begin
                            chain_q <= c_dig; v_done <= 1'b1; v_tok <= DONE_TOKEN; mode <= M_DONE;
                        end else bad <= 1'b1;
                    end
                end
                default: ;
            endcase
            if (bad) begin v_done <= 1'b0; v_tok <= '0; end
        end
        if (!rst_n || chain_clear) begin chain_q <= '0; bad <= 1'b0; end   // last: the clear wins
    end
    wire unused = ^{s2_o, a_dig[0]};
endmodule
