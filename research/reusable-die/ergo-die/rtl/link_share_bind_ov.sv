// link_share_bind_ov: the die-link share binding of link_share_bind.sv with the check OVERLAPPED with the
// exchange.
//
// WHAT IS CHECKED is exactly what link_share_bind.sv checks, with the same hash, the same messages and the same
// transcript (its header has the argument and the limits; sim/link_bind_model.py is the model of both):
//     leaf(o, l) = H(LEAF; header(LEAF, l, o), the `half` words of half l, zero fill)       l = 0, 1
//     root(o)    = H(ROOT; header(ROOT, 0, o), chain, leaf(o, 0), leaf(o, 1))
//     for every origin o = 0..7 (its own included): copy from lane 0 == copy from lane 1 == root(o) recomputed from
//     the words this die holds; then chain <- H(CHAIN; root(0), .., root(7)); only then v_done.
// WHAT CHANGES is when. link_share_bind.sv reads and hashes all sixteen halves after the seventh phase, one word per
// clock through two sponges: 8 * 4 * ceil((half + 1) / 4) clocks on every collective's path. Here the sequencer
// copies the halves out of the endpoint in a short window after each phase (gather_lane lets its scratch be read only
// between a complete phase and the next phase_start, H-G3; one read gives the word at one index of one origin from
// every unit and both lanes, so a half costs ceil(half / UNITS) reads), into two banks per lane, and the two leaf
// sponges hash them while the next phase runs. Roots are made as soon as both leaves of an origin exist. After the
// last phase only the last two halves (origins rank + 1 and rank - 1), their roots and the transcript remain.
//
// WINDOWS (the sequencer's read plan; lane 0 receives origin rank - 1 - p in phase p, lane 1 origin rank + 1 + p):
//     after phase 0   own origin (both lanes: the die's own share as it sits in scratch, and the commit unit's two
//                     copies of its own commitment), then origin rank - 1 (lane 0), then rank + 1 (lane 1)
//     after phase 3   origin rank + 4 (both lanes: it is the origin of both lanes' halves in that phase)
//     after phase p   origin rank - 1 - p (lane 0), then rank + 1 + p (lane 1)
// Each read carries cap_lanes (which lanes' words belong to the group), cap_j (the read index: unit u's word j is word
// u + UNITS * j of the half), cap_first / cap_last (the group's first and last read) and cap_o (the origin). With the
// first read of a group the commit unit's word of that origin on each captured lane is taken as that lane's copy.
//
// BANKS. Two per lane, used in turn (the own half and the phase-0 half need two at once). A bank is free again when
// the feeder has given its last word to the sponge. cap_ok tells the sequencer that both lanes have a free bank; it
// may open a window only then (a slow sponge stalls the next phase, never the check).
//
// FAULTS (sticky until chain_clear), in addition to link_share_bind.sv's: a group read into a lane with no free bank;
// a leaf of a (lane, origin) that already has one; a sponge digest with no message waiting for it; the end of the
// exchange (v_start) before commit_valid; after v_start, every capture and hash finished and not all sixteen leaves
// (the exchange ended early).
//
// WHAT AN UPSET CAN DO that it could not in link_share_bind.sv: a scratch word changed between its window and the
// read of the result is not seen (link_share_bind.sv read the scratch once more after the seventh phase). Nothing on
// the link can rewrite a slot after its phase: gather_lane writes origin o's slot of a lane only in the one phase that
// carries o on that lane. (ergo_gather_seq checks every result read against a 32-bit
// fold of the row taken in the window: on a difference nothing is shown and the die faults, in the same clock.)
//
// TWO-RAIL VERDICT. A relay die that holds its link keys can change a relayed word AND
// put the root recomputed over the changed share as that lane's commitment copy; then only "the two copies are equal"
// rejects it. Every per-origin verdict is therefore computed twice, by separate logic, and kept as a complemented
// pair: side A compares the root with the lane-0 copy and takes a copies-equal bit (rr_cceq) at the root's start;
// side B compares the root with the lane-1 copy and takes a copies-differ bit (rr_ccne) from a second comparator.
// The pass of an origin is recorded in pass_a (set) and pass_bn (cleared), at the origin in rr_o and at the complement
// of rr_on. The two sides disagreeing on a root, or pass_a and pass_bn not complements in any clock, is a fault;
// v_done needs pass_a all ones AND pass_bn all zeros. So no single upset of a verdict register or a single stuck
// comparator lets a root through that is not equal to both copies.
//
// FILL AND PADDING. The leaf of lane 1 hashes the words past the count (the zero fill) as received (an
// honest origin loads zeros there, so the commitment is the same as link_share_bind.sv's); a word read in a window at a slot past
// the half (u + UNITS * j >= half: padding of the units' interleave, outside every leaf) must be zero, else a fault.
//
// PORTS: as link_share_bind.sv, except the verification interface:
//   cap_v, cap_lanes[1:0], cap_j, cap_o, cap_first, cap_last   one read of a window (registered in the sequencer)
//   cap_data[u][l]   the endpoint's result word of data unit u, lane l, at the read's address (combinational)
//   cap_cdata[l]     the commit unit's result word of lane l at the read's origin
//   cap_ok           both lanes have a free bank
//   v_start          one clock: the last window has been read (the sequencer's end of the exchange)
module link_share_bind_ov import link_bind_pkg::*; #(
    parameter int RANK_BITS = 3,
    parameter int RPC = 3,
    parameter int TOKQ = 4,
    parameter int UNITS = 1,
    parameter int MAX_WORDS = 64,
    parameter int JB = 6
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
    input  logic cap_v, input logic [1:0] cap_lanes, input logic [JB-1:0] cap_j, input logic [RANK_BITS-1:0] cap_o,
    input  logic cap_first, cap_last,
    input  logic [UNITS-1:0][1:0][255:0] cap_data,
    input  logic [1:0][255:0] cap_cdata,
    output logic cap_ok,
    input  logic v_start,
    output logic v_done, output logic [7:0] v_tok,
    output logic fault,
    output logic [255:0] chain
);
    localparam int NR = 1 << RANK_BITS;
    if (RANK_BITS != 3) begin: bad_ranks $fatal(1, "link_share_bind_ov: eight ranks (the chain block holds eight roots)"); end
    if (TOKQ < 2 || (TOKQ & (TOKQ - 1)) != 0) begin: bad_tokq $fatal(1, "link_share_bind_ov: TOKQ a power of two >= 2"); end
    if (MAX_WORDS < 1 || MAX_WORDS > 64 || MAX_WORDS % UNITS != 0 || (MAX_WORDS / UNITS) > (1 << JB))
        begin: bad_words $fatal(1, "link_share_bind_ov: MAX_WORDS 1..64, a multiple of UNITS"); end
    localparam logic [7:0] K_LEAF = 8'd1, K_ROOT = 8'd2, K_CHAIN = 8'd3, K_TOKEN = 8'd5;
    localparam logic [127:0] MAGIC = 128'h4c494e4b2d53484152452d42494e4431;   // "LINK-SHARE-BIND1"
    localparam logic [7:0] DONE_TOKEN = 8'hA5;

    // ---- context of the collective ----
    logic [31:0] gen_q; logic [15:0] pos_q; logic [7:0] layer_q, stage_q, words_q; logic [6:0] half_q;
    logic [RANK_BITS-1:0] rank_q;
    function automatic logic [255:0] header(input logic [7:0] kind, input logic lane, input logic [RANK_BITS-1:0] origin);
        header = {MAGIC, 32'd0, kind, 7'd0, lane, 8'(origin), words_q, stage_q, layer_q, pos_q, gen_q};
    endfunction

    logic bad;                                               // sticky
    // A difference found during the exchange is reported when the exchange has ended (v_start), as the serial check
    // of link_share_bind.sv, which found it only then: the die goes on relaying to the end, so every die downstream
    // of an alteration finishes its phases and reports it itself (a die that stopped at once would leave the dies
    // after it waiting for the time-out). Until then v_done cannot rise (it needs !bad); nothing is released earlier.
    wire hold_fault;
    assign fault = bad && !hold_fault;
    logic [255:0] chain_q;
    assign chain = chain_q;

    // ---- token queue (as link_share_bind.sv) ----
    localparam int TQB = $clog2(TOKQ);
    logic [32:0] tq [0:TOKQ-1];
    logic [TQB:0] tq_n;
    logic [TQB-1:0] tq_rd, tq_wr;
    logic tq_pop;
    wire tq_empty = tq_n == '0;
    wire tq_full = tq_n == (TQB + 1)'(TOKQ);

    // ---- sponges: A and B (lane 0 and lane 1 leaves), R0 and R1 (roots; R0 also the own root), C (transcript) ----
    logic a_wv, a_wl, b_wv, b_wl, c_wv, c_wl;
    logic [255:0] a_wd, b_wd, c_wd;
    logic a_bv, a_br, a_bl, b_bv, b_br, b_bl, c_bv, c_br, c_bl, a_ovf, b_ovf, c_ovf;
    logic [3:0][255:0] a_bd, b_bd, c_bd;
    logic a_done, b_done, c_done;
    logic [255:0] a_dig, b_dig, c_dig;
    logic [1:0] rr_done, rr_ready, rr_bv;
    logic [1:0][255:0] rr_dig;
    logic [1:0][3:0][255:0] rr_bd;
    logic [7:0] c_kind, a_bk, b_bk, c_bk;
    logic sp_clear;
    /* verilator lint_off PINCONNECTEMPTY */
    logic a_wr, b_wr;                                        // the leaf packers can take a word
    link_bind_pack #(.PAD(1'b1)) pa (.clk, .rst_n, .clear(sp_clear), .w_valid(a_wv), .w_last(a_wl), .w_data(a_wd), .w_kind(K_LEAF), .w_ready(a_wr),
                       .blk_valid(a_bv), .blk_ready(a_br), .blk_data(a_bd), .blk_last(a_bl), .blk_kind(a_bk), .ovf(a_ovf));
    link_bind_pack #(.PAD(1'b1)) pb (.clk, .rst_n, .clear(sp_clear), .w_valid(b_wv), .w_last(b_wl), .w_data(b_wd), .w_kind(K_LEAF), .w_ready(b_wr),
                       .blk_valid(b_bv), .blk_ready(b_br), .blk_data(b_bd), .blk_last(b_bl), .blk_kind(b_bk), .ovf(b_ovf));
    link_bind_pack pc (.clk, .rst_n, .clear(!run), .w_valid(c_wv), .w_last(c_wl), .w_data(c_wd), .w_kind(c_kind), .w_ready(),
                       .blk_valid(c_bv), .blk_ready(c_br), .blk_data(c_bd), .blk_last(c_bl), .blk_kind(c_bk), .ovf(c_ovf));
    link_bind_sponge #(.RPC(RPC)) sa (.clk, .rst_n, .clear(sp_clear), .blk_valid(a_bv), .blk_ready(a_br), .blk_data(a_bd),
                                      .blk_last(a_bl), .blk_kind(a_bk), .busy(), .done(a_done), .digest(a_dig));
    link_bind_sponge #(.RPC(RPC)) sb (.clk, .rst_n, .clear(sp_clear), .blk_valid(b_bv), .blk_ready(b_br), .blk_data(b_bd),
                                      .blk_last(b_bl), .blk_kind(b_bk), .busy(), .done(b_done), .digest(b_dig));
    for (genvar s = 0; s < 2; s++) begin: rs
        link_bind_sponge #(.RPC(RPC)) sr (.clk, .rst_n, .clear(sp_clear), .blk_valid(rr_bv[s]), .blk_ready(rr_ready[s]),
                                          .blk_data(rr_bd[s]), .blk_last(1'b1), .blk_kind(K_ROOT), .busy(), .done(rr_done[s]),
                                          .digest(rr_dig[s]));
    end
    link_bind_sponge #(.RPC(RPC)) sc (.clk, .rst_n, .clear(!run), .blk_valid(c_bv), .blk_ready(c_br), .blk_data(c_bd),
                                      .blk_last(c_bl), .blk_kind(c_bk), .busy(), .done(c_done), .digest(c_dig));
    /* verilator lint_on PINCONNECTEMPTY */

    // ---- own share (from col_start to the commitment), as link_share_bind.sv ----
    typedef enum logic [1:0] {M_IDLE, M_OWN, M_VERIFY, M_DONE} mode_t;
    mode_t mode;
    logic own_hdr;
    logic [6:0] own_na, own_nb;
    logic own_pa, own_pb;
    logic own_da_v, own_db_v, own_root_sent, r_own;
    logic [255:0] own_da, own_db;
    logic fold_need;
    logic fold_run; logic [1:0] fold_i; logic fold_wait, fold_last; logic [31:0] fold_tok;
    wire ch_open;                                            // the transcript step of the last collective is still running
    assign tq_pop = fold_need && !fold_run && !fold_wait && !ch_open && !tq_empty && run && !col_start;

    // ---- banks: [lane][bank][word] ----
    logic [1:0][1:0][MAX_WORDS-1:0][255:0] bk;
    logic [1:0][1:0] bk_full;                                // the bank holds a complete half not yet fed
    logic [1:0][1:0][RANK_BITS-1:0] bk_o;
    logic [1:0] bw, br;                                      // per lane: the bank the next group goes to / the feeder reads
    assign cap_ok = !bk_full[0][bw[0]] && !bk_full[1][bw[1]];
    // ---- feeders (one per lane): header, the half's words from the bank, zero fill ----
    logic [1:0] f_run;
    logic [1:0][7:0] f_k;                                    // slot of the message: 0 header, 1..half words, then fill
    logic [1:0][RANK_BITS-1:0] f_o;
    // origins whose leaf message is in the lane's packer or sponge, in order (at most two)
    logic [1:0][1:0][RANK_BITS-1:0] lq_o;
    logic [1:0][1:0] lq_n;                                   // per lane: 0..2 (only [l][1:0] counts; one-hot-free count)
    // ---- per origin: the two leaves, the two commitment copies, the root ----
    logic [1:0][NR-1:0][255:0] leaf;
    logic [1:0][NR-1:0] leaf_v;
    logic [1:0][NR-1:0][255:0] cc;                           // [lane][origin] the copy of origin's commitment
    logic [NR-1:0] r_started, root_v;
    logic [NR-1:0][255:0] root_q;
    logic [4:0] leaves_n;
    (* keep = "true", dont_touch = "true" *) logic [NR-1:0] pass_a;    // side A: origin's root equal to both copies
    (* keep = "true", dont_touch = "true" *) logic [NR-1:0] pass_bn;   // side B, complemented: bit cleared on pass
    logic [1:0] rr_ver;                                      // root sponge s holds an origin's root (not the own commitment)
    logic [1:0][RANK_BITS-1:0] rr_o;
    (* keep = "true", dont_touch = "true" *) logic [1:0][255:0] rr_ca;   // side A: the copy from lane 0 of the origin in it
    (* keep = "true", dont_touch = "true" *) logic [1:0] rr_cceq;        // side A: its two copies were equal at the root's start
    (* keep = "true", dont_touch = "true" *) logic [1:0][255:0] rr_cb;   // side B: the copy from lane 1
    (* keep = "true", dont_touch = "true" *) logic [1:0] rr_ccne;        // side B: its two copies differed (second comparator)
    (* keep = "true", dont_touch = "true" *) logic [1:0][RANK_BITS-1:0] rr_on;   // side B: ~origin
    logic [3:0] co;                                          // the next origin whose root goes into the transcript
    logic ch_wait, v_seen;
    assign ch_open = co != 4'd0 || ch_wait;
    assign hold_fault = mode == M_VERIFY && !v_seen;

    // feeder words
    function automatic logic [255:0] fword(input int l);
        logic [255:0] w;
        logic [7:0] k;
        k = f_k[l];
        w = '0;
        if (k == 8'd0) w = header(K_LEAF, l[0], f_o[l]);
        else if (k <= {1'b0, half_q}) begin
            // lane 1: word k-1 of the half is payload word half + k - 1; past the count it is the zero fill, hashed as
            // received (an honest origin loads zeros)
            w = bk[l][br[l]][int'(k) - 1];
        end
        return w;
    endfunction
    wire [1:0] f_wr = {b_wr, a_wr};
    wire [1:0] f_go = f_run & f_wr;                          // the feeder gives its word this clock
    // a feeder with nothing pending starts in the clock of its bank's first read: the header goes to the sponge then,
    // word 0 in the next clock (the reads give UNITS words a clock, the feeder takes one, so it never overtakes them)
    wire [1:0] f_early;
    for (genvar l = 0; l < 2; l++) begin: fe
        assign f_early[l] = mode == M_VERIFY && !f_run[l] && cap_v && cap_first && cap_lanes[l] && br[l] == bw[l] && !bk_full[l][br[l]] &&
                            f_wr[l];
    end
    wire [1:0] f_last;
    // the last word of a leaf message is the half's last word (slot `half`); the packer pads the block
    // (a feeder waits while its packer is full: f_go)
    assign f_last[0] = f_go[0] && f_k[0] == {1'b0, half_q};
    assign f_last[1] = f_go[1] && f_k[1] == {1'b0, half_q};

    // the next origin whose two leaves are ready and whose root is not started (lowest first)
    logic rs_any; logic [RANK_BITS-1:0] rs_o;
    always_comb begin
        rs_any = 1'b0; rs_o = '0;
        for (int o = NR - 1; o >= 0; o--) if (leaf_v[0][o] && leaf_v[1][o] && !r_started[o]) begin rs_any = 1'b1; rs_o = RANK_BITS'(o); end
    end

    // ---- sponge inputs ----
    always_comb begin
        a_wv = 1'b0; a_wl = 1'b0; a_wd = '0; b_wv = 1'b0; b_wl = 1'b0; b_wd = '0;
        if (mode == M_OWN) begin
            if (own_hdr) begin
                a_wv = 1'b1; a_wd = header(K_LEAF, 1'b0, rank_q); b_wv = 1'b1; b_wd = header(K_LEAF, 1'b1, rank_q);
            end else begin
                // (the packers pad the last block with zero words: the zero fill takes no clocks)
                if (own_valid && !own_lane && !own_pa) begin a_wv = 1'b1; a_wd = own_word; a_wl = own_na + 7'd1 == half_q; end
                if (own_valid && own_lane && !own_pb) begin b_wv = 1'b1; b_wd = own_word; b_wl = own_nb + 7'd1 == half_q; end
            end
        end else if (mode == M_VERIFY) begin
            if (f_go[0]) begin a_wv = 1'b1; a_wd = fword(0); a_wl = f_last[0]; end
            else if (f_early[0] && !f_run[0]) begin a_wv = 1'b1; a_wd = header(K_LEAF, 1'b0, cap_o); end
            if (f_go[1]) begin b_wv = 1'b1; b_wd = fword(1); b_wl = f_last[1]; end
            else if (f_early[1] && !f_run[1]) begin b_wv = 1'b1; b_wd = header(K_LEAF, 1'b1, cap_o); end
        end
    end
    // the own root needs the transcript of every collective before (it is in the root): it waits for the last step
    // A root sponge takes its block from a register (rq): the sponge absorbs a block into its state and starts the
    // rounds in the same clock, so the choice of the next root must not sit in front of it (timing).
    logic [1:0] rq_v;
    logic [1:0][3:0][255:0] rq_blk;
    wire [1:0] r_free = ~rq_v & ~rr_ver & rr_ready;
    wire own_root_go = mode == M_OWN && own_da_v && own_db_v && !own_root_sent && !fold_need && !fold_run && !fold_wait && !ch_open && r_free[0];
    // one origin's root started per clock, on R0 if it is free, else on R1 (the last two origins' leaves end together)
    wire [1:0] ver_go;
    assign ver_go[0] = mode == M_VERIFY && rs_any && r_free[0];
    assign ver_go[1] = mode == M_VERIFY && rs_any && !ver_go[0] && r_free[1];
    wire [3:0][255:0] ver_blk = {leaf[1][rs_o], leaf[0][rs_o], chain_q, header(K_ROOT, 1'b0, rs_o)};
    assign rr_bv = rq_v;
    assign rr_bd = rq_blk;
    // the root of an origin against its two copies (registered at the start of the root: rr_ca, rr_cceq)
    (* keep = "true", dont_touch = "true" *) wire [1:0] root_ok;     // side A
    (* keep = "true", dont_touch = "true" *) wire [1:0] root_okb;    // side B (other comparators, other copy)
    for (genvar s = 0; s < 2; s++) begin: rk
        assign root_ok[s] = rr_done[s] && rr_ver[s] && rr_dig[s] == rr_ca[s] && rr_cceq[s];
        assign root_okb[s] = rr_done[s] && rr_ver[s] && ~|(rr_dig[s] ^ rr_cb[s]) && !rr_ccne[s];
    end
    // the second copies-equal comparator (side B), on the same two copies, as a separate net
    (* keep = "true", dont_touch = "true" *) wire cc_ne_b = |(cc[0][rs_o] ^ cc[1][rs_o]);
    wire [1:0] r_done = rr_done;
    // transcript: the token fold (before the own root) or the eight verified roots in origin order
    // (after v_done too, and into the next collective's load: the transcript is not part of this collective's check;
    // the next collective's own root waits for it)
    wire ch_feed = co < 4'd8 && root_v[co[2:0]] && !ch_wait && !fold_run && !fold_wait;
    always_comb begin
        c_wv = 1'b0; c_wl = 1'b0; c_wd = '0; c_kind = K_CHAIN;
        if (fold_run) begin
            c_kind = K_TOKEN; c_wv = 1'b1; c_wl = fold_i == 2'd3;
            c_wd = fold_i == 2'd0 ? chain_q : fold_i == 2'd1 ? {224'd0, fold_tok} : '0;
        end else if (ch_feed) begin c_wv = 1'b1; c_wd = root_q[co[2:0]]; c_wl = co == 4'd7; end
    end
    assign sp_clear = !run || col_start;
    // everything of the check has run: no capture, feed, leaf, root or transcript step can still come
    wire idle_all = !f_run[0] && !f_run[1] && bk_full == '0 && lq_n[0] == 2'd0 && lq_n[1] == 2'd0 && rr_ver == 2'b00 && !rs_any;

    // a word of a window at a slot past the half (padding of the interleave, outside every leaf) must be zero
    logic cap_pad_bad;
    always_comb begin
        cap_pad_bad = 1'b0;
        for (int l = 0; l < 2; l++)
            for (int u = 0; u < UNITS; u++)
                if (cap_lanes[l] && 8'(u) + 8'(UNITS) * 8'(cap_j) >= 8'(half_q) && cap_data[u][l] != '0) cap_pad_bad = 1'b1;
    end

    // the banks' words, in a block of their own with constant indices (the same writes as a loop over a dynamic bank
    // index in the block below would make; this form keeps synthesis from building a chain over the whole array)
    for (genvar gl = 0; gl < 2; gl++) begin : g_bkl
        for (genvar gb = 0; gb < 2; gb++) begin : g_bkb
            for (genvar gi = 0; gi < MAX_WORDS; gi++) begin : g_bki
                always_ff @(posedge clk)
                    if (rst_n && run && !col_start && cap_v && cap_lanes[gl] && bw[gl] == 1'(gb) && JB'(gi / UNITS) == cap_j)
                        bk[gl][gb][gi] <= cap_data[gi % UNITS][gl];
            end
        end
    end

    always_ff @(posedge clk) begin
        if (!rst_n || tok_clear) begin tq_n <= '0; tq_rd <= '0; tq_wr <= '0; end
        else begin
            if (tok_valid && !tq_full) begin tq[tq_wr] <= {tok_last, tok_data}; tq_wr <= tq_wr + 1'b1; end
            if (tq_pop && !tq_empty) tq_rd <= tq_rd + 1'b1;
            tq_n <= tq_n + (TQB + 1)'(tok_valid && !tq_full) - (TQB + 1)'(tq_pop && !tq_empty);
        end
        if (tok_valid && tq_full && !tok_clear) bad <= 1'b1;
        if (fold_need && !fold_run && !fold_wait && !ch_open && tq_empty && run && !col_start) bad <= 1'b1;
        if (a_ovf || b_ovf || c_ovf) bad <= 1'b1;
        if (!rst_n || !run) begin
            mode <= M_IDLE; own_hdr <= 1'b0; own_na <= '0; own_nb <= '0; own_pa <= 1'b0; own_pb <= 1'b0;
            own_da_v <= 1'b0; own_db_v <= 1'b0; own_root_sent <= 1'b0; own_da <= '0; own_db <= '0;
            fold_need <= 1'b0; fold_run <= 1'b0; fold_i <= '0; fold_wait <= 1'b0; fold_last <= 1'b0; fold_tok <= '0;
            r_own <= 1'b0; commit_valid <= 1'b0; commit_word <= '0; v_done <= 1'b0; v_tok <= '0;
            bk_full <= '0; bw <= '0; br <= '0; f_run <= '0; f_k <= '0; lq_n <= '0; leaf_v <= '0; r_started <= '0; root_v <= '0;
            leaves_n <= '0; pass_a <= '0; pass_bn <= '1; rr_ver <= '0; rq_v <= '0; co <= '0; ch_wait <= 1'b0; v_seen <= 1'b0;
        end else if (col_start) begin
            gen_q <= ctx_generation; pos_q <= ctx_position; layer_q <= ctx_layer; stage_q <= ctx_stage; words_q <= ctx_words;
            half_q <= ctx_half; rank_q <= my_rank;
            mode <= M_OWN; own_hdr <= 1'b1; own_na <= '0; own_nb <= '0; own_pa <= 1'b0; own_pb <= 1'b0;
            own_da_v <= 1'b0; own_db_v <= 1'b0; own_root_sent <= 1'b0;
            fold_need <= col_newpos; fold_run <= 1'b0; fold_i <= '0; fold_wait <= 1'b0; fold_last <= 1'b0;
            r_own <= 1'b0; commit_valid <= 1'b0; commit_word <= '0; v_done <= 1'b0; v_tok <= '0;
            bk_full <= '0; bw <= '0; br <= '0; f_run <= '0; f_k <= '0; lq_n <= '0; leaf_v <= '0; r_started <= '0;
            if (!ch_open) root_v <= '0;                      // (else the transcript step clears it when it ends)
            leaves_n <= '0; pass_a <= '0; pass_bn <= '1; rr_ver <= '0; rq_v <= '0; v_seen <= 1'b0;
        end else begin
            for (int r = 0; r < 2; r++) if (rq_v[r] && rr_ready[r]) rq_v[r] <= 1'b0;      // taken by its sponge
            if (own_root_go) begin rq_v[0] <= 1'b1; rq_blk[0] <= {own_db, own_da, chain_q, header(K_ROOT, 1'b0, rank_q)}; end
            for (int r = 0; r < 2; r++) if (ver_go[r]) begin rq_v[r] <= 1'b1; rq_blk[r] <= ver_blk; end
            if (tq_pop) begin fold_run <= 1'b1; fold_i <= '0; fold_tok <= tq[tq_rd][31:0]; fold_last <= tq[tq_rd][32]; end
            if (fold_run) begin fold_i <= fold_i + 2'd1; if (fold_i == 2'd3) begin fold_run <= 1'b0; fold_wait <= 1'b1; end end
            if (mode == M_OWN && ((a_wv && !a_wr) || (b_wv && !b_wr))) bad <= 1'b1;   // (never: the load gives a word a clock)
            if (fold_wait && c_done) begin chain_q <= c_dig; fold_wait <= 1'b0; if (fold_last) fold_need <= 1'b0; end
            // ---- captures (only after the commitment: the sequencer starts the exchange after it) ----
            if (cap_v) begin
                if (mode != M_VERIFY) bad <= 1'b1;
                if (cap_pad_bad) bad <= 1'b1;                      // padding not zero
                for (int l = 0; l < 2; l++) if (cap_lanes[l]) begin
                    if (cap_first) begin
                        if (bk_full[l][bw[l]]) bad <= 1'b1;            // no free bank: the sequencer must wait for cap_ok
                        bk_o[l][bw[l]] <= cap_o;
                        cc[l][cap_o] <= cap_cdata[l];
                    end
                    // (the words themselves: the bank block below)
                    if (cap_last) begin bk_full[l][bw[l]] <= 1'b1; bw[l] <= ~bw[l]; end
                end
            end
            if (v_start) begin if (!commit_valid || mode != M_VERIFY) bad <= 1'b1; else v_seen <= 1'b1; end
            case (mode)
                M_OWN: begin
                    own_hdr <= 1'b0;
                    if (!own_hdr) begin
                        if (own_valid && !own_lane) begin
                            if (own_pa) bad <= 1'b1;
                            else begin own_na <= own_na + 7'd1; if (own_na + 7'd1 == half_q) begin own_pa <= 1'b1; end end
                        end
                        if (own_valid && own_lane) begin
                            if (own_pb) bad <= 1'b1;
                            else begin own_nb <= own_nb + 7'd1; if (own_nb + 7'd1 == half_q) begin own_pb <= 1'b1; end end
                        end
                    end
                    if (a_done) begin own_da <= a_dig; own_da_v <= 1'b1; end
                    if (b_done) begin own_db <= b_dig; own_db_v <= 1'b1; end
                    if (own_root_go) begin own_root_sent <= 1'b1; r_own <= 1'b1; end
                    if (r_done[0] && r_own) begin commit_word <= rr_dig[0]; commit_valid <= 1'b1; r_own <= 1'b0; mode <= M_VERIFY; end
                    if (r_done[1]) bad <= 1'b1;
                end
                M_VERIFY: begin
                    // feeders
                    for (int l = 0; l < 2; l++) begin
                        if (!f_run[l]) begin
                            if (bk_full[l][br[l]]) begin f_run[l] <= 1'b1; f_k[l] <= '0; f_o[l] <= bk_o[l][br[l]]; end
                            else if (f_early[l]) begin f_run[l] <= 1'b1; f_k[l] <= 8'd1; f_o[l] <= cap_o; end
                        end else if (f_last[l]) begin
                            f_run[l] <= 1'b0; f_k[l] <= '0; bk_full[l][br[l]] <= 1'b0; br[l] <= ~br[l];
                        end else if (f_go[l]) f_k[l] <= f_k[l] + 8'd1;
                    end
                    // leaf queues: push the origin with its message's last word, pop with the sponge's digest
                    for (int l = 0; l < 2; l++) begin
                        logic dn; logic [1:0] n;
                        dn = l == 0 ? a_done : b_done;
                        n = lq_n[l];
                        if (dn) begin
                            if (n == 2'd0) bad <= 1'b1;
                            else begin
                                if (leaf_v[l][lq_o[l][0]]) bad <= 1'b1;   // a second leaf of the same (lane, origin)
                                leaf[l][lq_o[l][0]] <= l == 0 ? a_dig : b_dig; leaf_v[l][lq_o[l][0]] <= 1'b1;
                                lq_o[l][0] <= lq_o[l][1];
                                n = n - 2'd1;
                            end
                        end
                        if (f_last[l]) begin
                            if (n == 2'd2) bad <= 1'b1;
                            lq_o[l][n[0]] <= f_o[l];
                            n = n + 2'd1;
                        end
                        lq_n[l] <= n;
                    end
                    leaves_n <= leaves_n + 5'(a_done && lq_n[0] != 2'd0) + 5'(b_done && lq_n[1] != 2'd0);
                    // roots
                    for (int r = 0; r < 2; r++) if (ver_go[r]) begin
                        rr_ver[r] <= 1'b1; rr_o[r] <= rs_o; r_started[rs_o] <= 1'b1;
                        rr_ca[r] <= cc[0][rs_o]; rr_cceq[r] <= cc[0][rs_o] == cc[1][rs_o];
                        rr_cb[r] <= cc[1][rs_o]; rr_ccne[r] <= cc_ne_b; rr_on[r] <= ~rs_o;
                    end
                    for (int r = 0; r < 2; r++) if (r_done[r]) begin
                        if (!rr_ver[r]) bad <= 1'b1;
                        else if (root_ok[r]) begin root_v[rr_o[r]] <= 1'b1; root_q[rr_o[r]] <= rr_dig[r]; end
                        else bad <= 1'b1;                                // a share or a commitment was changed on the way
                        if (root_ok[r] != root_okb[r] || rr_o[r] != ~rr_on[r]) bad <= 1'b1;   // the two sides disagree
                        if (root_ok[r]) pass_a[rr_o[r]] <= 1'b1;
                        if (root_okb[r]) pass_bn[~rr_on[r]] <= 1'b0;
                        rr_ver[r] <= 1'b0;
                    end
                    // all sixteen leaves made, all eight roots equal to both copies on both sides, the exchange ended
                    if (v_seen && pass_a == '1 && pass_bn == '0 && leaves_n == 5'd16 && !bad) begin
                        v_done <= 1'b1; v_tok <= DONE_TOKEN; mode <= M_DONE;
                    end
                    // the exchange ended and nothing is left to do, but not every leaf was made: an early end
                    if (v_seen && idle_all && !ch_wait && leaves_n != 5'd16) bad <= 1'b1;
                end
                default: ;
            endcase
            if ((pass_a ^ pass_bn) != '1) bad <= 1'b1;           // the two pass records are not complements
            if (bad) begin v_done <= 1'b0; v_tok <= '0; end
        end
        // ---- transcript: chain <- H(CHAIN; root(0), .., root(7)), the eight verified roots in origin order, fed as
        // they pass; it runs on across v_done and col_start (not across !run) ----
        if (rst_n && run) begin
            if (ch_feed) begin co <= co + 4'd1; if (co == 4'd7) ch_wait <= 1'b1; end
            if (c_done && !fold_wait) begin
                if (ch_wait) begin chain_q <= c_dig; ch_wait <= 1'b0; co <= '0; root_v <= '0; end
                else bad <= 1'b1;
            end
        end else begin co <= '0; ch_wait <= 1'b0; root_v <= '0; end
        if (!rst_n || chain_clear) begin chain_q <= '0; bad <= 1'b0; end
    end
endmodule
