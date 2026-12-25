// Page roots on the die.
//
// WHAT THIS IS FOR. The AES-256-GCM tag of a weight page isn't enough. Whoever holds the sealing key
// (the image builder, or a later owner who obtained the key) can seal other weights that every tag check
// accepts. Here every weight page is also compared with the admitted roots BEFORE a lane releases one of its
// words to the multipliers: ergo_stream_lane_open with ROOT_CHECK = 1 releases a page only when its tag has
// verified and ergo_page_check has granted it. A page whose root is not the admitted one is never released, and
// the die faults (ergo_die's `fault`, so the session is revoked and the die is zeroized).
//
// WHAT IS HASHED (the reference is sim/page_roots.py; f = the SHA-256 compression function, IV its initial
// value, chain(B0, B1, ..) = f(.. f(f(IV, B0), B1) ..), no length padding: every shape is a build constant).
//   page root   r = chain(H, {s0,s1}, {s2,s3}, {s4,s5}, {s6,s7}); s_j = chain(the beats of strand j), strand j =
//               beats floor(j PAGE / 8) .. floor((j + 1) PAGE / 8) - 1, each beat as the opener's 512-bit word;
//               H = "ERGO-PAGE-ROOT-1" || PAGE (32) || page number (32) || 0^64 || blind (256). The page number
//               is the one in the page's GCM IV and AAD: {rank[2:0], lane[6:0], index[21:0]}.
//   slice root  S_p, one per page index p: the same tree over the N lanes' page roots of index p (pair blocks
//               {r_2m, r_2m+1}; max(1, N/16) strands), Hs = "ERGO-SLICE-ROOT1" || N (32) || {rank, 7'd0, p} (32)
//               || 0^320. Every lane of a die fetches the same page indexes in the same order (one region table
//               for all lanes, rtl/ergo_die.sv), so the k-th pages of the N lanes are one slice.
//   the table   the admitted root table is S_p for p = 0 .. ROOT_PAGES - 1. It reaches the die as the root blocks
//               ergo_controls already verifies against its digest ROM at admission (awic_root_block_verifier,
//               unchanged). ergo_page_check copies the beats the verifier accepts into its own RAM and uses the
//               RAM only after `admitted`, and only if it then holds exactly the verified beats (a count check).
// The roots are over the PLAINTEXT, because the lane key is derived from the digest ROM (ergo_wkey_kdf), so the
// ROM cannot depend on the sealed pages. With blind = 0 the table is a public commitment to the weights.
//
// WHY A TREE. qwen_sha256_pipeline takes one block per clock and answers about 36 clocks later. A plain
// SHA-256 of a page is one chain of 69 blocks: 2,500 clocks. Eight strands hash in parallel through one
// pipeline, 73 compressions a page; the opener gives at most one page per 91.4 clocks, so one pipeline per lane
// (0.80 blocks per clock) keeps the opener's full rate, and one more pipeline hashes the slices (69 blocks per
// slice). HASH_SHARE = K puts K lanes on one pipeline (less hardware); the lanes then
// slow down (the tree stops a lane's next page while it has no free slot).
//
// Modules: ergo_hash_tree (the tree scheduler of one leaf stream), ergo_sha_share (K schedulers on one
// pipeline), ergo_page_check (a die's lanes, the slice tree, the table and the compare).
`default_nettype none

// ---------------------------------------------------------------------------------------------------------
// One leaf stream -> roots, through a SHA-256 pipeline it does not own.
// A page is LEAVES 512-bit leaves, arriving in order (leaf_first with leaf 0, with the page's header block and
// a user word that comes back with the root). Up to SLOTS pages are in work; `reserve` announces a page before
// its first leaf and `room` says one more may be announced. Roots leave in page order (root_valid/root_take).
// Jobs: tag = {slot, strand (STRANDS = the final chain), step}. A context (a strand or a final chain) is in the
// pipeline or in the request stage; at most MAX_FLY contexts are in flight, so the pipeline never refuses a job.
module ergo_hash_tree #(
    parameter int LEAVES  = 68,
    parameter int STRANDS = 8,
    parameter int SLOTS   = 16,            // a power of two, at least 2
    parameter int UW      = 32,
    parameter int TW      = 16,
    parameter int MAX_FLY = 96,
    parameter int ZEROIZE_CLOCKS = 8194
)(
    input  wire          clk, rst_n, clear,
    input  wire          reserve,
    output logic         room,
    input  wire          leaf_valid, leaf_first,
    input  wire  [511:0] leaf_data,
    input  wire  [511:0] leaf_header,
    input  wire  [UW-1:0] leaf_user,
    output logic         job_valid,
    input  wire          job_ready,
    output logic [511:0] job_block,
    output logic [255:0] job_state,
    output logic [TW-1:0] job_tag,
    input  wire          res_valid,
    output logic         res_ready,
    input  wire  [255:0] res_state,
    /* verilator lint_off UNUSEDSIGNAL */     // the tag's top bits are unused when SW + JW + KW < TW
    input  wire  [TW-1:0] res_tag,
    /* verilator lint_on UNUSEDSIGNAL */
    output logic         root_valid,
    output logic [255:0] root,
    output logic [UW-1:0] root_user,
    input  wire          root_take,
    output logic [15:0]  used_max,         // observation: the most slots ever in use since reset
    output logic [1:0]   erase_done,       // the leaf buffer's zeroize sweep (the leaves are plaintext weights)
    output logic         fault
);
    localparam int SW = $clog2(SLOTS);
    localparam int LW = $clog2(LEAVES + 1);
    localparam int JW = $clog2(STRANDS + 1);
    localparam int FB = (STRANDS + 1) / 2;                       // digest-pair blocks of the final chain
    localparam int ML = (LEAVES + STRANDS - 1) / STRANDS;        // the longest strand
    localparam int KW = $clog2((ML > FB + 1 ? ML : FB + 1) + 1);
    localparam int FW = $clog2(MAX_FLY + 1);
    localparam int BW = $clog2(SLOTS * LEAVES);
    localparam int PW = FB > 1 ? $clog2(FB) : 1;
    localparam logic [255:0] IV = 256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
    if (SW + JW + KW > TW) begin : bad_tag $fatal(1, "ergo_hash_tree: the tag does not fit TW"); end
    if ((1 << SW) != SLOTS || SLOTS < 2) begin : bad_slots $fatal(1, "ergo_hash_tree: SLOTS is a power of two, >= 2"); end
    if (STRANDS < 1 || STRANDS > LEAVES) begin : bad_strands $fatal(1, "ergo_hash_tree: 1 <= STRANDS <= LEAVES"); end

    logic [LW-1:0] start_t [0:STRANDS];
    always_comb for (int j = 0; j <= STRANDS; j++) start_t[j] = LW'((j * LEAVES) / STRANDS);

    wire alive = rst_n && !clear;

    // ---- stores ----
    logic [511:0] lbuf [0:SLOTS*LEAVES-1];     // the leaves of the pages in work
    logic [511:0] hdr  [0:SLOTS-1];
    logic [UW-1:0] usr [0:SLOTS-1];
    logic [255:0] dig_e [0:SLOTS*FB-1], dig_o [0:SLOTS*FB-1];    // strand digests: strand 2m in dig_e, 2m+1 in dig_o
    logic [255:0] roots [0:SLOTS-1];
    logic [SLOTS-1:0] rdone;
    logic [JW-1:0] sdone [0:SLOTS-1];

    // ---- slots ----
    logic [SW-1:0] a_ptr, r_ptr, w_slot, l_slot, f_slot;
    logic [SW:0]   used, resv, n_launch, n_final;
    logic [LW-1:0] w_cnt;
    logic [JW-1:0] l_j;
    logic [FW-1:0] fly;
    wire  first_ok = leaf_valid && leaf_first && used != (SW+1)'(SLOTS) && w_cnt == LW'(LEAVES);
    wire  next_ok  = leaf_valid && !leaf_first && w_cnt != LW'(LEAVES);
    wire  leaf_bad = leaf_valid && !first_ok && !next_ok;
    wire  take_ok  = root_take && root_valid;
    assign room = alive && ({1'b0, used} + {1'b0, resv}) < (SW+2)'(SLOTS);
    assign root_valid = alive && used != 0 && rdone[r_ptr];
    assign root = roots[r_ptr];
    assign root_user = usr[r_ptr];

    // ---- leaf buffer write port: the zeroize sweep, else a leaf ----
    logic sweep_write;
    logic [BW-1:0] sweep_address;
    qwen_zeroize_sweep_checked #(.DEPTH(SLOTS * LEAVES), .BUDGET(ZEROIZE_CLOCKS)) sweep (
        .clk, .rst_n, .wipe(clear), .sweep_write, .sweep_address, .erase_done);
    wire [SW-1:0] wr_slot = leaf_first ? a_ptr : w_slot;
    wire [LW-1:0] wr_idx  = leaf_first ? LW'(0) : w_cnt;
    wire [BW-1:0] wr_addr = BW'(wr_slot) * BW'(LEAVES) + BW'(wr_idx);
    wire lbuf_we = sweep_write || (alive && (first_ok || next_ok));
    always_ff @(posedge clk) if (lbuf_we) lbuf[sweep_write ? sweep_address : wr_addr] <= sweep_write ? 512'd0 : leaf_data;
    always_ff @(posedge clk) if (alive && first_ok) begin hdr[a_ptr] <= leaf_header; usr[a_ptr] <= leaf_user; end

    // ---- the result at the pipeline's output ----
    wire [SW-1:0] p_s = res_tag[JW+KW +: SW];
    wire [JW-1:0] p_j = res_tag[KW +: JW];
    wire [KW-1:0] p_k = res_tag[0 +: KW];
    wire          p_fin = p_j == JW'(STRANDS);
    wire [LW-1:0] p_len = start_t[p_fin ? 0 : p_j + 1] - start_t[p_fin ? 0 : p_j];
    wire          p_end = p_fin ? p_k == KW'(FB) : LW'(p_k) + LW'(1) == p_len;

    // ---- request stage (R) and inject stage (I) ----
    logic          r_valid, r_zero_o;
    logic [1:0]    r_kind;                    // 0 leaf, 1 header, 2 digest pair
    logic [TW-1:0] r_tag;
    logic [255:0]  r_state;
    logic [511:0]  lbuf_q, hdr_q;
    logic [255:0]  dige_q, digo_q;
    wire adv = !r_valid || job_ready;
    assign res_ready = alive && adv;
    wire pop      = res_valid && res_ready;
    wire cont     = pop && !p_end;
    wire can_fly  = fly < FW'(MAX_FLY);
    wire fin_go   = adv && !cont && can_fly && n_final != 0 && sdone[f_slot] == JW'(STRANDS);
    wire l_avail  = (l_slot != w_slot) || w_cnt == LW'(LEAVES) || w_cnt >= start_t[l_j + 1];
    wire str_go   = adv && !cont && !fin_go && can_fly && n_launch != 0 && l_avail;
    wire [SW-1:0] q_s = cont ? p_s : fin_go ? f_slot : l_slot;
    wire [JW-1:0] q_j = cont ? p_j : fin_go ? JW'(STRANDS) : l_j;
    wire [KW-1:0] q_k = cont ? p_k + KW'(1) : KW'(0);
    wire [1:0]    q_kind = (cont ? p_fin : fin_go) ? (cont ? 2'd2 : 2'd1) : 2'd0;
    wire [LW-1:0] q_leaf = start_t[q_j == JW'(STRANDS) ? 0 : q_j] + LW'(q_k);
    wire [PW-1:0] q_pair = PW'(p_k);          // a continued final chain: after block p_k comes digest pair p_k
    wire [BW-1:0] rd_addr = BW'(q_s) * BW'(LEAVES) + BW'(q_leaf);
    wire [$clog2(SLOTS*FB)-1:0] dg_addr = $clog2(SLOTS*FB)'(int'(q_s) * FB + int'(q_pair));
    always_ff @(posedge clk) if (adv) begin
        lbuf_q <= lbuf[rd_addr];
        hdr_q  <= hdr[q_s];
        dige_q <= dig_e[dg_addr];
        digo_q <= dig_o[dg_addr];
    end
    assign job_valid = alive && r_valid;
    assign job_block = r_kind == 2'd0 ? lbuf_q : r_kind == 2'd1 ? hdr_q : {dige_q, r_zero_o ? 256'd0 : digo_q};
    assign job_state = r_state;
    assign job_tag   = r_tag;

    wire [$clog2(SLOTS*FB)-1:0] dw_addr = $clog2(SLOTS*FB)'(int'(p_s) * FB + (int'(p_j) >> 1));
    always_ff @(posedge clk) if (alive && pop && p_end) begin
        if (p_fin) roots[p_s] <= res_state;
        else if (p_j[0]) dig_o[dw_addr] <= res_state;
        else dig_e[dw_addr] <= res_state;
    end

    always_ff @(posedge clk) begin
        if (!alive) begin
            a_ptr <= '0; r_ptr <= '0; w_slot <= '0; l_slot <= '0; f_slot <= '0; used <= '0; resv <= '0; n_launch <= '0;
            n_final <= '0; w_cnt <= LW'(LEAVES); l_j <= '0; fly <= '0; r_valid <= 1'b0; rdone <= '0; fault <= 1'b0;
            used_max <= '0; r_zero_o <= 1'b0; r_kind <= '0;
        end else begin
            // leaves
            if (first_ok) begin
                w_slot <= a_ptr; a_ptr <= a_ptr + 1'b1; w_cnt <= LW'(1); sdone[a_ptr] <= '0;
            end else if (next_ok) w_cnt <= w_cnt + 1'b1;
            used <= used + (SW+1)'(first_ok) - (SW+1)'(take_ok);
            resv <= resv + (SW+1)'(reserve) - (SW+1)'(first_ok && resv != 0);
            n_launch <= n_launch + (SW+1)'(first_ok) - (SW+1)'(str_go && l_j == JW'(STRANDS - 1));
            n_final  <= n_final + (SW+1)'(first_ok) - (SW+1)'(fin_go);
            if (16'(used) > used_max) used_max <= 16'(used);
            // roots out
            if (take_ok) begin rdone[r_ptr] <= 1'b0; r_ptr <= r_ptr + 1'b1; end
            // results
            if (pop && p_end) begin
                if (p_fin) rdone[p_s] <= 1'b1;
                else sdone[p_s] <= sdone[p_s] + 1'b1;
            end
            fly <= fly + FW'(fin_go || str_go) - FW'(pop && p_end);
            // request stage
            if (adv) begin
                r_valid <= cont || fin_go || str_go;
                r_tag   <= TW'({q_s, q_j, q_k});
                r_state <= cont ? res_state : IV;
                r_kind  <= q_kind;
                r_zero_o <= (STRANDS % 2 == 1) && cont && p_fin && int'(p_k) == FB - 1;
            end
            if (fin_go) f_slot <= f_slot + 1'b1;
            if (str_go) begin
                if (l_j == JW'(STRANDS - 1)) begin l_j <= '0; l_slot <= l_slot + 1'b1; end
                else l_j <= l_j + 1'b1;
            end
            if (leaf_bad || (root_take && !root_valid) || (reserve && !room)) fault <= 1'b1;
        end
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// K job streams on one qwen_sha256_pipeline (round robin). The schedulers bound their contexts in flight
// (K x MAX_FLY <= 120 < the pipeline's 128 credits), so the pipeline's in_ready is never low in use.
module ergo_sha_share #(
    parameter int K  = 1,
    parameter int TW = 16
)(
    input  wire              clk, rst_n, clear,
    input  wire  [K-1:0]     job_valid,
    output logic [K-1:0]     job_ready,
    input  wire  [K*512-1:0] job_block,
    input  wire  [K*256-1:0] job_state,
    input  wire  [K*TW-1:0]  job_tag,
    output logic [K-1:0]     res_valid,
    input  wire  [K-1:0]     res_ready,
    output logic [255:0]     res_state,
    output logic [TW-1:0]    res_tag
);
    localparam int KB = K > 1 ? $clog2(K) : 1;
    logic [KB-1:0] last, sel, o_src;
    logic          any, in_ready, out_valid;
    logic [TW+KB-1:0] o_tag;
    always_comb begin
        sel = '0; any = 1'b0;
        for (int i = K; i >= 1; i--) begin           // the nearest requester after `last` wins
            /* verilator lint_off UNUSEDSIGNAL */     // an int used as an index: its top bits are unused
            automatic int c = (int'(last) + i) % K;
            /* verilator lint_on UNUSEDSIGNAL */
            if (job_valid[c]) begin sel = KB'(c); any = 1'b1; end
        end
    end
    always_ff @(posedge clk)
        if (!rst_n || clear) last <= '0;
        else if (any && in_ready) last <= sel;
    always_comb begin
        job_ready = '0;
        job_ready[sel] = any && in_ready;
    end
    qwen_sha256_pipeline #(.TAG_BITS(TW + KB), .RETURN_CREDIT_LOOKAHEAD(1'b0)) sha (
        .clk, .rst_n, .clear, .in_valid(any), .in_ready,
        .block_data(job_block[512*sel +: 512]), .initial_state(job_state[256*sel +: 256]),
        .in_tag({sel, job_tag[TW*sel +: TW]}),
        .out_valid, .out_ready(res_ready[o_src]), .final_state(res_state), .out_tag(o_tag),
        /* verilator lint_off PINCONNECTEMPTY */ .busy() /* verilator lint_on PINCONNECTEMPTY */);
    assign o_src = K > 1 ? o_tag[TW +: KB] : '0;
    assign res_tag = o_tag[TW-1:0];
    always_comb begin
        res_valid = '0;
        res_valid[o_src] = out_valid;
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// A die's page check. Per lane a tree over the opened beats of each page; one tree over the lanes' roots of
// each page index; the admitted table; the compare. `grant` (one clock) says: the oldest page not yet granted,
// on every lane, met the admitted slice root. A lane releases a page only after its tag verified and its grant.
// cause (sticky, the first fault stays visible with the others): [0] a slice root differs from the admitted one
// [1] a page index outside the table  [2] the lanes' page numbers of one slice are not {rank, lane, the same
// index}  [3] the table was not the verified blocks (a block's beats without the verifier's verdict on it, a
// verdict on a block of the wrong length, or a count off at `admitted`)  [4] a scheduler fault  [5] the two compares
// of one slice disagree.
module ergo_page_check #(
    parameter int N_LANES         = 128,
    parameter int PAGE_BEATS      = 68,
    parameter int ROOT_PAGES      = 8,       // entries of the admitted table
    parameter int ROOTS_PER_BLOCK = 4,
    // The page indexes the table covers, as two runs (the layout has one large hole, below the expert regions):
    // entry t < ROOT_SPLIT is page index t; entry t >= ROOT_SPLIT is page index ROOT_HI_BASE + (t - ROOT_SPLIT).
    // ROOT_SPLIT = ROOT_PAGES (the default, -1) is one run from 0. A wrong map cannot admit a page: the index is
    // in the slice root's header, so an entry matches only the index it was made for.
    parameter int ROOT_SPLIT      = -1,
    parameter int ROOT_HI_BASE    = 0,
    parameter int HASH_SHARE      = 1,       // lanes per SHA-256 pipeline (1 = the full rate)
    parameter int LANE_SLOTS      = 16,
    parameter int SLICE_SLOTS     = 16,
    parameter int ZEROIZE_CLOCKS  = 8194
)(
    input  wire          clk, rst_n, wipe,
    input  wire  [2:0]   rank,
    input  wire  [255:0] blind,
    input  wire  [N_LANES-1:0]     lane_start,      // a lane gave a page to its opener
    output logic [N_LANES-1:0]     lane_room,       // a lane may start one more page
    input  wire  [N_LANES-1:0]     plain_valid,
    input  wire  [N_LANES-1:0]     plain_first,
    input  wire  [N_LANES*512-1:0] plain_data,
    input  wire  [N_LANES*32-1:0]  plain_page,
    output logic         grant,
    input  wire          load_valid,                // an admission data beat the verifier accepted
    input  wire  [511:0] load_data,
    input  wire          load_ok,                   // the verifier's verdict on the block being loaded (its `verified`)
    input  wire          admitted,
    output logic         table_ok,                  // the table is the admitted one; pages are being checked
    output logic [1:0]   erase_done,
    output logic [31:0]  slices_granted,            // observation
    output logic [15:0]  lane_used_max, slice_used_max,
    output logic         fault,
    output logic [5:0]   cause
);
    localparam int TW = 16;
    localparam int LV = N_LANES > 1 ? N_LANES / 2 : 1;             // pair blocks of a slice
    localparam int SS = LV >= 16 ? LV / 8 : 1;                     // slice strands
    localparam int NG = (N_LANES + HASH_SHARE - 1) / HASH_SHARE;   // lane pipelines
    localparam int RB = (ROOT_PAGES + ROOTS_PER_BLOCK - 1) / ROOTS_PER_BLOCK;
    localparam int TB = RB * (ROOTS_PER_BLOCK / 2);                // table beats: two roots each
    localparam int AW = TB > 1 ? $clog2(TB) : 1;
    localparam int FLY = HASH_SHARE == 1 ? 96 : 120 / HASH_SHARE;
    if (N_LANES > 1 && N_LANES % 2 != 0) begin : bad_lanes $fatal(1, "ergo_page_check: N_LANES is 1 or even"); end
    if (HASH_SHARE < 1 || HASH_SHARE > 32) begin : bad_share $fatal(1, "ergo_page_check: 1 <= HASH_SHARE <= 32"); end
    if (ROOTS_PER_BLOCK % 2 != 0) begin : bad_rpb $fatal(1, "ergo_page_check: ROOTS_PER_BLOCK is even"); end

    wire alive = rst_n && !wipe;

    // ---- lane trees ----
    logic [N_LANES-1:0] j_valid, j_ready, r_valid, r_ready, lroot_valid, lfault;
    logic [N_LANES*512-1:0] j_block;
    logic [N_LANES*256-1:0] j_state;
    logic [N_LANES*TW-1:0]  j_tag;
    logic [255:0] lroot [0:N_LANES-1];
    logic [31:0]  lpage [0:N_LANES-1];
    logic [15:0]  lmax  [0:N_LANES-1];
    logic [1:0]   lerase [0:N_LANES-1];
    logic         ltake;
    for (genvar g = 0; g < NG; g++) begin : grp
        localparam int K = (g + 1) * HASH_SHARE <= N_LANES ? HASH_SHARE : N_LANES - g * HASH_SHARE;
        logic [255:0] rs;
        logic [TW-1:0] rt;
        ergo_sha_share #(.K(K), .TW(TW)) share (.clk, .rst_n, .clear(wipe),
            .job_valid(j_valid[g*HASH_SHARE +: K]), .job_ready(j_ready[g*HASH_SHARE +: K]),
            .job_block(j_block[512*g*HASH_SHARE +: 512*K]), .job_state(j_state[256*g*HASH_SHARE +: 256*K]),
            .job_tag(j_tag[TW*g*HASH_SHARE +: TW*K]),
            .res_valid(r_valid[g*HASH_SHARE +: K]), .res_ready(r_ready[g*HASH_SHARE +: K]), .res_state(rs), .res_tag(rt));
        for (genvar i = 0; i < K; i++) begin : ln
            localparam int L = g * HASH_SHARE + i;
            ergo_hash_tree #(.LEAVES(PAGE_BEATS), .STRANDS(8), .SLOTS(LANE_SLOTS), .UW(32), .TW(TW), .MAX_FLY(FLY),
                             .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS)) tree (.clk, .rst_n, .clear(wipe),
                .reserve(lane_start[L]), .room(lane_room[L]),
                .leaf_valid(plain_valid[L]), .leaf_first(plain_first[L]), .leaf_data(plain_data[512*L +: 512]),
                .leaf_header({128'h4552474f2d504147452d524f4f542d31, 32'(PAGE_BEATS), plain_page[32*L +: 32], 64'd0, blind}),
                .leaf_user(plain_page[32*L +: 32]),
                .job_valid(j_valid[L]), .job_ready(j_ready[L]), .job_block(j_block[512*L +: 512]),
                .job_state(j_state[256*L +: 256]), .job_tag(j_tag[TW*L +: TW]),
                .res_valid(r_valid[L]), .res_ready(r_ready[L]), .res_state(rs), .res_tag(rt),
                .root_valid(lroot_valid[L]), .root(lroot[L]), .root_user(lpage[L]), .root_take(ltake),
                .used_max(lmax[L]), .erase_done(lerase[L]), .fault(lfault[L]));
        end
    end

    // ---- the slice tree: the lanes' roots of one page index, two per clock ----
    localparam int MW = LV > 1 ? $clog2(LV) : 1;
    logic          g_busy;
    logic [MW-1:0] g_m;
    logic [21:0]   g_p;
    logic          s_room, sj_valid, sj_ready, sr_valid, sr_ready, s_root_valid, s_fault, s_take;
    logic [511:0]  sj_block;
    logic [255:0]  sj_state, sr_state, s_root;
    logic [TW-1:0] sj_tag, sr_tag;
    logic [21:0]   s_p;
    logic [1:0]    s_erase;
    logic          order_bad;
    always_comb begin
        erase_done = 2'b11; lane_used_max = '0;
        for (int l = 0; l < N_LANES; l++) begin
            erase_done = erase_done & lerase[l];
            if (lmax[l] > lane_used_max) lane_used_max = lmax[l];
        end
        erase_done = erase_done & s_erase;
    end
    wire [21:0] p0 = lpage[0][21:0];
    always_comb begin
        order_bad = 1'b0;
        for (int l = 0; l < N_LANES; l++) if (lpage[l] != {rank, 7'(l), p0}) order_bad = 1'b1;
    end
    wire all_roots = &lroot_valid;
    wire g_first = !g_busy && all_roots && s_room && table_ok && admitted && !fault && !order_bad;
    wire g_leaf  = g_first || g_busy;
    wire [MW-1:0] g_idx = g_busy ? g_m : '0;
    wire [255:0] pair_hi = lroot[2 * int'(g_idx)];
    wire [255:0] pair_lo = N_LANES > 1 ? lroot[(2 * int'(g_idx) + 1) % N_LANES] : 256'd0;
    assign ltake = g_leaf && int'(g_idx) == LV - 1;
    ergo_hash_tree #(.LEAVES(LV), .STRANDS(SS), .SLOTS(SLICE_SLOTS), .UW(22), .TW(TW), .MAX_FLY(96),
                     .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS)) stree (.clk, .rst_n, .clear(wipe),
        .reserve(1'b0), .room(s_room), .leaf_valid(g_leaf), .leaf_first(g_first), .leaf_data({pair_hi, pair_lo}),
        .leaf_header({128'h4552474f2d534c4943452d524f4f5431, 32'(N_LANES), rank, 7'd0, p0, 320'd0}), .leaf_user(p0),
        .job_valid(sj_valid), .job_ready(sj_ready), .job_block(sj_block), .job_state(sj_state), .job_tag(sj_tag),
        .res_valid(sr_valid), .res_ready(sr_ready), .res_state(sr_state), .res_tag(sr_tag),
        .root_valid(s_root_valid), .root(s_root), .root_user(s_p), .root_take(s_take),
        .used_max(slice_used_max), .erase_done(s_erase), .fault(s_fault));
    ergo_sha_share #(.K(1), .TW(TW)) sshare (.clk, .rst_n, .clear(wipe), .job_valid(sj_valid), .job_ready(sj_ready),
        .job_block(sj_block), .job_state(sj_state), .job_tag(sj_tag), .res_valid(sr_valid), .res_ready(sr_ready),
        .res_state(sr_state), .res_tag(sr_tag));
    wire unused_gp = ^g_p;
    always_ff @(posedge clk)
        if (!alive) begin g_busy <= 1'b0; g_m <= '0; g_p <= '0; end
        else if (g_leaf) begin
            if (g_first) g_p <= p0;
            if (int'(g_idx) == LV - 1) begin g_busy <= 1'b0; g_m <= '0; end
            else begin g_busy <= 1'b1; g_m <= g_idx + 1'b1; end
        end

    // ---- the admitted table: the root blocks' beats, each block counted only on the verifier's verdict ----
    // A beat is written to entry {blocks_ok, bib}: beat bib of block blocks_ok, the
    // first block without a verdict. The verifier's verdict on that block (load_ok rising: awic_root_block_verifier's
    // `verified`, which rises once per block after its digest has matched the digest ROM) commits the block:
    // blocks_ok + 1, only if exactly PAIRS beats of it came. table_ok needs `admitted`, RB verdicts and TB beats, and
    // a slice is granted only on table_ok, so no root is used before its block's verdict. A beat past PAIRS before a
    // verdict, a verdict with fewer, a verdict and a beat in one clock or a count that is off at `admitted` raise
    // count_bad (cause[3]). load_ok is taken as rising only after it has been seen low (ok_q resets to 1), so a level
    // left high from before a reset or zeroize is not a verdict. A verifier changed to retry a failed block must also
    // restart bib: as built, a retry here is a fault (the die stops), never a bypass.
    localparam int PAIRS = ROOTS_PER_BLOCK / 2;
    logic [255:0] tab_e [0:TB-1], tab_o [0:TB-1];     // roots 2n and 2n + 1 of table beat n
    logic [31:0]  load_cnt, blocks_ok, bib;
    logic         locked, count_bad, ok_q;
    wire          taking  = load_valid && !locked && !admitted;
    wire          verdict = load_ok && !ok_q && !locked && !admitted;
    wire          load_we = alive && taking && bib < 32'(PAIRS) && blocks_ok < 32'(RB);
    wire  [AW-1:0] waddr  = AW'(blocks_ok * 32'(PAIRS) + bib);   // < TB whenever load_we
    always_ff @(posedge clk) if (load_we) begin
        tab_e[waddr] <= load_data[511:256];
        tab_o[waddr] <= load_data[255:0];
    end
    always_ff @(posedge clk)
        if (!alive) begin
            load_cnt <= '0; blocks_ok <= '0; bib <= '0; ok_q <= 1'b1; locked <= 1'b0; count_bad <= 1'b0; table_ok <= 1'b0;
        end else begin
            ok_q <= load_ok;
            if (taking) begin
                load_cnt <= load_cnt + 32'd1;                                          // counts every accepted beat
                if (bib < 32'(PAIRS) && blocks_ok < 32'(RB)) bib <= bib + 32'd1; else count_bad <= 1'b1;
            end
            if (verdict) begin
                if (!taking && bib == 32'(PAIRS) && blocks_ok < 32'(RB)) begin blocks_ok <= blocks_ok + 32'd1; bib <= '0; end
                else count_bad <= 1'b1;
            end
            if (admitted && !locked) begin
                locked <= 1'b1;
                if (load_cnt == 32'(TB) && blocks_ok == 32'(RB) && bib == '0) table_ok <= 1'b1; else count_bad <= 1'b1;
            end
        end

    // ---- compare: two reads of the table, two decisions ----
    typedef enum logic [2:0] {C_IDLE, C_IDX, C_A, C_B, C_END} cmp_t;
    cmp_t c_st;
    localparam int SPLIT = ROOT_SPLIT < 0 ? ROOT_PAGES : ROOT_SPLIT;
    if (SPLIT > ROOT_PAGES) begin : bad_split $fatal(1, "ergo_page_check: ROOT_SPLIT <= ROOT_PAGES"); end
    logic [255:0] tq_e, tq_o;
    logic         eq_a, range_bad, miss, split;
    logic [22:0]  t_q;               // the table entry of page index s_p
    logic         in_range;
    wire          in_lo = int'(s_p) < SPLIT;
    wire  [22:0]  hi_off = 23'(s_p) - 23'(ROOT_HI_BASE);
    wire          in_hi = int'(s_p) >= ROOT_HI_BASE && int'(hi_off) < ROOT_PAGES - SPLIT;
    always_ff @(posedge clk) begin
        t_q <= in_lo ? 23'(s_p) : 23'(SPLIT) + hi_off;
        in_range <= in_lo || in_hi;
    end
    wire [255:0]  tq = t_q[0] ? tq_o : tq_e;
    wire          eq_now = tq == s_root;
    always_ff @(posedge clk) begin tq_e <= tab_e[AW'(t_q >> 1)]; tq_o <= tab_o[AW'(t_q >> 1)]; end
    assign s_take = c_st == C_END;
    always_ff @(posedge clk)
        if (!alive) begin
            c_st <= C_IDLE; eq_a <= 1'b0; grant <= 1'b0; range_bad <= 1'b0; miss <= 1'b0; split <= 1'b0; slices_granted <= '0;
        end else begin
            grant <= 1'b0;
            case (c_st)
                C_IDLE: if (s_root_valid && !fault) c_st <= C_IDX;          // t_q, in_range are registered from s_p
                C_IDX:  if (!in_range) begin range_bad <= 1'b1; c_st <= C_IDLE; end else c_st <= C_A;
                C_A:    begin eq_a <= eq_now; c_st <= C_B; end
                C_B:    begin
                            if (eq_a && eq_now) begin grant <= 1'b1; slices_granted <= slices_granted + 32'd1; c_st <= C_END; end
                            else if (eq_a != eq_now) begin split <= 1'b1; c_st <= C_IDLE; end
                            else begin miss <= 1'b1; c_st <= C_IDLE; end
                        end
                default: c_st <= C_IDLE;
            endcase
        end
    logic order_q, sched_q;
    always_ff @(posedge clk)
        if (!alive) begin order_q <= 1'b0; sched_q <= 1'b0; end
        else begin
            if (!g_busy && all_roots && table_ok && order_bad) order_q <= 1'b1;
            if ((|lfault) || s_fault) sched_q <= 1'b1;
        end
    assign cause = {split, sched_q, count_bad, order_q, range_bad, miss};
    assign fault = |cause;
endmodule
`default_nettype wire
