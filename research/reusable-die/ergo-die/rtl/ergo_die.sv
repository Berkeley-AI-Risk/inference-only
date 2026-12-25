// ergo_die: the streaming core of one die of the 8-die Ergo board.
//
// The parts (DESIGN.md):
//
//   ready signals    The consumer shows the region at
//                    its head (role, layer, slot, user) and starts it when the part that feeds it says it is ready:
//                    the vector path for MAC and data regions (its input codes are complete and its output store is
//                    free), the K/V path for K and V regions. The clock count is kept for statistics only.
//   K/V              The staging buffer and the attention unit are in the K/V path. K/V record beats go out in
//                    lockstep to the K/V path (ergo_kv_path), which opens and verifies them, replaces the newest
//                    record by the bypass and feeds the attention unit. Each K or V region is announced to the K/V
//                    path when it is appended (layer, kind, user, position, records, base). K/V regions are in one
//                    K/V area (kv_base ..), a ring of WIN records per user and kind on sliding layers.
//   data regions     Layer const pages (role 16), expert const pages (17), the embedding page (14) and the router's
//                    gate rows (4) are handed to the vector path beat by beat (all lanes' beats at once).
//   lanes            The lane MAC is ergo_lane_mac (48 bits; FP4, native BF16, INT8, INT16; per-block activation
//                    exponents). The activation codes of a beat come from the vector path's code store, addressed
//                    one clock ahead (act_role/slot/beat_next); the region bound of a BF16 region comes from the
//                    layer's const page through the vector path (bf_lsb).
//   layout           Region kinds are 3 bits, roles 5 bits; no gap or dependency fields. The sequencer appends, per
//                    layer: const, QKV, K_u/V_u per user, O, then dense up/down or router, shared up/down and, when
//                    the route arrives, every chosen expert's up region, then for each its const page and its down
//                    region; after the last layer the final const region and the head. The embedding is F32,
//                    sharded: one page per user holds the token's row.
//   end of session   Positions are 20 bits. The sequencer takes no token at position min(ctx_max, MAX_CTX), the
//                    loaded limit under the build's: it raises ctx_full and stops with nothing of that token
//                    started.
//
// Also here: the consumer's beat accounting (rows, row beats, passes, page padding), the ring, page
// check or opener and verify before release in the lanes, the wrap-safe compares of region indexes.
//
// EXPERT_HIDE: what the memory address bus shows of the router's choice.
//   0  (default) after the route arrives the sequencer appends the regions of the chosen experts
//      only, so the page addresses name the token's experts. The memory bus is inside the package (HBM), and the
//      die link's timing is the same for every route (measured).
//   2  fixed pattern: NOT PROTECTIVE AS BUILT. It hides the route from the memory address bus but moves it to the
//      die link, which is on the board: ergo_vec starts each chosen expert's collectives when that expert's region
//      arrives, about a + 4,353 x (expert index) clocks into the layer (8 lanes), so the link's timing names the
//      route. It also leaves the multipliers idle on dummy regions (a supply-current channel, not examined). Keep
//      it off until ergo_vec issues its per-expert collectives at fixed times and every dummy region drives the
//      multipliers. What it does: in every MoE layer the
//      sequencer appends the regions of ALL experts in index order (every expert's up region, then for each expert
//      its const page and its down region), without waiting for the route and without reading it: no signal of the route reaches the sequencer or a lane's request side.
//      The number of experts is estride / eregion of the loaded layout (a running sum that ends at estride). The
//      consumer keeps the route (8 experts, ascending) and decides at the head of each expert region whether it
//      is one of them: a region of a chosen expert is used (same slot), a region of any other expert (a
//      "dummy") is streamed, checked and consumed in the same number of clocks, but is never multiplied (no mac),
//      never handed to the vector path (no data_valid, no row) and does not wait for vec_ok.
//      Time: an expert region never waits. If it is not ready at the clock it reaches the head (the route is not
//      complete, or vec_ok is low for a chosen expert), hide_fault rises and nothing more starts. The region after
//      the last expert region starts exactly HIDE_GAP clocks after that region's last beat; if it is not ready
//      then, hide_fault rises. So the consumer's timing, and with it the request times, are the same for every
//      route, or the die stops with hide_fault.
//   1  (the chosen experts plus PAD dummies) is not built: a build with EXPERT_HIDE = 1 stops at elaboration.
// One user only (as ergo_vec): with the fixed pattern every expert region is one pass; a schedule with more
// users than `groups` raises hide_bad (hide_cause[4]).
module ergo_token_seq #(
    parameter int DW = 8,                     // log2 of the region table: a window of regions between the consumer and the sequencer
    parameter int N_LANES = 128,
    parameter int PAGE_BEATS = 68,               // 68 beats = 4,352 B
    parameter int MAX_CTX = 131072,          // the build's context limit in positions (at most 1,048,576)
    parameter logic [31:0] IDX0 = 0,         // test only: reset value of the region index
    parameter int EXPERT_HIDE = 0            // 0 the chosen experts' regions; 2 every expert's regions in index order
)(
    input  logic clk, rst_n, go,
    input  logic go_n,                       // the false rail of go (pair): a token starts only on
                                             // go && !go_n. Unconnected in a bench it is 0 (then go alone).
    input  logic        cfg_we,
    input  logic [4:0]  cfg_field,
    input  logic [4:0]  cfg_role,
    input  logic [31:0] cfg_data,
    // the loaded registers, read back for ergo_layout_bind. rb_data is the
    // register that the word {field, role, data} wrote, zero-extended to 32 bits (0 for a field with no register).
    input  logic [4:0]  rb_field,
    input  logic [4:0]  rb_role,
    output logic [31:0] rb_data,
    input  logic        route_we,
    input  logic [7:0]  route_expert,
    input  logic [7:0]  route_tok,
    input  logic        route_last,
    input  logic        tok_we,              // the next step's token ids, one per user, in user order
    input  logic [31:0] tok_id,
    // The next step may enter the table only when the K/V records of this step are in memory: qk_last is the
    // vector path's pulse for the last layer's K and V of the step, kv_wr_idle the K/V writer's level.
    input  logic        qk_last, kv_wr_idle,
    // zeroize: the die's table sweep also clears the token ids and the route list; rst_n is low
    input  logic        wz_we,
    input  logic [7:0]  wz_addr,
    input  logic [31:0] cons_idx,
    output logic        d_we,
    output logic [31:0] d_idx,
    output logic [31:0] d_base, d_beats,
    output logic [15:0] d_rows,
    output logic [15:0] d_row_beats,
    output logic [7:0]  d_rep,
    output logic [2:0]  d_scale_beats,
    output logic [2:0]  d_kind,              // 0 INT8, 1 FP4, 2 data, 3 K/V records, 4 INT16, 5 BF16
    output logic signed [7:0] d_cmw,
    output logic [4:0]  d_role,              // 0 qkv 1 k 2 v 3 o 4 router 5 sh-up 6 sh-down 7 e-up 8 e-down
                                             // 9 k-global 10 v-global 11 dense-up 12 dense-down 13 head 14 emb
                                             // 16 layer const 17 expert const
    output logic [7:0]  d_layer, d_expert, d_user,
    output logic [3:0]  d_slot,              // expert regions: index of the expert in the layer's route list
    output logic [7:0]  d_sel,               // emb: token row in its page; expert const: expert in its page
    output logic [20:0] d_len,               // K/V regions: records read (up to 1,048,576)
    output logic [19:0] d_pos,               // the step's position (20 bits)
    // K/V regions are announced to the K/V path as they are appended
    output logic        reg_valid,
    input  logic        reg_ready,
    output logic        reg_glob,
    // the K/V writer asks where a record region starts (same function as the regions the sequencer appends)
    input  logic [7:0]  wq_layer, wq_user,
    input  logic        wq_kind,
    output logic [31:0] wq_base,
    output logic [31:0] wq_beats,            // and its size in beats (the K/V writer refuses a record past it)
    output logic [20:0] ctx_max_o,
    output logic        ctx_full,            // the next position is ctx_max: the session has ended
    output logic        seq_done,
    // the token id the embedding lookup of the next step reads, in the clock it reads it (one clock
    // per user and step; tok_use_last with the step's last user), for the die link's share binding
    output logic        tok_use, tok_use_last,
    output logic [31:0] tok_use_id,
    output logic        hide_bad             // EXPERT_HIDE = 2, sticky: the loaded schedule cannot run under the fixed pattern
);
    localparam bit HIDE = EXPERT_HIDE == 2;
    localparam int CH  = 1024 / N_LANES;                 // channels of an 8,192-vector a lane owns
    localparam int VB  = (CH * 4 >= 64) ? CH * 4 / 64 : 1;   // beats of one const vector per lane
    localparam int TPP = PAGE_BEATS * 64 / (CH * 4);     // embedding rows per page and lane
    localparam int EPP = PAGE_BEATS / VB;                // expert const vectors per page
    logic clear_list;
    logic [31:0] t_off [0:31], t_beats [0:31];
    logic [15:0] t_rows [0:31], t_rb [0:31];
    logic [7:0]  t_rep [0:31];
    logic [2:0]  t_sb [0:31];
    logic [2:0]  t_kind [0:31];
    logic signed [7:0] t_cmw [0:31];
    logic [31:0] layer_stride, ebase, estride, eregion, n_layers, groups;
    logic [31:0] l0_base, moe_base, head_base, emb_base, n_tokens, users;
    logic [31:0] dense_layers, l0_stride;   // leading dense layers (Ergo: 1) and their stride; dense models: all layers
    logic        glob_all;                  // every layer attends the whole context (dense models)
    logic [31:0] pos0;                      // test only: position of the first step
    logic [31:0] lconst_base, econst_base, econst_stride, kv_base, kv_s, kv_d, ctx_max;
    always_ff @(posedge clk) if (cfg_we) case (cfg_field)
        0: t_off[cfg_role] <= cfg_data;   1: t_beats[cfg_role] <= cfg_data;
        2: t_rows[cfg_role] <= cfg_data[15:0];  3: t_rb[cfg_role] <= cfg_data[15:0];  4: t_rep[cfg_role] <= cfg_data[7:0];
        5: t_sb[cfg_role] <= cfg_data[2:0];  6: t_kind[cfg_role] <= cfg_data[2:0];  7: t_cmw[cfg_role] <= cfg_data[7:0];
        8: layer_stride <= cfg_data;  9: ebase <= cfg_data;  10: estride <= cfg_data;  11: eregion <= cfg_data;
        12: n_layers <= cfg_data;  13: groups <= cfg_data;
        14: l0_base <= cfg_data;  15: moe_base <= cfg_data;  16: head_base <= cfg_data;  17: emb_base <= cfg_data;
        18: n_tokens <= cfg_data;  19: users <= cfg_data;
        20: dense_layers <= cfg_data;  21: l0_stride <= cfg_data;  22: glob_all <= cfg_data[0];
        23: pos0 <= cfg_data;
        24: lconst_base <= cfg_data;  25: econst_base <= cfg_data;  26: econst_stride <= cfg_data;
        27: kv_base <= cfg_data;  28: kv_s <= cfg_data;  29: kv_d <= cfg_data;  30: ctx_max <= cfg_data;
        default: ;
    endcase
    always_comb case (rb_field)
        0: rb_data = t_off[rb_role];   1: rb_data = t_beats[rb_role];
        2: rb_data = 32'(t_rows[rb_role]);  3: rb_data = 32'(t_rb[rb_role]);  4: rb_data = 32'(t_rep[rb_role]);
        5: rb_data = 32'(t_sb[rb_role]);  6: rb_data = 32'(t_kind[rb_role]);  7: rb_data = {24'd0, t_cmw[rb_role]};
        8: rb_data = layer_stride;  9: rb_data = ebase;  10: rb_data = estride;  11: rb_data = eregion;
        12: rb_data = n_layers;  13: rb_data = groups;
        14: rb_data = l0_base;  15: rb_data = moe_base;  16: rb_data = head_base;  17: rb_data = emb_base;
        18: rb_data = n_tokens;  19: rb_data = users;
        20: rb_data = dense_layers;  21: rb_data = l0_stride;  22: rb_data = {31'd0, glob_all};
        23: rb_data = pos0;
        24: rb_data = lconst_base;  25: rb_data = econst_base;  26: rb_data = econst_stride;
        27: rb_data = kv_base;  28: rb_data = kv_s;  29: rb_data = kv_d;  30: rb_data = ctx_max;
        default: rb_data = 32'd0;
    endcase
    // the limit in force: the loaded one, never above the build's and never above what the layout's global K/V
    // region holds (role 9's template), so no token is ever computed from a truncated history
    wire [31:0] cap_glob = 32'(t_rows[5'd9]) * N_LANES;
    wire [31:0] ctx_lim0 = (ctx_max > 32'(MAX_CTX)) ? 32'(MAX_CTX) : ctx_max;
    wire [31:0] ctx_lim = (cap_glob != 0 && cap_glob < ctx_lim0) ? cap_glob : ctx_lim0;
    assign ctx_max_o = ctx_lim[20:0];
    if (MAX_CTX < 1 || MAX_CTX > 1048576) $fatal(1, "ergo_token_seq: MAX_CTX must be 1..1,048,576");
    if (EXPERT_HIDE != 0 && EXPERT_HIDE != 2) begin : bad_hide $fatal(1, "ergo_token_seq: EXPERT_HIDE must be 0 or 2 (1 is not built)"); end

    // routing list of the current layer
    logic [7:0] rl_e [0:255];
    logic [7:0] rl_t [0:255];
    // rl_e / EPP and rl_e % EPP, made when the entry is written (route_expert is a register of ergo_vec). Doing
    // the divide in put()'s clock would make a long path into d_base.
    logic [7:0] rl_pg [0:255];
    logic [7:0] rl_sl [0:255];
    logic [8:0] rl_n;
    logic        rl_full;
    always_ff @(posedge clk) begin
        if (!rst_n) begin rl_n <= 0; rl_full <= 0; end
        else begin
            if (route_we && !HIDE) begin        // fixed pattern: the sequencer never holds the route (the consumer does)
                rl_e[8'(rl_n)] <= route_expert; rl_t[8'(rl_n)] <= route_tok;
                rl_pg[8'(rl_n)] <= 8'(32'(route_expert) / EPP); rl_sl[8'(rl_n)] <= 8'(32'(route_expert) % EPP);
                rl_n <= rl_n + 1;
                if (route_last) rl_full <= 1;
            end
            if (clear_list) begin rl_n <= 0; rl_full <= 0; end
        end
        if (wz_we) begin rl_e[wz_addr] <= '0; rl_t[wz_addr] <= '0; rl_pg[wz_addr] <= '0; rl_sl[wz_addr] <= '0; end
    end
    // token ids of the next step
    logic [31:0] tk [0:255];
    logic [8:0]  tk_n;
    logic        tk_clear;
    always_ff @(posedge clk) begin
        if (!rst_n) tk_n <= 0;
        else begin
            if (tok_we) begin tk[8'(tk_n)] <= tok_id; tk_n <= tk_n + 1; end
            if (tk_clear) tk_n <= 0;
        end
        if (wz_we) tk[wz_addr] <= '0;
    end

    typedef enum logic [4:0] {S_IDLE, S_TOK, S_EMB, S_LC, S_QKV, S_K, S_V, S_O, S_DUP, S_DDN, S_RTR, S_SUP, S_SDN,
                              S_WAIT, S_UPS, S_EC, S_DNS, S_FC, S_HEAD, S_DONE, S_FULL, S_KV1, S_KV2,
                              S_HUP, S_HEC, S_HDN} st_t;   // the last three: EXPERT_HIDE = 2 only
    st_t st;
    logic [31:0] L, idx, i, u, tok;
    // TIMING: every value put() writes
    // is computed from registers in at most one multiply or one add chain. The step's position is a register
    // (pos0 + tok, stepped with tok); the K/V regions' record counts are computed once per token in S_KV1 / S_KV2;
    // the two divides by a register or a non-power-of-two constant (the token's embedding page, tk / TPP, and the
    // expert regions' repeat count, ceil(rl_t / groups)) use one iterative divider (32 clocks each: once per user
    // and token, twice per routed expert and layer, behind the lanes' streaming of the experts before it).
    logic [31:0] pos;
    // Layer bases as running sums (L * stride in put()'s clock would be a long path): set when L is set to 0, stepped with L, so each equals its product form mod 2^32:
    //   lb  = dense ? l0_base + L * l0_stride : moe_base + (L - dense_layers) * layer_stride
    //   lc  = lconst_base + L * t_beats[16]     eb = ebase + L * estride     ec = econst_base + L * econst_stride
    //   kvl = kv_base + L * kv_s + (glob_all ? 0 : (L >> 2) * kv_d)
    // kv_cur walks the K/V entries of a layer (K0, V0, K1, V1, ...: kvl + j * t_beats[glob ? 9 : 1]); ex_off is the
    // expert's region offset rl_e * eregion, from e_q latched at the divider's start (ready long before it ends).
    // They follow the configuration at the token's start: the configuration is not rewritten during a run.
    logic [31:0] lb, lc, eb, ec, kvl, kv_cur, ex_off;
    logic [7:0]  e_q;
    // EXPERT_HIDE = 2: the walk over all experts, e = i. hx = e * eregion and hx_n = hx + eregion as running sums (the
    // walk ends when hx_n reaches estride, the layout's size of a layer's expert area, or at expert 255);
    // hsl = e % EPP and hpo = (e / EPP) * PAGE_BEATS, the expert's vector in its const page and the page's offset.
    logic [31:0] hx, hx_n, hpo;
    logic [7:0]  hsl;
    wire         hx_last = hx_n == estride || i[7:0] == 8'd255;
    // K/V record counts of this token for the four K/V roles (index {global, V}: roles 1, 2, 9, 10)
    logic [31:0] kv_n [0:3], kv_rows [0:3], kv_bt [0:3];
    function automatic logic [1:0] kvk(input logic [4:0] r);
        return {r == 5'd9 || r == 5'd10, r == 5'd2 || r == 5'd10};
    endfunction
    function automatic logic [4:0] kvr_of(input logic [1:0] k);
        return k[1] ? (k[0] ? 5'd10 : 5'd9) : (k[0] ? 5'd2 : 5'd1);
    endfunction
    // the iterative divider: restoring, one quotient bit per clock (dv_a / dv_b, quotient dv_q, remainder dv_r)
    logic [31:0] dv_a, dv_b, dv_q, dv_r;
    logic [5:0]  dv_n;
    logic        dv_busy, dv_done;
    wire  [32:0] dv_r1 = {dv_r, dv_a[31]};
    wire glob = glob_all || (L % 4) == 3;
    wire dense = L < dense_layers;
    // an entry is appended only when the table has room and no K/V announce is pending (the announce is the
    // registered entry itself). Not `!reg_valid || reg_ready`: the K/V path's reg_ready (its announce check of
    // reg_pos, reg_len and the last announce) in the same clock as idx's update would be a long path. It costs one clock after each announce, and none if
    // the sequencer is ahead of the consumer.
    wire space = (idx - cons_idx) < (32'd1 << DW) - 8 && !reg_valid;
    // K/V area: per layer a block of users x {K, V}. A sliding block is kv_s beats and a global one kv_s + kv_d;
    // with glob_all the layout gives kv_s the global size and kv_d = 0.
    function automatic logic [31:0] kv_of(input logic [31:0] lay, input logic kind, input logic [31:0] usr);
        logic g;
        g = glob_all || (lay % 4) == 3;
        return kv_base + lay * kv_s + (glob_all ? 32'd0 : (lay >> 2) * kv_d) + (2 * usr + 32'(kind)) * t_beats[g ? 5'd9 : 5'd1];
    endfunction
    assign wq_base = kv_of(32'(wq_layer), wq_kind, 32'(wq_user));
    assign wq_beats = t_beats[(glob_all || (wq_layer % 8'd4) == 8'd3) ? 5'd9 : 5'd1];
    // one table entry from role r's template
    assign tok_use = rst_n && st == S_EMB && !dv_busy && !dv_done;     // the clock of div_start(tk[u], ..) below
    assign tok_use_last = u + 1 == users;
    assign tok_use_id = tk[8'(u)];
    task automatic div_start(input logic [31:0] a, input logic [31:0] b);
        dv_a <= a; dv_b <= b; dv_q <= '0; dv_r <= '0; dv_n <= 6'd32; dv_busy <= 1'b1; dv_done <= 1'b0;
    endtask
    // the layer bases of layer L + 1 (assigned with L <= L + 1 in S_DDN and S_DNS)
    wire [31:0] lb_nx  = (L + 1 < dense_layers) ? lb + l0_stride : (L + 1 == dense_layers) ? moe_base : lb + layer_stride;
    wire [31:0] kvl_nx = kvl + kv_s + ((!glob_all && ((L + 1) % 4) == 0) ? kv_d : 32'd0);
    task automatic put(input logic [4:0] r, input logic [31:0] base, input logic [7:0] rep, input logic [7:0] ex,
                       input logic [7:0] usr, input logic [3:0] slot, input logic [7:0] sel);
        // K/V regions hold one record per position attended: min(position + 1, the template's capacity), so a
        // short context reads only the records that exist. Every other region is its template.
        logic kvr;
        logic [31:0] n, rows;
        kvr = r == 5'd1 || r == 5'd2 || r == 5'd9 || r == 5'd10;
        n = kv_n[kvk(r)]; rows = kv_rows[kvk(r)];   // S_KV1 / S_KV2 of this token
        d_we <= 1; d_idx <= idx; d_layer <= 8'(L); d_expert <= ex; d_user <= usr; d_slot <= slot; d_sel <= sel;
        d_role <= r; d_base <= base; d_beats <= kvr ? kv_bt[kvk(r)] : t_beats[r];
        d_rows <= kvr ? 16'(rows) : t_rows[r]; d_row_beats <= t_rb[r]; d_len <= kvr ? 21'(n) : 21'd0;
        d_rep <= rep; d_scale_beats <= t_sb[r]; d_kind <= t_kind[r]; d_cmw <= t_cmw[r]; d_pos <= 20'(pos);
        reg_valid <= kvr; reg_glob <= r == 5'd9 || r == 5'd10;
        idx <= idx + 1;
    endtask
    logic await_kv;
    logic [2:0] await_n;
    always_ff @(posedge clk) begin
        d_we <= 0; clear_list <= 0; tk_clear <= 0;
        if (reg_valid && reg_ready) reg_valid <= 0;
        // a few clocks after the last layer's K and V left the vector path, the writer's idle level is current
        if (qk_last) await_n <= 3'd7;
        else if (await_n != 0) begin await_n <= await_n - 3'd1; if (await_n == 3'd1) await_kv <= 0; end
        if (dv_busy) begin                    // one quotient bit per clock
            if (dv_r1 >= {1'b0, dv_b}) begin dv_r <= 32'(dv_r1 - {1'b0, dv_b}); dv_q <= {dv_q[30:0], 1'b1}; end
            else begin dv_r <= dv_r1[31:0]; dv_q <= {dv_q[30:0], 1'b0}; end
            dv_a <= dv_a << 1; dv_n <= dv_n - 6'd1;
            if (dv_n == 6'd1) begin dv_busy <= 1'b0; dv_done <= 1'b1; end
        end
        ex_off <= 32'(e_q) * eregion;          // settles in the 32 clocks of the divide that follows e_q's load
        if (!rst_n) begin
            st <= S_IDLE; L <= 0; idx <= IDX0; i <= 0; u <= 0; tok <= 0; seq_done <= 0; ctx_full <= 0; reg_valid <= 0;
            await_kv <= 0; await_n <= 0; pos <= '0; dv_busy <= 1'b0; dv_done <= 1'b0; dv_a <= '0; dv_b <= '0; dv_q <= '0; dv_r <= '0; dv_n <= '0;
            for (int k = 0; k < 4; k++) begin kv_n[k] <= '0; kv_rows[k] <= '0; kv_bt[k] <= '0; end
            lb <= '0; lc <= '0; eb <= '0; ec <= '0; kvl <= '0; kv_cur <= '0; ex_off <= '0; e_q <= '0;
            hx <= '0; hx_n <= '0; hpo <= '0; hsl <= '0;
        end else case (st)
            S_IDLE: begin pos <= pos0; if (go && !go_n) st <= S_TOK; end   // tok is 0 here (reset); pos follows a late pos0 write
            S_TOK: if (pos >= ctx_lim) begin st <= S_FULL; ctx_full <= 1; end
                   else if (32'(tk_n) >= users && !await_kv && kv_wr_idle) begin st <= S_KV1; u <= 0; await_kv <= 1; end
            S_KV1: begin                      // records attended per K/V role: min(position + 1, the role's capacity)
                for (int k = 0; k < 4; k++) begin
                    logic [31:0] cap;
                    cap = 32'(t_rows[kvr_of(2'(k))]) * N_LANES;   // N_LANES is a power of two: a shift
                    kv_n[k] <= (pos + 1 < cap) ? pos + 1 : cap;
                end
                st <= S_KV2;
            end
            S_KV2: begin                      // rows (N_LANES records each) and beats of each K/V region
                for (int k = 0; k < 4; k++) begin
                    logic [31:0] rw;
                    rw = (kv_n[k] + N_LANES - 1) / N_LANES;     // a shift
                    kv_rows[k] <= rw; kv_bt[k] <= 32'(rw[15:0]) * 32'(t_rb[kvr_of(2'(k))]);   // rows <= t_rows: 16 x 16 bits
                end
                st <= S_EMB;
            end
            S_EMB: if (!dv_busy && !dv_done) div_start(tk[8'(u)], 32'(TPP));   // the token's page and row in it
                   else if (dv_done && space) begin   // the page holding the token's F32 row (TPP rows per page and lane)
                put(5'd14, emb_base + dv_q * PAGE_BEATS, 8'd1, 0, 8'(u), 0, 8'(dv_r));
                dv_done <= 1'b0;
                if (u + 1 == users) begin st <= S_LC; tk_clear <= 1; L <= 0; lb <= dense_layers != 0 ? l0_base : moe_base; lc <= lconst_base; eb <= ebase; ec <= econst_base; kvl <= kv_base; end else u <= u + 1;
            end
            S_LC: if (space) begin put(5'd16, lc, 8'd1, 0, 0, 0, 0); st <= S_QKV; end
            S_QKV: if (space) begin put(5'd0, lb + t_off[0], t_rep[0], 0, 0, 0, 0); u <= 0; kv_cur <= kvl; st <= S_K; end
            S_K: if (space) begin
                put(glob ? 5'd9 : 5'd1, kv_cur, 8'd1, 0, 8'(u), 0, 0); kv_cur <= kv_cur + t_beats[glob ? 5'd9 : 5'd1];
                st <= S_V;
            end
            S_V: if (space) begin
                put(glob ? 5'd10 : 5'd2, kv_cur, 8'd1, 0, 8'(u), 0, 0); kv_cur <= kv_cur + t_beats[glob ? 5'd9 : 5'd1];
                if (u + 1 == users) st <= S_O; else begin u <= u + 1; st <= S_K; end
            end
            S_O: if (space) begin put(5'd3, lb + t_off[3], t_rep[3], 0, 0, 0, 0); st <= dense ? S_DUP : S_RTR; end
            S_DUP: if (space) begin put(5'd11, lb + t_off[11], t_rep[11], 0, 0, 0, 0); st <= S_DDN; end
            S_DDN: if (space) begin
                put(5'd12, lb + t_off[12], t_rep[12], 0, 0, 0, 0);
                if (L + 1 == n_layers) st <= S_FC; else begin L <= L + 1; lb <= lb_nx; lc <= lc + t_beats[16]; eb <= eb + estride; ec <= ec + econst_stride; kvl <= kvl_nx; st <= S_LC; end
            end
            S_RTR: if (space) begin put(5'd4, lb + t_off[4], t_rep[4], 0, 0, 0, 0); st <= S_SUP; end
            S_SUP: if (space) begin put(5'd5, lb + t_off[5], t_rep[5], 0, 0, 0, 0); st <= S_SDN; end
            S_SDN: if (space) begin
                put(5'd6, lb + t_off[6], t_rep[6], 0, 0, 0, 0);
                if (HIDE) begin st <= S_HUP; i <= 0; hx <= '0; hx_n <= eregion; end   // no wait for the route
                else st <= S_WAIT;
            end
            S_WAIT: if (rl_full) begin st <= S_UPS; i <= 0; end
            S_UPS: if (!dv_busy && !dv_done) begin div_start(32'(rl_t[8'(i)]) + groups - 1, groups); e_q <= rl_e[8'(i)]; end   // ceil(rl_t / groups)
                   else if (dv_done && space) begin
                put(5'd7, eb + ex_off + t_off[7],
                    8'(dv_q), rl_e[8'(i)], 0, 4'(i), 0);
                dv_done <= 1'b0;
                if (i + 1 == 32'(rl_n)) begin st <= S_EC; i <= 0; end else i <= i + 1;
            end
            S_EC: if (space) begin            // the page with this expert's output-norm scale, then its down rows
                put(5'd17, ec + 32'(rl_pg[8'(i)]) * PAGE_BEATS, 8'd1,
                    rl_e[8'(i)], 0, 4'(i), rl_sl[8'(i)]);
                st <= S_DNS;
            end
            S_DNS: if (!dv_busy && !dv_done) begin div_start(32'(rl_t[8'(i)]) + groups - 1, groups); e_q <= rl_e[8'(i)]; end
                   else if (dv_done && space) begin
                put(5'd8, eb + ex_off + t_off[8],
                    8'(dv_q), rl_e[8'(i)], 0, 4'(i), 0);
                dv_done <= 1'b0;
                if (i + 1 == 32'(rl_n)) begin
                    clear_list <= 1; i <= 0;
                    if (L + 1 == n_layers) st <= S_FC; else begin L <= L + 1; lb <= lb_nx; lc <= lc + t_beats[16]; eb <= eb + estride; ec <= ec + econst_stride; kvl <= kvl_nx; st <= S_LC; end
                end else begin i <= i + 1; st <= S_EC; end
            end
            // EXPERT_HIDE = 2 (S_SDN goes here, never to S_WAIT): every expert's up region in index order, then for
            // every expert its const page and its down region. d_expert = e; the slot is the consumer's to give.
            S_HUP: if (space) begin
                put(5'd7, eb + hx + t_off[7], 8'd1, 8'(i), 0, 4'd0, 0);
                if (hx_last) begin st <= S_HEC; i <= 0; hx <= '0; hx_n <= eregion; hpo <= '0; hsl <= '0; end
                else begin i <= i + 1; hx <= hx_n; hx_n <= hx_n + eregion; end
            end
            S_HEC: if (space) begin put(5'd17, ec + hpo, 8'd1, 8'(i), 0, 4'd0, hsl); st <= S_HDN; end
            S_HDN: if (space) begin
                put(5'd8, eb + hx + t_off[8], 8'd1, 8'(i), 0, 4'd0, 0);
                if (hx_last) begin
                    i <= 0;
                    if (L + 1 == n_layers) st <= S_FC; else begin L <= L + 1; lb <= lb_nx; lc <= lc + t_beats[16]; eb <= eb + estride; ec <= ec + econst_stride; kvl <= kvl_nx; st <= S_LC; end
                end else begin
                    i <= i + 1; hx <= hx_n; hx_n <= hx_n + eregion; st <= S_HEC;
                    if (32'(hsl) + 1 == EPP) begin hsl <= '0; hpo <= hpo + PAGE_BEATS; end else hsl <= hsl + 8'd1;
                end
            end
            S_FC: if (space) begin put(5'd16, lc + t_beats[16], 8'd1, 0, 0, 0, 0); L <= n_layers; st <= S_HEAD; end   // L = n_layers - 1 here
            S_HEAD: if (space) begin
                put(5'd13, head_base + t_off[13], t_rep[13], 0, 0, 0, 0);
                if (n_tokens != 0 && tok + 1 == n_tokens) st <= S_DONE; else begin tok <= tok + 1; pos <= pos + 1; L <= 0; st <= S_TOK; end
            end
            S_DONE: seq_done <= 1;
            default: ;                        // S_FULL: the session has ended; only a reset or zeroize leaves it
        endcase
    end
    // EXPERT_HIDE = 2: a schedule the fixed pattern cannot run. Every expert region is one pass, which is right only
    // while no expert can have more than `groups` tokens (users <= groups); and the walk must end at estride, not at
    // the index bound (estride a whole number of at most 256 expert regions).
    always_ff @(posedge clk) begin
        if (!rst_n) hide_bad <= 1'b0;
        else if (HIDE && ((st == S_SDN && users > groups) || ((st == S_HUP || st == S_HDN) && i[7:0] == 8'd255 && hx_n != estride)))
            hide_bad <= 1'b1;
    end
endmodule

module ergo_die #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 68,               // 68 beats = 4,352 B
    parameter int VERIFY_LAT = 40,
    parameter int ACC_BITS   = 48,
    parameter int BF_FORM    = 2,              // BF16 lane rounding: 0 floor, 1 round half up, 2 two-stage half up ("rhu2")
    parameter int DW         = 8,               // log2 of the region table (a register file read by every lane)
    parameter int MAX_CTX    = 131072,         // the build's context limit in positions
    // OPENER = 1: every lane is ergo_stream_lane_open (the hardened AES-256-GCM page opener at PAGE_BEATS,
    // keyed and wiped by ergo_controls). OPENER = 0: ergo_stream_lane with the harness fold check.
    // Test only: reset value of the region indexes, to cross their 32-bit wrap in a short simulation. IDX0 != 0
    // needs OPENER = 0.
    parameter logic [31:0] IDX0 = 0,
    parameter bit OPENER     = 0,
    parameter bit VERIFY_BUFFER = 1,
    parameter int RXQ        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    // Unbound until the build supplies the Ergo model and layout commitments.
    parameter logic [255:0] MODEL  = 256'b0,
    parameter logic [255:0] LAYOUT = 256'b0,
    // 0 = the chosen experts' regions only; 2 = every expert's regions in index order, whatever the route
    // (the header of this file). HIDE_GAP: with EXPERT_HIDE = 2, the clocks from the last beat of a layer's last
    // expert region to the start of the region after it, the same for every route. It must cover the vector path's
    // longest tail after a chosen expert's down region (ergo_vec's program steps 41 to 48 for eight experts in
    // adjacent regions, plus its step 1): 8 x (852 + 72 + 2) + 78 + 852 + 75 + 1 + 7 = 8,421 clocks as read from
    // ergo_vec.sv with VW = 16 and 583 clocks per one-word collective; 12,288 leaves 46% over that.
    parameter int EXPERT_HIDE = 0,
    parameter int HIDE_GAP    = 12288,
    // ROOT_CHECK = 1 (with OPENER = 1): a lane releases a weight page only when its tag has verified AND
    // ergo_page_check (rtl/ergo_page_audit.sv) has found the page's slice root in the admitted table of
    // ROOT_PAGES slice roots (one per page index; ergo_controls' ROOT_PAGES and ROOTS_PER_BLOCK). A page that
    // differs is never released and `fault` rises. 0 = the tag alone. HASH_SHARE = lanes per SHA-256 pipeline:
    // 1 keeps the openers' full rate (N_LANES + 1 pipelines); a larger value shares them between lanes.
    parameter bit ROOT_CHECK      = 1,
    parameter int ROOT_PAGES      = 134705,
    parameter int ROOTS_PER_BLOCK = 1024,
    parameter int ROOT_SPLIT      = -1,      // ergo_page_check's map from page index to table entry (two runs)
    parameter int ROOT_HI_BASE    = 0,
    parameter int HASH_SHARE      = 1
)(
    input  logic clk, rst_n, go,
    input  logic go_n,                       // the false rail of go: ergo_controls' run pair carried to its point of use.
                                             // Here go is used as go && !go_n; go == go_n is a fault.
    // inference-only controls (ergo_controls; tied off by a timing testbench when OPENER = 0)
    input  logic        lane_session_n, lane_key_valid,
    input  logic [255:0] lane_key,
    output logic [N_LANES-1:0] lane_key_ready,
    input  logic [2:0]  link_rank,             // the rank bound at the link handshake: page_base = {rank, lane} << 22 (CONTROLS.md section 3)
    input  logic        wipe,                  // ergo_controls zeroize
    output logic [1:0]  erase_done,            // every lane's ring sweep is complete (two lines)
    output logic [N_LANES-1:0] lane_faults, open_faults,
    input  logic        cfg_we,
    input  logic [4:0]  cfg_field,
    input  logic [4:0]  cfg_role,
    input  logic [31:0] cfg_data,
    input  logic [4:0]  rb_field,            // ergo_token_seq's read-back of the loaded schedule registers
    input  logic [4:0]  rb_role,
    output logic [31:0] rb_data,
    input  logic        route_we,
    input  logic [7:0]  route_expert, route_tok,
    input  logic        route_last,
    input  logic        tok_we,
    input  logic [31:0] tok_id,
    input  logic        qk_last, kv_wr_idle,   // see ergo_token_seq
    // HBM read ports
    output logic [N_LANES-1:0]        req_valid,
    output logic [N_LANES-1:0]        req_tag,
    output logic [N_LANES*32-1:0]     req_addr,
    input  logic [N_LANES-1:0]        rsp_valid,
    input  logic [N_LANES-1:0]        rsp_tag,
    input  logic [N_LANES*512-1:0]    rsp_data,
    // the region at the consumer's head, and whether its feeder is ready
    output logic        q_valid,               // a region is waiting to start
    output logic [4:0]  q_role,
    output logic [2:0]  q_kind,
    output logic [7:0]  q_layer, q_user,
    output logic [3:0]  q_slot,
    output logic [19:0] q_pos,
    input  logic        vec_ok,                // MAC and data regions
    input  logic        kv_ok,                 // K and V regions
    output logic        reg_start,             // the region at the head starts this clock
    // activation codes of the beat, read one clock ahead from the vector path's code store
    output logic [4:0]  act_role,
    output logic [3:0]  act_slot,
    output logic [2:0]  act_kind,
    output logic [15:0] act_beat_next,         // the weight beat (scale beats not counted) the next MAC step will use
    input  logic [2047:0] act,
    input  logic [31:0] act_xe,
    input  logic [7:0]  act_xetok,
    input  logic signed [10:0] bf_lsb,         // the BF16 region's bound, MSB - ACC_BITS (from the layer's const page)
    // every lane's head beat, for the data regions and the K/V records
    output logic [N_LANES*512-1:0]    beats,
    output logic        data_valid,            // a data-region beat (kind 2) is consumed this clock
    output logic [4:0]  data_role,
    output logic [7:0]  data_layer, data_sel, data_user,
    output logic [3:0]  data_slot,
    output logic [15:0] data_beat,
    output logic        kv_beat_valid,         // a K/V record beat is consumed this clock
    input  logic        kv_beat_ready,
    // K/V region announce and the writer's address query (ergo_token_seq)
    output logic        reg_valid,
    input  logic        reg_ready,
    output logic [7:0]  reg_layer, reg_user,
    output logic        reg_kind, reg_glob,
    output logic [19:0] reg_pos,
    output logic [20:0] reg_len,
    output logic [31:0] reg_base,
    input  logic [7:0]  wq_layer, wq_user,
    input  logic        wq_kind,
    output logic [31:0] wq_base, wq_beats,
    output logic [20:0] ctx_max,
    output logic        ctx_full,
    output logic        tok_use, tok_use_last,     // see ergo_token_seq
    output logic [31:0] tok_use_id,
    // row sums of a MAC region, one row per lane, with the row's tags
    output logic                      row_valid,
    output logic [N_LANES*ACC_BITS-1:0] row_sums,
    output logic [N_LANES*10-1:0]     row_lsb8s,
    output logic [4:0]                row_role,
    output logic [2:0]                row_kind,
    output logic [3:0]                row_slot,
    output logic [7:0]                row_layer,
    output logic [15:0]               row_index,
    output logic                      row_last,           // the last row of its region
    // observation
    output logic                      desc_done,
    output logic [31:0]               done_idx,
    output logic [4:0]                done_role,
    output logic                      run_done,
    output logic [1:0]                phase,
    output logic                      consuming,
    output logic                      starved,
    output logic [N_LANES*32-1:0]     occupancy,
    output logic                      fault,
    output logic [N_LANES-1:0]        lane_fault_rx,
    // EXPERT_HIDE = 2, sticky until reset or zeroize: a region could not start at its fixed time, so the request
    // times would have shown something of the route; nothing more starts. hide_cause: [0] an expert region came to
    // the head before the route was complete, [1] a chosen expert's region came to the head with vec_ok low, [2] the
    // region after the expert regions was not ready HIDE_GAP clocks after them, [3] the route was not eight ascending
    // experts of the layout (more than eight entries, or an entry that met no region), [4] the sequencer's hide_bad.
    output logic                      hide_fault,
    output logic [4:0]                hide_cause,
    // the page check (tie the inputs to 0 when ROOT_CHECK = 0 or OPENER = 0): the admission data beats
    // ergo_controls' verifier accepts (adm_data_valid && adm_data_ready, adm_data) and `admitted`; observation.
    input  logic                      root_load_valid,
    input  logic [511:0]              root_load_data,
    input  logic                      root_block_ok,       // the verifier's verdict on the block being loaded (`verified`)
    input  logic                      root_admitted,
    output logic                      root_table_ok,
    output logic                      root_fault,          // sticky until reset or zeroize; part of `fault`
    output logic [5:0]                root_cause           // ergo_page_check's cause
);
    if (EXPERT_HIDE != 0 && EXPERT_HIDE != 2) begin : bad_hide $fatal(1, "ergo_die: EXPERT_HIDE must be 0 or 2 (1 is not built)"); end
    if (HIDE_GAP < 0) begin : bad_gap $fatal(1, "ergo_die: HIDE_GAP >= 0"); end
    localparam int TS = 1 << DW;
    // ergo_controls' zeroize holds the sequencer and the consumer in reset, as it holds each lane
    // (ergo_stream_lane_open lrst). The schedule registers are reloaded for the next session.
    wire rrst_n = rst_n && !wipe;
    // Zeroize of the region table, the token ids and the route list: one address per clock, inside
    // the hold; its two lines are ANDed into erase_done with the lanes'.
    wire tz_we;
    wire [DW-1:0] tz_addr;
    wire [1:0] tz_erase;
    qwen_zeroize_sweep_checked #(.DEPTH(TS), .BUDGET(ZEROIZE_CLOCKS)) table_sweep (
        .clk, .rst_n, .wipe, .sweep_write(tz_we), .sweep_address(tz_addr), .erase_done(tz_erase));
    // ---------------- table ----------------
    logic [31:0] t_base [0:TS-1], t_beats [0:TS-1];
    logic [15:0] t_rows [0:TS-1], t_rb [0:TS-1];
    logic [7:0]  t_rep [0:TS-1];
    logic [2:0]  t_sb [0:TS-1];
    logic [2:0]  t_kind [0:TS-1];
    logic [19:0] t_pos [0:TS-1];
    logic [4:0]  t_role [0:TS-1];
    logic [7:0]  t_layer [0:TS-1], t_user [0:TS-1], t_sel [0:TS-1];
    logic [3:0]  t_slot [0:TS-1];
    logic signed [7:0] t_cmw [0:TS-1];
    logic [31:0] count;
    logic [31:0] c;
    logic seq_done;
    logic        d_we;
    logic [31:0] d_idx, d_base, d_beats;
    logic [15:0] d_rows, d_row_beats;
    logic [20:0] d_len;
    logic [19:0] d_pos;
    logic [7:0]  d_rep, d_layer, d_expert, d_user, d_sel;
    logic [3:0]  d_slot;
    logic [2:0]  d_scale_beats, d_kind;
    logic [4:0]  d_role;
    logic signed [7:0] d_cmw;
    logic        seq_hide_bad;
    // The run pair at its point of use (two rails, carried down): the consumer, the request
    // walks of the lanes and the gap counter use go_on = go && !go_n; the sequencer takes both rails and ANDs them
    // itself. go == go_n in any clock after reset (a stuck or flipped rail) is go_rail_bad, sticky until reset, a
    // term of `fault` (core_fault -> dp_fault -> the controls' die fault -> the one fault line).
    logic        go_on, go_rail_bad;
    // Kept as its own hierarchy: here go_n is computed from go above the die,
    // so a flattening synthesis proved go_n == !go and removed the pair (bad constant 0, on = go). Re-check after
    // synthesis that f is not reduced to !t.
    (* keep_hierarchy = "yes", dont_touch = "true" *) ergo_rail_pair go_pair (.clk, .rst_n, .t(go), .f(go_n), .on(go_on), .bad(go_rail_bad));
    ergo_token_seq #(.DW(DW), .N_LANES(N_LANES), .PAGE_BEATS(PAGE_BEATS), .MAX_CTX(MAX_CTX), .IDX0(IDX0), .EXPERT_HIDE(EXPERT_HIDE)) seq (
        .clk, .rst_n(rrst_n), .go, .go_n, .cfg_we, .cfg_field, .cfg_role, .cfg_data, .rb_field, .rb_role, .rb_data,
        .route_we, .route_expert, .route_tok, .route_last, .tok_we, .tok_id, .qk_last, .kv_wr_idle, .wz_we(tz_we), .wz_addr(tz_addr[7:0]),
        .cons_idx(c),
        .d_we, .d_idx, .d_base, .d_beats, .d_rows, .d_row_beats, .d_rep, .d_scale_beats,
        .d_kind, .d_cmw, .d_role, .d_layer, .d_expert, .d_user, .d_slot, .d_sel, .d_len, .d_pos,
        .reg_valid, .reg_ready, .reg_glob, .wq_layer, .wq_user, .wq_kind, .wq_base, .wq_beats,
        .ctx_max_o(ctx_max), .ctx_full, .seq_done, .tok_use, .tok_use_last, .tok_use_id, .hide_bad(seq_hide_bad));
    // the announce of a K/V region is the sequencer's registered entry, held until the K/V path takes it
    assign reg_layer = d_layer;
    assign reg_user = d_user;
    assign reg_kind = d_role == 5'd2 || d_role == 5'd10;
    assign reg_pos = d_pos;
    assign reg_len = d_len;
    assign reg_base = d_base;
    always_ff @(posedge clk) begin
        if (!rrst_n) count <= IDX0;
        else if (d_we) begin
            t_base[DW'(d_idx)] <= d_base; t_beats[DW'(d_idx)] <= d_beats;
            t_rows[DW'(d_idx)] <= d_rows; t_rb[DW'(d_idx)] <= d_row_beats;
            t_rep[DW'(d_idx)] <= d_rep; t_sb[DW'(d_idx)] <= d_scale_beats; t_kind[DW'(d_idx)] <= d_kind;
            t_cmw[DW'(d_idx)] <= d_cmw; t_role[DW'(d_idx)] <= d_role; t_pos[DW'(d_idx)] <= d_pos;
            t_layer[DW'(d_idx)] <= d_layer; t_user[DW'(d_idx)] <= d_user; t_sel[DW'(d_idx)] <= d_sel;
            t_slot[DW'(d_idx)] <= d_slot;
            count <= d_idx + 1;
        end
        if (tz_we) begin
            t_base[tz_addr] <= '0; t_beats[tz_addr] <= '0; t_rows[tz_addr] <= '0; t_rb[tz_addr] <= '0; t_rep[tz_addr] <= '0;
            t_sb[tz_addr] <= '0; t_kind[tz_addr] <= '0; t_cmw[tz_addr] <= '0; t_role[tz_addr] <= '0; t_pos[tz_addr] <= '0;
            t_layer[tz_addr] <= '0; t_user[tz_addr] <= '0; t_sel[tz_addr] <= '0; t_slot[tz_addr] <= '0;
        end
    end

    // ---------------- consumer ----------------
    wire [DW-1:0] ci = DW'(c);
    // Region indexes are 32-bit and wrap: every compare is an equality.
    wire have = c != count;
    wire [4:0] role = t_role[ci];
    wire [2:0] kind = t_kind[ci];
    wire is_kv = kind == 3'd3;
    wire is_data = kind == 3'd2;
    wire is_mac = !is_kv && !is_data;
    logic        running;
    logic [15:0] r, b;
    logic [7:0]  p;
    logic [31:0] nb;      // beats of the entry walked so far (each beat once, after its repeat passes; pad beats too)
    // nb + 1 and c + 1 in registers (nb -> nb + 1 == t_beats -> fin -> c + 1 -> c was
    // two 32-bit carry chains mapped as ripples in one clock). nb_p1 is 1 where nb goes to 0 and c_p1 is
    // IDX0 + 1 where c goes to IDX0; each steps from its own value, through a kept incrementer, in the clock where
    // nb or c steps, so nb_p1 == nb + 1 and c_p1 == c + 1 (mod 2^32) in every clock after reset.
    logic [31:0] nb_p1, c_p1;
    (* keep *) wire [31:0] nb_p2 = nb_p1 + 32'd1;
    (* keep *) wire [31:0] c_p2 = c_p1 + 32'd1;
    logic        in_pad;
    wire [N_LANES-1:0] avail, lane_fault, lane_row_valid, lane_bad_weight;
    wire [511:0] hb [0:N_LANES-1];
    wire all_avail = &avail;
    wire [2:0] sb = (kind == 3'd1) ? t_sb[ci] : 3'd0;
    wire last_pass = p + 1 >= t_rep[ci];
    wire kv_block = is_kv && !in_pad && !kv_beat_ready;         // the K/V path cannot take this record beat
    wire step = running && all_avail && !fault && !kv_block;
    // the fixed fetch pattern (the block `hide` below): x_dummy: the region at the head is a region of an expert the router did not
    // choose; x_slot: the head region's slot; x_hold: the head region may not start in this clock. With
    // EXPERT_HIDE = 0 they are 0, t_slot[ci] and 0.
    wire        x_dummy, x_hold;
    wire [3:0]  x_slot;
    wire mac = step && !in_pad && p == 0 && is_mac && !x_dummy;
    wire cons = step && (in_pad || last_pass);
    wire last_beat_row = b + 1 == t_rb[ci];
    wire last_row = r + 1 == t_rows[ci];
    // The entry's padding ends when the walked beats reach t_beats (the earlier
    // npad = t_beats - t_rows * t_rb, compared with a pad count, put a 256:1 read and a 16 x 16 multiply in the
    // step's clock). nb counts rows x rb beats, then the pad beats, so nb + 1 == t_beats is the
    // same test as pad + 1 == npad, and nb + 1 != t_beats after the last row is npad != 0, both mod 2^32.
    wire last_beat = nb_p1 == t_beats[ci];
    wire is_scale = (kind == 3'd1) && (b < 16'(sb));
    wire [15:0] wbeat = (kind == 3'd1) ? b - 16'(sb) : b;       // weight beat of the row (scale beats not counted)
    assign fault = (|lane_fault) || (|lane_bad_weight) || root_fault || go_rail_bad;
    assign phase = !have ? 2'd0 : !running ? 2'd1 : 2'd2;
    assign consuming = step;
    assign starved = running && all_avail == 0;
    assign q_valid = have && !running;
    assign q_role = role;
    assign q_kind = kind;
    assign q_layer = t_layer[ci];
    assign q_user = t_user[ci];
    assign q_slot = x_slot;
    assign q_pos = t_pos[ci];
    wire start_ok = have && go_on && !x_hold && (is_kv ? kv_ok : (x_dummy || vec_ok));
    assign reg_start = !running && start_ok && rrst_n;
    // the code store is read one clock ahead: the beat the next MAC step will use
    assign act_role = role;
    assign act_kind = kind;
    assign act_slot = x_slot;
    always_comb begin
        act_beat_next = is_scale ? 16'd0 : wbeat;
        if (!running) act_beat_next = 16'd0;
        else if (step && !in_pad && last_pass && !is_scale) act_beat_next = last_beat_row ? 16'd0 : wbeat + 16'd1;
    end
    for (genvar l = 0; l < N_LANES; l++) begin : hbv
        assign beats[512*l +: 512] = hb[l];
    end
    assign data_valid = step && is_data && !in_pad && p == 0 && !x_dummy;
    assign data_role = role;
    assign data_layer = t_layer[ci];
    assign data_sel = t_sel[ci];
    assign data_user = t_user[ci];
    assign data_slot = x_slot;
    assign data_beat = b;
    assign kv_beat_valid = step && is_kv && !in_pad;

    // tags of the rows in the lane MACs' pipeline, in order
    localparam int TQ = 8;
    logic [4:0]  tq_role [0:TQ-1];
    logic [2:0]  tq_kind [0:TQ-1];
    logic [3:0]  tq_slot [0:TQ-1];
    logic [7:0]  tq_layer [0:TQ-1];
    logic [15:0] tq_row [0:TQ-1];
    logic [TQ-1:0] tq_last;
    logic [$clog2(TQ)-1:0] tq_w, tq_r;
    assign row_valid = lane_row_valid[0];
    assign row_role = tq_role[tq_r];
    assign row_kind = tq_kind[tq_r];
    assign row_slot = tq_slot[tq_r];
    assign row_layer = tq_layer[tq_r];
    assign row_index = tq_row[tq_r];
    assign row_last = tq_last[tq_r];
    always_ff @(posedge clk) begin
        if (!rrst_n) begin tq_w <= '0; tq_r <= '0; end
        else begin
            if (mac && last_beat_row) begin
                tq_role[tq_w] <= role; tq_kind[tq_w] <= kind; tq_slot[tq_w] <= x_slot; tq_layer[tq_w] <= t_layer[ci];
                tq_row[tq_w] <= r; tq_last[tq_w] <= last_row; tq_w <= tq_w + 1'b1;
            end
            if (row_valid) tq_r <= tq_r + 1'b1;
        end
    end

    always_ff @(posedge clk) begin
        if (!rrst_n) begin
            c <= IDX0; running <= 0; r <= 0; b <= 0; p <= 0; nb <= 0; in_pad <= 0;
            c_p1 <= IDX0 + 32'd1; nb_p1 <= 32'd1;
            desc_done <= 0; run_done <= 0; done_idx <= 0; done_role <= 0;
        end else begin
            desc_done <= 0;
            if (!running) begin
                if (start_ok) begin
                    running <= 1; r <= 0; b <= 0; p <= 0; in_pad <= 0; nb <= 0; nb_p1 <= 32'd1;
                end else if (seq_done && c == count) run_done <= 1;
            end else if (step) begin : stp
                logic fin;
                fin = 0;
                if (!in_pad && !last_pass) p <= p + 1;
                else begin
                    p <= 0; nb <= nb_p1; nb_p1 <= nb_p2;
                    if (in_pad) begin
                        if (last_beat) fin = 1;
                    end else begin
                        if (!last_beat_row) b <= b + 1;
                        else begin
                            b <= 0;
                            if (!last_row) r <= r + 1;
                            else if (!last_beat) in_pad <= 1;
                            else fin = 1;
                        end
                    end
                    if (fin) begin
                        running <= 0; desc_done <= 1; done_idx <= c; done_role <= role; c <= c_p1; c_p1 <= c_p2;
                    end
                end
            end
        end
    end

    // ---------------- expert regions under the fixed pattern ----------------
    if (EXPERT_HIDE == 2) begin : hide
        localparam int GW = HIDE_GAP > 0 ? $clog2(HIDE_GAP + 1) : 1;
        // the expert of each region (the sequencer's d_expert), beside the table
        logic [7:0] t_exp [0:TS-1];
        always_ff @(posedge clk) begin
            if (rrst_n && d_we) t_exp[DW'(d_idx)] <= d_expert;
            if (tz_we) t_exp[tz_addr] <= '0;
        end
        // the layer's route, as the vector path sends it: eight experts, ascending. Cleared when the layer's router
        // region starts (its route follows) and with the consumer (reset, zeroize).
        logic [7:0] hr_e [0:7];
        logic [3:0] hr_n;                    // entries, 0 .. 8
        logic       hr_full;                 // route_last has been seen
        logic [3:0] hp_up, hp_dn;            // chosen experts whose up region / down region has been consumed
        wire is_up = role == 5'd7, is_ec = role == 5'd17, is_dn = role == 5'd8;
        wire is_exp = is_up || is_ec || is_dn;
        wire [3:0] hp = is_up ? hp_up : hp_dn;
        // the regions come in index order and the route is ascending: the head region is a chosen expert's exactly
        // when its expert is the next one of the route not yet passed
        wire h_match = hp < hr_n && hr_e[hp[2:0]] == t_exp[ci];
        assign x_dummy = is_exp && !h_match;
        assign x_slot = is_exp ? hp : t_slot[ci];
        // the region ends in this clock (the consumer's `fin`)
        wire x_fin = step && (in_pad ? last_beat : (last_pass && last_beat_row && last_row && last_beat));
        // the fixed gap: after_exp from the end of an expert region to the next start; gap_cnt counts its clocks
        logic          after_exp;
        logic [GW-1:0] gap_cnt;
        wire gap_on = 1'b1;                  // (the mutant of sim/build_hide.sh sets this to 0: no fixed gap)
        wire gap_end = gap_cnt == GW'(HIDE_GAP);
        wire gap_hold = gap_on && after_exp && !is_exp && !gap_end;
        assign x_hold = hide_fault || gap_hold || (is_exp && !hr_full);
        // what must hold at a fixed time and does not
        wire at_head = have && !running && go_on;
        wire late_route = at_head && is_exp && !hr_full;
        wire late_real = at_head && is_exp && hr_full && h_match && !vec_ok;
        wire late_next = gap_on && go_on && !running && after_exp && gap_end && !(have && is_exp) && !start_ok;
        // every route entry met a region: all of them by the first const page, and again by the region after the experts
        wire miss_up = reg_start && (is_ec || is_dn) && hp_up != hr_n;
        wire miss_dn = reg_start && !is_exp && after_exp && hp_dn != hr_n;
        wire route_over = route_we && (hr_full || hr_n == 4'd8);
        always_ff @(posedge clk) begin
            if (!rrst_n) begin
                hr_n <= '0; hr_full <= 1'b0; hp_up <= '0; hp_dn <= '0; after_exp <= 1'b0; gap_cnt <= '0; hide_cause <= '0;
                for (int k = 0; k < 8; k++) hr_e[k] <= '0;
            end else begin
                if (route_we && !route_over) begin
                    hr_e[hr_n[2:0]] <= route_expert; hr_n <= hr_n + 4'd1;
                    if (route_last) hr_full <= 1'b1;
                end
                if (reg_start && role == 5'd4) begin hr_n <= '0; hr_full <= 1'b0; hp_up <= '0; hp_dn <= '0; end
                if (x_fin && is_up && h_match) hp_up <= hp_up + 4'd1;
                if (x_fin && is_dn && h_match) hp_dn <= hp_dn + 4'd1;
                if (x_fin && is_exp) begin after_exp <= 1'b1; gap_cnt <= '0; end
                else begin
                    if (reg_start) after_exp <= 1'b0;
                    if (after_exp && go_on && !gap_end) gap_cnt <= gap_cnt + 1'b1;
                end
                hide_cause <= hide_cause | {seq_hide_bad, miss_up || miss_dn || route_over, late_next, late_real, late_route};   // sticky
            end
        end
        assign hide_fault = |hide_cause;
        wire unused_hide = ^{route_tok};
    end else begin : nohide
        assign x_dummy = 1'b0;
        assign x_hold = 1'b0;
        assign x_slot = t_slot[ci];
        assign hide_fault = 1'b0;
        assign hide_cause = '0;
        wire unused_d = ^{d_expert, seq_hide_bad};
    end

    // ---------------- lanes ----------------
    wire [1:0] lane_erase [0:N_LANES-1];
    logic [1:0] erase_and;
    always_comb begin
        erase_and = 2'b11;
        for (int i = 0; i < N_LANES; i++) erase_and = erase_and & lane_erase[i];
    end
    assign erase_done = erase_and & tz_erase & rc_erase;
    assign lane_faults = lane_fault;
    // INT rows are not shifted (int_lsb = 0); a BF16 region's bound comes with its codes
    wire signed [5:0] int_lsb = 6'sd0;
    // every weight page against the admitted roots, before a lane releases it
    localparam bit RCK = OPENER && ROOT_CHECK;
    logic [N_LANES-1:0] rc_start, rc_pv, rc_pf, rc_room;
    logic [N_LANES*512-1:0] rc_pd;
    logic [N_LANES*32-1:0] rc_pp;
    logic rc_grant;
    logic [1:0] rc_erase;
    if (RCK) begin : rootchk
        /* verilator lint_off PINCONNECTEMPTY */
        ergo_page_check #(.N_LANES(N_LANES), .PAGE_BEATS(PAGE_BEATS), .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK),
                          .ROOT_SPLIT(ROOT_SPLIT), .ROOT_HI_BASE(ROOT_HI_BASE), .HASH_SHARE(HASH_SHARE),
                          .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS)) check (
            .clk, .rst_n, .wipe, .rank(link_rank), .blind(256'd0), .lane_start(rc_start), .lane_room(rc_room),
            .plain_valid(rc_pv), .plain_first(rc_pf), .plain_data(rc_pd), .plain_page(rc_pp), .grant(rc_grant),
            .load_valid(root_load_valid), .load_data(root_load_data), .load_ok(root_block_ok), .admitted(root_admitted), .table_ok(root_table_ok),
            .erase_done(rc_erase), .slices_granted(), .lane_used_max(), .slice_used_max(), .fault(root_fault), .cause(root_cause));
        /* verilator lint_on PINCONNECTEMPTY */
    end else begin : norootchk
        assign rc_room = '1; assign rc_grant = 1'b0; assign rc_erase = 2'b11;
        assign root_table_ok = 1'b0; assign root_fault = 1'b0; assign root_cause = '0;
        wire unused_rc = ^{rc_start, rc_pv, rc_pf, rc_pd, rc_pp, root_load_valid, root_load_data, root_block_ok, root_admitted};
        if (!OPENER) begin : rcfold
            wire unused_rcf = ^{rc_room, rc_grant};       // fold lanes take no grant
        end
    end
    for (genvar l = 0; l < N_LANES; l++) begin : lanes
        logic signed [ACC_BITS-1:0] s;
        logic signed [9:0] lsb;
        logic [31:0] occ, ra, wi;
        if (OPENER) begin : open
            // The lane's region entry from registers (ergo_walk_read). That keeps
            // the 256:1 table read out of the lane's region-end compare and walk_idx's step.
            // The values are the same in every clock.
            logic wadv;
            logic [66:0] wcur;
            logic [DW-1:0] wra;
            ergo_walk_read #(.DW(DW)) wread (.clk, .lrst(rrst_n), .adv(wadv), .wi, .ra(wra),
                .rd({t_kind[wra], t_beats[wra], t_base[wra]}),
                .t0({t_kind[0], t_beats[0], t_base[0]}), .t1({t_kind[1], t_beats[1], t_base[1]}),
                .we(rrst_n && d_we), .wa(DW'(d_idx)), .wd({d_kind, d_beats, d_base}), .ze(tz_we), .za(tz_addr), .cur(wcur));
            ergo_stream_lane_open #(.BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT), .ACC_BITS(ACC_BITS),
                                    .BF_FORM(BF_FORM), .RXQ(RXQ), .VERIFY_BUFFER(VERIFY_BUFFER), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS),
                                    .MODEL(MODEL), .LAYOUT(LAYOUT), .ROOT_CHECK(RCK)) lane (
                .clk, .rst_n, .go(go_on), .desc_count(count), .walk_idx(wi), .walk_adv(wadv),
                .walk_base(wcur[31:0]), .walk_beats(wcur[63:32]), .walk_kind(wcur[66:64]),
                .req_valid(req_valid[l]), .req_tag(req_tag[l]), .req_addr(ra),
                .rsp_valid(rsp_valid[l]), .rsp_tag(rsp_tag[l]), .rsp_data(rsp_data[512*l +: 512]),
                .beat_avail(avail[l]), .head_beat(hb[l]), .consume(cons), .mac_en(mac), .is_scale, .first(b == 0), .last(last_beat_row),
                .kind, .blk_mode(1'b1), .beat_idx(8'(is_scale ? b : wbeat)), .cmw(t_cmw[ci]), .int_lsb, .bf_lsb,
                .x(act), .xe(act_xe), .xetok(act_xetok),
                .row_valid(lane_row_valid[l]), .row_sum(s), .row_lsb8(lsb), .bad_weight(lane_bad_weight[l]),
                .occupancy(occ), .fault(lane_fault[l]), .fault_rx(lane_fault_rx[l]),
                .session_n(lane_session_n), .key_valid(lane_key_valid), .key_ready(lane_key_ready[l]), .private_key(lane_key),
                .page_base({link_rank, 7'(l), 22'd0}), .wipe, .erase_done(lane_erase[l]), .open_fault(open_faults[l]),
                .rc_start(rc_start[l]), .rc_plain_valid(rc_pv[l]), .rc_plain_first(rc_pf[l]), .rc_plain_data(rc_pd[512*l +: 512]),
                .rc_plain_page(rc_pp[32*l +: 32]), .rc_room(rc_room[l]), .rc_grant);
        end else begin : fold
            ergo_stream_lane #(.BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT),
                               .ACC_BITS(ACC_BITS), .BF_FORM(BF_FORM), .IDX0(IDX0)) lane (
                .clk, .rst_n, .go(go_on), .desc_count(count), .walk_idx(wi),
                .walk_base(t_base[DW'(wi)]), .walk_beats(t_beats[DW'(wi)]), .walk_kind(t_kind[DW'(wi)]),
                .req_valid(req_valid[l]), .req_tag(req_tag[l]), .req_addr(ra),
                .rsp_valid(rsp_valid[l]), .rsp_tag(rsp_tag[l]), .rsp_data(rsp_data[512*l +: 512]),
                .beat_avail(avail[l]), .head_beat(hb[l]), .consume(cons), .mac_en(mac), .is_scale, .first(b == 0), .last(last_beat_row),
                .kind, .blk_mode(1'b1), .beat_idx(8'(is_scale ? b : wbeat)), .cmw(t_cmw[ci]), .int_lsb, .bf_lsb,
                .x(act), .xe(act_xe), .xetok(act_xetok),
                .row_valid(lane_row_valid[l]), .row_sum(s), .row_lsb8(lsb), .bad_weight(lane_bad_weight[l]),
                .occupancy(occ), .fault(lane_fault[l]), .fault_rx(lane_fault_rx[l]));
            assign lane_key_ready[l] = 1'b1;
            assign lane_erase[l] = 2'b11;
            assign open_faults[l] = 1'b0;
            assign rc_start[l] = 1'b0; assign rc_pv[l] = 1'b0; assign rc_pf[l] = 1'b0;
            assign rc_pd[512*l +: 512] = '0; assign rc_pp[32*l +: 32] = '0;
        end
        assign req_addr[32*l +: 32] = ra;
        assign row_sums[ACC_BITS*l +: ACC_BITS] = s;
        assign row_lsb8s[10*l +: 10] = lsb;
        assign occupancy[32*l +: 32] = occ;
    end
    if (!OPENER) begin : tie
        wire unused_ctl = ^{lane_session_n, lane_key_valid, lane_key, link_rank};
    end
endmodule

// One lane's region entry, {kind, beats, base} of the region table at the lane's walk_idx, held in
// a register (cur), with the entry at walk_idx + 1 (nxt). After a clock with lrst low the lane's walk_idx is 0; in a
// clock with adv it steps to walk_idx + 1; otherwise it keeps its value. The table's two writes are those of
// ergo_die: the sequencer's (we, wa, wd; only with lrst high) and the zeroize sweep's zeros (ze, za), which win.
// Invariant, from the clock after the first one with lrst low: cur == T[walk_idx], nxt == T[walk_idx + 1] (T the
// table, indices mod 2^DW): each register takes the next clock's entry, with this clock's writes bypassed. The one
// read of the table (rd at ra = walk_idx + 2) has a whole clock; adv only selects between registers.
module ergo_walk_read #(parameter int DW = 8) (
    input  logic clk, lrst, adv,
    input  logic [31:0] wi,
    output logic [DW-1:0] ra,
    input  logic [66:0] rd, t0, t1,
    input  logic we, input logic [DW-1:0] wa, input logic [66:0] wd,
    input  logic ze, input logic [DW-1:0] za,
    output logic [66:0] cur
);
    logic [66:0] nxt;
    function automatic logic [66:0] byp(input logic [DW-1:0] a, input logic [66:0] v);
        byp = (ze && za == a) ? '0 : (we && wa == a) ? wd : v;
    endfunction
    wire [DW-1:0] a0 = DW'(wi), a1 = DW'(wi + 32'd1);
    assign ra = DW'(wi + 32'd2);
    always_ff @(posedge clk)
        if (!lrst) begin cur <= byp(DW'(0), t0); nxt <= byp(DW'(1), t1); end
        else if (adv) begin cur <= byp(a1, nxt); nxt <= byp(ra, rd); end
        else begin cur <= byp(a0, cur); nxt <= byp(a1, nxt); end
endmodule

// The two rails of a run decision at their point of use: ergo_controls
// gives each decision as a true rail and a false rail (run_enable / run_enable_n, dp_permit / dp_permit_n), and its
// own pair check stops the die when they agree. Below the die top a single wire carried the AND of the two, so one
// fault on it bypassed the pair. Each consumer here takes both rails: on = t && !f, so one stuck or flipped rail can
// only close it, and bad (sticky until reset) when t == f in any clock after reset, so a latent fault on one rail
// is reported before a second fault could open it.
module ergo_rail_pair (
    input  logic clk, rst_n, t, f,
    output logic on, bad
);
    assign on = t && !f;
    always_ff @(posedge clk)
        if (!rst_n) bad <= 1'b0;
        else if (t == f) bad <= 1'b1;
endmodule
