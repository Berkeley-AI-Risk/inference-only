// ergo_die: one die of the 8-die Ergo board, revision 2 (revision 2).
//
// Derived from revision 1's moe_die_stream.sv (../moe-die-ergo/rtl, earlier RTL). What changed:
//
//   ergo_token_seq   (from moe_expert_seq) walks a whole token from a build-time layout instead of
//                    N MoE layers: the embedding row (a data-dependent page, appended when the token
//                    id is known), layer 0 (QKV, K/V, O, the dense FFN's up and down rows; the number
//                    of leading dense layers is a layout field, so a dense model is all of them), layers
//                    1-63 (QKV, K/V, O, router, shared expert, then the routed experts when the route
//                    arrives), and the head (262,144 / 8 rows). K and V are per-user record regions
//                    (K_u, V_u for u = 0..B-1), in the order the attention unit uses them.
//   attention        ergo_attention (real RTL) replaces revision 1's softmax gap. The consumer hands
//                    each K/V region's records (4 data beats per lane = 128 positions) to a two-slot
//                    staging buffer; the attention unit takes P positions per clock from it. A K
//                    region starts the unit; a V region's beats wait until the unit asks for V; the O
//                    region waits until the unit is idle with every result out, plus its gap (the
//                    all-gather of the attention output and its quantization, modelled).
//   lanes            ergo_stream_lane: as revision 1, plus per-record checks for K/V regions; or, with
//                    OPENER = 1, ergo_stream_lane_open: the same lane with the hardened AES-256-GCM page
//                    opener, keyed and wiped by ergo_controls (see ergo_die_top.sv, CONTROLS.md).
//
// Unchanged from revision 1: the consumer's beat accounting (rows, row beats, passes, page padding),
// region dependencies + gaps for everything that is not attention, the MAC lanes (group 0 computed and
// checked, other groups time only), the ring, page check and verify-before-release.
module ergo_token_seq #(
    parameter int DW = 13,
    parameter int N_LANES = 128,
    parameter logic [31:0] IDX0 = 0          // test only: reset value of the region index
)(
    input  logic clk, rst_n, go,
    input  logic        cfg_we,
    input  logic [4:0]  cfg_field,
    input  logic [3:0]  cfg_role,
    input  logic [31:0] cfg_data,
    input  logic        route_we,
    input  logic [7:0]  route_expert,
    input  logic [7:0]  route_tok,
    input  logic        route_last,
    input  logic        tok_we,              // the next step's token ids, one per user, in user order
    input  logic [31:0] tok_id,
    input  logic [31:0] cons_idx,
    output logic        d_we,
    output logic [31:0] d_idx,
    output logic [31:0] d_base, d_beats, d_gap, d_dep,
    output logic [15:0] d_rows,
    output logic [15:0] d_row_beats,         // r2: 16 bits (layer 0's dense down rows are 512 beats)
    output logic [7:0]  d_rep,
    output logic [2:0]  d_scale_beats,
    output logic [1:0]  d_kind,              // 0 INT8, 1 FP4, 2 data (router, embedding), 3 K/V records
    output logic signed [7:0] d_cmw,
    output logic [3:0]  d_role,              // 0 qkv 1 k 2 v 3 o 4 router 5 sh-up 6 sh-down 7 e-up 8 e-down
                                             // 9 k-global 10 v-global 11 dense-up 12 dense-down 13 head 14 emb
                                             // (template 15 holds only layer 0's QKV gap)
    output logic [7:0]  d_layer, d_expert, d_user,
    output logic [15:0] d_token,
    output logic [15:0] d_len,               // K/V regions: positions attended (records in the region)
    output logic        seq_done
);
    logic clear_list;
    logic [31:0] t_off [0:15], t_beats [0:15], t_gap [0:15];
    logic [15:0] t_rows [0:15], t_rb [0:15];
    logic [7:0]  t_rep [0:15];
    logic [2:0]  t_sb [0:15];
    logic [1:0]  t_kind [0:15];
    logic signed [7:0] t_cmw [0:15];
    logic [31:0] layer_stride, ebase, estride, eregion, n_layers, groups, gd0, gdslope;
    logic [31:0] l0_base, moe_base, head_base, emb_base, n_tokens, users;
    logic [31:0] dense_layers, l0_stride;   // leading dense layers (Ergo: 1) and their stride; dense models: all layers
    logic        glob_all;                  // every layer attends the whole context (dense models)
    logic [31:0] pos0;                      // position of the first step (0 in the die; timing runs preset the context)
    always_ff @(posedge clk) if (cfg_we) case (cfg_field)
        0: t_off[cfg_role] <= cfg_data;   1: t_beats[cfg_role] <= cfg_data;  2: t_gap[cfg_role] <= cfg_data;
        3: t_rows[cfg_role] <= cfg_data[15:0];  4: t_rb[cfg_role] <= cfg_data[15:0];  5: t_rep[cfg_role] <= cfg_data[7:0];
        6: t_sb[cfg_role] <= cfg_data[2:0];  7: t_kind[cfg_role] <= cfg_data[1:0];  8: t_cmw[cfg_role] <= cfg_data[7:0];
        9: layer_stride <= cfg_data;  10: ebase <= cfg_data;  11: estride <= cfg_data;  12: eregion <= cfg_data;
        13: n_layers <= cfg_data;  14: groups <= cfg_data;  15: gd0 <= cfg_data;  16: gdslope <= cfg_data;
        17: l0_base <= cfg_data;  18: moe_base <= cfg_data;  19: head_base <= cfg_data;  20: emb_base <= cfg_data;
        21: n_tokens <= cfg_data;  22: users <= cfg_data;
        23: dense_layers <= cfg_data;  24: l0_stride <= cfg_data;  25: glob_all <= cfg_data[0];
        26: pos0 <= cfg_data;
        default: ;
    endcase

    // routing list of the current layer (revision 1)
    logic [7:0] rl_e [0:255];
    logic [7:0] rl_t [0:255];
    logic [8:0] rl_n;
    logic [31:0] sumtok;
    logic        rl_full;
    always_ff @(posedge clk) begin
        if (!rst_n) begin rl_n <= 0; sumtok <= 0; rl_full <= 0; end
        else begin
            if (route_we) begin
                rl_e[8'(rl_n)] <= route_expert; rl_t[8'(rl_n)] <= route_tok;
                rl_n <= rl_n + 1; sumtok <= sumtok + 32'(route_tok);
                if (route_last) rl_full <= 1;
            end
            if (clear_list) begin rl_n <= 0; sumtok <= 0; rl_full <= 0; end
        end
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
    end

    typedef enum logic [4:0] {S_IDLE, S_TOK, S_EMB, S_QKV, S_K, S_V, S_O, S_DUP, S_DDN, S_RTR, S_SUP, S_SDN,
                              S_WAIT, S_UPS, S_DNS, S_HEAD, S_DONE} st_t;
    st_t st;
    logic [31:0] L, idx, i, u, tok, last_prev, o_idx, qkv_idx, last_up;
    logic have_prev;                        // a previous step exists (no sentinel index: indexes wrap)
    wire glob = glob_all || (L % 4) == 3;
    wire dense = L < dense_layers;
    wire space = (idx - cons_idx) < (32'd1 << DW) - 8;
    wire [31:0] lbase = dense ? l0_base + L * l0_stride : moe_base + (L - dense_layers) * layer_stride;
    function automatic logic [7:0] ceil_div(input logic [7:0] a, input logic [31:0] b);
        return 8'((32'(a) + b - 1) / b);
    endfunction
    // one table entry from role r's template
    task automatic put(input logic [3:0] r, input logic [31:0] base, input logic [31:0] dep, input logic [31:0] gap,
                       input logic [7:0] rep, input logic [7:0] ex, input logic [7:0] usr);
        // K/V regions hold one record per position attended: min(position + 1, the template's capacity), so a
        // short context reads only the records that exist. Every other region is its template.
        logic kvr;
        logic [31:0] cap, n, rows;
        kvr = r == 4'd1 || r == 4'd2 || r == 4'd9 || r == 4'd10;
        cap = 32'(t_rows[r]) * N_LANES;
        n = (pos0 + tok + 1 < cap) ? pos0 + tok + 1 : cap;
        rows = (n + N_LANES - 1) / N_LANES;
        d_we <= 1; d_idx <= idx; d_layer <= 8'(L); d_expert <= ex; d_user <= usr; d_token <= 16'(tok);
        d_role <= r; d_base <= base; d_beats <= kvr ? rows * 32'(t_rb[r]) : t_beats[r];
        d_rows <= kvr ? 16'(rows) : t_rows[r]; d_row_beats <= t_rb[r]; d_len <= kvr ? 16'(n) : 16'd0;
        d_rep <= rep; d_scale_beats <= t_sb[r]; d_kind <= t_kind[r]; d_cmw <= t_cmw[r]; d_gap <= gap; d_dep <= dep;
        idx <= idx + 1;
    endtask
    always_ff @(posedge clk) begin
        d_we <= 0; clear_list <= 0; tk_clear <= 0;
        if (!rst_n) begin
            st <= S_IDLE; L <= 0; idx <= IDX0; i <= 0; u <= 0; tok <= 0; seq_done <= 0; last_prev <= 0; have_prev <= 0;
        end else case (st)
            S_IDLE: if (go) st <= S_TOK;
            S_TOK: if (32'(tk_n) >= users) begin st <= S_EMB; u <= 0; end
            S_EMB: if (space) begin           // the page holding the token's embedding slice (17 tokens per page)
                put(4'd14, emb_base + (tk[8'(u)] / 17) * 34, last_prev, have_prev ? t_gap[14] : 0, 8'd1, 0, 8'(u));
                if (u + 1 == users) begin st <= S_QKV; tk_clear <= 1; L <= 0; end else u <= u + 1;
            end
            S_QKV: if (space) begin
                put(4'd0, lbase + t_off[0], (L == 0) ? idx - 1 : last_prev, (L == 0) ? t_gap[15] : t_gap[0], t_rep[0], 0, 0);
                qkv_idx <= idx; u <= 0; st <= S_K; have_prev <= 1;
            end
            S_K: if (space) begin             // user u's keys: on QKV (+ Q/K preparation) for u = 0, else in order
                logic [3:0] r;
                r = glob ? 4'd9 : 4'd1;
                put(r, lbase + t_off[r] + u * t_beats[r], (u == 0) ? qkv_idx : idx - 1, (u == 0) ? t_gap[r] : 0, 8'd1, 0, 8'(u));
                st <= S_V;
            end
            S_V: if (space) begin
                logic [3:0] r;
                r = glob ? 4'd10 : 4'd2;
                put(r, lbase + t_off[r] + u * t_beats[r], idx - 1, 0, 8'd1, 0, 8'(u));
                if (u + 1 == users) st <= S_O; else begin u <= u + 1; st <= S_K; end
            end
            S_O: if (space) begin             // the consumer also waits for the attention unit (ergo_die)
                put(4'd3, lbase + t_off[3], idx - 1, t_gap[3], t_rep[3], 0, 0);
                o_idx <= idx; st <= dense ? S_DUP : S_RTR;
            end
            S_DUP: if (space) begin put(4'd11, lbase + t_off[11], o_idx, t_gap[11], t_rep[11], 0, 0); st <= S_DDN; end
            S_DDN: if (space) begin
                put(4'd12, lbase + t_off[12], idx - 1, t_gap[12], t_rep[12], 0, 0);
                last_prev <= idx;
                if (L + 1 == n_layers) st <= S_HEAD; else begin L <= L + 1; st <= S_QKV; end
            end
            S_RTR: if (space) begin put(4'd4, lbase + t_off[4], o_idx, t_gap[4], t_rep[4], 0, 0); st <= S_SUP; end
            S_SUP: if (space) begin put(4'd5, lbase + t_off[5], o_idx, t_gap[5], t_rep[5], 0, 0); st <= S_SDN; end
            S_SDN: if (space) begin put(4'd6, lbase + t_off[6], idx - 1, t_gap[6], t_rep[6], 0, 0); st <= S_WAIT; end
            S_WAIT: if (rl_full) begin st <= S_UPS; i <= 0; end
            S_UPS: if (space) begin
                put(4'd7, ebase + L * estride + 32'(rl_e[8'(i)]) * eregion + t_off[7], o_idx, t_gap[7],
                    ceil_div(rl_t[8'(i)], groups), rl_e[8'(i)], 0);
                if (i + 1 == 32'(rl_n)) begin last_up <= idx; st <= S_DNS; i <= 0; end else i <= i + 1;
            end
            S_DNS: if (space) begin
                put(4'd8, ebase + L * estride + 32'(rl_e[8'(i)]) * eregion + t_off[8], last_up,
                    (i == 0) ? gd0 + ((sumtok * gdslope) >> 8) : 0, ceil_div(rl_t[8'(i)], groups), rl_e[8'(i)], 0);
                if (i + 1 == 32'(rl_n)) begin
                    last_prev <= idx; clear_list <= 1; i <= 0;
                    if (L + 1 == n_layers) st <= S_HEAD; else begin L <= L + 1; st <= S_QKV; end
                end else i <= i + 1;
            end
            S_HEAD: if (space) begin
                put(4'd13, head_base + t_off[13], last_prev, t_gap[13], t_rep[13], 0, 0);
                last_prev <= idx;
                if (tok + 1 == n_tokens) st <= S_DONE; else begin tok <= tok + 1; L <= 0; st <= S_TOK; end
            end
            S_DONE: seq_done <= 1;
            default: ;
        endcase
    end
endmodule

module ergo_die #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 34,
    parameter int VERIFY_LAT = 40,
    parameter int ACC_BITS   = 40,
    parameter int DW         = 13,
    parameter int AP         = 16,           // attention positions per clock
    parameter int ACH        = 0,            // attention heads computed (timing does not depend on it)
    parameter int MAXCTX     = 32768,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    // OPENER = 1: every lane is ergo_stream_lane_open (the hardened AES-256-GCM page opener at PAGE_BEATS,
    // keyed and wiped by ergo_controls). OPENER = 0: ergo_stream_lane with the harness fold check (timing runs).
    // Test only: reset values of the clock count and of the region indexes, to cross their 32-bit wrap in a short
    // simulation (sim/run_wrap.sh). IDX0 != 0 needs OPENER = 0.
    parameter logic [31:0] NOW0 = 0,
    parameter logic [31:0] IDX0 = 0,
    parameter bit OPENER     = 0,
    parameter bit VERIFY_BUFFER = 1,
    parameter int RXQ        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a
)(
    input  logic clk, rst_n, go,
    // inference-only controls (ergo_controls; tied off by the timing testbench when OPENER = 0)
    input  logic        lane_session_n, lane_key_valid,
    input  logic [255:0] lane_key,
    output logic [N_LANES-1:0] lane_key_ready,
    input  logic [2:0]  link_rank,             // the rank bound at LKA1: page_base = {rank, lane} << 22 (CONTROLS.md C3, C14)
    input  logic        wipe,                  // ergo_controls zeroize
    output logic [1:0]  erase_done,            // every lane's ring sweep is complete (two lines)
    output logic [N_LANES-1:0] lane_faults, open_faults,
    input  logic        cfg_we,
    input  logic [4:0]  cfg_field,
    input  logic [3:0]  cfg_role,
    input  logic [31:0] cfg_data,
    input  logic        route_we,
    input  logic [7:0]  route_expert, route_tok,
    input  logic        route_last,
    input  logic        tok_we,
    input  logic [31:0] tok_id,
    // table mirror for the testbench
    output logic        d_we,
    output logic [31:0] d_idx, d_base, d_beats, d_gap, d_dep,
    output logic [15:0] d_rows,
    output logic [15:0] d_row_beats,
    output logic [7:0]  d_rep, d_layer, d_expert, d_user,
    output logic [15:0] d_token,
    output logic [2:0]  d_scale_beats,
    output logic [1:0]  d_kind,
    output logic [3:0]  d_role,
    output logic signed [7:0] d_cmw,
    output logic [31:0] act_desc,
    output logic [15:0] act_beat,
    input  logic [2047:0] act,
    input  logic [8*2048-1:0] attn_q,          // the query of the attention run being started
    output logic [N_LANES-1:0]        req_valid,
    output logic [N_LANES-1:0]        req_tag,
    output logic [N_LANES*32-1:0]     req_addr,
    input  logic [N_LANES-1:0]        rsp_valid,
    input  logic [N_LANES-1:0]        rsp_tag,
    input  logic [N_LANES*512-1:0]    rsp_data,
    output logic                      row_valid,
    output logic [N_LANES*ACC_BITS-1:0] row_sums,
    output logic [N_LANES*10-1:0]     row_lsb8s,
    output logic [31:0]               row_desc,
    output logic [15:0]               row_index,
    output logic [3:0]                row_role,           // role of the row's region (13 = head)
    output logic                      row_last,           // the last row group of its region
    output logic                      desc_done,
    output logic [31:0]               done_idx,
    output logic                      run_done,
    output logic [1:0]                phase,
    output logic                      consuming,
    output logic                      starved,
    output logic [N_LANES*32-1:0]     occupancy,
    output logic                      fault,
    output logic [N_LANES-1:0]        lane_fault_rx,
    // attention observation
    output logic [3:0]                attn_phase,
    output logic                      attn_done,
    output logic [8*2048-1:0]         attn_out,
    output logic                      attn_err,
    output logic                      kv_wait            // a K/V beat is ready but the staging buffer is full
);
    localparam int TS = 1 << DW;
    // ergo_controls' zeroize holds the sequencer, the consumer, the K/V staging and the attention unit in reset,
    // as it holds each lane (ergo_stream_lane_open lrst). The schedule registers are reloaded for the next session.
    wire rrst_n = rst_n && !wipe;
    // ---------------- table ----------------
    logic [31:0] t_base [0:TS-1], t_beats [0:TS-1], t_gap [0:TS-1], t_dep [0:TS-1], t_end [0:TS-1];
    logic [15:0] t_rows [0:TS-1], t_rb [0:TS-1];
    logic [7:0]  t_rep [0:TS-1];
    logic [2:0]  t_sb [0:TS-1];
    logic [1:0]  t_kind [0:TS-1];
    logic [15:0] t_len [0:TS-1];
    logic [15:0] d_len;
    logic [3:0]  t_role [0:TS-1];
    logic signed [7:0] t_cmw [0:TS-1];
    logic [31:0] count;
    logic [31:0] c;
    logic seq_done;
    ergo_token_seq #(.DW(DW), .N_LANES(N_LANES), .IDX0(IDX0)) seq (.clk, .rst_n(rrst_n), .go, .cfg_we, .cfg_field, .cfg_role, .cfg_data,
        .route_we, .route_expert, .route_tok, .route_last, .tok_we, .tok_id, .cons_idx(c),
        .d_we, .d_idx, .d_base, .d_beats, .d_gap, .d_dep, .d_rows, .d_row_beats, .d_rep, .d_scale_beats,
        .d_kind, .d_cmw, .d_role, .d_layer, .d_expert, .d_user, .d_token, .d_len, .seq_done);
    always_ff @(posedge clk) begin
        if (!rrst_n) count <= IDX0;
        else if (d_we) begin
            t_base[DW'(d_idx)] <= d_base; t_beats[DW'(d_idx)] <= d_beats; t_gap[DW'(d_idx)] <= d_gap;
            t_dep[DW'(d_idx)] <= d_dep; t_rows[DW'(d_idx)] <= d_rows; t_rb[DW'(d_idx)] <= d_row_beats;
            t_rep[DW'(d_idx)] <= d_rep; t_sb[DW'(d_idx)] <= d_scale_beats; t_kind[DW'(d_idx)] <= d_kind;
            t_cmw[DW'(d_idx)] <= d_cmw; t_role[DW'(d_idx)] <= d_role; t_len[DW'(d_idx)] <= d_len;
            count <= d_idx + 1;
        end
    end

    // ---------------- attention unit and its K/V staging ----------------
    localparam int NG = N_LANES / AP;          // attention groups per staged slot
    logic [2047:0] slot [0:1][0:N_LANES-1];
    logic [1:0]    slot_full;
    logic          slot_v [0:1];               // slot holds V records
    logic [$clog2(NG+1)-1:0] slot_ng [0:1];    // groups of the slot's row that hold records: the last row of a region may be partly used
    logic          fill_w, rd_s;
    logic [$clog2(NG+1)-1:0] rd_g;
    logic          a_start_pend;
    logic [15:0]   a_len;
    logic          a_start_ready, a_k_ready, a_v_ready, a_out_valid;
    logic [AP*2048-1:0] a_kv;
    always_comb for (int p = 0; p < AP; p++) a_kv[2048*p +: 2048] = slot[rd_s][32'(rd_g) * AP + p];
    wire a_k_valid = slot_full[rd_s] && !slot_v[rd_s];
    wire a_v_valid = slot_full[rd_s] && slot_v[rd_s];
    wire a_take = (a_k_valid && a_k_ready) || (a_v_valid && a_v_ready);
    ergo_attention #(.HQ(8), .P(AP), .MAXCTX(MAXCTX), .CH(ACH), .EXP_ROM_FILE(EXP_ROM_FILE)) attn (
        .clk, .rst_n, .clear(wipe), .start_valid(a_start_pend), .start_ready(a_start_ready), .length(a_len), .q(attn_q),
        .k_valid(a_k_valid), .k_ready(a_k_ready), .k_data(a_kv), .v_valid(a_v_valid), .v_ready(a_v_ready), .v_data(a_kv),
        .out_valid(a_out_valid), .out_ready(1'b1), .out_data(attn_out), .out_error(attn_err), .phase(attn_phase));
    assign attn_done = a_out_valid;
    logic [31:0] runs_started, runs_done, attn_done_t;
    wire attn_quiet = runs_started == runs_done && !a_start_pend && slot_full == 2'b00;

    // ---------------- consumer ----------------
    logic [31:0] now;
    always_ff @(posedge clk) now <= !rst_n ? NOW0 : now + 1;
    wire [DW-1:0] ci = DW'(c);
    wire [31:0] dep = t_dep[ci];
    // Region indexes and the clock count are 32-bit and wrap (the indexes about every 50 minutes, the clock every
    // 4.3 s at 1 GHz): every compare is an equality or a difference. A region's dependency is an earlier region of
    // the same step, so its age is far below 2^32 clocks; if the die sat idle longer than that, the difference can
    // only make a region wait up to its gap again, never start early. (Review of the design review, D1 and D6.)
    wire have = c != count;
    wire [3:0] role = t_role[ci];
    wire dep_ok = (role == 4'd3) ? (attn_quiet && (now - attn_done_t) >= t_gap[ci]) :
                  ((now - t_end[DW'(dep)]) >= t_gap[ci]);
    logic        running;
    logic [15:0] r, b;
    logic [7:0]  p;
    logic [31:0] pad;
    logic        in_pad;
    wire [N_LANES-1:0] avail, lane_fault, lane_row_valid;
    wire [511:0] hb [0:N_LANES-1];
    wire all_avail = &avail;
    wire [1:0] kind = t_kind[ci];
    wire is_kv = kind == 2'd3;
    wire [2:0] sb = (kind == 2'd1) ? t_sb[ci] : 3'd0;
    wire last_pass = p + 1 >= t_rep[ci];
    wire kv_block = is_kv && slot_full[fill_w];                 // the slot this record row goes to is busy
    wire step = running && all_avail && !fault && !kv_block;
    wire mac = step && !in_pad && p == 0 && (kind == 2'd0 || kind == 2'd1);
    wire cons = step && (in_pad || last_pass);
    wire last_beat_row = b + 1 == t_rb[ci];
    wire last_row = r + 1 == t_rows[ci];
    wire [31:0] npad = t_beats[ci] - 32'(t_rows[ci]) * 32'(t_rb[ci]);
    assign fault = |lane_fault;
    assign phase = !have ? 2'd0 : !running ? 2'd1 : 2'd2;
    assign consuming = step;
    assign starved = running && !all_avail;
    assign kv_wait = running && all_avail && kv_block;
    assign act_desc = c;
    assign act_beat = (kind == 2'd1) ? b - 16'(sb) : b;
    wire is_scale = (kind == 2'd1) && (b < 16'(sb));
    // staging: beats 0-3 of a record row are its 128 BF16; beat 4 (tag/nonce share) is not kept
    always_ff @(posedge clk) begin
        if (!rrst_n) begin
            slot_full <= 0; fill_w <= 0; rd_s <= 0; rd_g <= 0; slot_v[0] <= 0; slot_v[1] <= 0; slot_ng[0] <= 0; slot_ng[1] <= 0;
            if (wipe) for (int l = 0; l < N_LANES; l++) begin slot[0][l] <= '0; slot[1][l] <= '0; end
        end else begin
            if (step && is_kv && !in_pad) begin
                if (b < 16'd4) for (int l = 0; l < N_LANES; l++) slot[fill_w][l][512*b +: 512] <= hb[l];
                if (b == 16'd4) begin : fill
                    // The attention unit takes ceil(n / AP) groups of a region in all, so the region's last row gives
                    // ceil(its records / AP) groups, which can be fewer than NG (review of 2026-12-05, H1: the slot was
                    // released only after NG takes, and the die hung on every context with a partly used last row).
                    logic [31:0] left;
                    left = 32'(t_len[ci]) - 32'(r) * N_LANES;       // records in this row and after it
                    slot_ng[fill_w] <= (left >= N_LANES) ? ($clog2(NG+1))'(NG) : ($clog2(NG+1))'((left + AP - 1) / AP);
                    slot_full[fill_w] <= 1; slot_v[fill_w] <= role == 4'd2 || role == 4'd10; fill_w <= !fill_w;
                end
            end
            if (a_take) begin
                if (32'(rd_g) + 1 >= 32'(slot_ng[rd_s])) begin rd_g <= 0; slot_full[rd_s] <= 0; rd_s <= !rd_s; end
                else rd_g <= rd_g + 1;
            end
        end
    end
    always_ff @(posedge clk) begin
        if (!rrst_n) begin
            c <= IDX0; running <= 0; r <= 0; b <= 0; p <= 0; pad <= 0; in_pad <= 0;
            desc_done <= 0; run_done <= 0; row_desc <= 0; row_index <= 0; row_role <= 0; row_last <= 0;
            a_start_pend <= 0; a_len <= 0; runs_started <= 0; runs_done <= 0; attn_done_t <= 0;
        end else begin
            desc_done <= 0;
            if (a_start_pend && a_start_ready) a_start_pend <= 0;
            if (a_out_valid) begin runs_done <= runs_done + 1; attn_done_t <= now; end
            if (mac && last_beat_row) begin row_desc <= c; row_index <= r; row_role <= role; row_last <= last_row; end
            if (!running) begin
                if (have && dep_ok && go && !(is_kv && (role == 4'd1 || role == 4'd9) && a_start_pend)) begin
                    running <= 1; r <= 0; b <= 0; p <= 0; in_pad <= 0; pad <= 0;
                    if (is_kv && (role == 4'd1 || role == 4'd9)) begin
                        a_start_pend <= 1; a_len <= t_len[ci]; runs_started <= runs_started + 1;
                    end
                end else if (seq_done && c == count && attn_quiet) run_done <= 1;
            end else if (step) begin : stp
                logic fin;
                fin = 0;
                if (!in_pad && !last_pass) p <= p + 1;
                else begin
                    p <= 0;
                    if (in_pad) begin
                        if (pad + 1 == npad) fin = 1; else pad <= pad + 1;
                    end else begin
                        if (!last_beat_row) b <= b + 1;
                        else begin
                            b <= 0;
                            if (!last_row) r <= r + 1;
                            else if (npad != 0) in_pad <= 1;
                            else fin = 1;
                        end
                    end
                    if (fin) begin
                        running <= 0; t_end[ci] <= now + 1; desc_done <= 1; done_idx <= c; c <= c + 1;
                    end
                end
            end
        end
    end

    // ---------------- lanes ----------------
    wire [1:0] lane_erase [0:N_LANES-1];
    logic [1:0] erase_and;
    always_comb begin
        erase_and = 2'b11;
        for (int i = 0; i < N_LANES; i++) erase_and = erase_and & lane_erase[i];
    end
    assign erase_done = erase_and;
    assign lane_faults = lane_fault;
    for (genvar l = 0; l < N_LANES; l++) begin : lanes
        logic signed [ACC_BITS-1:0] s;
        logic signed [9:0] lsb;
        logic [31:0] occ, ra, wi;
        if (OPENER) begin : open
            ergo_stream_lane_open #(.BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT), .ACC_BITS(ACC_BITS),
                                    .RXQ(RXQ), .VERIFY_BUFFER(VERIFY_BUFFER), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS),
                                    .MODEL(MODEL), .LAYOUT(LAYOUT)) lane (
                .clk, .rst_n, .go, .desc_count(count), .walk_idx(wi),
                .walk_base(t_base[DW'(wi)]), .walk_beats(t_beats[DW'(wi)]), .walk_kind(t_kind[DW'(wi)]),
                .req_valid(req_valid[l]), .req_tag(req_tag[l]), .req_addr(ra),
                .rsp_valid(rsp_valid[l]), .rsp_tag(rsp_tag[l]), .rsp_data(rsp_data[512*l +: 512]),
                .beat_avail(avail[l]), .head_beat(hb[l]), .consume(cons), .mac_en(mac), .is_scale, .first(b == 0), .last(last_beat_row),
                .int8_mode(kind == 2'd0), .beat_idx(8'(is_scale ? b : act_beat)), .cmw(t_cmw[ci]), .act,
                .row_valid(lane_row_valid[l]), .row_sum(s), .row_lsb8(lsb), .occupancy(occ), .fault(lane_fault[l]), .fault_rx(lane_fault_rx[l]),
                .session_n(lane_session_n), .key_valid(lane_key_valid), .key_ready(lane_key_ready[l]), .private_key(lane_key),
                .page_base({link_rank, 7'(l), 22'd0}), .wipe, .erase_done(lane_erase[l]), .open_fault(open_faults[l]));
        end else begin : fold
            ergo_stream_lane #(.BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT),
                               .ACC_BITS(ACC_BITS), .IDX0(IDX0)) lane (
                .clk, .rst_n, .go, .desc_count(count), .walk_idx(wi),
                .walk_base(t_base[DW'(wi)]), .walk_beats(t_beats[DW'(wi)]), .walk_kind(t_kind[DW'(wi)]),
                .req_valid(req_valid[l]), .req_tag(req_tag[l]), .req_addr(ra),
                .rsp_valid(rsp_valid[l]), .rsp_tag(rsp_tag[l]), .rsp_data(rsp_data[512*l +: 512]),
                .beat_avail(avail[l]), .head_beat(hb[l]), .consume(cons), .mac_en(mac), .is_scale, .first(b == 0), .last(last_beat_row),
                .int8_mode(kind == 2'd0), .beat_idx(8'(is_scale ? b : act_beat)), .cmw(t_cmw[ci]), .act,
                .row_valid(lane_row_valid[l]), .row_sum(s), .row_lsb8(lsb), .occupancy(occ), .fault(lane_fault[l]), .fault_rx(lane_fault_rx[l]));
            assign lane_key_ready[l] = 1'b1;
            assign lane_erase[l] = 2'b11;
            assign open_faults[l] = 1'b0;
        end
        assign req_addr[32*l +: 32] = ra;
        assign row_sums[ACC_BITS*l +: ACC_BITS] = s;
        assign row_lsb8s[10*l +: 10] = lsb;
        assign occupancy[32*l +: 32] = occ;
    end
    if (!OPENER) begin : tie
        wire unused_ctl = ^{lane_session_n, lane_key_valid, lane_key, link_rank};
    end
    assign row_valid = lane_row_valid[0];
endmodule
