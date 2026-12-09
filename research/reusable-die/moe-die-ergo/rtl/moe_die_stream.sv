// moe_die_stream: one Ergo MoE die of the 8-die board (the first revision).
//
// Derived from the memory architecture's hbm_die_stream.sv (copied/hbm_die_stream.sv, commit earlier RTL). the memory architecture's die runs
// a fixed list of segments per layer. An MoE layer's expert rows are known only after the router, so:
//
//   moe_expert_seq   (new) the expert address sequencer. It appends regions ("descriptors") to a
//                    die-level table: per layer, at once, the regions that do not depend on routing
//                    (QKV, K, V, O, router, shared-expert up and down), then, when the router's
//                    decision arrives (a list of experts in index order with their token counts), one up
//                    region per expert and one down region per expert, and then the next layer's fixed
//                    regions. The shared expert goes before the route so that HBM keeps streaming
//                    while the router decides. Sliding-window layers get 512-position K/V regions,
//                    global layers (every 4th) full-context ones. Expert regions are placed per lane, so
//                    the same table serves every lane.
//   lanes            moe_stream_lane: issue walks the table as far as the ring allows and never past the
//                    last appended region, so the HBM keeps streaming the shared expert and the next
//                    layer while the router decides, and waits only if the ring runs dry.
//   consumer         the lockstep consumer of the memory architecture, generalized: a region may start when the region it
//                    depends on has finished plus its gap (the modelled dependency: norm, softmax,
//                    all-gather, quantize), instead of "previous segment + gap". A region's beat is
//                    held for rep clocks: rep = ceil(tokens using the region / MAC groups per lane),
//                    so batches cost MAC time where they need it. Group 0's arithmetic is computed
//                    and checked; the other groups are copies of the same datapath (time only).
module moe_expert_seq #(
    parameter int DW = 12
)(
    input  logic clk, rst_n, go,
    // configuration
    input  logic        cfg_we,
    input  logic [4:0]  cfg_field,
    input  logic [3:0]  cfg_role,
    input  logic [31:0] cfg_data,
    // routing decision for the layer being processed: experts in index order with token counts
    input  logic        route_we,
    input  logic [7:0]  route_expert,
    input  logic [7:0]  route_tok,
    input  logic        route_last,
    // table writes
    input  logic [31:0] cons_idx,            // consumer's region index (table space check)
    output logic        d_we,
    output logic [31:0] d_idx,
    output logic [31:0] d_base, d_beats, d_gap, d_dep,
    output logic [15:0] d_rows,
    output logic [7:0]  d_row_beats, d_rep,
    output logic [2:0]  d_scale_beats,
    output logic [1:0]  d_kind,              // 0 INT8, 1 FP4, 2 ROUTER, 3 KV
    output logic signed [7:0] d_cmw,
    output logic [3:0]  d_role,              // 0 qkv 1 k 2 v 3 o 4 router 5 shared-up 6 shared-down 7 expert-up 8 expert-down
    output logic [7:0]  d_layer, d_expert,
    output logic        seq_done             // every region of every layer is appended
);
    // per-role templates (roles 0..8; K and V of global layers are roles 9 and 10)
    logic clear_list;
    logic [31:0] t_off [0:10], t_beats [0:10], t_gap [0:10];
    logic [15:0] t_rows [0:10];
    logic [7:0]  t_rb [0:10], t_rep [0:10];
    logic [2:0]  t_sb [0:10];
    logic [1:0]  t_kind [0:10];
    logic signed [7:0] t_cmw [0:10];
    logic [31:0] layer_stride, ebase, estride, eregion, n_layers, groups, gd0, gdslope;
    always_ff @(posedge clk) if (cfg_we) case (cfg_field)
        0: t_off[cfg_role] <= cfg_data;   1: t_beats[cfg_role] <= cfg_data;  2: t_gap[cfg_role] <= cfg_data;
        3: t_rows[cfg_role] <= cfg_data[15:0];  4: t_rb[cfg_role] <= cfg_data[7:0];  5: t_rep[cfg_role] <= cfg_data[7:0];
        6: t_sb[cfg_role] <= cfg_data[2:0];  7: t_kind[cfg_role] <= cfg_data[1:0];  8: t_cmw[cfg_role] <= cfg_data[7:0];
        9: layer_stride <= cfg_data;  10: ebase <= cfg_data;  11: estride <= cfg_data;  12: eregion <= cfg_data;
        13: n_layers <= cfg_data;  14: groups <= cfg_data;  15: gd0 <= cfg_data;  16: gdslope <= cfg_data;
        default: ;
    endcase

    // routing list of the current layer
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

    typedef enum logic [2:0] {S_IDLE, S_STATIC, S_WAIT, S_UPS, S_DNS, S_DONE} st_t;
    st_t st;
    logic [31:0] L, idx, i, last_prev, o_idx, last_up;
    wire glob = (L % 4) == 3;
    wire space = (idx - cons_idx) < (32'd1 << DW) - 8;
    function automatic logic [7:0] ceil_div(input logic [7:0] a, input logic [31:0] b);
        return 8'((32'(a) + b - 1) / b);
    endfunction
    always_ff @(posedge clk) begin
        d_we <= 0; clear_list <= 0;
        if (!rst_n) begin st <= S_IDLE; L <= 0; idx <= 0; i <= 0; seq_done <= 0; last_prev <= 32'hFFFF_FFFF; end
        else case (st)
            S_IDLE: if (go) begin st <= S_STATIC; i <= 0; end
            S_STATIC: if (space) begin           // qkv, k, v, o, router, shared-up, shared-down
                logic [3:0] r;
                r = (glob && i == 1) ? 4'd9 : (glob && i == 2) ? 4'd10 : 4'(i);
                d_we <= 1; d_idx <= idx; d_layer <= 8'(L); d_expert <= 0;
                d_role <= 4'(i);
                d_base <= L * layer_stride + t_off[r];
                d_beats <= t_beats[r]; d_rows <= t_rows[r]; d_row_beats <= t_rb[r]; d_rep <= t_rep[r];
                d_scale_beats <= t_sb[r]; d_kind <= t_kind[r]; d_cmw <= t_cmw[r];
                d_gap <= t_gap[r];
                // dependencies: qkv on the previous layer's last region; k on qkv; v on k; o on v;
                // router and shared-up on o; shared-down on shared-up
                d_dep <= (i == 0) ? last_prev : (i <= 3) ? idx - 1 : (i == 6) ? idx - 1 : o_idx;
                if (i == 3) o_idx <= idx;
                idx <= idx + 1;
                if (i == 6) begin i <= 0; st <= S_WAIT; end else i <= i + 1;
            end
            S_WAIT: if (rl_full) begin st <= S_UPS; i <= 0; end
            S_UPS: if (space) begin
                d_we <= 1; d_idx <= idx; d_layer <= 8'(L); d_expert <= rl_e[8'(i)]; d_role <= 4'd7;
                d_base <= ebase + L * estride + 32'(rl_e[8'(i)]) * eregion + t_off[7];
                d_beats <= t_beats[7]; d_rows <= t_rows[7]; d_row_beats <= t_rb[7]; d_scale_beats <= t_sb[7];
                d_kind <= t_kind[7]; d_cmw <= t_cmw[7]; d_rep <= ceil_div(rl_t[8'(i)], groups);
                d_gap <= t_gap[7]; d_dep <= o_idx;
                idx <= idx + 1;
                if (i + 1 == 32'(rl_n)) begin last_up <= idx; st <= S_DNS; i <= 0; end
                else i <= i + 1;
            end
            S_DNS: if (space) begin
                d_we <= 1; d_idx <= idx; d_layer <= 8'(L); d_expert <= rl_e[8'(i)]; d_role <= 4'd8;
                d_base <= ebase + L * estride + 32'(rl_e[8'(i)]) * eregion + t_off[8];
                d_beats <= t_beats[8]; d_rows <= t_rows[8]; d_row_beats <= t_rb[8]; d_scale_beats <= t_sb[8];
                d_kind <= t_kind[8]; d_cmw <= t_cmw[8]; d_rep <= ceil_div(rl_t[8'(i)], groups);
                // the experts' intermediates are all-gathered once all up regions are done
                d_gap <= (i == 0) ? gd0 + ((sumtok * gdslope) >> 8) : 0;
                d_dep <= last_up;
                idx <= idx + 1;
                if (i + 1 == 32'(rl_n)) begin
                    last_prev <= idx; clear_list <= 1; i <= 0;
                    if (L + 1 == n_layers) begin st <= S_DONE; end
                    else begin L <= L + 1; st <= S_STATIC; end
                end else i <= i + 1;
            end
            S_DONE: seq_done <= 1;
            default: ;
        endcase
    end
endmodule

module moe_die_stream #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 34,
    parameter int VERIFY_LAT = 40,
    parameter int ACC_BITS   = 40,
    parameter int DW         = 12
)(
    input  logic clk, rst_n, go,
    input  logic        cfg_we,
    input  logic [4:0]  cfg_field,
    input  logic [3:0]  cfg_role,
    input  logic [31:0] cfg_data,
    input  logic        route_we,
    input  logic [7:0]  route_expert, route_tok,
    input  logic        route_last,
    // table mirror for the testbench (what the sequencer appended)
    output logic        d_we,
    output logic [31:0] d_idx, d_base, d_beats, d_gap, d_dep,
    output logic [15:0] d_rows,
    output logic [7:0]  d_row_beats, d_rep, d_layer, d_expert,
    output logic [2:0]  d_scale_beats,
    output logic [1:0]  d_kind,
    output logic [3:0]  d_role,
    output logic signed [7:0] d_cmw,
    // activation for the beat being multiplied (the activation SRAM is the testbench's)
    output logic [31:0] act_desc,
    output logic [7:0]  act_beat,
    input  logic [2047:0] act,
    // pseudo-channels
    output logic [N_LANES-1:0]        req_valid,
    output logic [N_LANES-1:0]        req_tag,
    output logic [N_LANES*32-1:0]     req_addr,
    input  logic [N_LANES-1:0]        rsp_valid,
    input  logic [N_LANES-1:0]        rsp_tag,
    input  logic [N_LANES*512-1:0]    rsp_data,
    // results
    output logic                      row_valid,
    output logic [N_LANES*ACC_BITS-1:0] row_sums,
    output logic [N_LANES*10-1:0]     row_lsb8s,
    output logic [31:0]               row_desc,
    output logic [15:0]               row_index,
    output logic                      desc_done,
    output logic [31:0]               done_idx,
    output logic                      run_done,
    // observation: 0 no region yet (sequencer/route), 1 waiting on dependency+gap, 2 running
    output logic [1:0]                phase,
    output logic                      consuming,
    output logic                      starved,
    output logic [N_LANES*32-1:0]     occupancy,
    output logic                      fault,
    output logic [N_LANES-1:0]        lane_fault_rx
);
    localparam int TS = 1 << DW;
    // ---------------- table ----------------
    logic [31:0] t_base [0:TS-1], t_beats [0:TS-1], t_gap [0:TS-1], t_dep [0:TS-1], t_end [0:TS-1];
    logic [15:0] t_rows [0:TS-1];
    logic [7:0]  t_rb [0:TS-1], t_rep [0:TS-1];
    logic [2:0]  t_sb [0:TS-1];
    logic [1:0]  t_kind [0:TS-1];
    logic signed [7:0] t_cmw [0:TS-1];
    logic [31:0] count;
    logic [31:0] c;                      // region being consumed
    logic seq_done;
    moe_expert_seq #(.DW(DW)) seq (.clk, .rst_n, .go, .cfg_we, .cfg_field, .cfg_role, .cfg_data,
        .route_we, .route_expert, .route_tok, .route_last, .cons_idx(c),
        .d_we, .d_idx, .d_base, .d_beats, .d_gap, .d_dep, .d_rows, .d_row_beats, .d_rep, .d_scale_beats,
        .d_kind, .d_cmw, .d_role, .d_layer, .d_expert, .seq_done);
    always_ff @(posedge clk) begin
        if (!rst_n) count <= 0;
        else if (d_we) begin
            t_base[DW'(d_idx)] <= d_base; t_beats[DW'(d_idx)] <= d_beats; t_gap[DW'(d_idx)] <= d_gap;
            t_dep[DW'(d_idx)] <= d_dep; t_rows[DW'(d_idx)] <= d_rows; t_rb[DW'(d_idx)] <= d_row_beats;
            t_rep[DW'(d_idx)] <= d_rep; t_sb[DW'(d_idx)] <= d_scale_beats; t_kind[DW'(d_idx)] <= d_kind;
            t_cmw[DW'(d_idx)] <= d_cmw;
            count <= d_idx + 1;
        end
    end

    // ---------------- consumer ----------------
    logic [31:0] now;
    always_ff @(posedge clk) now <= !rst_n ? 0 : now + 1;
    wire [DW-1:0] ci = DW'(c);
    wire [31:0] dep = t_dep[ci];
    wire have = c < count;
    wire dep_ok = (dep == 32'hFFFF_FFFF) || (now >= t_end[DW'(dep)] + t_gap[ci]);
    logic        running;
    logic [15:0] r;
    logic [7:0]  b, p;
    logic [31:0] pad;
    logic        in_pad;
    wire [N_LANES-1:0] avail, lane_fault, lane_row_valid;
    wire all_avail = &avail;
    wire [1:0] kind = t_kind[ci];
    wire [2:0] sb = (kind == 2'd1) ? t_sb[ci] : 3'd0;
    wire last_pass = p + 1 >= t_rep[ci];
    wire step = running && all_avail && !fault;
    wire mac = step && !in_pad && p == 0 && (kind == 2'd0 || kind == 2'd1);
    wire cons = step && (in_pad || last_pass);
    wire last_beat_row = b + 1 == t_rb[ci];
    wire last_row = r + 1 == t_rows[ci];
    wire [31:0] npad = t_beats[ci] - 32'(t_rows[ci]) * 32'(t_rb[ci]);
    assign fault = |lane_fault;
    assign phase = !have ? 2'd0 : !running ? 2'd1 : 2'd2;
    assign consuming = step;
    assign starved = running && !all_avail;
    assign act_desc = c;
    assign act_beat = (kind == 2'd1) ? b - 8'(sb) : b;
    wire is_scale = (kind == 2'd1) && (b < 8'(sb));
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            c <= 0; running <= 0; r <= 0; b <= 0; p <= 0; pad <= 0; in_pad <= 0;
            desc_done <= 0; run_done <= 0; row_desc <= 0; row_index <= 0;
        end else begin
            desc_done <= 0;
            if (mac && last_beat_row) begin row_desc <= c; row_index <= r; end
            if (!running) begin
                if (have && dep_ok && go) begin running <= 1; r <= 0; b <= 0; p <= 0; in_pad <= 0; pad <= 0; end
                else if (seq_done && c == count && count != 0) run_done <= 1;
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
    for (genvar l = 0; l < N_LANES; l++) begin : lanes
        logic signed [ACC_BITS-1:0] s;
        logic signed [9:0] lsb;
        logic [31:0] occ, ra, wi;
        moe_stream_lane #(.BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT),
                          .ACC_BITS(ACC_BITS)) lane (
            .clk, .rst_n, .go, .desc_count(count), .walk_idx(wi),
            .walk_base(t_base[DW'(wi)]), .walk_beats(t_beats[DW'(wi)]),
            .req_valid(req_valid[l]), .req_tag(req_tag[l]), .req_addr(ra),
            .rsp_valid(rsp_valid[l]), .rsp_tag(rsp_tag[l]), .rsp_data(rsp_data[512*l +: 512]),
            .beat_avail(avail[l]), .consume(cons), .mac_en(mac), .is_scale, .first(b == 0), .last(last_beat_row),
            .int8_mode(kind == 2'd0), .beat_idx(is_scale ? b : act_beat), .cmw(t_cmw[ci]), .act,
            .row_valid(lane_row_valid[l]), .row_sum(s), .row_lsb8(lsb), .occupancy(occ), .fault(lane_fault[l]), .fault_rx(lane_fault_rx[l]));
        assign req_addr[32*l +: 32] = ra;
        assign row_sums[ACC_BITS*l +: ACC_BITS] = s;
        assign row_lsb8s[10*l +: 10] = lsb;
        assign occupancy[32*l +: 32] = occ;
    end
    assign row_valid = lane_row_valid[0];
endmodule
