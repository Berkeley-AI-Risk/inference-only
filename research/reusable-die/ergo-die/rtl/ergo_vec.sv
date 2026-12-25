// ergo_vec: the vector path of the Ergo MoE die.
//
// Everything between the lanes' row sums and the next region's activation codes, for one user (B = 1):
// the residual stream h (F32), the layer's const vectors, norms (sum of squares over the die link, 1/sqrt,
// norm multiply), residual gates, Q/K preparation, the router's score exchange and top 8, the experts' combine,
// the quantizer and the code stores the lanes read, and the head's candidate and its reduction.
// DESIGN.md section 2 is the step this module runs; golden/die_model.py computes the same step for all eight
// dies and the RTL is compared with it value for value.
//
// HOW IT RUNS. One program of steps per token (function `prog`): each step is one operation on the stores below,
// and the program counter moves when the operation is complete. Every die runs the same program, so every die
// asks for the same die-link collectives in the same order (ergo_gather_seq needs that). The core (ergo_die.sv)
// starts a region only when `vec_ok` says the region's input codes are complete and its output store is free;
// the program waits for a region's last row before it uses the rows. The attention consumer bounds the response time (R15).
//
// STORES (N = 128 channels per word = one row group; this die's share of an 8,192-channel vector is 8 words)
//   h_mem[8]       F32   the residual stream
//   cv[9][8]       F32   the layer's const vectors: n_in, n_pa, bg_a, rg_a, n_ff, n_pf, bg_f, rg_f, sh_n
//   ec[8][8]       F32   expert_output_norm.scale of the token's 8 experts (slot order = expert index order)
//   qn, kn         F32   q_norm, k_norm (128 each); bias_q[32] the die's router biases (Q.32); bound[5]
//   rs_mem[4]      F32   the per-row scales s_r of the layer's INT8 / INT16 rows (const page beats 30..33, 16 per
//                  lane and beat; zero on BF16 layers; in ergo_row_scale_store). An INT row's value is bf16(f32(row) x s_r)
//   raw_mem[10]    BF16  QKV rows: 8 query heads, the K head, the V head
//   loc[32]        BF16  the die's payload of the next all-gather (xn, attention out, x, relu^2 of an up region)
//   y_mem[8]       BF16  the branch a gate reads (ao, dn, the experts' combine)
//   sn_mem[8], on_mem[8][8]  BF16  shared-expert and expert outputs, normalized in place
//   xs[64], is[256]  int16 codes, 128 per word with the four block exponents: the 8,192-wide input of a region
//                  (xn, attention out, x) and the 32,768-wide one (dense intermediate; shared intermediate at 0;
//                  expert slot k at word 32k)
//
// THE ELEMENTWISE ENGINE takes VW channels per clock (a parameter: 128 is one row group per clock; 16 is an
// eighth of the multipliers and eight times the clocks).
//
// LIMITS, stated plainly: one user (B = 1); N = 128 only (the Q/K head unit and the const page layout are
// written for 128); the all-gather result is read at two words (32 values) per clock.
module ergo_vec
    import moe_fp_pkg::*;
    import moe_vec_pkg::*;
    import moe_router_pkg::*;
#(
    parameter int N = 128,
    parameter int VW = 16,
    parameter int ACC_BITS = 48,
    parameter logic [31:0] EPS = 32'h2b8cbccc,          // float32(1e-12): the checkpoint's rms_norm_eps
    parameter LUT = "sigmoid_q32.hex",
    parameter int LAT_RD = 2,                           // ergo_gather_seq read latency
    parameter int ZEROIZE_CLOCKS = 8194                 // the die's zeroize hold: the budget of the store sweep
)(
    input  logic clk, rst_n,                            // rst_n low also during zeroize
    input  logic wipe,                                  // zeroize: every store below is cleared
    output logic [1:0] erase_done,                      // the sweep of the two code memories is complete (two rails)
    // schedule constants: the same ROM replay the core's sequencer gets
    input  logic        cfg_we,
    input  logic [4:0]  cfg_field,
    input  logic [31:0] cfg_data,
    // this path's copies of fields 12, 20 and 22, for ergo_die_dp's compare
    // against the sequencer's copies (ergo_layout_bind)
    output logic [7:0]  cfg_n_layers, cfg_dense_layers,
    output logic        cfg_glob_all,
    // the region at the core's head
    input  logic [4:0]  q_role,
    input  logic [3:0]  q_slot,
    input  logic [19:0] q_pos,
    output logic        vec_ok,
    input  logic        reg_start,
    // activation codes of the next MAC beat
    input  logic [4:0]  act_role,
    input  logic [2:0]  act_kind,
    input  logic [3:0]  act_slot,
    input  logic [15:0] act_beat_next,
    output logic [2047:0] act,
    output logic [31:0] act_xe,
    output logic [7:0]  act_xetok,
    output logic signed [10:0] bf_lsb,
    // data-region beats
    input  logic [N*512-1:0] beats,
    input  logic        data_valid,
    input  logic [4:0]  data_role,
    input  logic [7:0]  data_sel,
    input  logic [3:0]  data_slot,
    input  logic [15:0] data_beat,
    // rows
    input  logic        row_valid,
    input  logic [N*ACC_BITS-1:0] row_sums,
    input  logic [N*10-1:0] row_lsb8s,
    input  logic [4:0]  row_role,
    input  logic [2:0]  row_kind,
    input  logic [3:0]  row_slot,
    input  logic [15:0] row_index,
    input  logic        row_last,
    // the token's experts, to the core's sequencer
    output logic        route_we,
    output logic [7:0]  route_expert, route_tok,
    output logic        route_last,
    // die link (ergo_gather_seq)
    output logic        req_valid,
    input  logic        req_ready,
    output logic [7:0]  req_layer, req_stage, req_words,
    output logic [19:0] req_position,
    input  logic [6:0]  ld_idx,
    output logic [255:0] ld_data,
    input  logic        g_done,
    output logic [2:0]  rd_origin,
    output logic [6:0]  rd_idx,
    input  logic [255:0] rd_data, rd_data_b,
    // K/V path and attention
    output logic        qk_valid,
    output logic [7:0]  qk_layer,
    output logic [19:0] qk_pos,
    output logic        qk_glob,
    output logic        qk_last,                        // with qk_valid: the step's last layer (the core's token gate)
    output logic [2047:0] k_row, v_row,
    output logic [8*2048-1:0] attn_q,
    output logic [31:0] qk_seq,
    input  logic [31:0] ao_seq,
    input  logic [8*128-1:0] ao_parity,
    output logic ao_protocol_fault, ao_logic_fault,
    input  logic [7:0]  ao_layer, ao_user,
    input  logic        ao_valid, ao_valid_n,
    input  logic [8*2048-1:0] ao,
    // the token
    output logic        tok_valid,
    input  logic        tok_ready,
    output logic [17:0] tok,
    // observation
    output logic [5:0]  pc_o,
    output logic [7:0]  layer_o,
    output logic        num_err                         // sticky: a unit reported a value outside its range
);
    if (N != 128) begin : bad_n $fatal(1, "ergo_vec: N = 128 only"); end
    if (N % VW != 0 || VW < 1) begin : bad_vw $fatal(1, "ergo_vec: VW must divide N"); end
    localparam int SUBS = N / VW;                       // engine steps per word
    localparam int NC = 8 * SUBS;                       // engine steps per vector
    localparam int CW = $clog2(NC + 64);
    // latencies of the vector units come from their packages (moe_elem.sv, moe_vec.sv, moe_router.sv)
    localparam int LAT_NM = LAT_NORM_MUL, LAT_RG = LAT_RESGATE, LAT_CB = LAT_COMBINE;
    localparam int LATW = (LAT_SSQ_F32 > LAT_VMAX ? LAT_SSQ_F32 : LAT_VMAX) + 2;   // the running maximum / sum has settled
    localparam int LATE = (LAT_NM > LAT_RG ? (LAT_NM > LAT_CB ? LAT_NM : LAT_CB) : (LAT_RG > LAT_CB ? LAT_RG : LAT_CB));

    // ---------------- schedule constants ----------------
    logic [7:0] n_layers, dense_layers;
    logic glob_all;
    always_ff @(posedge clk) if (cfg_we) begin
        if (cfg_field == 5'd12) n_layers <= cfg_data[7:0];
        if (cfg_field == 5'd20) dense_layers <= cfg_data[7:0];
        if (cfg_field == 5'd22) glob_all <= cfg_data[0];
    end
    assign cfg_n_layers = n_layers; assign cfg_dense_layers = dense_layers; assign cfg_glob_all = glob_all;

    // ---------------- program ----------------
    typedef enum logic [3:0] {O_WAIT, O_SSQ, O_NMUL, O_GATE, O_GQ, O_SET, O_QK, O_AO, O_SCORE, O_COMB, O_HEAD,
                              O_KSET, O_KLOOP, O_BR, O_NEXT, O_END} op_t;
    // wait conditions
    localparam logic [3:0] C_EMB = 0, C_LC = 1, C_QKV = 2, C_O = 3, C_DUP = 4, C_DDN = 5, C_RTR = 6, C_SUP = 7,
                           C_SDN = 8, C_EUP = 9, C_EDN = 10, C_HEAD = 11;
    // ready flags
    localparam logic [3:0] F_XN = 0, F_O = 1, F_X = 2, F_DD = 3, F_SD = 4, F_ED = 5, F_HD = 6;
    // sum-of-squares sources and norm-multiply targets
    localparam logic [3:0] S_H = 0, S_Y = 1, S_SN = 2, S_ON = 3;
    localparam logic [3:0] D_LOC = 0, D_SN = 2, D_ON = 3;
    localparam logic [3:0] W_EC = 15;                   // weight select: 0..8 a const vector, 15 the expert's
    // gather-and-quantize shapes
    localparam logic [3:0] GQ_X = 0, GQ_XR = 1, GQ_D0 = 2, GQ_D1 = 3, GQ_S = 4, GQ_E = 5;
    typedef struct packed { op_t op; logic [3:0] a, b, c; logic [4:0] st; logic kx; logic [5:0] tgt; } step_t;
    localparam logic [5:0] PC_LAYER = 6'd1, PC_DENSE = 6'd19, PC_MOE = 6'd27, PC_HEAD = 6'd49;
    // Every call gives all seven fields: no default arguments. sv2v 0.0.13 turns a function's default arguments into
    // assignments at the start of its body, which overwrite the caller's values, so every Yosys run of this unit saw
    // a program with a = b = c = st = kx = tgt = 0. Verilator reads
    // the SystemVerilog directly and was not affected.
    function automatic step_t mk(input op_t op, input logic [3:0] a, input logic [3:0] b, input logic [3:0] c,
                                 input logic [4:0] st, input logic kx, input logic [5:0] tgt);
        mk.op = op; mk.a = a; mk.b = b; mk.c = c; mk.st = st; mk.kx = kx; mk.tgt = tgt;
    endfunction
    function automatic step_t prog(input logic [5:0] p);
        case (p)
            6'd0:  return mk(O_WAIT, C_EMB, 0, 0, 5'd0, 1'b0, 6'd0);
            // attention half
            6'd1:  return mk(O_WAIT, C_LC, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd2:  return mk(O_SSQ, S_H, 0, 0, 5'd1, 1'b0, 6'd0);
            6'd3:  return mk(O_NMUL, S_H, 4'd0, D_LOC, 5'd0, 1'b0, 6'd0);
            6'd4:  return mk(O_GQ, GQ_X, 0, 0, 5'd2, 1'b0, 6'd0);
            6'd5:  return mk(O_SET, F_XN, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd6:  return mk(O_WAIT, C_QKV, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd7:  return mk(O_QK, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd8:  return mk(O_AO, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd9:  return mk(O_GQ, GQ_X, 0, 0, 5'd3, 1'b0, 6'd0);
            6'd10: return mk(O_SET, F_O, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd11: return mk(O_WAIT, C_O, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd12: return mk(O_SSQ, S_Y, 0, 0, 5'd4, 1'b0, 6'd0);
            6'd13: return mk(O_GATE, 4'd2, 4'd1, 4'd3, 5'd0, 1'b0, 6'd0);
            6'd14: return mk(O_SSQ, S_H, 0, 0, 5'd5, 1'b0, 6'd0);
            6'd15: return mk(O_NMUL, S_H, 4'd4, D_LOC, 5'd0, 1'b0, 6'd0);
            6'd16: return mk(O_GQ, GQ_XR, 0, 0, 5'd6, 1'b0, 6'd0);
            6'd17: return mk(O_SET, F_X, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd18: return mk(O_BR, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            // dense FFN
            6'd19: return mk(O_WAIT, C_DUP, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd20: return mk(O_GQ, GQ_D0, 0, 0, 5'd7, 1'b0, 6'd0);
            6'd21: return mk(O_GQ, GQ_D1, 0, 0, 5'd8, 1'b0, 6'd0);
            6'd22: return mk(O_SET, F_DD, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd23: return mk(O_WAIT, C_DDN, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd24: return mk(O_SSQ, S_Y, 0, 0, 5'd9, 1'b0, 6'd0);
            6'd25: return mk(O_GATE, 4'd6, 4'd5, 4'd7, 5'd0, 1'b0, 6'd0);
            6'd26: return mk(O_NEXT, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            // MoE FFN
            6'd27: return mk(O_WAIT, C_RTR, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd28: return mk(O_SCORE, 0, 0, 0, 5'd7, 1'b0, 6'd0);
            6'd29: return mk(O_WAIT, C_SUP, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd30: return mk(O_GQ, GQ_S, 0, 0, 5'd8, 1'b0, 6'd0);
            6'd31: return mk(O_SET, F_SD, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd32: return mk(O_WAIT, C_SDN, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd33: return mk(O_SSQ, S_SN, 0, 0, 5'd9, 1'b0, 6'd0);
            6'd34: return mk(O_NMUL, S_SN, 4'd8, D_SN, 5'd0, 1'b0, 6'd0);
            6'd35: return mk(O_KSET, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd36: return mk(O_WAIT, C_EUP, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd37: return mk(O_GQ, GQ_E, 0, 0, 5'd10, 1'b1, 6'd0);
            6'd38: return mk(O_SET, F_ED, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd39: return mk(O_KLOOP, 0, 0, 0, 0, 0, 6'd36);
            6'd40: return mk(O_KSET, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd41: return mk(O_WAIT, C_EDN, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd42: return mk(O_SSQ, S_ON, 0, 0, 5'd18, 1'b1, 6'd0);
            6'd43: return mk(O_NMUL, S_ON, W_EC, D_ON, 5'd0, 1'b0, 6'd0);
            6'd44: return mk(O_KLOOP, 0, 0, 0, 0, 0, 6'd41);
            6'd45: return mk(O_COMB, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd46: return mk(O_SSQ, S_Y, 0, 0, 5'd26, 1'b0, 6'd0);
            6'd47: return mk(O_GATE, 4'd6, 4'd5, 4'd7, 5'd0, 1'b0, 6'd0);
            6'd48: return mk(O_NEXT, 0, 0, 0, 5'd0, 1'b0, 6'd0);
            // final norm and head (layer id = n_layers)
            6'd49: return mk(O_WAIT, C_LC, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd50: return mk(O_SSQ, S_H, 0, 0, 5'd1, 1'b0, 6'd0);
            6'd51: return mk(O_NMUL, S_H, 4'd0, D_LOC, 5'd0, 1'b0, 6'd0);
            6'd52: return mk(O_GQ, GQ_X, 0, 0, 5'd2, 1'b0, 6'd0);
            6'd53: return mk(O_SET, F_HD, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd54: return mk(O_WAIT, C_HEAD, 0, 0, 5'd0, 1'b0, 6'd0);
            6'd55: return mk(O_HEAD, 0, 0, 0, 5'd3, 1'b0, 6'd0);
            default: return mk(O_END, 0, 0, 0, 5'd0, 1'b0, 6'd0);
        endcase
    endfunction

    logic [5:0] pc;
    logic [3:0] sub;
    logic [CW-1:0] cnt;
    logic [2:0] k;
    logic [7:0] layer;
    logic [19:0] pos;
    step_t st;
    assign st = prog(pc);
    assign pc_o = pc;
    assign layer_o = layer;
    wire is_dense = layer < dense_layers;
    wire is_glob = glob_all || layer[1:0] == 2'd3;
    wire [4:0] stage = st.st + (st.kx ? 5'(k) : 5'd0);

    // ---------------- stores ----------------
    logic [N*32-1:0] h_mem [0:7];
    logic [N*32-1:0] cv [0:8][0:7];
    logic [N*32-1:0] ec [0:7][0:7];
    logic [31:0] qn [0:127], kn [0:127];
    logic [35:0] bias_q [0:31];
    logic signed [15:0] bound [0:4];                    // qkv, o, up, down, head
    logic [7:0] ewmax;
    logic [N*16-1:0] raw_mem [0:9];
    logic [N*16-1:0] loc [0:31];
    logic [N*16-1:0] y_mem [0:7];
    logic [N*16-1:0] sn_mem [0:7];
    logic [N*16-1:0] on_mem [0:7][0:7];
    logic [2079:0] xs [0:63];
    logic [2079:0] is [0:255];
    logic [7:0] etok_x, etok_d, etok_e [0:7];
    // Zeroize. The two code memories (xs, is) are swept by address inside the hold; the register arrays and the
    // data registers are cleared in every clock of the wipe; the router lanes' x registers are overwritten with
    // zeros by the sweep and their partial sums by one flush beat; the units' pipelines take zeros from the
    // cleared stores. Registers inside the units that load only on a start are the units' own (moe_elem.sv,
    // moe_router.sv, ergo_qk_prep.sv).
    wire wz_we;
    wire [7:0] wz_addr;
    qwen_zeroize_sweep_checked #(.DEPTH(256), .BUDGET(ZEROIZE_CLOCKS)) store_sweep (
        .clk, .rst_n(rst_n || wipe), .wipe, .sweep_write(wz_we), .sweep_address(wz_addr), .erase_done);
    wire wz_flush = wipe && wz_we && wz_addr[7:2] == 6'd20;   // after the 64 x chunks are zero

    // ---------------- flags ----------------
    logic emb_loaded, lc_loaded, rtr_done, rope_ok;
    logic [7:0] ec_loaded;
    logic f_xn, f_o, f_x, f_dd, f_sd, f_hd;
    logic [7:0] f_ed;
    logic rd_qkv, rd_o, rd_dup, rd_ddn, rd_sup, rd_sdn;
    logic [7:0] rd_eup, rd_edn;
    wire head_cand_valid;
    always_comb begin
        case (q_role)
            5'd14:   vec_ok = st.op == O_WAIT && st.a == C_EMB && !emb_loaded;
            5'd16:   vec_ok = st.op == O_WAIT && st.a == C_LC && !lc_loaded;
            5'd0:    vec_ok = f_xn;
            5'd3:    vec_ok = f_o;
            5'd4, 5'd5, 5'd11: vec_ok = f_x;
            5'd12:   vec_ok = f_dd;
            5'd6:    vec_ok = f_sd;
            5'd7:    vec_ok = f_sd;                    // the shared intermediate has left `loc`
            5'd17:   vec_ok = f_sd;
            5'd8:    vec_ok = f_ed[q_slot[2:0]];
            5'd13:   vec_ok = f_hd;
            default: vec_ok = 1'b0;
        endcase
    end
    function automatic logic cond(input logic [3:0] c);
        case (c)
            C_EMB:  return emb_loaded;
            C_LC:   return lc_loaded;
            C_QKV:  return rd_qkv;
            C_O:    return rd_o;
            C_DUP:  return rd_dup;
            C_DDN:  return rd_ddn;
            C_RTR:  return rtr_done;
            C_SUP:  return rd_sup;
            C_SDN:  return rd_sdn;
            C_EUP:  return rd_eup[k];
            C_EDN:  return rd_edn[k] && ec_loaded[k];
            C_HEAD: return head_cand_valid;
            default: return 1'b0;
        endcase
    endfunction

    // ---------------- elementwise engine ----------------
    // step `cnt` of an operation takes VW channels: word eg, slice es
    wire [2:0] eg = 3'(cnt / SUBS);
    wire [$clog2(SUBS+1)-1:0] es = ($clog2(SUBS+1))'(cnt % SUBS);
    wire e_run = (st.op == O_NMUL || st.op == O_GATE || st.op == O_COMB) && sub == 4'd1 && int'(cnt) < NC;
    wire ssq_f32 = st.a == S_H;
    wire vmax_en = st.op == O_SSQ && sub == 4'd1;
    wire ssq_en = st.op == O_SSQ && sub == 4'd3;
    wire e_clear = st.op == O_SSQ && sub == 4'd0;
    // source words
    logic [N*16-1:0] src16;
    logic [N*32-1:0] wsel;
    always_comb begin
        case (st.a)
            S_Y:     src16 = y_mem[eg];
            S_SN:    src16 = sn_mem[eg];
            default: src16 = on_mem[k][eg];
        endcase
        wsel = st.b == W_EC ? ec[k][eg] : cv[st.b][eg];
    end
    // the word of each operand, then the step's VW channels of it
    wire [N*32-1:0] hword = h_mem[eg];
    wire [N*16-1:0] yword = y_mem[eg];
    wire [N*16-1:0] snword = sn_mem[eg];
    wire [N*32-1:0] npfword = cv[st.b][eg], bgword = cv[st.a][eg], rgword = cv[st.c][eg];
    wire [32*VW-1:0] exf = hword[32*VW*es +: 32*VW];    // the residual stream (F32)
    wire [16*VW-1:0] exb = src16[16*VW*es +: 16*VW];    // a BF16 source
    wire [32*VW-1:0] e_w = wsel[32*VW*es +: 32*VW];
    wire [16*VW-1:0] e_y = yword[16*VW*es +: 16*VW];
    wire [16*VW-1:0] e_sn = snword[16*VW*es +: 16*VW];
    wire [32*VW-1:0] e_npf = npfword[32*VW*es +: 32*VW], e_bg = bgword[32*VW*es +: 32*VW], e_rg = rgword[32*VW*es +: 32*VW];
    logic [16*VW-1:0] e_on [0:7];
    always_comb for (int e = 0; e < 8; e++) e_on[e] = on_mem[e][eg][16*VW*es +: 16*VW];
    logic [RW-1:0] R_q;
    logic signed [15:0] er_q;
    logic [127:0] wt;                                   // the routing weights, slot k at [16k +: 16]
    wire [31:0] nmf_y [0:VW-1], nmb_y [0:VW-1];
    wire [31:0] rg_y [0:VW-1];
    wire [15:0] cb_y [0:VW-1];
    wire [VW-1:0] rg_ix, cb_ix;
    for (genvar j = 0; j < VW; j++) begin : el
        wire [31:0] xh = exf[32*j +: 32];
        wire [31:0] w = e_w[32*j +: 32];
        moe_norm_mul #(.F32(1'b1), .OUT_F32(1'b0)) nmulf (.clk, .x(xh), .R(R_q), .er(er_q), .w, .y(nmf_y[j]));
        moe_norm_mul #(.F32(1'b0), .OUT_F32(1'b0)) nmulb (.clk, .x({16'b0, exb[16*j +: 16]}), .R(R_q), .er(er_q), .w, .y(nmb_y[j]));
        moe_resgate rgate (.clk, .y(e_y[16*j +: 16]), .R(R_q), .er(er_q), .npf(e_npf[32*j +: 32]), .bg(e_bg[32*j +: 32]),
                           .rg(e_rg[32*j +: 32]), .h(xh), .hn(rg_y[j]), .inexact(rg_ix[j]));
        logic [127:0] on_j;
        always_comb for (int e = 0; e < 8; e++) on_j[16*e +: 16] = e_on[e][16*j +: 16];
        wire [15:0] routed_j;
        moe_combine #(.K(8)) comb (.clk, .on(on_j), .wt, .sn(e_sn[16*j +: 16]), .routed(routed_j), .y(cb_y[j]),
                                   .inexact(cb_ix[j]));
        wire unused_el = ^{routed_j, nmf_y[j][31:16], nmb_y[j][31:16]};
    end
    wire unused_ix = ^{rg_ix, cb_ix};
    // sum of squares of this die's share, 1/sqrt of the eight dies' sum
    wire [7:0] vf_emax, vb_emax;
    wire [77:0] vf_sum, vb_sum;
    moe_vmax #(.V(VW), .F32(1'b1)) vmaxf (.clk, .rst_n, .clear(e_clear), .en(vmax_en && ssq_f32), .x(exf), .emax(vf_emax));
    moe_vmax #(.V(VW), .F32(1'b0)) vmaxb (.clk, .rst_n, .clear(e_clear), .en(vmax_en && !ssq_f32), .x(exb), .emax(vb_emax));
    moe_ssq #(.V(VW), .F32(1'b1)) ssqf (.clk, .rst_n, .clear(e_clear), .en(ssq_en && ssq_f32), .emax(vf_emax), .x(exf), .sum(vf_sum));
    moe_ssq #(.V(VW), .F32(1'b0)) ssqb (.clk, .rst_n, .clear(e_clear), .en(ssq_en && !ssq_f32), .emax(vb_emax), .x(exb), .sum(vb_sum));
    wire [7:0] v_emax = ssq_f32 ? vf_emax : vb_emax;
    wire [77:0] v_sum = ssq_f32 ? vf_sum : vb_sum;
    logic [8*78-1:0] psum;
    logic [8*8-1:0] pemax;
    wire [80:0] m_sum;
    wire [7:0] m_emax;
    wire m_done;
    moe_ssq_merge #(.P(8)) merge (.clk, .rst_n, .start(st.op == O_SSQ && sub == 4'd9), .psum, .pemax, .done(m_done),
                                  .sum(m_sum), .emax(m_emax));
    wire rs_busy, rs_done;
    wire [RW-1:0] rs_R;
    wire signed [15:0] rs_er;
    // mean over 8,192 = 2^13: the LSB of the merged sum is 2^(2 emax - 316 - 13)
    wire signed [15:0] rs_se = 16'(2 * int'(m_emax) - 329);
    moe_rsqrt rsq (.clk, .rst_n, .start(st.op == O_SSQ && sub == 4'd11), .S(m_sum), .se(rs_se), .eps(EPS),
                   .busy(rs_busy), .done(rs_done), .R(rs_R), .er(rs_er));
    logic [255:0] part_word;                            // this die's partial: sum in 77:0, exponent in 87:80
    // tags of the engine's results
    logic [LATE:0] tv;
    logic [CW-1:0] tc [0:LATE];
    always_comb begin tv[0] = e_run; tc[0] = cnt; end
    for (genvar i = 1; i <= LATE; i++) begin : tg
        always_ff @(posedge clk) begin tv[i] <= rst_n && tv[i-1]; tc[i] <= tc[i-1]; end
    end
    wire nm_wv = st.op == O_NMUL && tv[LAT_NM];
    wire rg_wv = st.op == O_GATE && tv[LAT_RG];
    wire cb_wv = st.op == O_COMB && tv[LAT_CB];
    wire [2:0] nm_g = 3'(tc[LAT_NM] / SUBS), rg_g = 3'(tc[LAT_RG] / SUBS), cb_g = 3'(tc[LAT_CB] / SUBS);
    wire [$clog2(SUBS+1)-1:0] nm_s = ($clog2(SUBS+1))'(tc[LAT_NM] % SUBS), rg_s = ($clog2(SUBS+1))'(tc[LAT_RG] % SUBS),
                              cb_s = ($clog2(SUBS+1))'(tc[LAT_CB] % SUBS);
    logic [16*VW-1:0] nm_o, cb_o;
    logic [32*VW-1:0] rg_o;
    always_comb for (int j = 0; j < VW; j++) begin
        nm_o[16*j +: 16] = ssq_f32 ? nmf_y[j][15:0] : nmb_y[j][15:0];
        cb_o[16*j +: 16] = cb_y[j];
        rg_o[32*j +: 32] = rg_y[j];
    end

    // ---------------- rows from the lanes ----------------
    // stage 0: one rounding of every lane's row sum to BF16 (zero when the token's exponent is 0)
    logic [7:0] row_etok;
    logic signed [15:0] row_bound;
    always_comb begin
        case (row_role)
            5'd6, 5'd12: row_etok = etok_d;
            5'd8:        row_etok = etok_e[row_slot[2:0]];
            default:     row_etok = etok_x;
        endcase
        case (row_role)
            5'd0:        row_bound = bound[0];
            5'd3:        row_bound = bound[1];
            5'd5, 5'd11: row_bound = bound[2];
            5'd6, 5'd12: row_bound = bound[3];
            default:     row_bound = bound[4];
        endcase
    end
    // tags of the rows inside row_round (LAT_ROW_ROUND) and relu2_bf16 (LAT_RELU2)
    // LRS: the row's BF16 value, LAT_ROW_SCALE clocks after row_round (the per-row scale of INT rows; every row takes
    // the same clocks, so the BF16 and FP4 rows keep their values)
    localparam int LAT_ROW_SCALE = 2;                   // ergo_row_scale: f, s -> bf16, range_err
    localparam int LRR = LAT_ROW_ROUND, LRS = LAT_ROW_ROUND + LAT_ROW_SCALE, LRQ = LRS + LAT_RELU2;
    typedef struct packed { logic v, last, zero, fp4, ir; logic [5:0] sk; logic [4:0] role; logic [3:0] slot; logic [4:0] idx; } rtag_t;
    rtag_t rq [0:LRQ];
    always_comb begin
        rq[0].v = row_valid && row_role != 5'd13; rq[0].last = row_last; rq[0].zero = row_etok == 8'd0; rq[0].fp4 = row_kind == 3'd1;
        rq[0].role = row_role; rq[0].slot = row_slot; rq[0].idx = row_index[4:0];
        // INT8 / INT16 rows: entry sk of the layer's scale table (qkv 0.., o 10.., up 18.., dense down 50.., shared down 26..)
        rq[0].ir = row_kind == 3'd0 || row_kind == 3'd4;
        case (row_role)
            5'd3:        rq[0].sk = 6'd10 + 6'(row_index[4:0]);
            5'd5, 5'd11: rq[0].sk = 6'd18 + 6'(row_index[4:0]);
            5'd6:        rq[0].sk = 6'd26 + 6'(row_index[4:0]);
            5'd12:       rq[0].sk = 6'd50 + 6'(row_index[4:0]);
            default:     rq[0].sk = 6'(row_index[4:0]);
        endcase
    end
    for (genvar i = 1; i <= LRQ; i++) begin : rqd
        always_ff @(posedge clk) begin rq[i] <= rq[i-1]; if (!rst_n) rq[i].v <= 1'b0; end
    end
    wire rtag_t r1 = rq[LRS], r2 = rq[LRQ];
    wire r1_up = r1.role == 5'd5 || r1.role == 5'd7 || r1.role == 5'd11;
    wire r2_up = r2.role == 5'd5 || r2.role == 5'd7 || r2.role == 5'd11;
    wire r1_w = r1.v && !r1_up, r2_w = r2.v && r2_up;
    wire [N*16-1:0] r1_b, r2_sq;
    // the per-row scales s_r of the INT rows: layer const page beats 30..33, lane l's own beat, 16 F32 words each
    // (entry k at beat 30 + k / 16, bits 32 (k mod 16) +: 32); read a clock before row_round's output
    // (ergo_row_scale_store: rs_mem and the read register sc_q, both cleared in every clock of the wipe)
    wire [N*32-1:0] sc_q;
    ergo_row_scale_store #(.N(N)) rss (.clk, .wipe,
        .we(data_valid && data_role == 5'd16 && data_beat >= 16'd30 && data_beat < 16'd34), .wsel(2'(data_beat - 16'd30)),
        .wdata(beats), .rk(rq[LRR-1].sk), .s(sc_q));
    wire [N-1:0] rr_err, sq_err;
    for (genvar l = 0; l < N; l++) begin : rr
        wire signed [9:0] lsb8 = row_lsb8s[10*l +: 10];
        // FP4: lsb8 - 128 + etok - 141; BF16: bound - ACC_BITS + etok - 141
        wire signed [11:0] kk = row_kind == 3'd1 ? 12'(lsb8) + 12'(row_etok) - 12'sd269
                                                 : 12'(row_bound) + 12'(row_etok) - 12'(ACC_BITS) - 12'sd141;
        wire [31:0] f32u;
        wire [15:0] b, b1;
        wire re, re2;
        // FP4 expert rows: F32, then BF16 (two roundings); BF16 lane rows: one rounding (fx_bf16)
        row_round #(.AW(ACC_BITS)) rnd (.clk, .a(row_sums[ACC_BITS*l +: ACC_BITS]), .k(kk), .f32(f32u), .bf16(b),
                                        .bf16_once(b1), .range_err(re));
        // the same LAT_ROW_SCALE clocks for every row; INT rows: BF16(F32(row) x s_r) (ergo_row_scale)
        logic [15:0] b_d [1:LAT_ROW_SCALE], b1_d [1:LAT_ROW_SCALE];
        logic re_d [1:LAT_ROW_SCALE];
        always_ff @(posedge clk) begin
            b_d[1] <= b; b1_d[1] <= b1; re_d[1] <= re;
            for (int i = 2; i <= LAT_ROW_SCALE; i++) begin b_d[i] <= b_d[i-1]; b1_d[i] <= b1_d[i-1]; re_d[i] <= re_d[i-1]; end
        end
        wire [15:0] bs;
        wire se;
        ergo_row_scale scl (.clk, .f(f32u), .s(sc_q[32*l +: 32]), .bf16(bs), .range_err(se));
        assign r1_b[16*l +: 16] = r1.zero ? 16'd0 : r1.ir ? bs : r1.fp4 ? b_d[LAT_ROW_SCALE] : b1_d[LAT_ROW_SCALE];
        assign rr_err[l] = (re_d[LAT_ROW_SCALE] || (r1.ir && se)) && r1.v && !r1.zero;
        relu2_bf16 sqr (.clk, .u(r1_b[16*l +: 16]), .y(r2_sq[16*l +: 16]), .range_err(re2));
        assign sq_err[l] = re2 && r2_w;
    end
    // the head's candidate: the largest accumulator on this die, lower index on ties
    wire [14:0] cand_idx;
    wire signed [ACC_BITS-1:0] cand_acc;
    logic cand_take;
    ergo_head_argmax #(.N_LANES(N), .ACC_BITS(ACC_BITS), .ROWS(32768)) hmax (
        .clk, .rst_n, .row_valid, .row_head(row_role == 5'd13), .row_last, .row_index, .row_sums,
        .tok_valid(head_cand_valid), .tok_ready(cand_take), .tok(cand_idx), .tok_sum(cand_acc));

    // ---------------- Q/K preparation ----------------
    logic [64*32-1:0] rope_c, rope_s;        // float32 cos and sin of the position's 64 angles (the released rule)
    logic rope_start;
    wire rp_busy, rp_done, rp_we;
    wire [5:0] rp_idx;
    wire [31:0] rp_cos, rp_sin;
    ergo_rope_angle rope (.clk, .rst_n, .start(rope_start), .pos, .busy(rp_busy), .done(rp_done), .we(rp_we), .widx(rp_idx),
                          .wcos(rp_cos), .wsin(rp_sin));
    always_ff @(posedge clk) begin
        if (rp_we) begin rope_c[32*rp_idx +: 32] <= rp_cos; rope_s[32*rp_idx +: 32] <= rp_sin; end
        if (!rst_n) begin rope_c <= '0; rope_s <= '0; end
    end
    logic [128*32-1:0] qn_w, kn_w;
    always_comb for (int i = 0; i < 128; i++) begin qn_w[32*i +: 32] = qn[i]; kn_w[32*i +: 32] = kn[i]; end
    wire qk_start = st.op == O_QK && sub == 4'd1;
    wire [8:0] qh_done, qh_busy, qh_err;
    wire [2047:0] qh_y [0:8];
    for (genvar g = 0; g < 9; g++) begin : qh
        ergo_qk_head head (.clk, .rst_n, .start(qk_start), .rope(!is_glob), .x(raw_mem[g]), .w(g == 8 ? kn_w : qn_w),
                           .eps(EPS), .cs(rope_c), .sn(rope_s), .busy(qh_busy[g]), .done(qh_done[g]), .y(qh_y[g]),
                           .err(qh_err[g]));
    end
    logic ao_take;
    wire [8*128-1:0] ao_parity_bad;
    for (genvar word = 0; word < 8*128; word++) begin : check_word
        assign ao_parity_bad[word] = (^ao[16*word +: 16]) != ao_parity[word];
    end
    ergo_kv_ao_guard ao_guard (
        .clk, .rst_n, .await_ao(st.op == O_AO),
        .qk_valid, .qk_layer, .qk_user(8'd0), .qk_seq,
        .ao_valid, .ao_valid_n, .ao_layer, .ao_user, .ao_seq, .ao_take,
        .data_bad(|ao_parity_bad), .protocol_fault(ao_protocol_fault), .logic_fault(ao_logic_fault));

    // ---------------- router ----------------
    wire rt_en = data_valid && data_role == 5'd4 && data_beat < 16'd64;
    logic rt_xclear, rt_xwe;
    logic [5:0] rt_xchunk;
    logic [2047:0] rt_xdata;
    wire [7:0] rt_exmax;
    wire [32*72-1:0] rt_logit;
    router_core #(.N_LANES(N), .F(40), .AW(72)) rcore (
        .clk, .rst_n(rst_n || wipe), .x_clear(rt_xclear), .x_we(rt_xwe), .x_chunk(rt_xchunk), .x_wdata(rt_xdata), .ewmax,
        .exmax(rt_exmax), .en(rt_en || wz_flush), .first(data_beat == 16'd0 || wz_flush), .k(data_beat[5:0]), .w(beats),
        .logit(rt_logit));
    logic [4:0] rt_wait;
    // this die's 32 scores, one per clock; the bias table is written from the const page
    logic bw_run;
    logic [4:0] bw_i;
    wire sc_lgv = st.op == O_SCORE && sub == 4'd1;
    wire sc_valid;
    wire [4:0] sc_idx;
    wire [32:0] sc_sig;
    wire [36:0] sc_score;
    router_score #(.AW(72), .F(40), .IW(5), .LUT(LUT)) rscore (
        .clk, .rst_n, .exmax(rt_exmax), .ewmax, .bias_we(bw_run), .bias_addr(bw_i), .bias_wdata(bias_q[bw_i]),
        .lg_valid(sc_lgv), .lg_idx(cnt[4:0]), .lg(rt_logit[72*cnt[4:0] +: 72]),
        .sc_valid, .sc_idx, .sig(sc_sig), .score(sc_score));
    logic [32:0] my_sig [0:31];
    logic [36:0] my_score [0:31];
    // the 256 scores in index order -> top 8 and their weights
    logic t8_start, t8_in, t8_finish;
    logic [7:0] t8_idx;
    logic [32:0] t8_sig;
    logic [36:0] t8_score;
    wire t8_done;
    wire [63:0] top_idx;
    wire [127:0] top_w;
    wire [8*37-1:0] top_score;
    wire [8*33-1:0] top_sig;
    router_top8 rtop (.clk, .rst_n, .start(t8_start), .in_valid(t8_in), .in_idx(t8_idx), .in_sig(t8_sig),
                      .in_score(t8_score), .finish(t8_finish), .done(t8_done), .top_idx, .top_w, .top_score, .top_sig);
    wire unused_top = ^{top_score, top_sig};
    logic [7:0] sel [0:7];                              // the token's experts in index order
    // rank of each of the top 8 by expert index (all distinct)
    logic [2:0] rank8 [0:7];
    always_comb for (int a = 0; a < 8; a++) begin
        rank8[a] = '0;
        for (int b = 0; b < 8; b++) if (top_idx[8*b +: 8] < top_idx[8*a +: 8]) rank8[a] = rank8[a] + 3'd1;
    end
    logic [255:0] pw;                                   // a score word read back from the link

    // ---------------- die link ----------------
    // reads: (origin, index) now, the word LAT_RD clocks later
    logic rdv;
    logic [2:0] ro;
    logic [6:0] ri;
    logic [LAT_RD:0] rtv;
    logic [2:0] rto [0:LAT_RD];
    logic [6:0] rti [0:LAT_RD];
    always_comb begin rtv[0] = rdv; rto[0] = ro; rti[0] = ri; end
    for (genvar i = 1; i <= LAT_RD; i++) begin : rt
        always_ff @(posedge clk) begin rtv[i] <= rst_n && rtv[i-1]; rto[i] <= rto[i-1]; rti[i] <= rti[i-1]; end
    end
    wire rv = rtv[LAT_RD];
    wire [2:0] rvo = rto[LAT_RD];
    wire [6:0] rvi = rti[LAT_RD];
    // head reduction over the eight candidates (reads the link itself while it is busy)
    logic hr_start;
    wire hr_busy, hr_tok_valid;
    wire [2:0] hr_origin, hr_wrank;
    wire [6:0] hr_idx;
    wire [17:0] hr_tok;
    wire signed [47:0] hr_wacc;
    wire signed [15:0] hr_wbound;
    ergo_head_reduce #(.RD_LAT(LAT_RD)) hred (
        .clk, .rst_n, .clear(1'b0), .start(hr_start), .busy(hr_busy), .rd_origin(hr_origin), .rd_idx(hr_idx), .rd_data,
        .tok_valid(hr_tok_valid), .tok(hr_tok), .win_rank(hr_wrank), .win_acc(hr_wacc), .win_bound(hr_wbound));
    wire unused_hr = ^{hr_wrank, hr_wacc, hr_wbound, rs_busy, rp_busy, qh_busy};
    assign rd_origin = hr_busy ? hr_origin : ro;
    assign rd_idx = hr_busy ? hr_idx : ri;
    // gather-and-quantize shape of the current step
    logic [7:0] gq_words, gq_base;
    logic [5:0] gq_dstride;
    logic [4:0] gq_lbase;
    logic gq_i, gq_clear, gq_rtr;
    always_comb begin
        gq_words = 8'd64; gq_base = 8'd0; gq_dstride = 6'd8; gq_lbase = 5'd0; gq_i = 1'b0; gq_clear = 1'b1; gq_rtr = 1'b0;
        case (st.a)
            GQ_XR: gq_rtr = 1'b1;
            GQ_D0: begin gq_words = 8'd128; gq_dstride = 6'd32; gq_i = 1'b1; end
            GQ_D1: begin gq_words = 8'd128; gq_dstride = 6'd32; gq_i = 1'b1; gq_base = 8'd16; gq_lbase = 5'd16; gq_clear = 1'b0; end
            GQ_S:  gq_i = 1'b1;
            GQ_E:  begin gq_words = 8'd32; gq_dstride = 6'd4; gq_i = 1'b1; gq_base = {k, 5'd0}; gq_lbase = {k, 2'd0}; end
            default: ;
        endcase
    end
    wire [6:0] gq_half = 7'(gq_words >> 1);
    wire [3:0] gq_hch = 4'(gq_words >> 4);              // chunks per half
    // request
    assign req_valid = (st.op == O_SSQ && sub == 4'd5) || (st.op == O_GQ && sub == 4'd1) || (st.op == O_SCORE && sub == 4'd2)
                       || (st.op == O_HEAD && sub == 4'd1);
    assign req_layer = layer;
    assign req_stage = 8'(stage);
    assign req_words = st.op == O_GQ ? gq_words : st.op == O_SCORE ? 8'd16 : 8'd1;
    assign req_position = pos;
    // the local payload, one clock after its index
    logic [255:0] cand_word;
    always_ff @(posedge clk) begin
        case (st.op)
            O_GQ:    ld_data <= loc[gq_lbase + 5'(ld_idx[6:3])][256*ld_idx[2:0] +: 256];
            O_SCORE: ld_data <= {27'b0, my_score[{ld_idx[3:0], 1'b1}], 31'b0, my_sig[{ld_idx[3:0], 1'b1}],
                                 27'b0, my_score[{ld_idx[3:0], 1'b0}], 31'b0, my_sig[{ld_idx[3:0], 1'b0}]};
            O_HEAD:  ld_data <= cand_word;
            default: ld_data <= part_word;
        endcase
        if (!rst_n) ld_data <= '0;
    end
    // quantizer: a chunk of 128 gathered values -> 128 codes and four block exponents
    logic [2047:0] ca, cb, hb;
    logic pend_a, pend_b, q_clear;
    logic [7:0] pa_addr, pb_addr;
    logic [5:0] pa_x, pb_x;
    wire [2047:0] q_in = pend_a ? ca : hb;
    wire [7:0] q_etok;
    wire [31:0] q_eb;
    wire [2047:0] q_codes;
    // act_quant_blk128_p: codes and block maxima one clock after q_in (a register between the max tree and the
    // element quantizers). The code store write follows one clock later with them.
    act_quant_blk128_p quant (.clk, .rst_n, .clear(q_clear), .acc(pend_a || pend_b), .xin(q_in),
                              .etok(q_etok), .eb(q_eb), .q(q_codes));
    logic q_we;
    logic [7:0] q_addr;
    always_ff @(posedge clk) begin
        q_we <= pend_a || pend_b; q_addr <= pend_a ? pa_addr : pb_addr;
        if (!rst_n) begin q_we <= 1'b0; q_addr <= '0; end
    end
    always_comb begin
        // zeroize: zeros into the 64 x chunks (sweep addresses 0..63), then the running maximum is cleared (72..75),
        // then one beat with first = 1 makes every partial sum zero (80..83, wz_flush)
        rt_xwe = wipe ? wz_we && wz_addr[7:6] == 2'd0 : (pend_a || pend_b) && gq_rtr;   // raw values: not delayed
        rt_xchunk = wipe ? wz_addr[5:0] : pend_a ? pa_x : pb_x;
        rt_xdata = wipe ? '0 : q_in;
        rt_xclear = wipe ? wz_we && wz_addr[7:2] == 6'd18 : st.op == O_GQ && sub == 4'd0 && gq_rtr;
    end

    // ---------------- activation codes for the lanes ----------------
    wire [1:0] a_sh = act_kind == 3'd1 ? 2'd2 : act_kind == 3'd0 ? 2'd1 : 2'd0;
    wire [17:0] a0 = 18'(act_beat_next) << a_sh;
    wire a_use_i = act_role == 5'd6 || act_role == 5'd8 || act_role == 5'd12;
    wire [7:0] a_addr = (act_role == 5'd8 ? {act_slot[2:0], 5'd0} : 8'd0) + 8'(a0 >> 2);
    always_ff @(posedge clk) begin : actrd
        logic [2079:0] w;
        w = a_use_i ? is[a_addr] : xs[a_addr[5:0]];
        act <= w[2047:0] >> (512 * a0[1:0]);
        act_xe <= w[2079:2048] >> (8 * a0[1:0]);
        act_xetok <= act_role == 5'd8 ? etok_e[act_slot[2:0]] : a_use_i ? etok_d : etok_x;
        case (act_role)
            5'd0:        bf_lsb <= 11'(bound[0]) - 11'(ACC_BITS);
            5'd3:        bf_lsb <= 11'(bound[1]) - 11'(ACC_BITS);
            5'd5, 5'd11: bf_lsb <= 11'(bound[2]) - 11'(ACC_BITS);
            5'd6, 5'd12: bf_lsb <= 11'(bound[3]) - 11'(ACC_BITS);
            default:     bf_lsb <= 11'(bound[4]) - 11'(ACC_BITS);
        endcase
        if (!rst_n) begin act <= '0; act_xe <= '0; act_xetok <= '0; bf_lsb <= '0; end
    end

    // ---------------- stores: every write ----------------
    always_ff @(posedge clk) begin : stores
        // data regions
        if (data_valid && data_role == 5'd14 && data_beat == 16'(data_sel >> 1))
            for (int g = 0; g < 8; g++) for (int l = 0; l < N; l++)
                h_mem[g][32*l +: 32] <= beats[512*l + (data_sel[0] ? 256 : 0) + 32*g +: 32];
        if (data_valid && data_role == 5'd16) begin
            if (data_beat < 16'd9)
                for (int g = 0; g < 8; g++) for (int l = 0; l < N; l++)
                    cv[data_beat[3:0]][g][32*l +: 32] <= beats[512*l + 32*g +: 32];
            else if (data_beat < 16'd30)
                for (int j = 0; j < 16; j++) begin
                    automatic int wi = (int'(data_beat) - 9) * 16 + j;
                    automatic logic [31:0] wd = beats[32*j +: 32];
                    if (wi < 128) qn[wi[6:0]] <= wd;
                    else if (wi < 256) kn[wi[6:0]] <= wd;
                    else if (wi < 320) begin
                        if (wi[0]) bias_q[5'((wi - 256) >> 1)][35:32] <= wd[3:0];
                        else bias_q[5'((wi - 256) >> 1)][31:0] <= wd;
                    end else if (wi < 325) bound[wi - 320] <= wd[15:0];
                    else if (wi == 325) ewmax <= wd[7:0];
                end
        end
        if (data_valid && data_role == 5'd17 && data_beat == 16'(data_sel))
            for (int g = 0; g < 8; g++) for (int l = 0; l < N; l++)
                ec[data_slot[2:0]][g][32*l +: 32] <= beats[512*l + 32*g +: 32];
        // rows
        if (r1_w) case (r1.role)
            5'd0:  raw_mem[r1.idx[3:0]] <= r1_b;
            5'd3, 5'd12: y_mem[r1.idx[2:0]] <= r1_b;
            5'd6:  sn_mem[r1.idx[2:0]] <= r1_b;
            5'd8:  on_mem[r1.slot[2:0]][r1.idx[2:0]] <= r1_b;
            default: ;
        endcase
        if (r2_w) begin
            if (r2.role == 5'd7) loc[{r2.slot[2:0], r2.idx[1:0]}] <= r2_sq;
            else loc[r2.idx] <= r2_sq;
        end
        // the engine's results
        if (nm_wv) case (st.c)
            D_LOC:   loc[{2'b0, nm_g}][16*VW*nm_s +: 16*VW] <= nm_o;
            D_SN:    sn_mem[nm_g][16*VW*nm_s +: 16*VW] <= nm_o;
            default: on_mem[k][nm_g][16*VW*nm_s +: 16*VW] <= nm_o;
        endcase
        if (rg_wv) h_mem[rg_g][32*VW*rg_s +: 32*VW] <= rg_o;
        if (cb_wv) y_mem[cb_g][16*VW*cb_s +: 16*VW] <= cb_o;
        // attention output: head g is word g of the die's share
        if (st.op == O_AO && ao_take)
            for (int g = 0; g < 8; g++) loc[g] <= ao[2048*g +: 2048];
        // codes
        if (q_we) begin
            if (gq_i) is[q_addr] <= {q_eb, q_codes};
            else xs[q_addr[5:0]] <= {q_eb, q_codes};
        end
        // zeroize: the code memories by address, the register arrays at once
        if (wz_we) begin is[wz_addr] <= '0; xs[wz_addr[5:0]] <= '0; end
        if (wipe) begin
            for (int g = 0; g < 8; g++) begin h_mem[g] <= '0; y_mem[g] <= '0; sn_mem[g] <= '0; end
            for (int a = 0; a < 9; a++) for (int g = 0; g < 8; g++) cv[a][g] <= '0;
            for (int a = 0; a < 8; a++) for (int g = 0; g < 8; g++) begin ec[a][g] <= '0; on_mem[a][g] <= '0; end
            for (int i = 0; i < 128; i++) begin qn[i] <= '0; kn[i] <= '0; end
            for (int i = 0; i < 32; i++) begin bias_q[i] <= '0; loc[i] <= '0; end
            for (int i = 0; i < 10; i++) raw_mem[i] <= '0;
            for (int i = 0; i < 5; i++) bound[i] <= '0;
            ewmax <= '0;
        end
    end

    // ---------------- the program's state ----------------
    logic [17:0] tok_q;
    logic [2:0] rtk;
    assign tok = tok_q;
    assign route_tok = 8'd0;
    always_ff @(posedge clk) begin : main
        // pulses
        rope_start <= 1'b0; qk_valid <= 1'b0; qk_last <= 1'b0; hr_start <= 1'b0; cand_take <= 1'b0; q_clear <= 1'b0;
        t8_start <= 1'b0; t8_in <= 1'b0; t8_finish <= 1'b0; route_we <= 1'b0; route_last <= 1'b0; rdv <= 1'b0;
        pend_a <= 1'b0; pend_b <= pend_a;
        if (pend_a) hb <= cb;
        if ((|rr_err) || (|sq_err) || (|qh_err)) num_err <= 1'b1;
        if (r1_w && r1.last) case (r1.role)
            5'd0:  rd_qkv <= 1'b1;
            5'd3:  rd_o <= 1'b1;
            5'd12: rd_ddn <= 1'b1;
            5'd6:  rd_sdn <= 1'b1;
            5'd8:  rd_edn[r1.slot[2:0]] <= 1'b1;
            default: ;
        endcase
        if (r2_w && r2.last) case (r2.role)
            5'd11: rd_dup <= 1'b1;
            5'd5:  rd_sup <= 1'b1;
            default: rd_eup[r2.slot[2:0]] <= 1'b1;
        endcase
        // data regions: what has been loaded
        if (reg_start && q_role == 5'd14) begin pos <= q_pos; rope_ok <= 1'b0; end
        if (data_valid && data_role == 5'd14 && data_beat == 16'(data_sel >> 1)) begin emb_loaded <= 1'b1; rope_start <= 1'b1; end
        if (rp_done) rope_ok <= 1'b1;
        if (data_valid && data_role == 5'd16 && data_beat == 16'd33) begin lc_loaded <= 1'b1; bw_run <= 1'b1; bw_i <= '0; end
        if (bw_run) begin bw_i <= bw_i + 5'd1; if (bw_i == 5'd31) bw_run <= 1'b0; end
        if (sc_valid) begin my_sig[sc_idx] <= sc_sig; my_score[sc_idx] <= sc_score; end
        if (data_valid && data_role == 5'd17 && data_beat == 16'(data_sel)) ec_loaded[data_slot[2:0]] <= 1'b1;
        // the router's logits are complete a few clocks after its last weight beat
        if (rt_en && data_beat == 16'd63) rt_wait <= 5'd1;
        else if (rt_wait != 5'd0) begin
            rt_wait <= rt_wait + 5'd1;
            if (int'(rt_wait) == LAT_ROUTER_CORE + 2) begin rt_wait <= 5'd0; rtr_done <= 1'b1; end
        end
        // words read back from the link
        if (rv && st.op == O_SSQ) begin psum[78*rvo +: 78] <= rd_data[77:0]; pemax[8*rvo +: 8] <= rd_data[87:80]; end
        if (rv && st.op == O_GQ) begin
            ca[256*rvi[2:0] +: 256] <= rd_data;
            cb[256*rvi[2:0] +: 256] <= rd_data_b;
            if (rvi[2:0] == 3'd7) begin
                pend_a <= 1'b1;
                pa_addr <= gq_base + 8'(rvo) * 8'(gq_dstride) + 8'(rvi[6:3]);
                pb_addr <= gq_base + 8'(rvo) * 8'(gq_dstride) + 8'(rvi[6:3]) + 8'(gq_hch);
                pa_x <= {rvo, 3'd0} + 6'(rvi[6:3]);
                pb_x <= {rvo, 3'd0} + 6'(rvi[6:3]) + 6'(gq_hch);
            end
        end
        if (rv && st.op == O_SCORE) pw <= rd_data;

        if (!rst_n) begin
            pc <= '0; sub <= '0; cnt <= '0; k <= '0; layer <= '0; pos <= '0;
            emb_loaded <= 0; lc_loaded <= 0; rtr_done <= 0; rope_ok <= 0; ec_loaded <= '0; rt_wait <= '0;
            f_xn <= 0; f_o <= 0; f_x <= 0; f_dd <= 0; f_sd <= 0; f_hd <= 0; f_ed <= '0;
            rd_qkv <= 0; rd_o <= 0; rd_dup <= 0; rd_ddn <= 0; rd_sup <= 0; rd_sdn <= 0; rd_eup <= '0; rd_edn <= '0;
            bw_run <= 0; bw_i <= '0; pend_a <= 0; pend_b <= 0; tok_valid <= 0; num_err <= 0; tok_q <= '0;
            R_q <= '0; er_q <= '0; ro <= '0; ri <= '0; rtk <= '0;
            // data registers (zeroize holds rst_n low)
            attn_q <= '0; k_row <= '0; v_row <= '0; psum <= '0; pemax <= '0; ca <= '0; cb <= '0; hb <= '0;
            pw <= '0; part_word <= '0; cand_word <= '0; wt <= '0; etok_x <= '0; etok_d <= '0;
            qk_layer <= '0; qk_pos <= '0; qk_glob <= 1'b0; t8_idx <= '0; t8_sig <= '0; t8_score <= '0; route_expert <= '0;
            pa_addr <= '0; pb_addr <= '0; pa_x <= '0; pb_x <= '0;
            for (int i = 0; i < 8; i++) begin sel[i] <= '0; etok_e[i] <= '0; end
            for (int i = 0; i < 32; i++) begin my_sig[i] <= '0; my_score[i] <= '0; end
        end else case (st.op)
            O_WAIT: if (cond(st.a)) begin
                if (st.a == C_EMB) begin emb_loaded <= 1'b0; layer <= '0; end
                if (st.a == C_LC) lc_loaded <= 1'b0;
                pc <= pc + 6'd1;
            end
            O_SET: begin
                case (st.a)
                    F_XN: f_xn <= 1'b1;
                    F_O:  f_o <= 1'b1;
                    F_X:  f_x <= 1'b1;
                    F_DD: f_dd <= 1'b1;
                    F_SD: f_sd <= 1'b1;
                    F_ED: f_ed[k] <= 1'b1;
                    default: f_hd <= 1'b1;
                endcase
                pc <= pc + 6'd1;
            end
            O_KSET: begin k <= '0; pc <= pc + 6'd1; end
            O_KLOOP: if (k == 3'd7) begin k <= '0; pc <= pc + 6'd1; end else begin k <= k + 3'd1; pc <= st.tgt; end
            O_BR: pc <= is_dense ? PC_DENSE : PC_MOE;
            O_NEXT, O_END: begin
                if (st.op == O_NEXT || !tok_valid || tok_ready) begin
                    f_xn <= 0; f_o <= 0; f_x <= 0; f_dd <= 0; f_sd <= 0; f_hd <= 0; f_ed <= '0;
                    rd_qkv <= 0; rd_o <= 0; rd_dup <= 0; rd_ddn <= 0; rd_sup <= 0; rd_sdn <= 0; rd_eup <= '0; rd_edn <= '0;
                    rtr_done <= 0; ec_loaded <= '0; sub <= '0; cnt <= '0;
                end
                if (st.op == O_NEXT) begin
                    layer <= layer + 8'd1;
                    pc <= (layer + 8'd1 == n_layers) ? PC_HEAD : PC_LAYER;
                end else if (!tok_valid || tok_ready) begin tok_valid <= 1'b0; pc <= '0; end
            end
            // sum of squares of this die's share; the eight partials; 1/sqrt
            O_SSQ: case (sub)
                4'd0: begin cnt <= '0; sub <= 4'd1; end
                4'd1, 4'd3: begin
                    cnt <= cnt + 1'b1;
                    if (int'(cnt) == NC - 1) begin cnt <= '0; sub <= sub + 4'd1; end
                end
                4'd2: begin cnt <= cnt + 1'b1; if (int'(cnt) == LATW) begin cnt <= '0; sub <= 4'd3; end end
                4'd4: begin
                    cnt <= cnt + 1'b1;
                    if (int'(cnt) == LATW) begin part_word <= {168'b0, v_emax, 2'b0, v_sum}; cnt <= '0; sub <= 4'd5; end
                end
                4'd5: if (req_ready) sub <= 4'd6;
                4'd6: if (g_done) begin ro <= '0; ri <= '0; rdv <= 1'b1; sub <= 4'd7; end
                4'd7: begin
                    if (ro == 3'd7) sub <= 4'd8;
                    else begin ro <= ro + 3'd1; rdv <= 1'b1; end
                end
                4'd8: begin cnt <= cnt + 1'b1; if (int'(cnt) == LAT_RD + 1) begin cnt <= '0; sub <= 4'd9; end end
                4'd9: sub <= 4'd10;                             // merge start
                4'd10: if (m_done) sub <= 4'd11;
                4'd11: sub <= 4'd12;                            // 1/sqrt start
                default: if (rs_done) begin R_q <= rs_R; er_q <= rs_er; sub <= '0; pc <= pc + 6'd1; end
            endcase
            // norm multiply, residual gate, combine: NC steps
            O_NMUL, O_GATE, O_COMB: case (sub)
                4'd0: begin cnt <= '0; sub <= 4'd1; end
                default: begin
                    cnt <= cnt + 1'b1;
                    if (int'(cnt) == NC - 1 + (st.op == O_NMUL ? LAT_NM : st.op == O_GATE ? LAT_RG : LAT_CB)) begin
                        cnt <= '0; sub <= '0; pc <= pc + 6'd1;
                    end
                end
            endcase
            // all-gather of `loc`, then quantize the eight dies' values into a code store
            O_GQ: case (sub)
                4'd0: begin
                    q_clear <= gq_clear;
                    if (!gq_i) begin f_xn <= 1'b0; f_o <= 1'b0; f_x <= 1'b0; f_hd <= 1'b0; end
                    sub <= 4'd1;
                end
                4'd1: if (req_ready) sub <= 4'd2;
                4'd2: if (g_done) begin ro <= '0; ri <= '0; rdv <= 1'b1; sub <= 4'd3; end
                4'd3: begin
                    if (ri == gq_half - 7'd1) begin
                        ri <= '0;
                        if (ro == 3'd7) begin cnt <= '0; sub <= 4'd4; end
                        else begin ro <= ro + 3'd1; rdv <= 1'b1; end
                    end else begin ri <= ri + 7'd1; rdv <= 1'b1; end
                end
                4'd4: begin cnt <= cnt + 1'b1; if (int'(cnt) == LAT_RD + 4) begin cnt <= '0; sub <= 4'd5; end end
                default: begin
                    if (!gq_i) etok_x <= q_etok;
                    else if (st.a == GQ_E) etok_e[k] <= q_etok;
                    else etok_d <= q_etok;
                    sub <= '0; pc <= pc + 6'd1;
                end
            endcase
            // Q/K preparation of the nine heads; this position's K and V and the queries go to the K/V path
            O_QK: case (sub)
                4'd0: if (rope_ok) sub <= 4'd1;
                4'd1: sub <= 4'd2;
                default: if (qh_done[0]) begin
                    for (int g = 0; g < 8; g++) attn_q[2048*g +: 2048] <= qh_y[g];
                    k_row <= qh_y[8]; v_row <= raw_mem[9];
                    qk_valid <= 1'b1; qk_last <= layer + 8'd1 == n_layers; qk_layer <= layer; qk_pos <= pos; qk_glob <= is_glob;
                    sub <= '0; pc <= pc + 6'd1;
                end
            endcase
            O_AO: if (ao_take) pc <= pc + 6'd1;
            // router: this die's 32 scores, the exchange, the top 8 of 256, the routes
            O_SCORE: case (sub)
                4'd0: begin cnt <= '0; sub <= 4'd1; end
                4'd1: begin
                    cnt <= cnt + 1'b1;
                    if (cnt == CW'(31)) begin cnt <= '0; sub <= 4'd12; end
                end
                4'd12: begin cnt <= cnt + 1'b1; if (int'(cnt) == LAT_ROUTER_SCORE + 1) begin cnt <= '0; sub <= 4'd2; end end
                4'd2: if (req_ready) sub <= 4'd3;
                4'd3: if (g_done) begin t8_start <= 1'b1; ro <= '0; ri <= '0; rdv <= 1'b1; cnt <= '0; sub <= 4'd4; end
                4'd4: begin cnt <= cnt + 1'b1; if (int'(cnt) == LAT_RD) begin cnt <= '0; sub <= 4'd5; end end   // pw holds the word
                4'd5: begin
                    t8_in <= 1'b1; t8_idx <= {ro, ri[3:0], 1'b0}; t8_sig <= pw[32:0]; t8_score <= pw[100:64];
                    sub <= 4'd6;
                end
                4'd6: begin
                    t8_in <= 1'b1; t8_idx <= {ro, ri[3:0], 1'b1}; t8_sig <= pw[160:128]; t8_score <= pw[228:192];
                    if (ri == 7'd15) begin
                        ri <= '0;
                        if (ro == 3'd7) sub <= 4'd7;
                        else begin ro <= ro + 3'd1; rdv <= 1'b1; sub <= 4'd4; end
                    end else begin ri <= ri + 7'd1; rdv <= 1'b1; sub <= 4'd4; end
                end
                4'd7: sub <= 4'd8;                              // the last score is in
                4'd8: begin t8_finish <= 1'b1; sub <= 4'd9; end
                4'd9: sub <= 4'd10;
                4'd10: if (t8_done) begin
                    for (int a = 0; a < 8; a++) begin sel[rank8[a]] <= top_idx[8*a +: 8]; wt[16*rank8[a] +: 16] <= top_w[16*a +: 16]; end
                    rtk <= '0; sub <= 4'd11;
                end
                4'd11: begin
                    route_we <= 1'b1; route_expert <= sel[rtk]; route_last <= rtk == 3'd7;
                    rtk <= rtk + 3'd1;
                    if (rtk == 3'd7) begin sub <= '0; pc <= pc + 6'd1; end
                end
                default: ;
            endcase
            // the head's candidate, the exchange of the eight candidates, the token
            O_HEAD: case (sub)
                4'd0: begin
                    cand_word <= {177'b0, cand_idx, bound[4], 48'(cand_acc)};
                    cand_take <= 1'b1; sub <= 4'd1;
                end
                4'd1: if (req_ready) sub <= 4'd2;
                4'd2: if (g_done) begin hr_start <= 1'b1; sub <= 4'd3; end
                4'd3: sub <= 4'd4;
                default: if (!hr_busy && hr_tok_valid) begin
                    tok_q <= hr_tok; tok_valid <= 1'b1; sub <= '0; pc <= pc + 6'd1;
                end
            endcase
            default: ;
        endcase
    end
endmodule

// This die's candidate for the token: the largest of its head accumulators (its eighth of the vocabulary),
// lowest index on ties. All rows of the head region share
// their scale (one bound per region, one token exponent), so the largest signed accumulator is the largest logit.
module ergo_head_argmax #(
    parameter int N_LANES  = 128,
    parameter int ACC_BITS = 48,
    parameter int ROWS     = 32768           // head rows on this die
)(
    input  logic clk, rst_n,
    input  logic row_valid, row_head, row_last,
    input  logic [15:0] row_index,
    input  logic [N_LANES*ACC_BITS-1:0] row_sums,
    output logic tok_valid,
    input  logic tok_ready,
    output logic [14:0] tok,
    output logic signed [ACC_BITS-1:0] tok_sum
);
    localparam int LV = $clog2(N_LANES);
    // parameter check: a power of two from 4 lanes (LV >= 2; fewer lanes give empty ranges and a
    // non-power of two would drop lanes from the tree), and every row index * N_LANES + lane fits the 15-bit token
    if (N_LANES < 4 || (N_LANES & (N_LANES - 1)) != 0 || ROWS < 1 || ROWS > 32768 || ACC_BITS < 2)
        begin : bad_parameters
`ifndef SYNTHESIS
            $fatal(1, "ergo_head_argmax: bad parameters");
`else
            ergo_head_argmax_BAD_PARAMETERS stop_synthesis ();
`endif
        end
    typedef struct packed { logic signed [ACC_BITS-1:0] v; logic [14:0] i; logic ok; } ent_t;
    ent_t t [0:LV][0:N_LANES-1];
    logic [LV-1:0] pv, pl;                                // pv[k]: t[k+1] holds a head row's entries
    function automatic ent_t pick(input ent_t a, input ent_t b);
        if (!b.ok) return a;
        if (!a.ok) return b;
        return (b.v > a.v) ? b : a;                       // ties keep the lower index (a)
    endfunction
    always_comb for (int l = 0; l < N_LANES; l++) begin
        t[0][l].v = row_sums[ACC_BITS*l +: ACC_BITS];
        t[0][l].i = 15'(32'(row_index) * N_LANES + l);
        t[0][l].ok = (32'(row_index) * N_LANES + l) < ROWS;
    end
    for (genvar k = 1; k <= LV; k++) begin : lv
        for (genvar l = 0; l < (N_LANES >> k); l++) begin : n
            always_ff @(posedge clk) t[k][l] <= pick(t[k-1][2*l], t[k-1][2*l+1]);
        end
    end
    ent_t best;
    always_ff @(posedge clk) begin
        if (!rst_n) begin pv <= '0; pl <= '0; best <= '0; tok_valid <= 0; tok <= '0; tok_sum <= '0; end
        else begin
            // t[LV] is LV clocks after row_valid, as pv[LV-1] (pv[LV] would be one
            // clock late, which took the next row group's index and sums once the core's row queue advanced)
            pv <= {pv[LV-2:0], row_valid && row_head};
            pl <= {pl[LV-2:0], row_valid && row_head && row_last};
            if (pv[LV-1]) begin
                automatic ent_t nb = pick(best, t[LV][0]);
                if (pl[LV-1]) begin tok <= nb.i; tok_sum <= nb.v; tok_valid <= 1; best <= '0; end
                else best <= nb;
            end
            if (tok_valid && tok_ready) tok_valid <= 0;
        end
    end
endmodule

// INT8 / INT16 rows: BF16 of the row's F32 value times its per-row scale s_r, two registered stages.
// f is row_round's float32 (a normal number or a signed zero); s is s_r = max |w| / qmax (a positive normal float32).
// An f with exponent field 0 is taken as zero (row_round gives a signed zero and never a subnormal).
// Stage 1: 24 x 24 significand product and exponent sum. Stage 2: p = f x s rounded to float32 (nearest even,
// exponent unbounded), then bf16(p) as row_round rounds its float32 (top 16 bits, ties to even).
// Zeros: for f = +-0 the result is the zero with the sign of f (f x s for the positive s of the contract; the
// sign of s is not used, so that after the wipe no register depends on an old s); for a p whose rounded exponent is
// below the smallest normal (underflow) it is the zero with the sign of f x s. Underflow is not a range error. range_err: f or s not normal (f = 0
// excepted), or p or bf16(p) at or above 2^128 (overflow); the output is then not meaningful.
// Equal to numpy's float32 f * s followed by that bf16 rounding whenever range_err is low and p is a normal number
// above 2^-126; golden/elem_fx.py row_scale is the bit-exact model, underflow included.
// Zeroize: no reset; with f and s held at zero (row_round's output and the cleared scale table during the wipe) every
// register holds a constant of the zero inputs after 2 clocks.
module ergo_row_scale (
    input  logic clk,
    input  logic [31:0] f, s,
    output logic [15:0] bf16,
    output logic        range_err
);
    wire fz = f[30:23] == 8'd0;
    logic [47:0] p_q;
    logic signed [9:0] e_q;
    logic sg_q, z_q, bad_q;
    always_ff @(posedge clk) begin
        p_q <= {1'b1, f[22:0]} * {1'b1, s[22:0]};
        e_q <= $signed({2'b0, f[30:23]}) + $signed({2'b0, s[30:23]}) - 10'sd127;
        sg_q <= f[31] ^ (s[31] & !fz); z_q <= fz;           // a zero f keeps its own sign: no old s after the wipe
        bad_q <= !fz && (f[30:23] == 8'hFF || s[30:23] == 8'd0 || s[30:23] == 8'hFF);
    end
    wire hi = p_q[47];                                     // the product of two significands is in [1, 4)
    wire [23:0] m = hi ? p_q[47:24] : p_q[46:23];
    wire g = hi ? p_q[23] : p_q[22];
    wire st = hi ? (|p_q[22:0]) : (|p_q[21:0]);
    wire [24:0] mr = {1'b0, m} + 25'(g && (st || m[0]));
    wire signed [9:0] eb = e_q + 10'(hi) + 10'(mr[24]);
    wire [31:0] p = {sg_q, eb[7:0], mr[24] ? mr[23:1] : mr[22:0]};
    wire [15:0] b = 16'((p + 32'h7FFF + {31'd0, p[16]}) >> 16);
    always_ff @(posedge clk) begin
        bf16 <= (z_q || eb <= 10'sd0) ? {sg_q, 15'd0} : b;                       // underflow -> signed zero
        range_err <= !z_q && (bad_q || eb >= 10'sd255 || (eb > 10'sd0 && b[14:7] == 8'hFF));   // eb <= 0 wraps eb[7:0]
    end
endmodule

// The per-row scale table of ergo_vec: rs_mem[4] holds the layer const page's beats 30..33 (16 F32 scales per
// lane and beat); s is lane l's scale of entry rk (beat rk / 16, word rk mod 16), registered. Zeroize: while
// wipe is high, rs_mem and s are cleared in every clock, so after 1 clock of the wipe nothing of an earlier
// layer's scales is left.
module ergo_row_scale_store #(parameter int N = 128) (
    input  logic clk,
    input  logic wipe,
    input  logic we,
    input  logic [1:0] wsel,
    input  logic [N*512-1:0] wdata,
    input  logic [5:0] rk,
    output logic [N*32-1:0] s
);
    logic [N*512-1:0] rs_mem [0:3];
    always_ff @(posedge clk) begin
        if (wipe) begin
            for (int i = 0; i < 4; i++) rs_mem[i] <= '0;
            s <= '0;
        end else begin
            if (we) rs_mem[wsel] <= wdata;
            for (int l = 0; l < N; l++) s[32*l +: 32] <= rs_mem[rk[5:4]][512*l + 32*int'(rk[3:0]) +: 32];
        end
    end
endmodule
