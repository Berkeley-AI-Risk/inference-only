`timescale 1ns/1ps
module stories260k_core (
    input wire clk, rst_n, cancel, start,
    input wire [6:0] first_pos, last_pos,
    output logic busy,
    output wire score_write,
    output wire [8:0] score_index,
    output wire signed [39:0] score,
    output wire tape_read,
    output wire [6:0] tape_addr,
    input wire signed [9:0] tape_data
);
    `include "geometry.svh"
    logic [7:0] pc;
    logic [6:0] age, pos, last_q;
    logic [2:0] ell;
    logic [9:0] ii, jj, kk;
    logic fault;
    wire live = rst_n && busy && !cancel && !fault;
    wire store;
    logic signed [63:0] result;

    `include "schedule.svh"

    wire slow = op == OP_DIV || op == OP_ISQRT;
    wire final_age = slow ? age == 127 : age == 7;
    wire issue = live && age == 2;
    assign store = live && final_age;
    assign tape_read = live && age == 0 && pc == 0;
    assign tape_addr = pos;
    assign score_write = store && pc == FINISH && jj == 63;
    assign score_index = ii[8:0];
    assign score = result[39:0];

    wire div_ready, div_valid, div_fault, root_ready, root_valid, root_fault;
    wire signed [63:0] quotient;
    wire [22:0] root_value;
    board0_exact_rne_div_signed64_iterative divider (
        .clk(clk), .rst_n(rst_n), .cancel_i(cancel),
        .request_valid_i(issue && op==OP_DIV), .request_ready_o(div_ready),
        .request_numerator_i(arg0), .request_denominator_i(arg1),
        .response_valid_o(div_valid), .response_ready_i(store && op==OP_DIV),
        .response_result_o(quotient), .response_fault_o(div_fault)
    );
    board0_exact_isqrt_u45_iterative root (
        .clk(clk), .rst_n(rst_n), .cancel_i(cancel),
        .request_valid_i(issue && op==OP_ISQRT), .request_ready_o(root_ready),
        .request_value_i(arg0[44:0]), .response_valid_o(root_valid),
        .response_ready_i(store && op==OP_ISQRT),
        .response_result_o(root_value), .response_fault_o(root_fault)
    );

    wire [30:0] exp_value;
    wire exp_valid, exp_fault, exp_range;
    wire [12:0] exp_index = arg0 < 0 ? 0 : arg0 > 4096 ? 4096 : arg0[12:0];
    board1_fixed_attention_exp_lut_sync #(.FILE("exp.hex")) exponential (
        .clk(clk), .rst_n(rst_n), .clear_i(cancel),
        .request_valid_i(live && age==1 && op==OP_LUT), .index_i(exp_index),
        .response_valid_o(exp_valid), .value_o(exp_value),
        .response_fault_o(exp_fault), .range_fault_o(exp_range)
    );

    // Register inputs on issue; multiplier and adder occupy distinct cycles.
    // Narrow W10 model coefficients use the unchanged SimpleStories lane.
    logic signed [46:0] mul_a;
    logic signed [32:0] mul_b;
    logic signed [15:0] activation;
    logic signed [9:0] coefficient;
    wire signed [25:0] w10_product;
    logic signed [63:0] accumulator, product, simple_value, mac_value;
    wire multiply = op==OP_MUL || op==OP_MAC || op==OP_MSUB;
    board1_w10_a16_mul_exact w10 (
        .activation_i(activation), .weight_i(coefficient), .product_o(w10_product)
    );
    always_ff @(posedge clk) begin
        if (issue) begin
            if (multiply) begin
                if (use_w10) begin
                    coefficient <= arg1[9:0];
                    activation <= arg2[15:0];
                end else begin
                    mul_a <= op==OP_MUL ? arg0[46:0] : arg1[46:0];
                    mul_b <= op==OP_MUL ? arg1[32:0] : arg2[32:0];
                end
                accumulator <= op==OP_MUL ? 64'sd0 : arg0;
            end else case(op)
                OP_COPY: simple_value <= arg0;
                OP_EMBED: simple_value <= weight_q;
                OP_LUT: simple_value <= $signed({1'b0, exp_value});
                OP_ADD: simple_value <= arg0 + arg1;
                OP_SUB: simple_value <= arg0 - arg1;
                OP_ABS: simple_value <= arg0 < 0 ? -arg0 : arg0;
                OP_SAT: simple_value <= arg0 < -32768 ? -64'sd32768
                                       : arg0 > 32767 ? 64'sd32767 : arg0;
                OP_MAX: simple_value <= arg0 > arg1 ? arg0 : arg1;
                OP_SIGN_SELECT: simple_value <= arg0 < 0 ? arg1 : arg2;
                OP_WINNER: simple_value <= arg0 > arg1 ? arg2 : arg3;
                default: ;
            endcase
        end
        if (live && age==3 && multiply) begin
            if (use_w10) product <= w10_product;
            else product <= mul_a * mul_b;
        end
        if (live && age==4 && multiply)
            mac_value <= op==OP_MSUB ? accumulator-product : accumulator+product;
    end
    always_comb begin
        case (op)
            OP_MUL, OP_MAC, OP_MSUB: result = mac_value;
            OP_DIV: result = quotient;
            OP_ISQRT: result = $signed({1'b0,root_value});
            default: result = simple_value;
        endcase
    end

    wire bad_issue = issue && ((op==OP_DIV && !div_ready) ||
                               (op==OP_ISQRT && !root_ready) ||
                               (op==OP_LUT && (!exp_valid || exp_fault || exp_range)));
    wire bad_result = store && ((op==OP_DIV && (!div_valid || div_fault)) ||
                                (op==OP_ISQRT && (!root_valid || root_fault)));
    always_ff @(posedge clk) begin
        if (!rst_n || cancel) begin
            busy<=0; fault<=0; pc<=0; age<=0; pos<=0; last_q<=0;
            ell<=0; ii<=0; jj<=0; kk<=0;
        end else if (bad_issue || bad_result) begin
            fault<=1;
        end else if (start && !busy) begin
            busy<=1; pc<=0; age<=0; pos<=first_pos; last_q<=last_pos;
            ell<=0; ii<=0; jj<=0; kk<=0;
        end else if (live) begin
            if (!final_age) age <= age + 1'b1;
            else begin
                age <= 0;
                if (!block_last) pc <= pc + 1'b1;
                else if (kk+1 < nk) begin
                    kk<=kk+1'b1; pc<=block_first;
                end else if (jj+1 < nj) begin
                    kk<=0; jj<=jj+1'b1; pc<=block_first;
                end else if (ii+1 < ni) begin
                    kk<=0; jj<=0; ii<=ii+1'b1; pc<=block_first;
                end else begin
                    ii<=0; jj<=0; kk<=0;
                    if (pc==FINISH) busy<=0;
                    else if (pc!=LAYER_END) pc<=pc+1'b1;
                    else if (ell<TP_LAYERS-1) begin ell<=ell+1'b1; pc<=LAYER_START; end
                    else if (pos<last_q) begin ell<=0; pos<=pos+1'b1; pc<=0; end
                    else begin ell<=0; pc<=HEAD_START; end
                end
            end
        end
    end
endmodule
