// PRIVATE fixed 128-wide Qwen query/key dot + fixed head-size scaling.
// The model controller/reader owns both vectors. No host operands/addresses.
// FP32 RNE products -> seven adjacent-pair FP32 RNE tree levels -> BF16 RNE
// -> multiply FP32(1/sqrt(128)) -> BF16 RNE. Not an unspecified GEMM reduction.
// Fully pipelined, one complete vector pair per accepted cycle. Its very wide
// internal port does NOT establish corresponding HBM delivery bandwidth.
module qwen_qk_dot128 (
    input wire clk,
    input wire rst_n,
    input wire clear,
    input wire in_valid,
    output wire in_ready,
    input wire [2047:0] query,
    input wire [2047:0] key,
    output wire out_valid,
    input wire out_ready,
    output reg [15:0] score,
    output reg out_error
);
    localparam integer STAGES=20;
    reg [STAGES-1:0] valid;
    wire advance=(!valid[STAGES-1] || out_ready) && rst_n && !clear;
    assign in_ready=advance;
    assign out_valid=valid[STAGES-1] && rst_n && !clear;
    // Heap numbering: leaves 128..255; fixed pair sums terminate at root 1.
    wire [32:0] tree [1:255];
    wire errors [1:255];
    genvar lane,node;
    generate for(lane=0;lane<128;lane=lane+1) begin:products
        wire [15:0] q=query[16*lane +: 16],k=key[16*lane +: 16];
        wire [32:0] qr,kr;
        fNToRecFN #(8,24) decode_q(.in({q,16'b0}),.out(qr));
        fNToRecFN #(8,24) decode_k(.in({k,16'b0}),.out(kr));
        w4_qwen_fp32_mul_stage multiply(.clk(clk),.rst_n(rst_n),.advance(advance),.a(qr),.b(kr),
            .in_error((&q[14:7]) || (&k[14:7])),
            .result(tree[128+lane]),.out_error(errors[128+lane]));
    end
    for(node=1;node<128;node=node+1) begin:reduction
        qwen_fp32_add_stage add(.clk(clk),.rst_n(rst_n),.advance(advance),
            .a(tree[2*node]),.b(tree[2*node+1]),
            .in_error(errors[2*node] || errors[2*node+1]),
            .result(tree[node]),.out_error(errors[node]));
    end endgenerate
    wire [16:0] dot_bf_rec;
    wire [15:0] dot_bits;
    wire [4:0] dot_flags;
    reg [15:0] dot_reg;
    reg dot_error;
    recFNToRecFN #(8,24,8,8) dot_narrow(.control(1'b1),.in(tree[1]),
        .roundingMode(3'b000),.out(dot_bf_rec),.exceptionFlags(dot_flags));
    recFNToFN #(8,8) dot_encode(.in(dot_bf_rec),.out(dot_bits));
    wire [32:0] dot_wide,scale_rec,scaled;
    wire scale_error;
    fNToRecFN #(8,24) dot_decode(.in({dot_reg,16'b0}),.out(dot_wide));
    fNToRecFN #(8,24) scale_decode(.in(32'h3db504f3),.out(scale_rec));
    w4_qwen_fp32_mul_stage scale(.clk(clk),.rst_n(rst_n),.advance(advance),.a(dot_wide),
        .b(scale_rec),.in_error(dot_error),.result(scaled),.out_error(scale_error));
    wire [16:0] score_rec;
    wire [15:0] score_bits;
    wire [4:0] score_flags;
    recFNToRecFN #(8,24,8,8) score_narrow(.control(1'b1),.in(scaled),
        .roundingMode(3'b000),.out(score_rec),.exceptionFlags(score_flags));
    recFNToFN #(8,8) score_encode(.in(score_rec),.out(score_bits));
    always @(posedge clk) begin
        if(!rst_n || clear) begin valid<=0;dot_reg<=0;dot_error<=0;score<=0;out_error<=0;end
        else if(advance) begin
            valid<={valid[STAGES-2:0],in_valid};
            dot_reg<=dot_bits;
            dot_error<=errors[1] || |dot_flags[4:2] || (&dot_bits[14:7]);
            score<=score_bits;
            out_error<=scale_error || |score_flags[4:2] || (&score_bits[14:7]);
        end
    end
    wire unused_flags=^{dot_flags[1:0],score_flags[1:0]};
endmodule
