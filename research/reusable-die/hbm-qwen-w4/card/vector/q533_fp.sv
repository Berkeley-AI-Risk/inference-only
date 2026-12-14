// Internal binary32 arithmetic shared by the fixed decoder's vector passes.
// The release die's recoded HardFloat blocks use round-to-nearest, ties to even.
module q533_div(
    input logic clk, live, start, sqrt,
    input logic [31:0] a,b,
    output logic done, fault,
    output logic [31:0] value
);
    wire [32:0] ar,br,qr;
    wire [31:0] raw;
    wire ready,valid;
    wire [4:0] flags;
    fNToRecFN #(8,24) ca(.in(a),.out(ar));
    fNToRecFN #(8,24) cb(.in(b),.out(br));
    divSqrtRecFN_small #(8,24,0) core(
        .clock(clk),.nReset(live),.control(1'b1),.inReady(ready),.inValid(live && start),
        .sqrtOp(sqrt),.a(ar),.b(br),.roundingMode(3'b0),.outValid(valid),
        .sqrtOpOut(),.out(qr),.exceptionFlags(flags));
    recFNToFN #(8,24) co(.in(qr),.out(raw));
    // Fixed public retirement slot, including skipped divider iterations.
    logic [4:0] cycles;
    logic seen;
    assign done=live && cycles==1 && seen;
    always_ff @(posedge clk) begin
        if(!live) begin
            seen<=0; cycles<=0; value<=0; fault<=0;
        end else begin
            if(start) begin
                if(!ready || cycles!=0) fault<=1;
                cycles<=28; seen<=0;
            end else if(cycles!=0) cycles<=cycles-1'b1;
            if(valid) begin
                seen<=1; value<=raw;
                if(seen || cycles==0 || |flags[4:2] || raw[31] || !(|raw[30:0]) || &raw[30:23]) fault<=1;
            end
            if(cycles==1 && !seen) fault<=1;
        end
    end
endmodule

// Ordered FP32 accumulation of up to eight nonnegative FP32 squares.
// Within one exponent bin the spacing is fixed. For each term, compute its
// integer increment in those units. Only exact half-way increments need the
// previous sum's low bit. An accepted prefix may never cross the bin boundary.
// At a crossing the first term is handled alone by the regular FP32 adder.
// This preserves every intermediate rounding, including at normal/subnormal
// transitions. The caller supplies finite inputs and suppresses faulted results.
module q533_ordered8 (
    input logic [31:0] acc,
    input logic [255:0] terms,
    input logic [2:0] offset,
    output logic [31:0] next_sum,
    output logic [3:0] next_offset,
    output logic fault
);
    wire [7:0] e=acc[30:23]==0 ? 8'd1 : acc[30:23];
    wire [23:0] m={|acc[30:23],acc[22:0]};
    wire [32:0] a,b,sum;
    wire [31:0] scalar;
    wire [4:0] flags;
    fNToRecFN #(8,24) ca(.in(acc),.out(a));
    fNToRecFN #(8,24) cb(.in(terms[32*offset+:32]),.out(b));
    addRecFN #(8,24) plus(.control(1'b1),.subOp(1'b0),.a,.b,
        .roundingMode(3'b0),.out(sum),.exceptionFlags(flags));
    recFNToFN #(8,24) co(.in(sum),.out(scalar));

    wire [7:0] reject, tie;
    wire [23:0] increment[0:7];
    for(genvar i=0;i<8;i++) begin: align
        wire [7:0] exponent=terms[32*i+23+:8];
        wire [23:0] mantissa={|exponent,terms[32*i+:23]};
        wire [7:0] effective=exponent==0 ? 8'd1 : exponent;
        wire [7:0] delta=e-effective;
        wire [47:0] adjusted=delta>24 ? 48'b0 : ({mantissa,24'b0}>>delta[4:0]);
        assign reject[i]=effective>e;
        assign tie[i]=adjusted[23] && !(|adjusted[22:0]);
        assign increment[i]=adjusted[47:24]+24'(adjusted[23] && |adjusted[22:0]);
    end
    logic [27:0] count;
    logic fits;
    always_comb begin
        next_sum=scalar;
        next_offset={1'b0,offset}+1'b1;
        fault=|flags[4:2];
        count={4'b0,m};
        fits=1;
        for(int i=0;i<8;i++) begin
            if(i>=offset) begin
                count=count+{4'b0,increment[i]}+28'(tie[i] && (count[0]^increment[i][0]));
                fits=fits && !reject[i] && !(|count[27:24]);
                if(fits) begin
                    next_sum={1'b0,count[23] ? e : 8'd0,count[22:0]};
                    next_offset=4'(i+1);
                    fault=0;
                end
            end
        end
    end
endmodule

// FP32 product followed by a BF16 rounding. Inputs are supplied in the
// HardFloat encoding, so the same two-stage multiplier can square vectors
// and apply the inverse RMS. out_rec is used only for the FP32 square.
module q533_product(
    input logic clk,live,
    input logic [32:0] a,b,
    output wire [32:0] out_rec,
    output wire [15:0] bf,
    output wire fp_error,bf_error
);
    wire [16:0] r;
    wire [4:0] flags;
    qwen_fp32_mul_stage mul(.clk,.advance(live),.zero(!live),.a,.b,.in_error(1'b0),
        .result(out_rec),.out_error(fp_error));
    recFNToRecFN #(8,24,8,8) narrow(.control(1'b1),.in(out_rec),.roundingMode(3'b0),
        .out(r),.exceptionFlags(flags));
    recFNToFN #(8,8) enc(.in(r),.out(bf));
    assign bf_error=fp_error || |flags[4:2] || &bf[14:7];
endmodule
