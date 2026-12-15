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
// Experimental replacement for q533_ordered8 on its nonnegative finite
// domain. The caller computes squares and rejects nonfinite values.
// Compute all partial sums in parallel. A term exactly halfway between two
// integers only depends on the previous sum's parity. If it is rounded up
// the resulting sum is even, otherwise it was already even.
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
    wire [7:0] reject, tie;
    wire [23:0] increment[0:7];
    wire [8:0] parity;
    wire [7:0] bump;
    assign parity[0]=m[0];
    for(genvar i=0;i<8;i++) begin: align
        wire [7:0] exponent=terms[32*i+23+:8];
        wire [23:0] mantissa={|exponent,terms[32*i+:23]};
        wire [7:0] effective=exponent==0 ? 8'd1 : exponent;
        wire [7:0] delta=e-effective;
        wire [47:0] adjusted=delta>24 ? 48'b0 : ({mantissa,24'b0}>>delta[4:0]);
        wire enabled=i>=offset;
        assign reject[i]=enabled && effective>e;
        assign tie[i]=enabled && adjusted[23] && !(|adjusted[22:0]);
        assign increment[i]=enabled ? adjusted[47:24]+24'(adjusted[23] && |adjusted[22:0]) : 24'd0;
        wire interim=parity[i]^increment[i][0];
        assign parity[i+1]=!tie[i] && interim;
        assign bump[i]=tie[i] && interim;
    end
    wire [27:0] count[0:7];
    wire [7:0] fits;
    for(genvar i=0;i<8;i++) begin: prefixes
        logic [27:0] candidate;
        always_comb begin
            candidate={4'b0,m};
            for(int k=0;k<=i;k++)
                candidate=candidate+{4'b0,increment[k]}+28'(bump[k]);
        end
        assign count[i]=candidate;
        assign fits[i]=!(|reject[i:0]) && !(|candidate[27:24]);
    end

    // The first term crossing a bin is added individually. Both operands
    // are nonnegative so no subtraction or left normalization is possible.
    // Keep the 24 low fraction bits until the output spacing is known.
    wire [31:0] term=terms[32*offset+:32];
    wire [7:0] te=(term[30:23]==0) ? 8'd1 : term[30:23];
    wire [23:0] tm={|term[30:23],term[22:0]};
    wire larger=te>e;
    wire [7:0] large_e=larger ? te : e;
    wire [7:0] delta=larger ? te-e : e-te;
    wire [23:0] large_m=larger ? tm : m;
    wire [23:0] small_m=larger ? m : tm;
    wire [47:0] align_small=delta>24 ? 48'd0 : {small_m,24'd0}>>delta[4:0];
    wire [24:0] whole={1'b0,large_m}+{1'b0,align_small[47:24]};
    wire up=align_small[23] && ((|align_small[22:0]) || whole[0]);
    wire carry_up=whole[0] && ((|align_small[23:0]) || whole[1]);
    wire [24:0] rounded=whole+25'(up);
    wire [23:0] normalized=whole[24:1]+24'(carry_up);
    wire scalar_carry=whole[24] || rounded[24];
    wire [7:0] out_e=scalar_carry ? large_e+1'b1 : (rounded[23] ? large_e : 8'b0);
    wire [22:0] out_frac=whole[24] ? normalized[22:0] : rounded[22:0];
    always_comb begin
        next_sum={1'b0,out_e,out_frac};
        next_offset={1'b0,offset}+1'b1;
        fault=&out_e;
        for(int i=0;i<8;i++) begin
            if(i>=offset && fits[i]) begin
                next_sum={1'b0,count[i][23] ? e : 8'd0,count[i][22:0]};
                next_offset=4'(i+1);
                fault=0;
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
