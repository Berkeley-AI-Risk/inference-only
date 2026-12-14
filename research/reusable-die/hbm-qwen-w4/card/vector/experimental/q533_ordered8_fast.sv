// Experimental replacement for q533_ordered8 on its nonnegative finite
// domain. The caller computes squares and rejects nonfinite values.
// Compute all partial sums in parallel. A term exactly halfway between two
// integers only depends on the previous sum's parity. If it is rounded up
// the resulting sum is even, otherwise it was already even.
module q533_ordered8_fast (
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
