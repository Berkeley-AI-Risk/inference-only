module s14_tape(input clk, we, re, input [7:0] slot, input [6:0] pos,
 input [8:0] data, input x, y, cin, output [8:0] q, output sum, carry);
 wire [35:0] out;
 SDPX9B #(.BIT_WIDTH_0(9), .BIT_WIDTH_1(9), .READ_MODE(1'b0), .RESET_MODE("SYNC"),
          .BLK_SEL_0(3'b0), .BLK_SEL_1(3'b0)) tape_ram (
    .CLKA(clk), .CEA(we), .ADA({3'b0,slot,3'b0}), .DI({27'b0,data}), .BLKSELA(3'b0),
    .CLKB(clk), .CEB(re), .ADB({4'b0,pos,3'b0}), .DO(out), .BLKSELB(3'b0),
    .OCE(1'b0), .RESET(1'b0));
 assign q = out[8:0];
 ALU #(.ALU_MODE(3)) ne (.I0(x), .I1(y), .CIN(cin), .I3(1'b0), .SUM(sum), .COUT(carry));
endmodule
