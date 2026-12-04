module s14_scratch(input clk, we, re, input [13:0] wa,ra, input [31:0] d, output [31:0] a,b, output [3:0] c);
 SDPB #(.BIT_WIDTH_0(16),.BIT_WIDTH_1(16),.READ_MODE(1'b0),.RESET_MODE("SYNC"),.BLK_SEL_0(3'b0),.BLK_SEL_1(3'b0)) width16 (
 .CLKA(clk),.CLKB(clk),.CEA(we),.CEB(re),.ADA(wa),.ADB(ra),.OCE(1'b0),.RESET(1'b0),.BLKSELA(3'b0),.BLKSELB(3'b0),.DI(d),.DO(a));
 SDPB #(.BIT_WIDTH_0(32),.BIT_WIDTH_1(32),.READ_MODE(1'b0),.RESET_MODE("SYNC"),.BLK_SEL_0(3'b0),.BLK_SEL_1(3'b0)) width32 (
 .CLKA(clk),.CLKB(clk),.CEA(we),.CEB(re),.ADA(wa),.ADB(ra),.OCE(1'b0),.RESET(1'b0),.BLKSELA(3'b0),.BLKSELB(3'b0),.DI(d),.DO(b));
 RAM16SDP4 distributed (.CLK(clk),.WRE(we),.WAD(wa[3:0]),.RAD(ra[3:0]),.DI(d[3:0]),.DO(c));
endmodule
