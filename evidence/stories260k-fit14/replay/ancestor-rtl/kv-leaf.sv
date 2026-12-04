module m5d_kv_leaf(
 input clk, read_enable, write_enable, input [13:0] ra, wa, input bit_data,
 input x, y, cin, output bit_out, sum, carry);
 wire [31:0] data;
 SDPB #(.BIT_WIDTH_0(1), .BIT_WIDTH_1(1), .READ_MODE(1'b0), .RESET_MODE("SYNC"),
        .BLK_SEL_0(3'b0), .BLK_SEL_1(3'b0)) cell_ram (
     .CLKA(clk), .CEA(write_enable), .ADA(wa), .DI({31'b0,bit_data}), .BLKSELA(3'b0),
     .CLKB(clk), .CEB(read_enable), .ADB(ra), .DO(data), .BLKSELB(3'b0),
     .OCE(1'b0), .RESET(1'b0));
 assign bit_out = data[0];
 ALU #(.ALU_MODE(0)) address_adder (.I0(x), .I1(y), .CIN(cin), .I3(1'b1), .SUM(sum), .COUT(carry));
endmodule
