// Functional read/write contract of the physical experiment's 1RW tiles.
// Poison a tile output on write so a test cannot rely on stale read data.
module fakeram7_2048x39(input wire wipe, input wire [10:0] sweep, input clk, ce_in, we_in, input [10:0] addr_in,
                        input [38:0] wd_in, output reg [38:0] rd_out);
    reg [38:0] mem [0:2047];
    always @(posedge clk) if(wipe) begin mem[sweep]<=0;rd_out<=0;end else if(ce_in) begin
        if(we_in) begin
            mem[addr_in]<=wd_in;
            rd_out<=39'h55aa55aa55;
        end else rd_out<=mem[addr_in];
    end
endmodule
