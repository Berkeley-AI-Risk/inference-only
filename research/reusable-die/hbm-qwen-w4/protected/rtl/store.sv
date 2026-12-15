// Each phase either reads or writes. Retain the high read address across
// stalls so the selected macro output has the original registered-read latency.
module softmax_store #(parameter WIDTH=16, ADDR=15)(
    input wire wipe, input wire [10:0] sweep, input wire clk, wr, rd,
    input wire [ADDR-1:0] wa, ra,
    input wire [WIDTH-1:0] din,
    output wire [WIDTH-1:0] dout
);
    localparam COUNT=1<<(ADDR-11);
    wire [WIDTH-1:0] words [COUNT];
    reg [ADDR-12:0] selected;
    always @(posedge clk) if(wipe) selected<=0; else if(rd) selected<=ra[ADDR-1:11];
    wire [ADDR-1:0] address=wr ? wa : ra;
    for(genvar i=0;i<COUNT;i++) begin : blocks
        wire [38:0] value;
        fakeram7_2048x39 ram(.clk(clk),.wipe(wipe),.sweep(sweep),.ce_in((wr||rd) && address[ADDR-1:11]==i),
            .we_in(wr),.addr_in(address[10:0]),.wd_in({{(39-WIDTH){1'b0}},din}),.rd_out(value));
        assign words[i]=value[WIDTH-1:0];
    end
    assign dout=words[selected];
endmodule
