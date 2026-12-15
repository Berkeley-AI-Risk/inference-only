// Current-key-first softmax writes the current score before overlapping,
// then writes chronological history. Consecutive writes in the same parity use successive tiles.
// Each parity array stripes consecutive pair addresses over eight SRAMs.
// On a collision, a single register delays that parity array's write one
// edge. The next read is either absent or targets a different tile.
module overlap_score_store(
    input wire wipe, input wire [10:0] sweep, input wire clk, flush, wr, rd,
    input wire [13:0] wa, ra,
    input wire [15:0] din,
    output wire [15:0] dout
);
    reg pending;
    reg [13:0] pending_address;
    reg [15:0] pending_data;
    reg [2:0] selected;
    wire [2:0] read_tile = ra[2:0];
    wire [2:0] write_tile = wa[2:0];
    wire collision = wr && rd && read_tile==write_tile;
    always @(posedge clk) begin
        if (wipe) begin
            selected <= 0;
            pending <= 0;
            pending_address <= 0;
            pending_data <= 0;
        end else begin
        if (rd) selected <= read_tile;
        if (flush) pending <= 0;
        else pending <= collision;
        if (collision) begin
            pending_address <= wa;
            pending_data <= din;
        end
`ifndef SYNTHESIS
        if (!flush && pending) begin
            if ((wr && write_tile==pending_address[2:0]) || (rd && read_tile==pending_address[2:0]))
                $fatal(1,"Deferred write cannot retire");
        end
        if (!flush && wr && rd && wa==ra)
            $fatal(1,"Reading a score before it was stored");
`endif
        end
    end

    wire [15:0] words [0:7];
    for (genvar tile=0;tile<8;tile++) begin : blocks
        wire reading = rd && read_tile==3'(tile);
        wire deferred_write = !flush && pending && pending_address[2:0]==3'(tile);
        wire direct_write = wr && !collision && write_tile==3'(tile);
        wire writing = deferred_write || direct_write;
        wire [10:0] address = deferred_write ? pending_address[13:3] :
            direct_write ? wa[13:3] : ra[13:3];
        wire [38:0] value;
        fakeram7_2048x39 ram(.clk(clk),.wipe(wipe),.sweep(sweep),.ce_in(reading || writing),.we_in(writing),
            .addr_in(address),.wd_in({23'b0,deferred_write ? pending_data : din}),.rd_out(value));
        assign words[tile]=value[15:0];
    end
    assign dout=words[selected];
endmodule
