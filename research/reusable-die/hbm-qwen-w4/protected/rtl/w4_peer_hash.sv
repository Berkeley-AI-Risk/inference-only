// One SHA3-256 packet digest per clock. The first eight bytes are a
// little-endian descriptor, then 256 low-byte-first payload bytes.
module w4_peer_hash(
    input wire clk, live, issue,
    input wire [63:0] identity,
    input wire [2047:0] row,
    output wire valid,
    output wire [255:0] digest
);
    reg [49:0] occupied;
    reg [1599:0] state[0:49];
    reg [1023:0] late[0:24];
    always @(posedge clk) begin
        occupied<=live ? {occupied[48:0],issue} : 0;
        state[0]<=live && issue ? {512'b0,row[1023:0],identity} : 0;
        late[0]<=live && issue ? row[2047:1024] : 0;
    end
    for(genvar i=1;i<=49;i++) begin : stage
        if(i<=24) begin
            always @(posedge clk) late[i]<=live ? late[i-1] : 0;
        end
        if(i==25) begin
            always @(posedge clk) state[i]<=live ?
                state[i-1]^{512'b0,8'h80,48'b0,8'h06,late[24]} : 0;
        end else begin
            localparam integer R=(i-1)%25;
            wire [1599:0] next_state;
            w4_round #(.INDEX(R%12)) k(.a(state[i-1]),.second(R>=12),.y(next_state));
            always @(posedge clk) state[i]<=live ? next_state : 0;
        end
    end
    assign valid=occupied[49] && live;
    assign digest=valid ? state[49][255:0] : 0;
endmodule
