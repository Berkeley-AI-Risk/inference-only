// SHA3-256(LE64(identity) || row[256 bytes] || previous[32 bytes]).
// Fixed three-block message. An input every clock, including adjacent streams.
// Keccak round constants and lane ordering are shared with the page checker.
module w4_history_hash(
    input wire clk,live,issue,seal,tail,
    input wire [5:0] layer,
    input wire [6:0] stripe,
    input wire [63:0] identity,
    input wire [2047:0] data,
    input wire [255:0] previous,
    output wire busy,valid,writing,last,
    output wire [12:0] address,
    output wire [255:0] digest
);
    reg [1599:0] state[0:74];
    reg [1279:0] late[0:23];
    reg [191:0] pad[24:48];
    reg [14:0] descriptor[0:74];
    reg [74:0] occupied;
    reg [1087:0] late_to_block;
    reg [191:0] pad_to_block;
    always @(posedge clk) begin
        late_to_block<=live ? late[23][1087:0] : 0;
        pad_to_block<=live ? pad[48] : 0;
    end
    always @(posedge clk) begin
        occupied<=live ? {occupied[73:0],issue} : 0;
        descriptor[0]<=live ? {seal,tail,layer,stripe} : 0;
        state[0]<=live && issue ? {512'b0,data[1023:0],identity} : 0;
        late[0]<=live && issue ? {previous,data[2047:1024]} : 0;
    end
    for(genvar t=1;t<=74;t++) begin : stage
        always @(posedge clk) descriptor[t]<=live ? descriptor[t-1] : 0;
        if(t<24) begin
            always @(posedge clk) late[t]<=live ? late[t-1] : 0;
        end
        if(t==24) begin
            always @(posedge clk) pad[t]<=live ? late[23][1279:1088] : 0;
        end else if(t>24 && t<=48) begin
            always @(posedge clk) pad[t]<=live ? pad[t-1] : 0;
        end
        if(t==25) begin
            // The remaining row and the low 64 bits of the previous chain.
            always @(posedge clk) state[t]<=live ?
                state[t-1]^{512'b0,late_to_block} : 0;
        end else if(t==50) begin
            always @(posedge clk) state[t]<=live ?
                state[t-1]^{512'b0,8'h80,880'b0,8'h06,pad_to_block} : 0;
        end else begin
            localparam integer R=(t-1)%25;
            wire [1599:0] y;
            w4_round #(.INDEX(R%12)) k(.a(state[t-1]),.second(R>=12),.y);
            always @(posedge clk) state[t]<=live ? y : 0;
        end
    end
    assign busy=|occupied;
    assign valid=occupied[74];
    assign {writing,last,address}=descriptor[74];
    assign digest=state[74][255:0];
endmodule
