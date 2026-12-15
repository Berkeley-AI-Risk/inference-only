// One guard per head. The 128 chains cover K and V at positions p, p+64, ... .
// An entry never depends on an external "initial" digest. Only local seal
// requests can advance the trusted table. The previous contents of a stripe
// are reconstructed from opened rows and checked before *any* new seal.
module w4_history_guard(
    input wire clk,rst_n,wipe,enable,
    input wire [31:0] session,
    input wire [1:0] rank_id,
    input wire [5:0] layer,
    input wire [11:0] position,
    input wire finished,complete,
    input wire seal,store,old_row,
    input wire [1:0] wr,
    input wire [14:0] retired,
    input wire [2047:0] fresh,opened,
    output wire busy,fault
);
    wire live=rst_n && !wipe && enable;
    // Keep continuity across the idle clocks between tokens. If the parent
    // drops enable inside a step, only a wipe may permit another attempt.
    reg [12:0] frontier;
    reg [33:0] owner;
    reg running,bound,failed;
    wire wrong=live && ((bound && owner!={session,rank_id}) ||
                       (!finished && frontier!={1'b0,position}));
    wire [11:0] pos=old_row ? retired[13:2] : position;
    wire [1:0] stream=seal ? wr : retired[1:0];
    wire [6:0] stripe={pos[5:0],stream[1]};
    wire [63:0] identity={10'h357,session,rank_id,layer,pos,stream};
    wire tail=!old_row || retired+15'd256>={1'b0,position,2'b00};
    wire [12:0] address;
    wire [255:0] digest;
    wire valid,writing,last,occupied;
    logic [255:0] scratch[0:127];
    wire [255:0] previous=pos<64 ? 256'b0 : scratch[stripe];
    w4_history_hash hash(.clk,.live,.issue(seal || store),.seal,.tail,.layer,
        .stripe,.identity,.data(seal ? fresh : opened),.previous,
        .busy(occupied),.valid,.writing,.last,.address,.digest);

    // One result per clock. At most one table access per result. A stripe
    // cannot recur until at least 128 issues after the preceding update.
    // During current reread scratch must still hold the PRE-append state.
    wire final_read=valid && !writing && last;
    reg compare,bank;
    reg [255:0] candidate;
    logic [255:0] expected[0:1];
    wire mismatch=compare && candidate!=expected[bank];
    assign fault=failed || wrong || mismatch;
    assign busy=occupied || compare;
    reg [11:0] sweep;
    always @(posedge clk) begin
        if(!rst_n || !wipe) sweep<=0;
        else sweep<=sweep+1'b1;
        if(wipe) scratch[sweep[6:0]]<=0;
        else if(live && valid && !writing && old_row)
            scratch[address[6:0]]<=digest;
        compare<=live && final_read;
        bank<=live && address[0];
        candidate<=live && final_read ? digest : 0;
        if(!rst_n || wipe) begin
            failed<=0;running<=0;bound<=0;frontier<=0;owner<=0;
        end else begin
            if(fault || (running && !enable)) failed<=1;
            if(enable && !bound) begin owner<={session,rank_id};bound<=1;end
            if(complete && live && !fault) begin
                running<=0;
                frontier<=frontier+1'b1;
            end else if(enable && !finished) running<=1;
        end
    end
    for(genvar b=0;b<2;b++) begin : table_bank
        logic [255:0] mem[0:2303];
        always_ff @(posedge clk) begin
            if(wipe && sweep<2304) mem[sweep]<=0;
            else if(live && valid && writing && address[0]==1'(b))
                mem[address[12:1]]<=digest;
            if(!live) expected[b]<=0;
            else if(final_read && address[0]==1'(b))
                expected[b]<=mem[address[12:1]];
        end
    end
endmodule
