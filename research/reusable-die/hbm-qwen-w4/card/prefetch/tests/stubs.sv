// Test-only. The record stub checks a visible identity in place of cryptography.
// Its bounded, data-dependent delay allows out-of-order worker completion.
module w4_record(
    input logic clk,rst_n,wipe,enable,in_valid,
    output logic in_ready,
    input logic decrypt,input logic [255:0] key,input logic [31:0] session,
    input logic [1:0] src,dst,input logic [5:0] layer,input logic [3:0] kind,
    input logic [15:0] position,index,input logic [2559:0] in_data,
    output logic out_valid,input logic out_ready,output logic [2559:0] out_data,
    output logic fault
);
    wire [511:0] header={384'b0,32'hcafe0149,session,16'b0,src,dst,layer,kind,2'b0,index,position};
    logic [6:0] delay;
    wire live=rst_n && !wipe && enable && !fault;
    assign in_ready=live && delay==0;
    assign out_valid=live && delay==1;
    always_ff @(posedge clk) begin
        if(!rst_n || wipe || !enable) begin
            delay<=0; out_data<=0; fault<=0;
        end else if(in_ready && in_valid) begin
            if(in_data[2559:2048]!=(decrypt ? header : 512'b0)) fault<=1;
            // Independent worker timing. One record may wait behind an older one.
            delay<=decrypt && position[4:0]==0 && !index[0] && !kind[0] ?
                7'd79 : 7'd2+{4'b0,position[2:0]^index[2:0]^{kind[0],2'b10}};
            out_data<={decrypt ? 512'b0 : header,in_data[2047:0]};
        end else if(delay>1 || (out_ready && out_valid)) delay<=delay-1'b1;
    end
endmodule

// Test-only sink. Protocol, query indices and every paired word are checked
// independently by the C++ scoreboard. No numerical operations take place.
module rank_attention(
    input logic clk,rst_n,clear,query_write,query_head,
    input logic [5:0] query_index,input logic [63:0] query_low,query_high,
    output logic query_ready,input logic [15:0] length,
    input logic start,output logic start_ready,
    input logic [1:0] key_valid,value_valid,output logic [1:0] key_ready,value_ready,
    input logic [8191:0] keys,values,input logic memory_error,memory_quiescent,
    output logic memory_abort,out_valid,out_error,input logic out_ready,
    output logic [16383:0] results
);
    logic [15:0] remaining;
    logic running;
    logic [15:0] lfsr;
    wire live=rst_n && !clear;
    assign query_ready=live && !running && lfsr[0];
    assign start_ready=live && !running && memory_quiescent && lfsr[1];
    assign key_ready=live && running ? {lfsr[2]|lfsr[3],lfsr[4]|lfsr[5]} : 0;
    assign value_ready=live && running ? {lfsr[6]|lfsr[7],lfsr[8]|lfsr[9]} : 0;
    assign out_valid=live && running && remaining==0;
    assign out_error=memory_error;
    assign memory_abort=!live || memory_error;
    assign results={512{32'hf0325a96}};
    always_ff @(posedge clk) begin
        if(!live) begin running<=0; remaining<=0;lfsr<=16'h8371;end
        else begin
            lfsr<={lfsr[14:0],lfsr[15]^lfsr[13]^lfsr[12]^lfsr[10]};
            if(start && start_ready) begin running<=1;remaining<=length;end
            if(|value_valid) remaining<=remaining>1 ? remaining-2 : 0;
            if(out_valid && out_ready) running<=0;
        end
    end
endmodule
