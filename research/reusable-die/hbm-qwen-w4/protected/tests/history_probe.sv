// Test-only attention sink. Exercise both a ready receiver and a slow one.
// Like rank_attention, leave FLUSH on a clock with memory_quiescent after wipe.
module rank_attention(
    input logic clk,por_n,rst_n,clear,query_write,query_head,
    input logic [5:0] query_index,input logic [63:0] query_low,query_high,
    output logic query_ready,input logic [15:0] length,
    input logic start,output logic start_ready,
    input logic [1:0] key_valid,value_valid,output logic [1:0] key_ready,value_ready,
    input logic [8191:0] keys,values,input logic memory_error,memory_quiescent,
    output logic memory_abort,out_valid,out_error,input logic out_ready,
    output logic [16383:0] results
);
    logic [15:0] remaining,lfsr;
    logic running,flush;
    logic [7:0] captured;
    logic [63:0] last_q;
    wire live=rst_n && !clear;
    assign query_ready=live && !flush && !running && (length[0] || lfsr[0]);
    assign start_ready=live && !flush && !running && memory_quiescent && lfsr[1];
    assign key_ready=live && running ? {lfsr[2]|lfsr[3],lfsr[4]|lfsr[5]} : 0;
    assign value_ready=live && running ? {lfsr[6]|lfsr[7],lfsr[8]|lfsr[9]} : 0;
    assign out_valid=live && running && remaining==0;
    assign out_error=memory_error;
    assign memory_abort=!live || flush || memory_error;
    assign results={256{out_valid ? last_q : 64'd0}};
    always_ff @(posedge clk) begin
        if(!live) begin
            running<=0;remaining<=0;flush<=1;lfsr<=16'h8371;
        end else begin
            if(memory_quiescent) flush<=0;
            lfsr<={lfsr[14:0],lfsr[15]^lfsr[13]^lfsr[12]^lfsr[10]};
            if(start && start_ready) begin running<=1;remaining<=length;end
            if(|value_valid) remaining<=remaining>1 ? remaining-2 : 0;
            if(out_valid && out_ready) running<=0;
        end
        // Count actual clocked writes. As in qwen_attention_pair, the
        // private query storage clears on wipe/reset, not enable loss.
        if(!rst_n) begin captured<=0;last_q<=0;end
        else if(query_write && query_ready) begin
            captured<=captured+1'b1;last_q<=query_high;
        end else if(out_valid && out_ready) captured<=0;
    end
endmodule

module history_probe(
    input logic clk,rst_n,wipe,enable,start,input logic [1:0] rank_id,
    input logic [31:0] session,input logic [5:0] layer,input logic [11:0] position,
    input logic [24575:0] qkv,
    output logic kv_valid,kv_write,output logic [31:0] kv_addr,
    output logic [5119:0] kv_wdata,input logic kv_ready,kv_rsp_valid,
    input logic [5119:0] kv_rdata,output logic kv_rsp_ready,done,fault,
    output logic [16383:0] result,
    output logic offer,qready,launch,aready,fetch,returned,result_valid,
    output logic [6:0] qindex,output logic [7:0] captured,
    output logic [63:0] lo,hi,last_q,output logic [15:0] size,
    output logic [1:0] keys,values,keyready,valueready,
    output logic [8191:0] data,
    output logic busy,committing,checking,record_fault,guard_fault,store,seal
);
    q533_history #(.OPENERS(27)) dut(.key(256'd0),.*);
    assign offer=dut.attention.query_write;
    assign qready=dut.attention.query_ready;
    assign captured=dut.attention.captured;
    assign last_q=dut.attention.last_q;
    assign launch=dut.attention.start;
    assign aready=dut.attention.start_ready;
    assign qindex={dut.attention.query_head,dut.attention.query_index};
    assign lo=dut.attention.query_low;
    assign hi=dut.attention.query_high;
    assign size=dut.attention.length;
    assign keys=dut.attention.key_valid;
    assign values=dut.attention.value_valid;
    assign keyready=dut.attention.key_ready;
    assign valueready=dut.attention.value_ready;
    assign data=(|values) ? dut.attention.values : dut.attention.keys;
    assign fetch=dut.fetch;
    assign returned=dut.attention.out_ready;
    assign result_valid=dut.attention.out_valid;
    assign record_fault=|dut.fail;
    assign guard_fault=|dut.damaged_chain;
    assign store=dut.store;
    assign seal=dut.protect0.seal && dut.protect1.seal;
    assign busy=dut.guard_busy;
    assign committing=dut.protect0.valid && dut.protect0.writing &&
                      dut.protect1.valid && dut.protect1.writing;
    assign checking=dut.protect0.compare && dut.protect1.compare;
endmodule
