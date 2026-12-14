// Test-only wrapper. Observations and fault injection use internal signals.
// No additional ports or test hooks are required on the shipped module.
module observe #(parameter int OPENERS=27)(
    input logic clk,rst_n,wipe,enable,start,input logic [1:0] rank_id,
    input logic [31:0] session,input logic [5:0] layer,input logic [11:0] position,
    input logic [24575:0] qkv,
    output logic kv_valid,kv_write,output logic [31:0] kv_addr,
    output logic [2559:0] kv_wdata,input logic kv_ready,kv_rsp_valid,
    input logic [2559:0] kv_rdata,output logic kv_rsp_ready,done,fault,
    output logic [16383:0] result,
    input logic [10:0] probe,input logic flip_payload,flip_check,soil,
    output logic [7:0] dirty,returned_dirty,output logic [3:0] damaged,
    output logic take_query,take_start,output logic [6:0] qindex,
    output logic [63:0] lo,hi,output logic [15:0] size,
    output logic [1:0] keys,values,keyready,valueready,
    output logic [8191:0] data,output logic feeding,send_values
);
    q533_history #(.OPENERS(OPENERS)) dut(.key(256'd0),.*);
    assign take_query=dut.attention.query_write && dut.attention.query_ready;
    assign take_start=dut.attention.start && dut.attention.start_ready;
    assign qindex={dut.attention.query_head,dut.attention.query_index};
    assign lo=dut.attention.query_low;
    assign hi=dut.attention.query_high;
    assign size=dut.attention.length;
    assign keys=dut.attention.key_valid;
    assign values=dut.attention.value_valid;
    assign keyready=dut.attention.key_ready;
    assign valueready=dut.attention.value_ready;
    assign data=(|values) ? dut.attention.values : dut.attention.keys;
    assign feeding=dut.reading;
    assign send_values=dut.send_values;
    assign damaged=dut.damaged;
    for(genvar b=0;b<8;b++) begin : check_bank
        assign dirty[b]=|dut.bank[b].mem[probe];
        assign returned_dirty[b]=|dut.returned[b];
        // The bench writes only on idle edges. A one-bit payload or parity
        // flip targets V1 at position 1 (bank 7, row 0) before LAUNCH.
        always_ff @(posedge clk) begin
            if(soil) dut.bank[b].mem[probe]<='1;
            else if(b==7 && flip_payload) dut.bank[b].mem[0][761]<=!dut.bank[b].mem[0][761];
            else if(b==7 && flip_check) dut.bank[b].mem[0][2071]<=!dut.bank[b].mem[0][2071];
        end
    end
endmodule
