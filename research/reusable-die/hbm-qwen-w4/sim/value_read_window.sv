// One verified V stream. The preceding transport reorders and authenticates
// responses, and drains outstanding requests before a new start after cancel.
module value_read_window #(
    parameter WIDTH=2048,
    parameter SLOTS=256
) (
    input wire clk, start, cancel,
    input wire [15:0] length,
    input wire [8:0] window,
    input wire keys_drained, demand,
    output wire request_valid,
    input wire request_ready,
    output wire [14:0] request_position,
    input wire returned_valid,
    output wire returned_ready,
    input wire [WIDTH-1:0] returned_data,
    output wire out_valid,
    input wire out_ready,
    output reg [WIDTH-1:0] out_data
);
    localparam ADDRESS=$clog2(SLOTS);
    reg active, head_valid, requests_enabled;
    reg [15:0] requested, received, retired;
    (* ram_style="block" *) reg [WIDTH-1:0] records [0:SLOTS-1];
    wire live=active && !start && !cancel;
    assign request_valid=live && (requests_enabled || keys_drained || demand) &&
        requested<length && requested-retired<{7'b0,window};
    assign request_position=requested[14:0];
    assign returned_ready=live && received<requested;
    assign out_valid=live && head_valid;
    wire fill=returned_ready && returned_valid;
    wire consume=out_valid && out_ready;
    wire [15:0] next_head=retired+16'(consume);

    always @(posedge clk) begin
        if(start || cancel) begin
            active<=start && !cancel;
            head_valid<=0;
            requests_enabled<=0;
            requested<=0;
            received<=0;
            retired<=0;
        end else if(live) begin
            if(keys_drained || demand) requests_enabled<=1;
            if(request_valid && request_ready) requested<=requested+1'b1;
            if(fill) received<=received+1'b1;
            if(consume) retired<=next_head;
            if(!head_valid || consume) head_valid<=next_head<received || fill;
        end
        if(fill) records[received[ADDRESS-1:0]]<=returned_data;
        if(live && (!head_valid || consume)) begin
            if(next_head<received) out_data<=records[next_head[ADDRESS-1:0]];
            else if(fill) out_data<=returned_data;
        end
    end

`ifndef SYNTHESIS
    initial assert(SLOTS>=2 && SLOTS<=256 && (SLOTS & (SLOTS-1))==0);
    always @(posedge clk) if(live) begin
        assert(length>0 && length<=16'd32768);
        assert(window>0 && int'(window)<=SLOTS);
        assert(retired<=received && received<=requested && requested<=length);
        assert(requested-retired<={7'b0,window});
    end
`endif
endmodule
