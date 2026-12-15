// Fixed row program. No writable configuration or gap counters.
module q533_projection #(parameter int RANK=0) (
    input logic clk, live,
    input logic [11:0] erase_idx,
    input logic [255:0] key, model_id, layout_id,
    input logic act_we, input logic [7:0] act_idx,
    input logic [1023:0] act_data,
    output logic [127:0] req_valid, req_tag,
    output logic [4095:0] req_addr,
    input logic [127:0] req_ready, rsp_valid, rsp_tag,
    input logic [65535:0] rsp_data,
    output logic row_valid, output logic [5119:0] sums,
    output logic [11:0] scale_idx,
    output logic [5:0] row_layer,
    output logic [2:0] row_op,
    output logic fault
);
    logic [5:0] layer;
    logic [2:0] seg;
    logic [8:0] row;
    logic [7:0] chunk;
    logic [11:0] ordinal;
    logic complete;
    logic [1023:0] act [0:191];
    wire [8:0] rows=seg==0 ? 12 : seg==2 ? 48 : seg==4 ? 297 : 8;
    wire [15:0] length=seg==3 ? 192 : 64;
    wire first_chunk=chunk==0, last_chunk=chunk+16'd1==length;
    wire last_row=row+9'd1==rows;
    wire accept, ready, invalid;
    wire [127:0] avail,failed,valids;
    wire consume=live && !complete && ready && (&avail) && !fault;
    activation_prefix #(.DEPTH(192)) prefix(
        .clk,.rst_n(live),.live(!complete),.bank(1'b0),.length,.chunk({8'd0,chunk}),
        .act_we,.act_bank(1'b0),.act_addr(act_idx),.act_loaded(act_we && act_idx+16'd1==length),
        .retire(consume && last_chunk && last_row),.accept,.ready,.fault(invalid));
    always_ff @(posedge clk) begin
        if (!live) begin
            if (erase_idx<192) act[erase_idx[7:0]]<=0;
            layer<=0; seg<=0; row<=0; chunk<=0; complete<=0;
            ordinal<=0; row_layer<=0; row_op<=0; scale_idx<=0;
        end else begin
            if (accept) act[act_idx]<=act_data;
            if (consume) begin
                if (!last_chunk) chunk<=chunk+1'b1;
                else begin
                    row_layer<=layer; row_op<=seg; scale_idx<=ordinal;
                    ordinal<=ordinal+1'b1; chunk<=0;
                    if (!last_row) row<=row+1'b1;
                    else begin
                        row<=0;
                        if (seg==4) complete<=1;
                        else if (seg==3 && layer<35) begin layer<=layer+1'b1;seg<=0;end
                        else seg<=seg+1'b1;
                    end
                end
            end
        end
    end
    for(genvar i=0;i<128;i++) begin : lane
        hbm_stream_lane #(.RANK(RANK),.LANE(i)) u(
            .clk,.rst_n(live),.erase_idx,.total_beats(32'd230976),.go(live),
            .key,.model_id,.layout_id,.page_base(i<<24),
            .req_valid(req_valid[i]),.req_ready(req_ready[i]),.req_tag(req_tag[i]),
            .req_addr(req_addr[i*32+:32]),.rsp_valid(rsp_valid[i]),
            .rsp_tag(rsp_tag[i]),.rsp_data(rsp_data[i*512+:512]),
            .beat_avail(avail[i]),.consume,.first_chunk,.last_chunk,.act(act[chunk]),
            .row_valid(valids[i]),.row_sum(sums[i*40+:40]),.occupancy(),.fault(failed[i]));
    end
    assign fault=invalid || (|failed) || ((|valids) && !(&valids));
    assign row_valid=&valids;
endmodule
