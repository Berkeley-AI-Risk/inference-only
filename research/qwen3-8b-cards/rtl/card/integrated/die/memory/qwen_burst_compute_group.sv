// ASIC core-clock boundary of 8 dies x 8 local authenticated memory ports.
// A PHY presents eight consecutive 32- or 64-bit transfers on each accepted beat.
module qwen_burst_compute_group #(parameter DQ_BITS=64)(
    input logic clk,rst_n,clear,permit,links_idle,
    input logic bind_valid,output logic bind_ready,input logic [31:0] bind_generation,
    input logic [2047:0] bind_record_keys,input logic [255:0] bind_peer_key,
    input logic start,output logic start_ready,input logic [17:0] token,
    input logic prefix_only, output logic prefix_valid, input logic prefix_ready,
    output logic [63:0] burst_valid, input logic [63:0] burst_ready,output logic [63:0][1:0] burst_id,
    output logic [63:0] burst_metadata,output logic [63:0][47:0] burst_address,
    input logic [63:0] rsp_valid,output logic [63:0] rsp_ready,input logic [63:0][1:0] rsp_id,
    input logic [63:0][8*DQ_BITS-1:0] rsp_data,input logic [63:0] rsp_last,rsp_error,phy_idle,
    input logic [7:0] record_idle,output logic [7:0] cmd_valid,input logic [7:0] cmd_ready,output logic [7:0] cmd_write,
    output logic [271:0] cmd_address,output logic [7:0] write_valid,input logic [7:0] write_ready,
    output logic [2047:0] write_data,output logic [7:0] write_last,input logic [7:0] ack_valid,ack_error,output logic [7:0] ack_ready,
    input logic [7:0] read_valid,read_last,read_error,input logic [2047:0] read_data,output logic [7:0] read_ready,
    output logic abort_memory,output logic [15:0] tx_valid,input logic [15:0] tx_ready,output logic [4095:0] tx_data,
    input logic [15:0] rx_valid,output logic [15:0] rx_ready,input logic [4095:0] rx_data,
    output logic result_valid,input logic result_ready,output logic [17:0] result_token,output logic done,fault
`ifdef FFN_TEST_PROBES
    ,output logic [7:0] probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [7:0][127:0] probe_operand,
    output logic [7:0][5:0] probe_layer,output logic probe_vote_fire,output logic [7:0][17:0] probe_votes
`endif
);
    logic [63:0] memory_idle,payload_slot,raw_valid,raw_last,payload_request,raw_ready;
    logic [2047:0] payload_page;
    logic [131071:0] raw_data;
    logic [63:0] meta_accept,meta_valid,meta_last,meta_idle,meta_req,meta_ready;
    logic [32767:0] meta_data;
    logic [2047:0] meta_block;
    logic [63:0] port_error;
    logic core_fault,halted,peer_fault,peer_idle;
    logic [15:0] core_tx_valid,core_tx_ready,core_rx_valid,core_rx_ready;
    logic [4095:0] core_tx_data,core_rx_data;
    wire transport_fault=(|port_error) || peer_fault;
    assign fault=core_fault || (rst_n && !clear && permit && transport_fault);
    always_ff @(posedge clk) begin
        if (!rst_n || clear || !permit) halted<=0;
        else if (core_fault) halted<=1;
    end
    for (genvar r=0;r<8;r++) begin: dies
        for (genvar b=0;b<8;b++) begin: local_ports
            localparam integer P=8*r+b;
            logic offer,region;
            logic [1:0] tag;
            logic [47:0] address;
            assign burst_valid[P]=offer && !core_fault;
            assign burst_id[P]=burst_valid[P] ? tag : '0;
            assign burst_metadata[P]=burst_valid[P] && region;
            assign burst_address[P]=burst_valid[P] ? address : '0;
            qwen_burst_memory_port #(.DQ_BITS(DQ_BITS)) port(.clk,.rst_n,.clear,.cancel(!permit),
                .group_fence(transport_fault || halted),.idle(memory_idle[P]),.fault(port_error[P]),
                .payload_slot(payload_slot[P]),.payload_request(payload_request[P]),.payload_page(payload_page[32*P+:32]),
                .meta_idle(meta_idle[P]),.meta_accept(meta_accept[P]),.meta_req(meta_req[P]),.meta_block(meta_block[32*P+:32]),
                .raw_valid(raw_valid[P]),.raw_data(raw_data[2048*P+:2048]),.raw_last(raw_last[P]),.raw_ready(raw_ready[P]),
                .meta_valid(meta_valid[P]),.meta_data(meta_data[512*P+:512]),.meta_last(meta_last[P]),.meta_ready(meta_ready[P]),
                .cmd_valid(offer),.cmd_ready(burst_ready[P] && !core_fault),.cmd_metadata(region),.cmd_address(address),.cmd_id(tag),
                .rsp_valid(rsp_valid[P]),.rsp_ready(rsp_ready[P]),.rsp_id(rsp_id[P]),.rsp_data(rsp_data[P]),
                .rsp_last(rsp_last[P]),.rsp_error(rsp_error[P]),.phy_idle(phy_idle[P]));
        end
    end
    qwen_peer_link_guard peers(.clk,.rst_n,.clear,.cancel(!permit),.group_fence((|port_error) || halted),
        .phy_idle(links_idle),.idle(peer_idle),.fault(peer_fault),.core_tx_valid,.core_tx_ready,.core_tx_data,
        .core_rx_valid,.core_rx_ready,.core_rx_data,.tx_valid,.tx_ready,.tx_data,.rx_valid,.rx_ready,.rx_data);
    qwen_compute_group compute(.bind_tape(1'b0),.job_tape(1'b0),.clear_tapes(2'b00),.result_tape(),.permit(permit && !transport_fault),.fault(core_fault),.links_idle(peer_idle),
        .tx_valid(core_tx_valid),.tx_ready(core_tx_ready),.tx_data(core_tx_data),
        .rx_valid(core_rx_valid),.rx_ready(core_rx_ready),.rx_data(core_rx_data),.*);
endmodule
