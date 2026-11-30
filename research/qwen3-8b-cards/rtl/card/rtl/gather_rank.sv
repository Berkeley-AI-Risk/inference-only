// One physical participant in an eight-rank activation exchange. Direction 0
// goes to rank+1, direction 1 to rank-1. Local and link ports are internal
// ready/valid buses. A board adapter supplies the PHY and clock crossings.
module gather_rank import qwen_card_shape::*; #(
    parameter int RANK=0, MAX_WORDS=48,
    parameter bit SESSION_KEYS=0, BOUND_RANK=0,
    parameter logic [255:0] KEY=256'hee2750172125a52b05de70cdd4f978a0c71405c3dd3bde8e1ecac4788763a19c
)(
    input logic [RANK_BITS-1:0] bound_rank,
    input logic [1:0][255:0] tx_master,rx_master,input logic [15:0] generation_high,
    input logic clk,rst_n,clear,phase_start,loading,output_enable,
    input logic [RANK_BITS-1:0] phase,
    input logic [15:0] generation,position,
    input logic [31:0] link_sequence,
    input logic [7:0] layer_id,stage_id,
    input logic [6:0] half_words,
    input logic [1:0] local_valid,
    output logic [1:0] local_ready,filled,
    input logic [1:0][255:0] local_data,
    output logic [1:0] tx_valid,
    input logic [1:0] tx_ready,
    output logic [1:0][255:0] tx_data,
    input logic [1:0] rx_valid,
    output logic [1:0] rx_ready,
    input logic [1:0][255:0] rx_data,
    output logic [1:0] phase_done,fault,
    input logic [RANK_BITS-1:0] read_origin,
    input logic [5:0] read_index,
    output logic [1:0][255:0] result_data
);
    for (genvar direction=0;direction<2;direction++) begin: links
        logic [6:0] loaded;
        assign filled[direction]=(loaded==half_words);
        gather_lane #(.RANK(RANK),.REVERSE(direction),.MAX_WORDS(MAX_WORDS),.KEY(KEY),.SESSION_KEYS(SESSION_KEYS),.BOUND_RANK(BOUND_RANK)) lane(
            .bound_rank,
            .tx_master(tx_master[direction]),.rx_master(rx_master[direction]),.generation_high,
            .clk,.rst_n,.clear,.phase_start,.loading,.output_enable,.phase,.generation,.position,.link_sequence,
            .layer_id,.stage_id,.half_words,.local_valid(local_valid[direction]),
            .local_ready(local_ready[direction]),.local_data(local_data[direction]),.loaded,
            .tx_valid(tx_valid[direction]),.tx_ready(tx_ready[direction]),.tx_data(tx_data[direction]),
            .rx_valid(rx_valid[direction]),.rx_ready(rx_ready[direction]),.rx_data(rx_data[direction]),
            .phase_done(phase_done[direction]),.fault(fault[direction]),.read_origin,.read_index,
            .result_data(result_data[direction]));
    end
endmodule
