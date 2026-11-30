// Test adapter for the shared bank, link and K/V driver. Only the scalar
// service result is a public port of the DUT. Each diagnostic word below
// records the corresponding die's internal vote on the consensus edge.
module qwen_compute_group_tb import qwen_card_shape::*; #(parameter bit TWO_TAPES=0)(
    input logic clk,rst_n,clear,permit,links_idle,
    input logic bind_tape,job_tape,input logic [1:0] clear_tapes,output logic result_tape,
    input logic bind_valid,output logic bind_ready,input logic [31:0] bind_generation,
    input logic [256*CARD_RANKS-1:0] bind_record_keys,input logic [255:0] bind_peer_key,
    input logic start,output logic start_ready,input logic [17:0] token,input logic [5:0] layer,input logic [14:0] position,
    input logic [CARD_RANKS-1:0] in_valid,output logic [CARD_RANKS-1:0] in_ready,input logic [128*CARD_RANKS-1:0] original,
    input logic [CARD_RANKS*CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [CARD_RANKS*CARD_BANKS-1:0] payload_request,raw_ready,
    output logic [CARD_RANKS*CARD_BANKS*32-1:0] payload_page,input logic [CARD_RANKS*CARD_BANKS*2048-1:0] raw_data,
    input logic [CARD_RANKS*CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [CARD_RANKS*CARD_BANKS*512-1:0] meta_data,
    output logic [CARD_RANKS*CARD_BANKS-1:0] meta_req,meta_ready,output logic [CARD_RANKS*CARD_BANKS*32-1:0] meta_block,
    input logic [CARD_RANKS-1:0] record_idle,output logic [CARD_RANKS-1:0] cmd_valid,input logic [CARD_RANKS-1:0] cmd_ready,output logic [CARD_RANKS-1:0] cmd_write,
    output logic [CARD_RANKS*(KV_ADDRESS_BITS+TWO_TAPES)-1:0] cmd_address,output logic [CARD_RANKS-1:0] write_valid,input logic [CARD_RANKS-1:0] write_ready,
    output logic [256*CARD_RANKS-1:0] write_data,output logic [CARD_RANKS-1:0] write_last,input logic [CARD_RANKS-1:0] ack_valid,ack_error,output logic [CARD_RANKS-1:0] ack_ready,
    input logic [CARD_RANKS-1:0] read_valid,read_last,read_error,input logic [256*CARD_RANKS-1:0] read_data,output logic [CARD_RANKS-1:0] read_ready,
    output logic abort_memory,output logic [2*CARD_RANKS-1:0] tx_valid,input logic [2*CARD_RANKS-1:0] tx_ready,output logic [512*CARD_RANKS-1:0] tx_data,
    input logic [2*CARD_RANKS-1:0] rx_valid,output logic [2*CARD_RANKS-1:0] rx_ready,input logic [512*CARD_RANKS-1:0] rx_data,
    output logic [CARD_RANKS-1:0] out_valid,input logic [CARD_RANKS-1:0] out_ready,output logic [128*CARD_RANKS-1:0] out_data,output logic out_last,done,fault,
    output logic [CARD_RANKS-1:0] probe_embedding_fire,probe_local_fire,output logic [CARD_RANKS-1:0][127:0] probe_embedding_words,probe_local_words,
    output logic [CARD_RANKS-1:0][5:0] probe_local_layer,output logic probe_public_valid,probe_public_ready,output logic [17:0] probe_public_token
);
    logic [CARD_RANKS-1:0] acknowledged;
    logic vote_fire;
    logic [CARD_RANKS-1:0][17:0] votes,saved_votes;
    logic [CARD_RANKS-1:0][127:0] operands;
    qwen_compute_group #(.TWO_TAPES(TWO_TAPES)) dut(.prefix_only(1'b0),.prefix_valid(),.prefix_ready(1'b0),.result_valid(probe_public_valid),.result_ready(probe_public_ready),.result_token(probe_public_token),
        .probe_vocabulary_start(),.probe_vote_fire(vote_fire),.probe_votes(votes),.probe_layer(probe_local_layer),.probe_operand(operands),.*);
    assign in_ready='0;
    assign probe_embedding_words=operands;
    assign probe_local_words=operands;
    assign probe_public_ready=probe_public_valid && (&(acknowledged|out_ready));
    assign out_valid={CARD_RANKS{probe_public_valid}} & ~acknowledged;
    assign out_last=|out_valid;
    for(genvar r=0;r<CARD_RANKS;r++) assign out_data[128*r+:128]=out_valid[r] ? 128'(saved_votes[r]) : '0;
    always_ff @(posedge clk) begin
        if(!rst_n || clear || !permit || fault || done || start || (TWO_TAPES && (|clear_tapes) && !probe_public_valid)) acknowledged<=0;
        else acknowledged<=acknowledged|(out_valid&out_ready);
        if(vote_fire) saved_votes<=votes;
    end
endmodule
