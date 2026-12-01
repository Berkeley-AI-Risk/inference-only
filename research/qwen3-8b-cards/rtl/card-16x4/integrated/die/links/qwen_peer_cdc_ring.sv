// Two 256-bit neighbors per rank. A coordinated cold reset initializes every
// domain. Warm revocation closes admission without resetting any FIFO pointer.
module qwen_peer_cdc_ring import qwen_card_shape::*; #(
    parameter integer ADDRESS_BITS=4
)(
    input logic management_clk,cold_reset_n,run_request,
    input logic [CARD_RANKS-1:0] rank_clk,
    output logic closed,granted,fault,management_reset_n,
    output logic [CARD_RANKS-1:0] rank_live,rank_reset_n,
    input logic [2*CARD_RANKS-1:0] tx_valid,output logic [2*CARD_RANKS-1:0] tx_ready,
    input logic [512*CARD_RANKS-1:0] tx_data,
    output logic [2*CARD_RANKS-1:0] rx_valid,input logic [2*CARD_RANKS-1:0] rx_ready,
    output logic [512*CARD_RANKS-1:0] rx_data
`ifdef PEER_TRANSPORT_TEST
    ,output logic [2*CARD_RANKS-1:0] observed_pop
`endif
);
    typedef enum logic [1:0] {CLOSING,ARMING,SERVING} phase_t;
    phase_t phase;
    (* async_reg="true" *) logic [1:0] management_release;
    always_ff @(posedge management_clk or negedge cold_reset_n) begin
        if(!cold_reset_n) management_release<='0;
        else management_release<={management_release[0],1'b1};
    end
    assign management_reset_n=management_release[1];
    logic arm_request,allow_traffic,aborted;
    logic [CARD_RANKS-1:0] acknowledged,rank_fault;
    (* async_reg="true" *) logic [CARD_RANKS-1:0] ack_meta,ack_sync,fault_meta,fault_sync;
    always_ff @(posedge management_clk or negedge management_reset_n) begin
        if(!management_reset_n) begin
            ack_meta<='0; ack_sync<='0; fault_meta<='0; fault_sync<='0;
        end else begin
            ack_meta<=acknowledged; ack_sync<=ack_meta;
            fault_meta<=rank_fault; fault_sync<=fault_meta;
        end
    end
    assign fault=|fault_sync;
    assign closed=management_reset_n && phase==CLOSING && !(|ack_sync);
    assign granted=allow_traffic;
    always_ff @(posedge management_clk or negedge management_reset_n) begin
        if(!management_reset_n) begin
            phase<=CLOSING; arm_request<=0; allow_traffic<=0; aborted<=0;
        end else case(phase)
            CLOSING: if(closed && run_request && !fault) begin
                arm_request<=1; aborted<=0; phase<=ARMING;
            end
            ARMING: begin
                // Complete the four-phase exchange even after a one-clock
                // cancellation. A late acknowledgement cannot arm a new run.
                if(!run_request || fault) aborted<=1;
                if(&ack_sync) begin
                    if(aborted || !run_request || fault) begin arm_request<=0; phase<=CLOSING; end
                    else begin allow_traffic<=1; phase<=SERVING; end
                end
            end
            SERVING: if(!run_request || fault) begin
                allow_traffic<=0; arm_request<=0; phase<=CLOSING;
            end
            default: begin phase<=CLOSING; arm_request<=0; allow_traffic<=0; end
        endcase
    end

    logic [CARD_RANKS-1:0] armed;
    logic [2*CARD_RANKS-1:0] source_empty,source_fault,destination_fault;
    for(genvar rank=0;rank<CARD_RANKS;rank++) begin: ranks
        logic ack_q;
        assign acknowledged[rank]=ack_q;
        (* async_reg="true" *) logic [1:0] reset_release,arm_sync,live_release;
        always_ff @(posedge rank_clk[rank] or negedge cold_reset_n) begin
            if(!cold_reset_n) reset_release<='0;
            else reset_release<={reset_release[0],1'b1};
        end
        assign rank_reset_n[rank]=reset_release[1];
        always_ff @(posedge rank_clk[rank] or negedge rank_reset_n[rank]) begin
            if(!rank_reset_n[rank]) arm_sync<='0;
            else arm_sync<={arm_sync[0],arm_request};
        end
        assign armed[rank]=arm_sync[1];
        // Removing the registered grant asserts this local fence even if
        // the rank clock stops. Only the local clock can release the fence.
        wire live_reset_n=rank_reset_n[rank] && allow_traffic && run_request;
        always_ff @(posedge rank_clk[rank] or negedge live_reset_n) begin
            if(!live_reset_n) live_release<='0;
            else live_release<={live_release[0],1'b1};
        end
        assign rank_fault[rank]=(|source_fault[2*rank+:2]) || (|destination_fault[2*rank+:2]);
        assign rank_live[rank]=live_release[1] && !rank_fault[rank];
        always_ff @(posedge rank_clk[rank] or negedge rank_reset_n[rank]) begin
            if(!rank_reset_n[rank]) ack_q<=0;
            else if(armed[rank]) ack_q<=1;
            else if(!rank_live[rank] && (&source_empty[2*rank+:2])) ack_q<=0;
        end
    end
    for(genvar lane=0;lane<2*CARD_RANKS;lane++) begin: links
        localparam integer SOURCE=lane/2;
        // Direction 0 of die r arrives at die r+1, direction 1 at die r-1, around the ring.
        localparam integer RECEIVER=(SOURCE+(lane%2 ? CARD_RANKS-1 : 1))%CARD_RANKS;
        localparam integer DEST=2*RECEIVER+lane%2;
        logic input_ready,output_valid;
        logic [255:0] word;
        assign tx_ready[lane]=rank_live[SOURCE] && input_ready;
        assign rx_valid[DEST]=rank_live[RECEIVER] && output_valid;
        assign rx_data[256*DEST+:256]=rx_valid[DEST] ? word : '0;
        // While armed but awaiting grant, a fast sender's first word must
        // remain in storage until the receiving rank can use it.
        wire consume=!armed[RECEIVER] || (rank_live[RECEIVER] && rx_ready[DEST]);
`ifdef PEER_TRANSPORT_TEST
        assign observed_pop[DEST]=output_valid && consume;
`endif
        board1_async_fifo_gray #(.WIDTH(256),.ADDR_BITS(ADDRESS_BITS)) crossing(
            .s_clk_i(rank_clk[SOURCE]),.s_reset_n_i(rank_reset_n[SOURCE]),
            .s_valid_i(tx_valid[lane] && rank_live[SOURCE]),.s_ready_o(input_ready),
            .s_data_i(tx_data[256*lane+:256]),.s_abort_i(!rank_live[SOURCE]),
            .s_empty_o(source_empty[lane]),.s_full_o(),.s_protocol_fault_o(source_fault[lane]),
            .m_clk_i(rank_clk[RECEIVER]),.m_reset_n_i(rank_reset_n[RECEIVER]),
            .m_valid_o(output_valid),.m_ready_i(consume),.m_data_o(word),.m_empty_o(),
            .m_protocol_fault_o(destination_fault[DEST]));
    end
endmodule
