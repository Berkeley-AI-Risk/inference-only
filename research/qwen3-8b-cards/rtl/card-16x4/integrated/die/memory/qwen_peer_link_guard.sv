// Common-core-clock boundary of the two directed neighbor links per die.
// Each accepted physical word returns once on its destination lane, at least
// one edge later. Warm cancellation drains outstanding words. Only a cold
// reset shared with the PHY can erase their counts.
module qwen_peer_link_guard import qwen_card_shape::*; #(
    parameter integer MAX_IN_FLIGHT=64
)(
    input logic clk,rst_n,clear,cancel,group_fence,phy_idle,
    output logic idle,fault,
    input logic [2*CARD_RANKS-1:0] core_tx_valid, output logic [2*CARD_RANKS-1:0] core_tx_ready,
    input logic [512*CARD_RANKS-1:0] core_tx_data,
    output logic [2*CARD_RANKS-1:0] core_rx_valid, input logic [2*CARD_RANKS-1:0] core_rx_ready,
    output logic [512*CARD_RANKS-1:0] core_rx_data,
    output logic [2*CARD_RANKS-1:0] tx_valid, input logic [2*CARD_RANKS-1:0] tx_ready, output logic [512*CARD_RANKS-1:0] tx_data,
    input logic [2*CARD_RANKS-1:0] rx_valid, output logic [2*CARD_RANKS-1:0] rx_ready, input logic [512*CARD_RANKS-1:0] rx_data
);
    localparam integer CW=$clog2(MAX_IN_FLIGHT+1);
    if(MAX_IN_FLIGHT<1) initial $fatal(1,"a physical link needs at least one credit");
    logic quarantine,failed;
    logic [2*CARD_RANKS-1:0] pending;
    wire unexpected=|(rx_valid & ~pending);
    // A previously unaccounted arrival closes every receive and transmit
    // gate on this edge. The external interface may consume it for disposal.
    assign fault=rst_n && !clear && (failed || (!quarantine && !cancel && unexpected));
    wire forward=rst_n && !clear && !cancel && !group_fence && !quarantine && !fault;
    wire empty=!(|pending) && !(|rx_valid) && phy_idle;
    assign idle=forward && empty;

    for(genvar source=0;source<2*CARD_RANKS;source++) begin: lanes
        // Direction 0 of die r arrives at die r+1, direction 1 at die r-1, around the ring.
        localparam integer DEST=2*((source/2+(source%2==0 ? 1 : CARD_RANKS-1))%CARD_RANKS)+source%2;
        logic [CW-1:0] outstanding;
        wire room=outstanding<CW'(MAX_IN_FLIGHT);
        assign pending[DEST]=outstanding!='0;
        assign tx_valid[source]=forward && room && core_tx_valid[source];
        assign core_tx_ready[source]=forward && room && tx_ready[source];
        assign tx_data[256*source+:256]=tx_valid[source] ? core_tx_data[256*source+:256] : '0;
        assign core_rx_valid[DEST]=forward && pending[DEST] && rx_valid[DEST];
        assign core_rx_data[256*DEST+:256]=core_rx_valid[DEST] ? rx_data[256*DEST+:256] : '0;
        assign rx_ready[DEST]=rst_n && (!forward || (pending[DEST] && core_rx_ready[DEST]));
        wire sent=tx_valid[source] && tx_ready[source];
        wire received=rx_valid[DEST] && rx_ready[DEST] && pending[DEST];
        always_ff @(posedge clk) begin
            if(!rst_n) outstanding<='0;
            else case({sent,received})
                2'b10: outstanding<=outstanding+1'b1;
                2'b01: outstanding<=outstanding-1'b1;
                default: ;
            endcase
        end
    end

    always_ff @(posedge clk) begin
        if(!rst_n) begin quarantine<=1;failed<=0;end
        else begin
            if(clear) failed<=0;
            else if(!quarantine && !cancel && unexpected) failed<=1;
            if(clear || cancel || group_fence || fault) quarantine<=1;
            else if(empty) quarantine<=0;
        end
    end
endmodule
