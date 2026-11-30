// Format local winners for stage 4 of the existing decoder ring, then select
// independently on each die from that die's own authenticated received bytes.
module winner_collective import qwen_card_shape::*; #(parameter int unsigned RANKS=8, parameter bit BOUND_RANK=0)(
    input logic [RANK_BITS-1:0] bound_rank,
    input logic clk,rst_n,clear,enable,
    input logic [RANKS-1:0] winner_valid,output logic [RANKS-1:0] winner_ready,
    input logic [RANKS-1:0][17:0] winner_token,input logic [RANKS-1:0][15:0] winner_score,
    output logic [RANKS-1:0] src_valid,input logic [RANKS-1:0] src_ready,
    output logic [RANKS-1:0][17:0] src_row,output logic [RANKS-1:0][127:0] src_data,output logic [RANKS-1:0] src_last,
    input logic [RANKS-1:0] dst_valid,output logic [RANKS-1:0] dst_ready,input logic [RANKS-1:0][127:0] dst_data,
    input logic [RANKS-1:0] dst_last,input logic exchange_done,exchange_fault,
    output logic [RANKS-1:0] token_valid,input logic [RANKS-1:0] token_ready,output logic [RANKS-1:0][17:0] token,
    output logic complete,fault
);
    import qwen_vocabulary_order::*;
    wire live=rst_n && enable && !clear;
    logic [RANKS-1:0] invalid,retired,accepted,finished;
    logic announced,failed;
    assign fault=live && (failed || exchange_fault || (|invalid));
    assign token_valid={RANKS{live && announced && !fault}} & ~retired;
    assign complete=live && announced && !fault && !(&retired) && (&(retired|(token_valid&token_ready)));

    function automatic logic owns_row(input logic [RANK_BITS-1:0] rank,input logic [17:0] row);
        // The model divides its 4,748 32-row vocabulary tiles at floor(rank*4748/CARD_RANKS).
        logic [17:0] lo,hi;
        lo=18'(((19'(rank)*19'd4748)>>RANK_BITS)<<5);
        hi=18'((((19'(rank)+19'd1)*19'd4748)>>RANK_BITS)<<5);
        return row>=lo && row<hi;
    endfunction

    for(genvar r=0;r<RANKS;r++) begin:ranks
        wire [RANK_BITS-1:0] owner=BOUND_RANK ? bound_rank : RANK_BITS'(r);
        candidate_t local_record,first_copy,best,decoded;
        logic [2:0] emitted;
        // Four words from each of the CARD_RANKS origins.
        logic [RANK_BITS+2:0] received;
        wire [RANK_BITS-1:0] origin=received[RANK_BITS+1:2];
        wire [1:0] slot=received[1:0];
        // Each direction carries one 32-byte payload. Its first eight bytes
        // are a little-endian uint32 token and its exactly expanded FP32 score.
        wire [127:0] record={64'd0,local_record.score,16'd0,14'd0,local_record.token};
        wire [127:0] incoming=dst_data[r];
        assign decoded.token=incoming[17:0];
        assign decoded.score=incoming[63:48];
        wire malformed=slot[0] ? (|incoming) :
            ((|incoming[127:64]) || (|incoming[47:18]) || (&decoded.score[14:7]) ||
             !owns_row(origin,decoded.token) || (slot==2 && decoded!=first_copy));
        wire bad_input=winner_valid[r] && !accepted[r] &&
                       (!owns_row(owner,winner_token[r]) || (&winner_score[r][14:7]));
        wire bad_data=dst_valid[r] && (int'(received)>=4*CARD_RANKS || malformed || dst_last[r]!=(int'(received)==4*CARD_RANKS-1));
        assign invalid[r]=live && (bad_input || bad_data || (exchange_done && !finished[r]));
        assign winner_ready[r]=live && !fault && !accepted[r];
        // The ring computes its error from this source. Drive the offered
        // record from admitted state; the ring gates ready and publication.
        assign src_valid[r]=live && !failed && accepted[r] && emitted<4;
        assign src_data[r]=src_valid[r] && !emitted[0] ? record : '0;
        assign src_row[r]=src_valid[r] ? 18'(owner)*18'd32+18'(emitted)*8 : '0;
        assign src_last[r]=src_valid[r] && emitted==3;
        assign dst_ready[r]=live && !fault && int'(received)<4*CARD_RANKS;
        assign token[r]=token_valid[r] ? best.token : '0;
        always_ff @(posedge clk) begin
            if (!live) begin accepted[r]<=0;emitted<=0;received<=0;finished[r]<=0;
                local_record<='0;first_copy<='0;best<='0; // zeroize (DESIGN.md Z20)
            end
            else if (!fault) begin
                if (winner_valid[r] && winner_ready[r]) begin
                    local_record.token<=winner_token[r];local_record.score<=winner_score[r];accepted[r]<=1;
                end
                if (src_valid[r] && src_ready[r]) emitted<=emitted+1'b1;
                if (dst_valid[r] && dst_ready[r]) begin
                    received<=received+1'b1;
                    if (slot==0) begin
                        first_copy<=decoded;
                        best<=origin==0 ? decoded : better(best,decoded);
                    end
                    if (int'(received)==4*CARD_RANKS-1) finished[r]<=1;
                end
            end
        end
    end
    always_ff @(posedge clk) begin
        if (!live) begin failed<=0;announced<=0;retired<=0;end
        else if (fault) begin failed<=1;announced<=0;end
        else begin
            if (exchange_done) announced<=1;
            retired<=retired|(token_valid&token_ready);
        end
    end
endmodule
