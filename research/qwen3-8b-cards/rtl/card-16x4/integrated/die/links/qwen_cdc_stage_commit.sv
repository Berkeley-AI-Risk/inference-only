// Each producer holds its tag until management accepts all eight proposals.
// Only single-bit handshake levels pass through synchronizers. The bundled
// tag buses need max-delay constraints relative to those handshake paths.
module qwen_cdc_stage_commit import qwen_card_shape::*; #(parameter integer TAG_BITS=57)(
    input logic management_clk,management_reset_n,session_requested,granted,
    input logic [CARD_RANKS-1:0] rank_clk,rank_live,prepared,endpoint_fault,consumer_ready,
    input logic [TAG_BITS-1:0] prepared_tag[CARD_RANKS],
    output logic [CARD_RANKS-1:0] commit_valid,output logic [TAG_BITS-1:0] commit_tag,
    output logic all_delivered,refused
);
    typedef enum logic [1:0] {COLLECT,COMPARE,DELIVER} phase_t;
    phase_t phase;
    logic decision;
    logic [CARD_RANKS-1:0] offers,source_error;
    logic [TAG_BITS-1:0] held_tag[CARD_RANKS],snapshot[CARD_RANKS];
    (* async_reg="true" *) logic [CARD_RANKS-1:0] offer_meta,offer_sync,error_meta,error_sync;
    logic [CARD_RANKS-1:0] differs;
    // All ranks have consumed this value; the bundled tag is still held.
    assign all_delivered=session_requested && granted && !refused && !(|error_sync) &&
                         phase==DELIVER && offer_sync==0;
    for(genvar r=0;r<CARD_RANKS;r++) begin: ranks
        logic offer_q,delivered_q,changed_q;
        logic [TAG_BITS-1:0] tag_q;
        assign held_tag[r]=tag_q;
        (* async_reg="true" *) logic [1:0] decision_sync;
        assign offers[r]=offer_q;
        assign source_error[r]=endpoint_fault[r] || changed_q;
        assign differs[r]=snapshot[r]!=snapshot[0];
        assign commit_valid[r]=rank_live[r] && offer_q && decision_sync[1] && prepared[r] && !changed_q &&
                               prepared_tag[r]==held_tag[r] && commit_tag==held_tag[r];
        // The per-rank grant asserts reset asynchronously on withdrawal and
        // is itself released synchronously to this rank by the peer ring.
        always_ff @(posedge rank_clk[r] or negedge rank_live[r]) begin
            if(!rank_live[r]) begin
                decision_sync<=0; offer_q<=0; delivered_q<=0; changed_q<=0;
            end else begin
                decision_sync<={decision_sync[0],decision};
                if(offer_q && (!prepared[r] || prepared_tag[r]!=held_tag[r] ||
                               (decision_sync[1] && commit_tag!=held_tag[r]))) changed_q<=1;
                if(commit_valid[r] && consumer_ready[r]) begin offer_q<=0; delivered_q<=1; end
                else if(!decision_sync[1]) begin
                    delivered_q<=0;
                    if(prepared[r] && !offer_q && !delivered_q) offer_q<=1;
                end
            end
        end
        // All tag bits are frozen from proposal through local delivery.
        always_ff @(posedge rank_clk[r]) begin
            if(rank_live[r] && prepared[r] && !offer_q && !delivered_q && !decision_sync[1])
                tag_q<=prepared_tag[r];
        end
        always_ff @(posedge management_clk) begin
            if(granted && phase==COLLECT && (&offer_sync)) snapshot[r]<=held_tag[r];
        end
    end

    always_ff @(posedge management_clk or negedge management_reset_n) begin
        if(!management_reset_n) begin
            offer_meta<=0; offer_sync<=0; error_meta<=0; error_sync<=0;
        end else if(!granted) begin
            offer_meta<=0; offer_sync<=0; error_meta<=0; error_sync<=0;
        end else begin
            offer_meta<=offers; offer_sync<=offer_meta; error_meta<=source_error; error_sync<=error_meta;
        end
    end
    always_ff @(posedge management_clk or negedge management_reset_n) begin
        if(!management_reset_n) begin phase<=COLLECT; decision<=0; refused<=0; commit_tag<=0; end
        else if(!session_requested) begin phase<=COLLECT; decision<=0; refused<=0; commit_tag<=0; end
        else if(!granted || refused) begin phase<=COLLECT; decision<=0; commit_tag<=0; end
        else if(|error_sync) begin refused<=1; decision<=0; phase<=COLLECT; end
        else case(phase)
            COLLECT: if(&offer_sync) phase<=COMPARE;
            COMPARE: begin
                if(!(&offer_sync) || (|differs)) refused<=1;
                else begin commit_tag<=snapshot[0]; decision<=1; phase<=DELIVER; end
            end
            DELIVER: if(offer_sync==0) begin decision<=0; phase<=COLLECT; end
            default: begin refused<=1; decision<=0; phase<=COLLECT; end
        endcase
    end
endmodule
