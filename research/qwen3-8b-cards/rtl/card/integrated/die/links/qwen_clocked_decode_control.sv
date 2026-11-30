// Management accepts one command and holds its entire payload until eight
// local receivers acknowledge. The rank clocks own the numerical handshakes.
module qwen_clocked_decode_control import qwen_card_shape::*; (
    input logic clk, management_reset_n, requested, granted,
    input logic [CARD_RANKS-1:0] rank_clk, rank_live,
    input logic bind_valid, output logic bind_ready, input logic [31:0] bind_generation,
    input logic [256*CARD_RANKS-1:0] bind_record_keys, input logic [255:0] bind_peer_key,
    input logic start, output logic start_ready, input logic [17:0] token, input logic prefix_only,
    input logic [CARD_RANKS-1:0] local_bind_ready,local_start_ready,errors,
    output logic [CARD_RANKS-1:0] local_bind,local_start, output logic [31:0] generation,
    output logic [256*CARD_RANKS-1:0] record_keys, output logic [255:0] peer_key,
    output logic [17:0] active_token, output logic active_prefix,
    input logic [CARD_RANKS-1:0] embedding_prepared,stage_prepared,prefix_present,token_present,
    input logic [56:0] stage_tag[CARD_RANKS], input logic [17:0] choices[CARD_RANKS],
    output logic [CARD_RANKS-1:0] embedding_commit,stage_commit,local_prefix_take,local_token_take,
    output logic [56:0] stage_commit_tag,
    output logic prefix_valid,input logic prefix_ready,
    output logic result_valid,input logic result_ready,output logic [17:0] result_token,
    output logic done,fault
);
    typedef enum logic [2:0] {UNBOUND,READY,SEND,RETURN_ACK,EXECUTE,RESULT,PREFIX} state_t;
    typedef enum logic [1:0] {EMBEDDING,STAGE,PREFIX_END,TOKEN_END} event_t;
    state_t state;
    logic command_is_start,request,done_q,failed;
    logic [17:0] winner;
    logic [CARD_RANKS-1:0] acks,local_error,offering,accept_event,consumer_ready;
    logic [76:0] proposal[CARD_RANKS],agreement;
    logic delivered,refused;
    (* async_reg="true" *) logic [CARD_RANKS-1:0] ack_meta,ack_sync;
    wire session_reset_n=management_reset_n && requested;
    wire serving=session_reset_n && granted && !fault;
    assign fault=session_reset_n && (failed || refused);
    assign bind_ready=serving && state==UNBOUND;
    assign start_ready=serving && state==READY;
    assign result_valid=serving && state==RESULT;
    assign result_token=result_valid ? winner : '0;
    assign prefix_valid=serving && state==PREFIX;
    assign done=serving && done_q;
    assign stage_commit_tag=agreement[74:18];

    qwen_cdc_stage_commit #(.TAG_BITS(77)) vote(.management_clk(clk),.management_reset_n,
        .session_requested(requested),.granted,.rank_clk,.rank_live,.prepared(offering),
        .consumer_ready,.endpoint_fault(local_error),.prepared_tag(proposal),.commit_valid(accept_event),
        .commit_tag(agreement),.all_delivered(delivered),.refused);

    for(genvar r=0;r<CARD_RANKS;r++) begin: ranks
        (* async_reg="true" *) logic [1:0] req_sync,execute_sync;
        logic ack_q,executing,is_prefix,protocol_fault;
        logic [31:0] bound_generation;
        logic [15:0] position;
        wire [3:0] views={token_present[r],prefix_present[r],stage_prepared[r],embedding_prepared[r]};
        wire multiple=(views & (views-4'd1))!=0;
        wire wrong_event=(|views) && (!executing || multiple ||
            (is_prefix && token_present[r]) || (!is_prefix && prefix_present[r]));
        assign acks[r]=ack_q;
        wire deliver=rank_live[r] && req_sync[1] && !ack_q;
        assign local_bind[r]=deliver && !command_is_start && local_bind_ready[r];
        assign local_start[r]=deliver && command_is_start && local_start_ready[r];
        wire [56:0] context_tag={bound_generation,position,9'b0};
        wire wrong_context=stage_prepared[r] && stage_tag[r][56:9]!={bound_generation,position};
        wire eligible=executing && execute_sync[1] && (|views) && !wrong_event && !wrong_context;
        wire [76:0] actual=stage_prepared[r] ? {STAGE,stage_tag[r],18'b0} :
            token_present[r] ? {TOKEN_END,context_tag,choices[r]} :
            prefix_present[r] ? {PREFIX_END,context_tag,18'b0} : {EMBEDDING,context_tag,18'b0};
        // Register the offer before voting. The decision to release an embedding
        // must be independent of combinational token and prefix fault outputs.
        logic holding;
        logic [76:0] held;
        assign offering[r]=holding;
        assign proposal[r]=held;
        assign consumer_ready[r]=eligible && held==actual && !errors[r];
        wire lost_offer=holding && !consumer_ready[r];
        assign local_error[r]=errors[r] || protocol_fault || wrong_event || wrong_context || lost_offer;
        assign embedding_commit[r]=accept_event[r] && agreement[76:75]==EMBEDDING && embedding_prepared[r];
        assign stage_commit[r]=accept_event[r] && agreement[76:75]==STAGE && stage_prepared[r] && stage_tag[r]==stage_commit_tag;
        assign local_token_take[r]=accept_event[r] && agreement[76:75]==TOKEN_END &&
                                    token_present[r] && choices[r]==agreement[17:0];
        assign local_prefix_take[r]=accept_event[r] && agreement[76:75]==PREFIX_END && prefix_present[r];
        always_ff @(posedge rank_clk[r] or negedge rank_live[r]) begin
            if(!rank_live[r]) holding<=0;
            else if(holding && accept_event[r] && consumer_ready[r]) holding<=0;
            else if(!holding && eligible && !protocol_fault) holding<=1;
        end
        always_ff @(posedge rank_clk[r]) begin
            if(rank_live[r] && !holding && eligible && !protocol_fault) held<=actual;
        end
        always_ff @(posedge rank_clk[r] or negedge rank_live[r]) begin
            if(!rank_live[r]) begin
                execute_sync<=0;req_sync<=0;ack_q<=0;executing<=0;is_prefix<=0;position<=0;bound_generation<=0;protocol_fault<=0;
            end else begin
                req_sync<={req_sync[0],request};
                execute_sync<={execute_sync[0],state==EXECUTE};
                if(!req_sync[1]) ack_q<=0;
                if(local_bind[r]) begin ack_q<=1;bound_generation<=generation;position<=0;end
                if(local_start[r]) begin ack_q<=1;executing<=1;is_prefix<=active_prefix;end
                if(local_prefix_take[r] || local_token_take[r]) begin executing<=0;position<=position+1'b1;end
                if(wrong_event || wrong_context || lost_offer) protocol_fault<=1;
            end
        end
    end
    always_ff @(posedge clk or negedge session_reset_n) begin
        if(!session_reset_n) begin
            request<=0;state<=UNBOUND;ack_meta<=0;ack_sync<=0;failed<=0;done_q<=0;
            command_is_start<=0;generation<=0;peer_key<=0;record_keys<=0;active_token<=0;active_prefix<=0;winner<=0;
        end else begin
            ack_meta<=acks;ack_sync<=ack_meta;done_q<=0;
            if(refused) failed<=1;
            if(serving) case(state)
                UNBOUND: if(bind_valid) begin
                    generation<=bind_generation;peer_key<=bind_peer_key;record_keys<=bind_record_keys;
                    command_is_start<=0;request<=1;state<=SEND;
                end
                READY: if(start) begin
                    active_token<=token;active_prefix<=prefix_only;command_is_start<=1;request<=1;state<=SEND;
                end
                SEND: if(&ack_sync) begin request<=0;state<=RETURN_ACK;end
                RETURN_ACK: if(ack_sync==0) state<=command_is_start ? EXECUTE : READY;
                EXECUTE: if(delivered) begin
                    if(agreement[76:75]==TOKEN_END) begin
                        if(active_prefix || agreement[17:0]>=18'd151936) failed<=1;
                        else begin winner<=agreement[17:0];state<=RESULT;end
                    end else if(agreement[76:75]==PREFIX_END) begin
                        if(!active_prefix) failed<=1;else state<=PREFIX;
                    end
                end
                RESULT: if(result_ready) begin done_q<=1;state<=READY;end
                PREFIX: if(prefix_ready) state<=READY;
                default: failed<=1;
            endcase
        end
    end
endmodule
