// Logical eight-die assembly with a single public token port. The model,
// K/V and neighbor interfaces are routed to the corresponding die by index.
module qwen_compute_group #(parameter bit TWO_TAPES=0)(
    input logic clk,rst_n,clear,permit,links_idle,
    input logic bind_tape,job_tape,input logic [1:0] clear_tapes,output logic result_tape,
    input logic bind_valid,output logic bind_ready,input logic [31:0] bind_generation,
    input logic [2047:0] bind_record_keys,input logic [255:0] bind_peer_key,
    input logic start,output logic start_ready,input logic [17:0] token,
    input logic prefix_only, output logic prefix_valid, input logic prefix_ready,
    input logic [63:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [63:0] payload_request,raw_ready,
    output logic [2047:0] payload_page,input logic [131071:0] raw_data,
    input logic [63:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [32767:0] meta_data,
    output logic [63:0] meta_req,meta_ready,output logic [2047:0] meta_block,
    input logic [7:0] record_idle,output logic [7:0] cmd_valid,input logic [7:0] cmd_ready,output logic [7:0] cmd_write,
    output logic [8*(34+TWO_TAPES)-1:0] cmd_address,output logic [7:0] write_valid,input logic [7:0] write_ready,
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
    typedef enum logic [2:0] {UNBOUND,READY,RUN,PUBLISH,FAILED,DRAIN} state_t;
    state_t state;
    logic [17:0] saved_result;
    logic done_q, saved_prefix, active_tape;
    logic [7:0] result_owners;
    wire negotiating=state==UNBOUND || state==READY;
    wire selected=TWO_TAPES && (negotiating ? job_tape : active_tape);
    wire [1:0] drop=TWO_TAPES ? clear_tapes : 2'b00;
    wire cancel=(state==RUN || state==PUBLISH) && drop[selected];
    wire fresh_bind=state==UNBOUND || (TWO_TAPES && state==READY);
    logic [7:0] prefix_present;
    logic [7:0] ready_bind,ready_start,embeddings,prepared,bad_tag,errors,token_present,bad_choice,aborts;
    logic [7:0][56:0] tags;
    logic [7:0][17:0] choices;
    wire live=rst_n && permit && !clear;
    wire drained=links_idle && (&memory_idle) && (&meta_idle) && (&record_idle);
    wire bind_attempt=live && fresh_bind && bind_valid && drained;
    wire dirty=bind_attempt && ((|raw_valid) || (|meta_valid) || (|ack_valid) || (|read_valid));
    wire all_prepared=&prepared;
    wire commit=state==RUN && !cancel && all_prepared && !(|bad_tag);
    wire wrong_kind=state==RUN && (saved_prefix ? (|token_present) : (|prefix_present));
    wire wrong_tape=|( (prefix_present | token_present) & (result_owners ^ {8{selected}}) );
    assign fault=live && (state==FAILED || dirty || (!cancel && state!=DRAIN &&
                         (wrong_kind || wrong_tape || (|errors) || (all_prepared && (|bad_tag)) ||
                          ((&token_present) && (|bad_choice)))));
    wire allowed=live && !fault && !cancel && state!=DRAIN;
    wire consensus=allowed && state==RUN && !saved_prefix && (&token_present) && !(|bad_choice);
    assign bind_ready=allowed && fresh_bind && drained && (&ready_bind);
    wire bind_pulse=bind_attempt && !dirty && (&ready_bind);
    wire start_pulse=live && state==READY && (&ready_start) && links_idle && (!TWO_TAPES || !bind_valid) && start;
    assign start_ready=allowed && state==READY && (&ready_start) && links_idle && (!TWO_TAPES || !bind_valid);
    assign prefix_valid=allowed && state==RUN && saved_prefix && (&prefix_present);
    wire retire_prefix=prefix_valid && prefix_ready;
    assign done=allowed && done_q;
    assign result_valid=allowed && state==PUBLISH;
    assign result_tape=(prefix_valid || result_valid) && selected;
    assign result_token=result_valid ? saved_result : '0;
    assign abort_memory=!allowed || (|aborts);
`ifdef FFN_TEST_PROBES
    assign probe_vote_fire=allowed && consensus;
    assign probe_votes=choices;
`endif

    for(genvar r=0;r<8;r++) begin: dies
        logic [1:0] send,take;
        logic [1:0][255:0] message;
        logic [7:0] fetch,raw_take,root_fetch,root_take;
        logic [255:0] page,block,data;
        logic command,is_write,offer_data,last,ack,read_take;
        logic [33+TWO_TAPES:0] address;
        assign bad_tag[r]=tags[r]!=tags[0];
        assign bad_choice[r]=choices[r]!=choices[0];
        qwen_compute_die #(.TWO_TAPES(TWO_TAPES)) die(.bind_tape,.job_tape(selected),.clear_tapes(drop),.result_tape(result_owners[r]),.sample_temperature(2'd0),.sample_draw(64'd0),.clk,.rst_n,.clear(clear || state==FAILED),.permit,.bind_valid(bind_pulse),
            .bind_ready(ready_bind[r]),.bind_rank(3'(r)),.bind_generation,.bind_record_key(bind_record_keys[256*r+:256]),
            .bind_peer_key,.start(start_pulse),.start_ready(ready_start[r]),.token,
            .prefix_only,.prefix_valid(prefix_present[r]),.prefix_ready(retire_prefix),
            .embedding_prepared(embeddings[r]),.embedding_commit(state==RUN && !cancel && (&embeddings)),
            .prepared(prepared[r]),.prepared_tag(tags[r]),.commit,.commit_tag(tags[0]),
            .tx_valid(send),.tx_ready(tx_ready[2*r+:2]),.tx_data(message),.rx_valid(rx_valid[2*r+:2]),
            .rx_ready(take),.rx_data(rx_data[512*r+:512]),
            .memory_idle(memory_idle[8*r+:8]),.payload_slot(payload_slot[8*r+:8]),.raw_valid(raw_valid[8*r+:8]),
            .raw_last(raw_last[8*r+:8]),.payload_request(fetch),.raw_ready(raw_take),.payload_page(page),.raw_data(raw_data[16384*r+:16384]),
            .meta_accept(meta_accept[8*r+:8]),.meta_valid(meta_valid[8*r+:8]),.meta_last(meta_last[8*r+:8]),.meta_idle(meta_idle[8*r+:8]),
            .meta_data(meta_data[4096*r+:4096]),.meta_req(root_fetch),.meta_ready(root_take),.meta_block(block),
            .record_idle(record_idle[r]),.cmd_valid(command),.cmd_ready(cmd_ready[r]),.cmd_write(is_write),.cmd_address(address),
            .write_valid(offer_data),.write_ready(write_ready[r]),.write_data(data),.write_last(last),
            .ack_valid(ack_valid[r]),.ack_error(ack_error[r]),.ack_ready(ack),.read_valid(read_valid[r]),.read_last(read_last[r]),
            .read_error(read_error[r]),.read_data(read_data[256*r+:256]),.read_ready(read_take),.abort_memory(aborts[r]),
            .token_valid(token_present[r]),.token_ready(consensus),.selected_token(choices[r]),.fault(errors[r])
`ifdef FFN_TEST_PROBES
            ,.probe_vocabulary_start(probe_vocabulary_start[r]),.probe_embedding_fire(probe_embedding_fire[r]),.probe_local_fire(probe_local_fire[r]),
            .probe_operand(probe_operand[r]),.probe_layer(probe_layer[r])
`endif
        );
        assign tx_valid[2*r+:2]=allowed ? send : '0;
        assign tx_data[512*r+:512]=allowed ? message : '0;
        assign rx_ready[2*r+:2]=allowed ? take : '0;
        assign payload_request[8*r+:8]=allowed ? fetch : '0;
        assign payload_page[256*r+:256]=allowed ? page : '0;
        assign raw_ready[8*r+:8]=allowed ? raw_take : '0;
        assign meta_req[8*r+:8]=allowed ? root_fetch : '0;
        assign meta_block[256*r+:256]=allowed ? block : '0;
        assign meta_ready[8*r+:8]=allowed ? root_take : '0;
        assign cmd_valid[r]=allowed && command;
        assign cmd_write[r]=allowed && is_write;
        assign cmd_address[(34+TWO_TAPES)*r+:34+TWO_TAPES]=allowed ? address : '0;
        assign write_valid[r]=allowed && offer_data;
        assign write_data[256*r+:256]=allowed ? data : '0;
        assign write_last[r]=allowed && last;
        assign ack_ready[r]=allowed && ack;
        assign read_ready[r]=allowed && read_take;
    end
    always_ff @(posedge clk) begin
        done_q<=0;
        if(!live) state<=UNBOUND;
        else if(fault) state<=FAILED;
        else if(cancel) state<=DRAIN;
        else case(state)
            UNBOUND: if(bind_pulse) state<=READY;
            READY: if(start_pulse) begin active_tape<=selected;saved_prefix<=prefix_only; state<=RUN; end
            RUN: if(retire_prefix) state<=READY;
                 else if(consensus) begin saved_result<=choices[0];state<=PUBLISH;end
            PUBLISH: if(result_ready) begin state<=READY;done_q<=1;end
            DRAIN: if(drained && !(|rx_valid) && !(|raw_valid) && !(|meta_valid) && !(|ack_valid) && !(|read_valid)) state<=READY;
            default: ;
        endcase
    end
endmodule
