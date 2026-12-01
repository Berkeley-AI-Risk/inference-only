// One rank of Qwen layer attention. Raw model and mutable record buses are
// independent. The session binds the physical rank before any residual enters.
module residual_attention_rank import qwen_card_shape::*; #(
    parameter EXP_ROM_FILE="softmax-exp2.hex",
    parameter int unsigned BUFFERED_ROWS=64,parameter bit SHARED_MATRIX=0,TOKEN_HEAD=0,WITH_EMBEDDING=0,SAMPLED_HEAD=0,TWO_TAPES=0,parameter int EARLY_ROOT=0
)(
    input logic clk,rst_n,clear,permit,
    input logic bind_tape,job_tape,input logic [1:0] clear_tapes,output logic result_tape,
    input logic embedding_start,input logic [17:0] embedding_token,input logic [15:0] embedding_generation,
    output logic embedding_valid,input logic embedding_ready,output logic [127:0] embedding_word,
    output logic winner_valid,input logic winner_ready,output logic [17:0] winner_token,output logic [15:0] winner_score,
    input logic matrix_start,input logic [2:0] matrix_op,output logic matrix_ready,
    input logic matrix_in_valid,output logic matrix_in_ready,input logic [127:0] matrix_input,
    output logic matrix_valid,input logic matrix_take,output logic [17:0] matrix_row,
    output logic [127:0] matrix_word,output logic matrix_last,matrix_done,
    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,
    // k2: bind_generation stays for the coefficient generations; the K/V record key is made in the attention unit.
    input logic [31:0] bind_generation,input logic [255:0] kv_entropy_seed_emulation,
    input logic start,output logic start_ready,input logic [5:0] layer,input logic [14:0] position,
    input logic activation_valid,output logic activation_ready,input logic [127:0] activation,
    input logic [CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [CARD_BANKS-1:0] payload_request,raw_ready,
    output logic [CARD_BANKS*32-1:0] payload_page,input logic [CARD_BANKS*2048-1:0] raw_data,
    input logic [CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [CARD_BANKS*512-1:0] meta_data,
    output logic [CARD_BANKS-1:0] meta_req,meta_ready,output logic [CARD_BANKS*32-1:0] meta_block,
    input logic record_idle,output logic cmd_valid,input logic cmd_ready,output logic cmd_write,
    output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,output logic write_valid,input logic write_ready,
    output logic [255:0] write_data,output logic write_last,input logic ack_valid,ack_error,output logic ack_ready,
    input logic read_valid,read_last,read_error,input logic [255:0] read_data,output logic read_ready,
    output logic abort_memory,output logic result_valid,input logic result_ready,output logic [QUERY_HEADS*2048-1:0] result,
    output logic fault
);
    typedef enum logic [2:0] {UNBOUND,IDLE,PREPARE,DISPATCH,ATTEND,FAILED,DRAIN} state_t;
    state_t state;
    localparam int SLOTS=TWO_TAPES ? 2 : 1;
    logic [SLOTS-1:0] bound;
    logic [RANK_BITS-1:0] ranks[SLOTS];
    logic [2:0] head;
    logic [15:0] coefficient_generations[SLOTS];
    logic active_tape,attention_tape;
    wire idle=state==UNBOUND || state==IDLE;
    wire selected=TWO_TAPES && (idle ? job_tape : active_tape);
    wire binding_tape=TWO_TAPES && bind_tape;
    wire [1:0] drop=TWO_TAPES ? clear_tapes : 2'b00;
    wire cancel=drop[selected];
    wire [RANK_BITS-1:0] owner=ranks[selected];
    wire [15:0] coefficient_generation=coefficient_generations[selected];
    logic [5:0] layer_q,pair_index;
    logic [14:0] position_q;
    logic [8:0] collected;
    logic [15:0] low_word,high_word;
    logic projection_ready,input_ready,pair_valid,projection_done,projection_fault;
    logic session_ready,attention_ready,attention_valid,attention_fault,attention_abort;
    logic [QUERY_HEADS*2048-1:0] attention_result,query_heads;
    logic [CARD_BANKS-1:0] fetch,fetch_take,root_fetch,root_take;
    logic [CARD_BANKS*32-1:0] page,root;
    logic command,is_write,data_valid,last,ack,read_take;
    logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] address;
    logic [255:0] data;
    wire live=rst_n && !clear && permit;
    wire flush=clear || state==FAILED;
    wire bind_window=state==UNBOUND || (TWO_TAPES && state==IDLE);
    wire malformed=state==PREPARE && ((pair_valid && (collected>=9'(PAIR_COUNT) || {head,pair_index}!=collected)) ||
                                      (projection_done && collected!=9'(PAIR_COUNT)));
    wire inconsistent_bind=bind_window && bind_valid && record_idle && (&memory_idle) &&
                           (&meta_idle) && ((|raw_valid) || (|meta_valid));
    wire wrong_owner=state==ATTEND && attention_valid && attention_tape!=selected;
    assign fault=live && (state==FAILED || (!cancel && (projection_fault || malformed || wrong_owner)) || attention_fault || inconsistent_bind);
    wire draining=state==DRAIN;
    wire drained=record_idle && (&memory_idle) && (&meta_idle) && !(|raw_valid) && !(|meta_valid) && !read_valid && !ack_valid;
    wire enable=live && !fault && !cancel && !draining;

    assign bind_ready=live && !fault && bind_window && session_ready && (&memory_idle) && (&meta_idle);
    assign start_ready=enable && state==IDLE && bound[selected] && projection_ready && attention_ready &&
                       (!TWO_TAPES || (!bind_valid && (&memory_idle) && (&meta_idle) && !(|raw_valid) && !(|meta_valid)));
    wire start_projection=start && start_ready;
    assign activation_ready=enable && state==PREPARE && input_ready;
    logic engine_matrix_ready,matrix_input_ready,matrix_output,matrix_end,engine_done;
    logic [17:0] engine_row;
    logic [127:0] engine_word;
    wire matrix_window=SHARED_MATRIX && state==IDLE && bound[selected] && !cancel;
    assign matrix_ready=matrix_window && enable && engine_matrix_ready;
    assign matrix_in_ready=matrix_window && enable && matrix_input_ready;
    assign matrix_valid=matrix_window && enable && matrix_output;
    assign matrix_row=matrix_valid ? engine_row : '0;
    assign matrix_word=matrix_valid ? engine_word : '0;
    assign matrix_last=matrix_valid && matrix_end;
    assign matrix_done=matrix_window && enable && engine_done;
    prepared_qkv_rank #(.EARLY_ROOT(EARLY_ROOT),.SHARED_MATRIX(SHARED_MATRIX),.TOKEN_HEAD(TOKEN_HEAD),.WITH_EMBEDDING(WITH_EMBEDDING),.SAMPLED_HEAD(SAMPLED_HEAD)) prepare(
        .embedding_start,.embedding_token,.embedding_generation,.embedding_valid,.embedding_ready,.embedding_word,
        .winner_valid,.winner_ready,.winner_token,.winner_score,
        .matrix_start(matrix_window && matrix_start),.matrix_ready(engine_matrix_ready),.matrix_op,.matrix_layer(TOKEN_HEAD && matrix_op==7 ? 6'd0 : layer_q),
        .matrix_in_valid(matrix_in_valid && matrix_window),.matrix_in_ready(matrix_input_ready),.matrix_input,
        .matrix_valid(matrix_output),.matrix_take(matrix_take && matrix_window),.matrix_row(engine_row),
        .matrix_word(engine_word),.matrix_last(matrix_end),.matrix_done(engine_done),.clk,.rst_n,.clear(flush || cancel || draining || state==UNBOUND),.permit,.start(start_projection),
        .start_ready(projection_ready),.rank(owner),.layer,.position({1'b0,position}),.generation(coefficient_generation),
        .activation_valid(activation_valid && state==PREPARE),.activation_ready(input_ready),.activation,
        .memory_idle,.payload_slot,.raw_valid,.raw_last,.payload_request(fetch),.raw_ready(fetch_take),
        .payload_page(page),.raw_data,.meta_accept,.meta_valid,.meta_last,.meta_idle,.meta_data,
        .meta_req(root_fetch),.meta_ready(root_take),.meta_block(root),.out_valid(pair_valid),
        .out_ready(state==PREPARE),.out_head(head),.out_pair(pair_index),.out_low(low_word),.out_high(high_word),
        .done(projection_done),.fault(projection_fault));

    // A job may see these registers only after all PAIR_COUNT ordered pairs and the
    // producer's completion. CLEAR drops ownership without resetting data RAM.
    // Heads 0..QUERY_HEADS-1 are the queries, then the new Key and the new Value.
    logic [2047:0] heads[QUERY_HEADS+2];
    for(genvar h=0;h<QUERY_HEADS;h++) begin:query_bus
        assign query_heads[2048*h+:2048]=heads[h];
    end
    for(genvar h=0;h<QUERY_HEADS+2;h++) begin:head_store
        always_ff @(posedge clk) if(!live) heads[h]<='0; // zeroize (DESIGN.md Z30)
        else if(enable && state==PREPARE && pair_valid && head==3'(h)) begin
            heads[h][16*pair_index+:16]<=low_word;
            heads[h][1024+16*pair_index+:16]<=high_word;
        end
    end
    rank_authenticated_attention #(.EXP_ROM_FILE(EXP_ROM_FILE),.BUFFERED_ROWS(BUFFERED_ROWS),.TWO_TAPES(TWO_TAPES)) attention(
        .clk,.rst_n,.clear(flush),.permit,.memory_idle(record_idle),
        .bind_tape(binding_tape),.job_tape(selected),.clear_tapes(drop),.result_tape(attention_tape),
        .bind_valid(bind_valid && bind_window && (&memory_idle) && (&meta_idle) && !inconsistent_bind),
        .bind_ready(session_ready),.bind_rank,.kv_entropy_seed_emulation,
        .job_valid(state==DISPATCH && !projection_fault),.job_ready(attention_ready),.layer(layer_q),.position(position_q),
        .queries(query_heads),.new_key(heads[QUERY_HEADS]),.new_value(heads[QUERY_HEADS+1]),
        .cmd_valid(command),.cmd_ready,.cmd_write(is_write),.cmd_address(address),.write_valid(data_valid),
        .write_ready,.write_data(data),.write_last(last),.ack_valid(ack_valid && !draining),.ack_error,.ack_ready(ack),
        .read_valid(read_valid && !draining),.read_last,.read_error,.read_data,.read_ready(read_take),.abort_memory(attention_abort),
        .result_valid(attention_valid),.result_ready(result_ready && state==ATTEND && !projection_fault),
        .result(attention_result),.fault(attention_fault));
    assign payload_request=enable ? fetch : '0;
    assign payload_page=enable ? page : '0;
    assign raw_ready=enable ? fetch_take : '0;
    assign meta_req=enable ? root_fetch : '0;
    assign meta_block=enable ? root : '0;
    assign meta_ready=enable ? root_take : '0;
    assign cmd_valid=enable && command;
    assign cmd_write=cmd_valid && is_write;
    assign cmd_address=cmd_valid ? address : '0;
    assign write_valid=enable && data_valid;
    assign write_data=write_valid ? data : '0;
    assign write_last=write_valid && last;
    assign ack_ready=enable && ack;
    assign read_ready=enable && read_take;
    assign abort_memory=!enable || attention_abort;
    assign result_valid=enable && state==ATTEND && attention_valid;
    assign result=result_valid ? attention_result : '0;
    assign result_tape=result_valid && attention_tape;

    for(genvar s=0;s<SLOTS;s++) begin: contexts
        always_ff @(posedge clk) begin
            if(!live || state==FAILED || drop[s]) bound[s]<=0;
            else if(bind_valid && bind_ready && binding_tape==1'(s)) begin
                bound[s]<=1;ranks[s]<=bind_rank;coefficient_generations[s]<=bind_generation[15:0];
            end
        end
    end

    always_ff @(posedge clk) begin
        if(!live) state<=UNBOUND;
        else if(fault) state<=FAILED;
        else if(!idle && cancel) state<=DRAIN;
        else case(state)
            UNBOUND: if(bind_valid && bind_ready) state<=IDLE;
            IDLE: if(start_projection) begin
                active_tape<=selected;collected<=0;layer_q<=layer;position_q<=position;state<=PREPARE;
            end
            PREPARE: begin
                if(pair_valid) collected<=collected+1'b1;
                if(projection_done) state<=DISPATCH;
            end
            DISPATCH: if(attention_ready) state<=ATTEND;
            ATTEND: if(result_valid && result_ready) state<=IDLE;
            DRAIN: if(drained) state<=IDLE;
            default: ;
        endcase
    end
endmodule
