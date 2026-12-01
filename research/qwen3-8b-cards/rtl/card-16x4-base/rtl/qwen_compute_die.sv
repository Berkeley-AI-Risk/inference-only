// Reusable Qwen3-8B silicon die. One typed token starts the fixed 36-layer
// program. Local model and K/V buses connect to this die's own memory system.
module qwen_compute_die #(parameter EXP_ROM_FILE="softmax-exp2.hex",parameter bit SAMPLED_HEAD=0,TWO_TAPES=0,parameter int EARLY_ROOT=0)(
    input logic clk,rst_n,clear,permit,
    input logic bind_tape,job_tape,input logic [1:0] clear_tapes,output logic result_tape,
    input logic bind_valid,output logic bind_ready,input logic [2:0] bind_rank,
    input logic [31:0] bind_generation,input logic [255:0] bind_record_key,bind_peer_key,
    input logic start,output logic start_ready,input logic [17:0] token,
    input logic [1:0] sample_temperature,input logic [63:0] sample_draw,
    input logic prefix_only, output logic prefix_valid, input logic prefix_ready,
    output logic embedding_prepared,input logic embedding_commit,
    output logic prepared,output logic [56:0] prepared_tag,input logic commit,input logic [56:0] commit_tag,
    output logic [1:0] tx_valid,input logic [1:0] tx_ready,output logic [1:0][255:0] tx_data,
    input logic [1:0] rx_valid,output logic [1:0] rx_ready,input logic [1:0][255:0] rx_data,
    input logic [7:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [7:0] payload_request,raw_ready,
    output logic [255:0] payload_page,input logic [16383:0] raw_data,
    input logic [7:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [4095:0] meta_data,
    output logic [7:0] meta_req,meta_ready,output logic [255:0] meta_block,
    input logic record_idle,output logic cmd_valid,input logic cmd_ready,output logic cmd_write,
    output logic [33+TWO_TAPES:0] cmd_address,output logic write_valid,input logic write_ready,
    output logic [255:0] write_data,output logic write_last,input logic ack_valid,ack_error,output logic ack_ready,
    input logic read_valid,read_last,read_error,input logic [255:0] read_data,output logic read_ready,
    output logic abort_memory,output logic token_valid,input logic token_ready,output logic [17:0] selected_token,
    output logic fault
`ifdef FFN_TEST_PROBES
    ,output logic probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [127:0] probe_operand,
    output logic [5:0] probe_layer
`endif
);
    typedef enum logic [2:0] {UNBOUND,READY,EMBED_START,EMBED_WAIT,COMPUTE,FAILED,DRAIN} state_t;
    state_t state;
    logic [2:0] owner;
    localparam int SLOTS=TWO_TAPES ? 2 : 1;
    logic [SLOTS-1:0] bound;
    logic [31:0] generations[SLOTS];
    logic [255:0] peer_keys[SLOTS];
    logic [15:0] positions[SLOTS];
    logic active_tape;
    wire idle=state==READY || state==UNBOUND;
    wire binding=TWO_TAPES && bind_tape;
    wire selected=TWO_TAPES && (idle ? job_tape : active_tape);
    wire [1:0] drop=TWO_TAPES ? clear_tapes : 2'b00;
    wire cancel=drop[selected];
    wire cancelling_job=!idle && cancel;
    wire [31:0] generation=generations[selected];
    wire [255:0] peer_key=peer_keys[selected];
    logic [5:0] layer;
    wire [15:0] next_position=positions[selected];
    logic [17:0] saved_token;
    logic saved_prefix, prefix_offer;
    logic [1:0] saved_temperature;
    logic [63:0] saved_draw;
    logic rank_bind_ready,rank_ready,rank_error,layer_error,embed_valid,activation_ready;
    logic result_valid,head_ready,head_last,next_layer,replay_valid,raw_winner,winner_ready;
    logic matrix_start,matrix_ready,matrix_in_valid,matrix_in_ready,matrix_valid,matrix_take,matrix_last,matrix_done;
    logic [2:0] matrix_op;
    logic [17:0] matrix_row,winner_token;
    logic [15:0] winner_score;
    logic [127:0] embed_word,replay_word,matrix_input,matrix_word;
    logic [8191:0] heads;
    logic [5:0] head_word_index;
    wire live=rst_n && !clear && permit;
    wire flush=clear || !permit || state==FAILED;
    wire drained=record_idle && (&memory_idle) && (&meta_idle);
    wire fresh_bind=(state==UNBOUND || (TWO_TAPES && state==READY && !bound[binding])) && !drop[binding];
    wire wrong_bind_rank=TWO_TAPES && state==READY && bind_rank!=owner;
    wire dirty=fresh_bind && bind_valid && drained && ((|raw_valid) || (|meta_valid) || ack_valid || read_valid);
    wire bad_token=state==READY && start && bound[selected] && !cancel && (token>=151936 || next_position>=32768);
    wire bad_embedding_commit=embedding_commit && !(state==EMBED_WAIT && embed_valid && rank_ready);
    // A ready signal used to form an atomic eight-die bind must be an offer
    // independent of the bind pulse. The rank independently rejects a stale
    // generation on the pulse and every such refusal fences the group.
    wire cannot_bind=fresh_bind && bind_valid && drained && (!rank_bind_ready || wrong_bind_rank);
    assign fault=live && (state==FAILED || dirty || cannot_bind || bad_token ||
                          (!cancelling_job && state!=DRAIN && (rank_error || layer_error || bad_embedding_commit)));
    wire allowed=live && !fault && !cancelling_job && state!=DRAIN;
    assign bind_ready=live && fresh_bind && drained && !wrong_bind_rank;
    // The outer assembly suppresses ready and all visible traffic on any peer refusal.
    assign start_ready=live && state==READY && rank_ready && bound[selected] && !cancel && (!TWO_TAPES || !bind_valid);
    assign embedding_prepared=live && !cancel && state==EMBED_WAIT && embed_valid && rank_ready;
    wire begin_first=embedding_commit && embedding_prepared;
    wire begin_next=state==COMPUTE && next_layer && rank_ready;
    wire begin_layer=begin_first || begin_next;
    wire [5:0] launch_layer=begin_next ? layer+6'd1 : layer;
    wire local_offer=state==COMPUTE && (layer==0 ? embed_valid : replay_valid);
    wire [127:0] operand=layer==0 ? embed_word : replay_word;
    wire accepted=local_offer && activation_ready;
    wire head_accept=result_valid && head_ready;
    logic token_offer;
    logic [17:0] choice;
    assign prefix_valid=allowed && prefix_offer;
    assign token_valid=allowed && token_offer;
    assign result_tape=(token_valid || prefix_valid) && active_tape && TWO_TAPES;
    assign selected_token=token_valid ? choice : '0;
    logic [7:0] fetch,raw_take,root_fetch,root_take;
    logic [255:0] page,block,payload;
    logic command,is_write,offer_data,last,ack,read_take,rank_abort;
    logic [33+TWO_TAPES:0] address;
    logic [1:0] send,take;
    logic [1:0][255:0] message;
    assign payload_request=allowed ? fetch : '0;
    assign raw_ready=allowed ? raw_take : '0;
    assign payload_page=allowed ? page : '0;
    assign meta_req=allowed ? root_fetch : '0;
    assign meta_ready=allowed ? root_take : '0;
    assign meta_block=allowed ? block : '0;
    assign cmd_valid=allowed && command;
    assign cmd_write=allowed && is_write;
    assign cmd_address=allowed ? address : '0;
    assign write_valid=allowed && offer_data;
    assign write_last=allowed && last;
    assign write_data=allowed ? payload : '0;
    assign ack_ready=allowed && ack;
    assign read_ready=allowed && read_take;
    assign abort_memory=!allowed || rank_abort;
    assign tx_valid=allowed ? send : '0;
    assign tx_data=allowed ? message : '0;
    assign rx_ready=allowed ? take : '0;
    residual_attention_rank #(.EARLY_ROOT(EARLY_ROOT),.EXP_ROM_FILE(EXP_ROM_FILE),.SHARED_MATRIX(1),.TOKEN_HEAD(1),.WITH_EMBEDDING(1),.SAMPLED_HEAD(SAMPLED_HEAD),.TWO_TAPES(TWO_TAPES)) arithmetic(
        .bind_tape(binding),.job_tape(selected),.clear_tapes(drop),.result_tape(),
        .clk,.rst_n,.clear(flush),.permit,.embedding_start(state==EMBED_START),
        .embedding_token(saved_token),.embedding_generation(generation[15:0]),
        .embedding_valid(embed_valid),.embedding_ready(state==COMPUTE && layer==0 && activation_ready),
        .embedding_word(embed_word),.winner_valid(raw_winner),.winner_ready,.winner_token,.winner_score,
        .matrix_start,.matrix_op,.matrix_ready,.matrix_in_valid,.matrix_in_ready,.matrix_input,
        .matrix_valid,.matrix_take,.matrix_row,.matrix_word,.matrix_last,.matrix_done,
        .bind_valid(bind_valid && bind_ready && !dirty),.bind_ready(rank_bind_ready),
        .bind_rank,.bind_generation,.bind_key(bind_record_key),.start(begin_layer),.start_ready(rank_ready),
        .layer(launch_layer),.position(next_position[14:0]),.activation_valid(local_offer),.activation_ready,.activation(operand),
        .memory_idle,.payload_slot,.raw_valid(state==DRAIN ? 8'b0 : raw_valid),.raw_last,.payload_request(fetch),.raw_ready(raw_take),.payload_page(page),.raw_data,
        .meta_accept,.meta_valid(state==DRAIN ? 8'b0 : meta_valid),.meta_last,.meta_idle,.meta_data,.meta_req(root_fetch),.meta_ready(root_take),.meta_block(block),
        .record_idle,.cmd_valid(command),.cmd_ready,.cmd_write(is_write),.cmd_address(address),.write_valid(offer_data),
        .write_ready,.write_data(payload),.write_last(last),
        .ack_valid(ack_valid && state!=DRAIN),.ack_error,.ack_ready(ack),.read_valid(read_valid && state!=DRAIN),.read_last,.read_error,.read_data,.read_ready(read_take),.abort_memory(rank_abort),
        .result_valid,.result_ready(head_accept && head_last),.result(heads),.fault(rank_error));

    die_layer #(.SAMPLED_HEAD(SAMPLED_HEAD),.TWO_TAPES(TWO_TAPES)) control(.tape(selected),.sample_temperature(saved_temperature),.sample_draw(saved_draw),.clk,.rst_n,.clear(flush || cancelling_job || state==DRAIN),.begin_layer,.first_layer(layer==0),.final_layer(layer==35),
        .prefix_only(saved_prefix),.prefix_valid(prefix_offer),.prefix_ready,
        .rank_id(owner),.layer,.position(next_position[14:0]),.generation,.peer_key,
        .original_fire(accepted),.original(operand),.replay_valid,.replay_word,.head_valid(result_valid),
        .head_word(heads[128*head_word_index+:128]),.head_ready,.head_last,
        .matrix_start,.matrix_ready,.matrix_op,.matrix_in_valid,.matrix_in_ready,.matrix_input,
        .matrix_valid,.matrix_take,.matrix_row,.matrix_word,.matrix_last,.matrix_done,
        .winner_valid(raw_winner),.winner_ready,.winner_token,.winner_score,
        .prepared,.prepared_tag,.commit,.commit_tag,.tx_valid(send),.tx_ready,.tx_data(message),.rx_valid,.rx_ready(take),.rx_data,
        .next_layer,.token_valid(token_offer),.token_ready,.token(choice),.fault(layer_error));
`ifdef FFN_TEST_PROBES
    assign probe_vocabulary_start=allowed && matrix_start && matrix_ready && matrix_op==3'd7;
    assign probe_embedding_fire=allowed && accepted && layer==0;
    assign probe_local_fire=allowed && accepted && layer!=0;
    assign probe_operand=operand;
    assign probe_layer=layer;
`endif
    for(genvar s=0;s<SLOTS;s++) begin: sessions
        always_ff @(posedge clk) begin
            if(!live || state==FAILED || fault || drop[s]) begin
                bound[s]<=0;peer_keys[s]<='0;
            end else if(bind_valid && bind_ready && binding==1'(s)) begin
                bound[s]<=1;generations[s]<=bind_generation;peer_keys[s]<=bind_peer_key;positions[s]<=0;
            end else if(state==COMPUTE && selected==1'(s) &&
                        ((token_valid && token_ready) || (prefix_valid && prefix_ready)))
                positions[s]<=next_position+1'b1;
        end
    end
    always_ff @(posedge clk) begin
        if(!live) state<=UNBOUND;
        else if(fault) state<=FAILED;
        else if(cancelling_job) state<=DRAIN;
        else begin
            if(begin_layer) head_word_index<=0;
            else if(head_accept) head_word_index<=head_word_index+1'b1;
            case(state)
                UNBOUND: if(bind_ready && bind_valid) begin
                    owner<=bind_rank;state<=READY;
                end
                READY: if(start && start_ready) begin active_tape<=selected;saved_token<=token;saved_prefix<=prefix_only;
                    saved_temperature<=sample_temperature;saved_draw<=sample_draw;layer<=0;state<=EMBED_START;end
                EMBED_START: state<=EMBED_WAIT;
                EMBED_WAIT: if(begin_first) state<=COMPUTE;
                COMPUTE: begin
                    if(begin_next) layer<=launch_layer;
                    if((token_valid && token_ready) || (prefix_valid && prefix_ready)) state<=READY;
                end
                DRAIN: if(drained && !(|raw_valid) && !(|meta_valid) && !ack_valid && !read_valid) state<=READY;
                default: ;
            endcase
        end
    end
endmodule
