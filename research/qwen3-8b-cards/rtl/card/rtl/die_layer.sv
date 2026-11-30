// One rank of numerical scheduling. All matrix and residual words terminate
// on this die. A stage is committed once every die has authenticated its shard.
module die_layer import qwen_card_shape::*; #(parameter bit SAMPLED_HEAD=0, TWO_TAPES=0)(
    input logic clk,rst_n,clear,begin_layer,first_layer,final_layer,
    input logic [1:0] sample_temperature, input logic [63:0] sample_draw,
    input logic prefix_only, output logic prefix_valid, input logic prefix_ready,
    input logic [RANK_BITS-1:0] rank_id,input logic [5:0] layer,input logic [14:0] position,input logic tape,
    input logic [31:0] generation,input logic [1:0][255:0] link_tx_master,link_rx_master,input logic [31:0] link_sequence,
    input logic original_fire,input logic [127:0] original,
    output logic replay_valid,output logic [127:0] replay_word,
    input logic head_valid,output logic head_ready,input logic [127:0] head_word,
    output logic head_last,
    output logic matrix_start,input logic matrix_ready,output logic [2:0] matrix_op,
    output logic matrix_in_valid,input logic matrix_in_ready,output logic [127:0] matrix_input,
    input logic matrix_valid,output logic matrix_take,input logic [17:0] matrix_row,
    input logic [127:0] matrix_word,input logic matrix_last,matrix_done,
    input logic winner_valid,output logic winner_ready,input logic [17:0] winner_token,input logic [15:0] winner_score,
    output logic prepared,output logic [56:0] prepared_tag,input logic commit,input logic [56:0] commit_tag,
    output logic [1:0] tx_valid,input logic [1:0] tx_ready,output logic [1:0][255:0] tx_data,
    input logic [1:0] rx_valid,output logic [1:0] rx_ready,input logic [1:0][255:0] rx_data,
    output logic next_layer,output logic token_valid,input logic token_ready,output logic [17:0] token,
    output logic fault
);
    typedef enum logic [3:0] {IDLE,HEADS,OUTPUT_PROJECTION,WAIT_O,START_FFN,PRODUCT,DOWN,WAIT_DOWN,
                              NEXT_LAYER,VOCABULARY,PUBLISH,FAILED,PREFIX_COMPLETE} state_t;
    state_t state;
    wire live=rst_n && !clear;
    wire flush=clear || state==FAILED;
    wire heads=state==HEADS, out_proj=state==OUTPUT_PROJECTION, product=state==PRODUCT;
    wire down=state==DOWN, vocabulary=state==VOCABULARY;
    wire exchanging=heads || out_proj || product || down || vocabulary;
    wire ffn=state==START_FFN || product || down;
    logic o_issued,o_finished,down_finished,vocab_issued,exhausted;
    logic [8:0] read_index;
    logic [$clog2(Q_GROUPS)-1:0] head_index;
    logic add_error,seq_error,exchange_error,winner_error;
    logic add_ready,add_complete,ffn_ready,ffn_input_ready,product_valid,product_last;
    logic down_ready,down_valid,down_last,down_done,seq_start,seq_source,seq_take;
    logic [2:0] seq_op;
    logic [17:0] product_row,down_row,win_row;
    logic [127:0] added,product_word,down_word,seq_input,win_word,received_word;
    logic win_source,win_last,win_take,received,received_last,source_ready,retired;
    assign fault=live && (state==FAILED || add_error || seq_error || exchange_error || winner_error);
    wire allowed=live && !fault;
    wire begin_ffn=state==START_FFN && ffn_ready;
    wire ffn_input=product && !exhausted;
    wire vocab_input=vocabulary && !exhausted;
    assign prefix_valid=allowed && state==PREFIX_COMPLETE;
    assign next_layer=state==NEXT_LAYER && allowed;
    assign replay_valid=heads && !first_layer && !exhausted;
    assign replay_word=replay_valid ? added : '0;
    wire accept_operand=(replay_valid && original_fire) || (ffn_input && ffn_input_ready) ||
                        (vocab_input && matrix_in_ready);
    assign head_last=&head_index;
    assign head_ready=heads && source_ready;
    assign matrix_start=vocabulary ? !vocab_issued : heads ? !o_issued : ffn && seq_start;
    assign matrix_op=vocabulary ? 3'd7 : heads ? 3'd3 : seq_op;
    assign matrix_in_valid=vocabulary ? vocab_input : heads ? received : ffn && seq_source;
    assign matrix_input=vocabulary ? added : heads ? received_word : seq_input;
    assign matrix_take=vocabulary || (out_proj && source_ready) || (ffn && seq_take);

    ffn_sequence #(.WITH_DOWN(1)) feed_forward(.clk,.rst_n,.clear(flush),.start(begin_ffn),.start_ready(ffn_ready),
        .rank(rank_id),.layer,.activation_valid(ffn_input),.activation_ready(ffn_input_ready),.activation(added),
        .out_valid(product_valid),.out_ready(product && source_ready),.first_row(product_row),.out_word(product_word),
        .out_last(product_last),.done(),.fault(seq_error),.down_input_valid(product && received),
        .down_input_ready(down_ready),.down_input(received_word),.down_valid,.down_ready(down && source_ready),
        .down_row,.down_word,.down_last,.down_done,.gate_fire(),.up_fire(),.observed_row(),.observed_projection(),
        .silu_fire(),.observed_silu(),.projection_clear(),.projection_start(seq_start),.projection_ready(matrix_ready),
        .projection_op(seq_op),.projection_rank_id(),.projection_layer(),.source_valid(seq_source),
        .source_ready(matrix_in_ready),.source_data(seq_input),.projection_valid(ffn && matrix_valid),
        .projection_take(seq_take),.projection_row(matrix_row),.projection_word(matrix_word),
        .projection_last(matrix_last),.projection_done(ffn && matrix_done),.projection_error(1'b0));

    ffn_residual sum(.clk,.rst_n,.clear(flush),.begin_job(begin_layer || begin_ffn),
        .save((heads && original_fire) || (ffn_input && ffn_input_ready)),
        .original(heads ? original : added),.in_valid((out_proj || down) && received),
        .in_ready(add_ready),.down(received_word),.in_last(received_last),.complete(add_complete),.fault(add_error),
        .read_index(accept_operand ? read_index+9'd1 : read_index),.read_data(added));

    logic start_link,start_link_ready,end_link;
    logic [2:0] sample_stage;
    // The sampled head's slice tables (seeded_rank, seeded_wire_rank) are written for eight ranks.
    if (SAMPLED_HEAD && CARD_RANKS!=8) begin: sampled_shape
        initial $fatal(1,"the sampled head supports eight ranks only");
    end
    if (SAMPLED_HEAD) begin: sampled
        // The eight local numerical rows never leave this die's score SRAM.
        // The downstream sampler owns row order, finite-score checks and argmax.
        assign winner_ready=vocabulary;
        seeded_wire_rank selector(.clk,.rst_n,.clear(flush),.permit(1'b1),
            .start(vocabulary && matrix_start && matrix_ready),.start_ready(),.bound_rank(3'(rank_id)),
            .temperature(sample_temperature),.draw_word(sample_draw),
            .accepted(vocabulary && matrix_valid && matrix_take),.last(matrix_last),
            .completed(vocabulary && matrix_done),.first_row(matrix_row),.scores(matrix_word),
            .exchange_begin(start_link),.exchange_ready(start_link_ready),
            .exchange_stage(sample_stage),.source_valid(win_source),.source_ready(source_ready),
            .source_last(win_last),.source_row(win_row),.source_word(win_word),
            .incoming(vocabulary && received),.incoming_word(received_word),.incoming_last(received_last),
            .incoming_ready(win_take),.retired(vocabulary && retired),.retire(end_link),
            .token_valid,.token_take(token_ready),.token,.fault(winner_error));
    end else begin: greedy
        assign start_link=1;assign end_link=1;assign sample_stage=3'd4;
        winner_collective #(.RANKS(1),.BOUND_RANK(1)) winner(.clk,.rst_n,.clear(flush),.bound_rank(rank_id),
        .enable(vocabulary || state==PUBLISH),.winner_valid,.winner_ready,.winner_token,.winner_score,
        .src_valid(win_source),.src_ready(source_ready),.src_row(win_row),.src_data(win_word),.src_last(win_last),
        .dst_valid(received),.dst_ready(win_take),.dst_data(received_word),.dst_last(received_last),
        .exchange_done(vocabulary && retired),.exchange_fault(exchange_error),.token_valid,.token_ready,
        .token,.complete(),.fault(winner_error));
    end

    wire [2:0] stage_id=heads ? 3'd0 : out_proj ? 3'd1 : product ? 3'd2 : down ? 3'd3 : sample_stage;
    wire [17:0] head_row=18'(rank_id)*18'(Q_ROWS) + 18'(head_index)*8;
    die_exchange #(.SAMPLING_STAGES(SAMPLED_HEAD),.TWO_TAPES(TWO_TAPES)) link(.clk,.rst_n,.clear(flush),.enable(exchanging),.begin_valid(!vocabulary || start_link),.begin_ready(start_link_ready),
        .rank_id,.stage_id,.layer(vocabulary ? 6'd36 : layer),.generation,.position({TWO_TAPES && tape,position}),
        .tx_master(link_tx_master),.rx_master(link_rx_master),.link_sequence,.src_valid(heads ? head_valid : out_proj ? matrix_valid : product ? product_valid :
                                      down ? down_valid : win_source),
        .src_ready(source_ready),.src_row(heads ? head_row : out_proj ? matrix_row : product ? product_row :
                                      down ? down_row : win_row),
        .src_data(heads ? head_word : out_proj ? matrix_word : product ? product_word : down ? down_word : win_word),
        .src_last(heads ? head_last : out_proj ? matrix_last : product ? product_last : down ? down_last : win_last),
        .tx_valid,.tx_ready,.tx_data,.rx_valid,.rx_ready,.rx_data,.prepared,.prepared_tag,
        .commit_valid(commit),.commit_tag,.dst_valid(received),.dst_data(received_word),.dst_last(received_last),
        .dst_ready(heads ? matrix_in_ready : product ? down_ready : vocabulary ? win_take : add_ready),
        .retired,.retire(!vocabulary || end_link),.fault(exchange_error));

    always_ff @(posedge clk) begin
        if(!live) state<=IDLE;
        else if(fault) state<=FAILED;
        else begin
            if(accept_operand) begin read_index<=read_index+1'b1; if(&read_index) exhausted<=1; end
            if(heads && head_valid && head_ready) head_index<=head_index+1'b1;
            if(heads && matrix_start && matrix_ready) o_issued<=1;
            if((heads || out_proj) && matrix_done) o_finished<=1;
            if((product || down) && down_done) down_finished<=1;
            if(vocabulary && matrix_start && matrix_ready) vocab_issued<=1;
            case(state)
                IDLE,NEXT_LAYER: if(begin_layer) begin
                    state<=HEADS;head_index<=0;read_index<=0;exhausted<=0;
                    o_issued<=0;o_finished<=0;down_finished<=0;
                end
                HEADS: if(retired) state<=OUTPUT_PROJECTION;
                OUTPUT_PROJECTION: if(retired) state<=WAIT_O;
                WAIT_O: if(add_complete && o_finished) state<=START_FFN;
                START_FFN: if(begin_ffn) begin state<=PRODUCT;read_index<=0;exhausted<=0;end
                PRODUCT: if(retired) state<=DOWN;
                DOWN: if(retired) state<=WAIT_DOWN;
                WAIT_DOWN: if(add_complete && down_finished) begin
                    if (!final_layer) state<=NEXT_LAYER;
                    else if (prefix_only) state<=PREFIX_COMPLETE;
                    else state<=VOCABULARY;
                    read_index<=0;exhausted<=0;vocab_issued<=0;
                end
                PREFIX_COMPLETE: if(prefix_ready) state<=IDLE;
                VOCABULARY: if(SAMPLED_HEAD) begin
                    if(token_valid && token_ready) state<=IDLE;
                end else if(retired) state<=PUBLISH;
                PUBLISH: if(token_valid && token_ready) state<=IDLE;
                default: ;
            endcase
        end
    end
endmodule
