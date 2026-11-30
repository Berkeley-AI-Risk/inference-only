// All seven layer matrices and the vocabulary head share one quantizer, one
// normalizer and the same eight qualified model banks on this physical die.
// The private controller sends 0 for the atomic Q/K/V sequence or 3..7 for
// O, Gate, Up, Down and the head. No direct Key or Value job is accepted.
module layer_projection_rank import qwen_card_shape::*; #(parameter bit WITH_DIRECT=1, WITH_HEAD_LINE=0, NORMALIZE_HEAD=0,LOCAL_HEAD_ONLY=0,WITH_EMBEDDING=0,CAPTURE_WINNER=1,parameter int EARLY_ROOT=0)(
    input logic clk,rst_n,clear,permit,start, output logic start_ready,
    input logic embedding_start,input logic [17:0] embedding_token,input logic [15:0] embedding_generation,
    output logic embedding_valid,input logic embedding_ready,output logic [127:0] embedding_word,
    input logic head_request, input logic [33:0] head_address, input logic [15:0] head_generation,
    output logic head_request_ready,head_valid, input logic head_ready,
    output logic [33:0] head_return_address, output logic [15:0] head_return_generation,
    output logic [2047:0] head_data,
    input logic [2:0] command, input logic [RANK_BITS-1:0] rank, input logic [5:0] layer,
    input logic activation_valid, output logic activation_ready, input logic [127:0] activation,
    input logic [CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last, output logic [CARD_BANKS-1:0] payload_request,raw_ready,
    output logic [CARD_BANKS*32-1:0] payload_page, input logic [CARD_BANKS*2048-1:0] raw_data,
    input logic [CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle, input logic [CARD_BANKS*512-1:0] meta_data,
    output logic [CARD_BANKS-1:0] meta_req,meta_ready, output logic [CARD_BANKS*32-1:0] meta_block,
    output logic out_valid, input logic out_ready, output logic [2:0] out_kind,
    output logic [17:0] first_row, output logic [127:0] out_word, output logic out_last,done,fault,
    output logic winner_valid, input logic winner_ready, output logic [17:0] winner_token, output logic [15:0] winner_score
`ifdef FFN_TEST_PROBES
    ,output logic [CARD_BANKS-1:0] code_fire,verified_beat,mac_group,output logic norm_fire,output logic [127:0] observed_norm,
    output logic [6:0] collected
`endif
);
    typedef enum logic [2:0] {IDLE, ISSUE, PROJECT, PUBLISH, FAILED} state_t;
    state_t state;
    wire live=rst_n && !clear && permit;
    logic [RANK_BITS-1:0] owner;
    logic [2:0] command_q;
    wire direct=WITH_DIRECT && command_q!=0;
    logic [5:0] layer_q;
    logic [1:0] phase;
    localparam int SCRATCH_AW=$clog2(QKV_GROUPS);
    logic [6:0] written,read_index,output_index;
    logic [6:0] stage_count;
    logic held,completed;
    assign done=live && completed;
    // Phase 0 is this rank's Query shard. Phases 1 and 2 are the whole Key and Value head owner>>KV_SHIFT.
    wire [6:0] groups=(phase==0 ? 7'(Q_GROUPS) : 7'd16);
    wire [11:0] shard_base=phase==0 ? 12'(owner)*12'(Q_ROWS) : 12'(owner>>KV_SHIFT)*12'd128;
    logic ready,rank_valid,rank_last,rank_done,rank_fault,input_ready;
    logic [17:0] row;
    logic [127:0] word,read_data;
    wire bad_row=rank_valid && (stage_count>=groups || row!=18'(shard_base)+18'(stage_count)*8 ||
                                rank_last!=(stage_count==groups-1'b1));
    logic winner_fault,embedding_fault;
    assign fault=live && (state==FAILED || rank_fault || winner_fault || embedding_fault ||
        (state==PROJECT && !direct && (bad_row || (rank_done && stage_count!=groups))));
    logic line_ready,block_valid,reply_valid,embedding_request,embedding_reply_ready,embedding_owner;
    logic [33:0] embedding_address,reply_address;
    logic [15:0] embedding_epoch,reply_epoch;
    logic [4:0] block_index;
    logic [2047:0] block_data,reply_data;
    // The projection rank is idle while the outer scratch releases Q/K/V.
    wire line_window=WITH_HEAD_LINE && live && !fault && !winner_valid && (state==IDLE || state==PUBLISH);
    assign head_request_ready=line_window && line_ready && !embedding_request && !embedding_owner;
    assign head_valid=reply_valid && !embedding_owner;
    assign head_data=head_valid ? reply_data : '0;
    assign head_return_address=head_valid ? reply_address : '0;
    assign head_return_generation=head_valid ? reply_epoch : '0;
    wire line_intent=embedding_request || head_request;
    if(WITH_EMBEDDING) begin: trained_embedding
        token_embedding reader(.clk,.rst_n,.clear(clear || !permit || state==FAILED),
            .start(embedding_start),.start_ready(),.token(embedding_token),.generation(embedding_generation),
            .request(embedding_request),.request_ready(line_window && line_ready),.address(embedding_address),
            .request_generation(embedding_epoch),.line_valid(block_valid),.line_index(block_index),.line_data(block_data),
            .reply_valid(reply_valid && embedding_owner),.reply_ready(embedding_reply_ready),
            .return_address(reply_address),.return_generation(reply_epoch),.valid(embedding_valid),
            .ready(embedding_ready),.word(embedding_word),.fault(embedding_fault));
        always_ff @(posedge clk) begin
            if(!live || state==FAILED) embedding_owner<=0;
            else if(line_window && line_ready && embedding_request) embedding_owner<=1;
            else if(reply_valid && embedding_reply_ready) embedding_owner<=0;
        end
    end else begin
        assign {embedding_valid,embedding_word,embedding_owner,embedding_request,embedding_epoch,
                embedding_address,embedding_reply_ready,embedding_fault}='0;
    end
    assign start_ready=live && !fault && state==IDLE && ready && !winner_valid && !(WITH_HEAD_LINE && line_intent);
    wire accept_input=live && state==PROJECT && phase==0 && (!direct || command_q!=5);
    assign activation_ready=accept_input && input_ready;
    wire internal_head=LOCAL_HEAD_ONLY && NORMALIZE_HEAD && command_q==7;
    wire rank_take=live && state==PROJECT && (!direct || internal_head || out_ready);
    wire capture=!direct && rank_take && rank_valid && !fault;
    if (NORMALIZE_HEAD && WITH_DIRECT && CAPTURE_WINNER) begin: head_result
        wire routing_head=state==PROJECT && command_q==7;
        vocabulary_winner selector(.clk,.rst_n,.clear,.permit,
            .start(state==ISSUE && ready && command_q==7),
            .accepted(routing_head && !rank_fault && rank_valid && (LOCAL_HEAD_ONLY || out_ready)),
            .last(rank_last),.completed(routing_head && !rank_fault && rank_done),
            .first_row(row),.scores(word),.valid(winner_valid),.ready(winner_ready),
            .token(winner_token),.score(winner_score),.fault(winner_fault));
    end else begin
        assign {winner_valid,winner_token,winner_score,winner_fault}='0;
    end
    wire clear_rank=clear || !permit || state==FAILED;
    projection_rank #(.EARLY_ROOT(EARLY_ROOT),.QKV_FRONT(1),.WITH_HEAD_LINE(WITH_HEAD_LINE),.NORMALIZE_GATE(WITH_DIRECT),.ALLOW_GATE_REUSE(WITH_DIRECT),
                      .NORMALIZE_HEAD(NORMALIZE_HEAD && WITH_DIRECT),.WITH_EMBEDDING(WITH_EMBEDDING))
        engine(.clk,.rst_n,.clear(clear_rank),.start(state==ISSUE),
        .head_request(line_window && line_intent),.head_address(embedding_request ? embedding_address : head_address),
        .head_generation(embedding_request ? embedding_epoch : head_generation),.head_block(embedding_request),
        .block_line_valid(block_valid),.block_line_index(block_index),.block_data,
        .head_request_ready(line_ready),.head_valid(reply_valid),.head_ready(embedding_owner ? embedding_reply_ready : head_ready),
        .head_return_address(reply_address),.head_return_generation(reply_epoch),.head_data(reply_data),
        .start_ready(ready),.reuse_gate(direct ? command_q==5 : phase!=0),.rank(owner),
        .operation(direct ? command_q : {1'b0,phase}),.layer(layer_q),
        .activation_valid(activation_valid && accept_input),.activation_ready(input_ready),.activation,
        .memory_idle,.payload_slot,.raw_valid,.raw_last,.payload_request,.raw_ready,.payload_page,.raw_data,
        .meta_accept,.meta_valid,.meta_last,.meta_idle,.meta_data,.meta_req,.meta_ready,.meta_block,
        .out_valid(rank_valid),.out_ready(rank_take),.first_row(row),.out_word(word),.out_last(rank_last),
        .done(rank_done),.fault(rank_fault),.row_fire(),.observed_codes(),.observed_factor(),
`ifdef FFN_TEST_PROBES
        .code_fire,.verified_beat,.mac_group,.norm_fire,.observed_norm
`else
        .code_fire(),.verified_beat(),.mac_group(),.norm_fire(),.observed_norm()
`endif
    );
`ifdef FFN_TEST_PROBES
    assign collected=written;
`endif
    logic [127:0] scratch[0:QKV_GROUPS-1];
    wire fetch=live && state==PUBLISH && read_index<7'(QKV_GROUPS) && (!held || out_ready);
    // Zeroize (DESIGN.md Z27)
    logic zeroize_write; logic [SCRATCH_AW-1:0] zeroize_address;
    qwen_zeroize_sweep #(.DEPTH(QKV_GROUPS)) zeroize_sweep(.clk,.wipe(!live),.sweep_write(zeroize_write),.sweep_address(zeroize_address));
    always_ff @(posedge clk) begin
        if (!live) begin
            read_data<='0;
            if (zeroize_write) scratch[zeroize_address]<='0;
        end else begin
            if (capture) scratch[SCRATCH_AW'(written)]<=word;
            if (fetch) read_data<=scratch[SCRATCH_AW'(read_index)];
        end
    end
    assign out_valid=live && !fault && !internal_head && (direct ? state==PROJECT && rank_valid : state==PUBLISH && held);
    assign out_kind=!out_valid ? 0 : direct ? command_q : output_index<7'(Q_GROUPS) ? 0 : output_index<7'(Q_GROUPS+16) ? 1 : 2;
    assign first_row=!out_valid ? 0 : direct ? row : output_index<7'(Q_GROUPS) ?
                     18'(owner)*18'(Q_ROWS)+18'(output_index)*8 : 18'(owner>>KV_SHIFT)*18'd128+18'(output_index[3:0])*8;
    assign out_word=out_valid ? (direct ? word : read_data) : '0;
    assign out_last=out_valid && (direct ? rank_last : output_index==7'(QKV_GROUPS-1));
    always_ff @(posedge clk) begin
        completed<=0;
        if (!live || fault) begin state<=live ? FAILED : IDLE; held<=0; written<=0; end
        else case (state)
            IDLE: if (start && start_ready) begin
                owner<=rank; layer_q<=layer; command_q<=command; phase<=0; written<=0; stage_count<=0;
                state<=(layer>=36 || (WITH_DIRECT && (command==1 || command==2 || (command==7 && layer!=0)))) ? FAILED : ISSUE;
            end
            ISSUE: if (ready) state<=PROJECT;
            PROJECT: begin
                if (capture) begin written<=written+1'b1; stage_count<=stage_count+1'b1; end
                if (rank_done) begin
                    if (direct) begin state<=IDLE; completed<=1; end
                    else if (phase==2) begin read_index<=0; held<=0; state<=PUBLISH; end
                    else begin phase<=phase+1'b1; stage_count<=0; state<=ISSUE; end
                end
            end
            PUBLISH: begin
                if (fetch) begin output_index<=read_index; read_index<=read_index+1'b1; held<=1; end
                else if (out_ready) held<=0;
                if (out_last && out_ready) begin state<=IDLE; completed<=1; end
            end
            default: ;
        endcase
    end
endmodule
