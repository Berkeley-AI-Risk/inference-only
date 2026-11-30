// One residual enters eight shared model banks. Bank zero also supplies all
// three coefficient lines to the per-rank query/key preparation unit.
module prepared_qkv_rank import qwen_card_shape::*; #(parameter bit SHARED_MATRIX=0,TOKEN_HEAD=0,WITH_EMBEDDING=0,SAMPLED_HEAD=0,parameter int EARLY_ROOT=0)(
    input logic clk,rst_n,clear,permit,start, output logic start_ready,
    input logic embedding_start,input logic [17:0] embedding_token,input logic [15:0] embedding_generation,
    output logic embedding_valid,input logic embedding_ready,output logic [127:0] embedding_word,
    output logic winner_valid,input logic winner_ready,output logic [17:0] winner_token,output logic [15:0] winner_score,
    input logic matrix_start,input logic [2:0] matrix_op,output logic matrix_ready,
    input logic matrix_in_valid,output logic matrix_in_ready,input logic [127:0] matrix_input,
    output logic matrix_valid,input logic matrix_take,output logic [17:0] matrix_row,
    output logic [127:0] matrix_word,output logic matrix_last,matrix_done,
    input logic [5:0] matrix_layer,
    input logic [RANK_BITS-1:0] rank,input logic [5:0] layer,input logic [15:0] position,generation,
    input logic activation_valid,output logic activation_ready,input logic [127:0] activation,
    input logic [CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [CARD_BANKS-1:0] payload_request,raw_ready,
    output logic [CARD_BANKS*32-1:0] payload_page,input logic [CARD_BANKS*2048-1:0] raw_data,
    input logic [CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [CARD_BANKS*512-1:0] meta_data,
    output logic [CARD_BANKS-1:0] meta_req,meta_ready,output logic [CARD_BANKS*32-1:0] meta_block,
    output logic out_valid,input logic out_ready,output logic [2:0] out_head,output logic [5:0] out_pair,
    output logic [15:0] out_low,out_high,output logic done,fault
);
    typedef enum logic [2:0] {IDLE,PROJECT,PREPARE,VALUE_FETCH,VALUE_OUTPUT,DIRECT,FAILED} state_t;
    state_t state;
    wire live=rst_n && !clear && permit;
    wire flush=clear || !permit || state==FAILED;
    logic proj_ready,proj_valid,proj_last,proj_take,proj_done,proj_fault,input_ready;
    logic [2:0] proj_kind;
    logic [17:0] proj_row;
    logic [127:0] proj_word;
    logic head_ready,head_started,head_input_ready,head_valid,head_take,head_done,head_fault;
    logic [2:0] head_id;
    logic [RANK_BITS-1:0] owner;
    logic [5:0] pair_id,layer_q;
    logic [15:0] low_result,high_result,position_q,generation_q;
    logic coeff_req,coeff_ready,coeff_valid,coeff_take;
    logic [33:0] coeff_address,returned_address;
    logic [15:0] coeff_generation,returned_generation;
    logic [2047:0] coeff_data;
    logic [6:0] groups;
    logic [2:0] lane;
    logic all_projections,completed;
    logic [5:0] value_index;
    logic [31:0] value_pair;
    logic [127:0] value_words[0:15];

    // Groups arrive as QUERY_HEADS query heads of 16, then 16 Key and 16 Value groups.
    wire query_group=groups<7'(Q_GROUPS);
    wire value_group=groups>=7'(Q_GROUPS+16);
    wire [2:0] kind=query_group ? 3'd0 : value_group ? 3'd2 : 3'd1;
    wire [17:0] row_base=query_group ? 18'(owner)*18'(Q_ROWS) : 18'(owner>>KV_SHIFT)*18'd128;
    wire [17:0] expected_row=row_base+(query_group ? 18'(groups)*8 : 18'(groups[3:0])*8);
    wire wrong_group=proj_valid && (groups>=7'(QKV_GROUPS) || proj_kind!=kind || proj_row!=expected_row || proj_last!=(groups==7'(QKV_GROUPS-1)));
    assign fault=live && (state==FAILED || proj_fault || head_fault || (state==PREPARE &&
        (wrong_group || (proj_done && groups!=7'(QKV_GROUPS)) || (head_done && !all_projections))));
    wire qualified=live && !fault;
    wire matrix_request=SHARED_MATRIX && matrix_start;
    wire direct=SHARED_MATRIX && state==DIRECT;
    assign matrix_ready=SHARED_MATRIX && qualified && state==IDLE && proj_ready;
    wire take_matrix=matrix_ready && matrix_request;
    assign matrix_in_ready=direct && qualified && input_ready;
    assign matrix_valid=direct && qualified && proj_valid;
    assign matrix_row=matrix_valid ? proj_row : '0;
    assign matrix_word=matrix_valid ? proj_word : '0;
    assign matrix_last=matrix_valid && proj_last;
    assign matrix_done=direct && qualified && proj_done;
    assign start_ready=qualified && state==IDLE && proj_ready && head_ready && !matrix_request;
    wire admit=start && start_ready;
    assign activation_ready=qualified && state==PROJECT && input_ready;
    wire prepare=state==PREPARE;
    wire consume_scalar=prepare && !value_group && proj_valid && head_input_ready && qualified;
    assign proj_take=prepare && qualified && (value_group || (head_input_ready && lane==7));
    wire begin_heads=prepare && !head_started && head_ready;
    logic [CARD_BANKS-1:0] bank_payload,bank_roots;
    assign payload_request=qualified ? bank_payload : '0;
    assign meta_req=qualified ? bank_roots : '0;
    layer_projection_rank #(.EARLY_ROOT(EARLY_ROOT),.WITH_DIRECT(1),.WITH_HEAD_LINE(1),.NORMALIZE_HEAD(TOKEN_HEAD),.CAPTURE_WINNER(!SAMPLED_HEAD),.LOCAL_HEAD_ONLY(TOKEN_HEAD && !SAMPLED_HEAD),.WITH_EMBEDDING(WITH_EMBEDDING)) projection(
        .embedding_start,.embedding_token,.embedding_generation,.embedding_valid,.embedding_ready,.embedding_word,
        .winner_valid,.winner_ready,.winner_token,.winner_score,
        .clk,.rst_n,.clear(flush),.permit, .start(admit || (take_matrix && matrix_op>=3)),.start_ready(proj_ready),
        .command(take_matrix ? matrix_op : 3'd0),.rank,.layer(take_matrix ? matrix_layer : layer),
        .activation_valid(direct ? matrix_in_valid : activation_valid && state==PROJECT),.activation_ready(input_ready),
        .activation(direct ? matrix_input : activation),
        .memory_idle,.payload_slot,.raw_valid,.raw_last,.payload_request(bank_payload),.raw_ready,.payload_page,.raw_data,
        .meta_accept,.meta_valid,.meta_last,.meta_idle,.meta_data,.meta_req(bank_roots),.meta_ready,.meta_block,
        .out_valid(proj_valid),.out_ready(direct ? matrix_take : proj_take),.out_kind(proj_kind),.first_row(proj_row),.out_word(proj_word),
        .out_last(proj_last),.done(proj_done),.fault(proj_fault),.head_request(coeff_req),.head_address(coeff_address),
        .head_generation(coeff_generation),.head_request_ready(coeff_ready),.head_valid(coeff_valid),
        .head_ready(coeff_take),.head_return_address(returned_address),.head_return_generation(returned_generation),
        .head_data(coeff_data)
`ifdef FFN_TEST_PROBES
        ,.code_fire(),.verified_beat(),.mac_group(),.norm_fire(),.observed_norm(),.collected()
`endif
    );
    qk_rank_prepare heads(.clk,.rst_n,.clear(flush),.permit,.start(begin_heads),.memory_idle(&memory_idle),
        .layer(layer_q),.position(position_q),.generation(generation_q),.start_ready(head_ready),
        .request_valid(coeff_req),.request_ready(coeff_ready),.request_address(coeff_address),
        .request_generation(coeff_generation),.response_valid(coeff_valid),.response_verified(1'b1),
        .response_address(returned_address),.response_generation(returned_generation),.response_data(coeff_data),
        .response_ready(coeff_take),.in_valid(prepare && proj_valid && !value_group),
        .in_ready(head_input_ready),.in_head(query_group ? groups[6:4] : 3'(QUERY_HEADS)),.in_index({groups[3:0],lane}),
        .activation(proj_word[16*lane+:16]),.out_valid(head_valid),.out_ready(head_take),.out_head(head_id),
        .out_pair(pair_id),.out_low(low_result),.out_high(high_result),.done(head_done),.fault(head_fault)
`ifdef FFN_TEST_PROBES
        ,.norm_fire(),.observed_norm()
`endif
    );
    wire output_heads=prepare && all_projections && head_valid;
    assign head_take=qualified && prepare && all_projections && out_ready;
    assign out_valid=qualified && (output_heads || state==VALUE_OUTPUT);
    assign out_head=out_valid ? (output_heads ? head_id : 3'(QUERY_HEADS+1)) : '0;
    assign out_pair=out_valid ? (output_heads ? pair_id : value_index) : '0;
    assign out_low=out_valid ? (output_heads ? low_result : value_pair[15:0]) : '0;
    assign out_high=out_valid ? (output_heads ? high_result : value_pair[31:16]) : '0;
    assign done=qualified && completed;

    always_ff @(posedge clk) begin
        if (!live) begin // zeroize (DESIGN.md Z28)
            for (int i=0;i<16;i++) value_words[i]<='0;
            value_pair<='0;
        end else begin
        if (proj_valid && proj_take && value_group) value_words[groups[3:0]]<=proj_word;
        if (state==VALUE_FETCH && qualified) begin
            value_pair[15:0]<=value_words[{1'b0,value_index[5:3]}][16*value_index[2:0]+:16];
            value_pair[31:16]<=value_words[{1'b1,value_index[5:3]}][16*value_index[2:0]+:16];
        end
        end
    end
    always_ff @(posedge clk) begin
        completed<=0;
        if (!live) state<=IDLE;
        else if (fault) state<=FAILED;
        else case(state)
            IDLE: if (take_matrix) state<=matrix_op>=3 ? DIRECT : FAILED;
            else if (admit) begin
                owner<=rank;layer_q<=layer;position_q<=position;generation_q<=generation;
                head_started<=0;all_projections<=0;groups<=0;lane<=0;
                state<=position>=32768 ? FAILED : PROJECT;
            end
            DIRECT: if(proj_done) state<=IDLE;
            PROJECT: if (proj_valid) state<=PREPARE;
            PREPARE: begin
                if (begin_heads) head_started<=1;
                if (consume_scalar) lane<=lane+1'b1;
                if (proj_valid && proj_take) groups<=groups+1'b1;
                if (proj_done) all_projections<=1;
                if (head_done) begin value_index<=0;state<=VALUE_FETCH;end
            end
            VALUE_FETCH: state<=VALUE_OUTPUT;
            VALUE_OUTPUT: if (out_ready) begin
                if (value_index==63) begin completed<=1;state<=IDLE;end
                else begin value_index<=value_index+1'b1;state<=VALUE_FETCH;end
            end
            default: ;
        endcase
    end
endmodule
