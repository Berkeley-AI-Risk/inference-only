// One private Qwen GQA rank: QUERY_HEADS Query heads (four on an eight-rank card), then one Key head.
// The weight bank returns a full verified 256-byte line with its identity.
module qk_rank_prepare import qwen_card_shape::*; (
    input logic clk,rst_n,clear,permit,start,memory_idle,
    input logic [5:0] layer,input logic [15:0] position,generation,
    output logic start_ready,
    output logic request_valid,input logic request_ready,output logic [33:0] request_address,
    output logic [15:0] request_generation,
    input logic response_valid,response_verified,input logic [33:0] response_address,
    input logic [15:0] response_generation,input logic [2047:0] response_data,output logic response_ready,
    input logic in_valid,output logic in_ready,input logic [2:0] in_head,input logic [6:0] in_index,
    input logic [15:0] activation,
    output logic out_valid,input logic out_ready,output logic [2:0] out_head,output logic [5:0] out_pair,
    output logic [15:0] out_low,out_high,output logic done,fault
`ifdef FFN_TEST_PROBES
    ,output logic norm_fire,output logic [15:0] observed_norm
`endif
);
    typedef enum logic [3:0] {IDLE,ADDRESS,REQUEST,RESPONSE,BEGIN_HEAD,COMPUTE,FETCH,OUTPUT_WORD,FAILED} state_t;
    state_t state;
    wire live=rst_n && !clear && permit;
    wire flush=!live || state==FAILED;
    logic [5:0] layer_q;
    logic [15:0] position_q,generation_q;
    logic [1:0] coeff;
    logic address_ready,address_valid,address_error;
    logic [33:0] decoded,expected_address;
    logic [18:0] decoded_bytes;
    logic [2:0] head;
    logic [7:0] inputs,normalized;
    logic [6:0] table_count,pairs;
    logic norm_ready,norm_valid,norm_bad,rotate_ready,table_ready,pair_valid,pair_bad;
    logic [11:0] norm_index;
    logic [15:0] norm_word,low_word,high_word;
    logic [5:0] pair_index;
    logic [2047:0] query_weights,key_weights,table_line;
    localparam int RESULT_AW=$clog2((QUERY_HEADS+1)*64);
    logic [8:0] output_index;
    logic [31:0] result_mem[0:(QUERY_HEADS+1)*64-1],held_word;
    logic completed;

    wire wrong_address=address_valid && (address_error || decoded_bytes!=256 || decoded[7:0]!=0);
    wire wrong_response=response_valid && (!response_verified || response_address!=expected_address ||
                                           response_generation!=generation_q);
    // A cancelled transaction may drain at the service boundary while idle.
    wire unsolicited_response=response_valid && state!=RESPONSE && (state!=IDLE || memory_idle);
    wire wrong_input=in_valid && inputs<128 && (in_head!=head || in_index!=inputs[6:0]);
    wire wrong_norm=norm_valid && (norm_bad || normalized>=128 || norm_index!={4'b0,normalized});
    wire wrong_pair=pair_valid && (pair_bad || pairs>=64 || pair_index!=pairs[5:0]);
    assign fault=live && (state==FAILED || unsolicited_response || (state==REQUEST && wrong_address) ||
        (state==RESPONSE && wrong_response) || (state==COMPUTE && (wrong_input || wrong_norm || wrong_pair)));
    wire allowed=live && !fault;
    assign start_ready=allowed && state==IDLE && memory_idle;
    assign done=allowed && completed;

    qwen_model_address layout(.clk,.rst_n,.clear(flush),
        .request_valid(state==ADDRESS && allowed),.request_ready(address_ready),
        .request_region(coeff==2 ? 3'd4 : 3'd2),.request_operation(coeff==2 ? 3'd0 : 3'd1+3'(coeff)),
        .request_layer(layer_q),.request_index(coeff==2 ? {2'b0,position_q} : 18'd0),
        .result_valid(address_valid),.result_ready(request_ready && state==REQUEST && allowed),
        .result_address(decoded),.result_bytes(decoded_bytes),.result_error(address_error),.result_prefetch_end());
    assign request_valid=allowed && state==REQUEST && address_valid;
    assign request_address=request_valid ? decoded : '0;
    assign request_generation=request_valid ? generation_q : '0;
    assign response_ready=allowed && state==RESPONSE;

    wire running=allowed && state==COMPUTE;
    assign in_ready=running && inputs<128 && norm_ready;
    wire launch=allowed && state==BEGIN_HEAD;
    wire [15:0] norm_weight=head==3'(QUERY_HEADS) ? key_weights[16*inputs[6:0]+:16] : query_weights[16*inputs[6:0]+:16];
    qwen_rms_norm normalize(.clk,.rst_n,.clear(flush),.start(launch),.head_mode(1'b1),
        .in_valid(in_valid && running && inputs<128),.in_ready(norm_ready),.activation,.norm_weight,
        .out_valid(norm_valid),.out_ready(running && rotate_ready),.out_index(norm_index),
        .result(norm_word),.out_error(norm_bad),.busy());
    qwen_rotary_head rotate(.clk,.rst_n,.clear(flush),.start(launch),
        .in_valid(running && norm_valid),.in_ready(rotate_ready),.activation(norm_word),
        .table_valid(running && table_count<64),.table_ready,
        .cosine(table_line[32*table_count[5:0]+:16]),.sine(table_line[32*table_count[5:0]+16+:16]),
        .out_valid(pair_valid),.out_ready(running),.out_pair_index(pair_index),
        .low_result(low_word),.high_result(high_word),.out_error(pair_bad),.busy());
`ifdef FFN_TEST_PROBES
    assign norm_fire=running && norm_valid && rotate_ready;
    assign observed_norm=norm_fire ? norm_word : '0;
`endif
    // The downstream private consumer commits its received pairs on done.
    assign out_valid=allowed && state==OUTPUT_WORD;
    assign out_head=out_valid ? output_index[8:6] : '0;
    assign out_pair=out_valid ? output_index[5:0] : '0;
    assign out_low=out_valid ? held_word[15:0] : '0;
    assign out_high=out_valid ? held_word[31:16] : '0;
    // Zeroize (DESIGN.md Z29)
    logic zeroize_write; logic [RESULT_AW-1:0] zeroize_address;
    qwen_zeroize_sweep #(.DEPTH((QUERY_HEADS+1)*64)) zeroize_sweep(.clk,.wipe(!live),.sweep_write(zeroize_write),.sweep_address(zeroize_address));
    always_ff @(posedge clk) begin
        if (!live) begin
            held_word<='0;
            if (zeroize_write) result_mem[zeroize_address]<='0;
        end else begin
            if (running && pair_valid) result_mem[RESULT_AW'({head,pair_index})]<={high_word,low_word};
            if (state==FETCH && allowed) held_word<=result_mem[RESULT_AW'(output_index)];
        end
    end
    always_ff @(posedge clk) begin
        completed<=0;
        if (!live) begin state<=IDLE; query_weights<='0; key_weights<='0; end
        else if (fault) state<=FAILED;
        else case(state)
            IDLE: if(start && start_ready) begin
                layer_q<=layer;position_q<=position;generation_q<=generation;coeff<=0;head<=0;
                state<=(layer>=36 || position>=32768) ? FAILED : ADDRESS;
            end
            ADDRESS: if(address_ready) state<=REQUEST;
            REQUEST: if(request_valid && request_ready) begin expected_address<=decoded;state<=RESPONSE;end
            RESPONSE: if(response_valid && response_ready) begin
                case(coeff)
                    0: query_weights<=response_data;
                    1: key_weights<=response_data;
                    2: table_line<=response_data;
                    default: ;
                endcase
                if(coeff==2) state<=BEGIN_HEAD;
                else begin coeff<=coeff+1'b1;state<=ADDRESS;end
            end
            BEGIN_HEAD: begin inputs<=0;normalized<=0;table_count<=0;pairs<=0;state<=COMPUTE;end
            COMPUTE: begin
                if(in_valid && in_ready) inputs<=inputs+1'b1;
                if(norm_valid && rotate_ready) normalized<=normalized+1'b1;
                if(table_count<64 && table_ready) table_count<=table_count+1'b1;
                if(pair_valid) begin
                    pairs<=pairs+1'b1;
                    if(pair_index==63) begin
                        if(inputs!=128 || normalized!=128 || table_count!=64) state<=FAILED;
                        else if(head==3'(QUERY_HEADS)) begin output_index<=0;state<=FETCH;end
                        else begin head<=head+1'b1;state<=BEGIN_HEAD;end
                    end
                end
            end
            FETCH: state<=OUTPUT_WORD;
            OUTPUT_WORD: if(out_ready) begin
                if(output_index==9'((QUERY_HEADS+1)*64-1)) begin state<=IDLE;completed<=1;end
                else begin output_index<=output_index+1'b1;state<=FETCH;end
            end
            default: ;
        endcase
    end
endmodule
