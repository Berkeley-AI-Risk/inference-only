// One accepted token selects one 8 KiB trained embedding at a fixed model address.
// Bank zero qualifies the full containing immutable page before the row is usable.
module token_embedding(
    input logic clk,rst_n,clear,start,output logic start_ready,input logic [17:0] token,
    input logic [15:0] generation,
    output logic request,input logic request_ready,output logic [33:0] address,output logic [15:0] request_generation,
    input logic line_valid,input logic [4:0] line_index,input logic [2047:0] line_data,
    input logic reply_valid,output logic reply_ready,input logic [33:0] return_address,input logic [15:0] return_generation,
    output logic valid,input logic ready,output logic [127:0] word,output logic fault
);
    typedef enum logic [2:0] {IDLE,DECODE,REQUEST,RECEIVE,READ,FAILED} state_t;
    state_t state;
    logic [33:0] base;
    logic [15:0] generation_q;
    logic [5:0] count;
    logic [9:0] next_word;
    logic held;
    logic [127:0] value;
    wire live=rst_n && !clear;
    wire admit=live && state==IDLE && start;
    wire decoded,decode_error;
    wire [33:0] decoded_address;
    wire [18:0] decoded_bytes;
    qwen_model_address layout(.clk,.rst_n,.clear,.request_valid(admit),.request_ready(),
        .request_region(3'd3),.request_operation(3'd0),.request_layer(6'd0),.request_index(token),
        .result_valid(decoded),.result_ready(1'b1),.result_address(decoded_address),.result_prefetch_end(),
        .result_bytes(decoded_bytes),.result_error(decode_error));
    wire bad_line=line_valid && (state!=RECEIVE || count>=32 || line_index!=count[4:0]);
    wire bad_reply=reply_valid && (state!=RECEIVE || count!=32 || return_address!=base ||
                                  return_generation!=generation_q);
    wire bad_address=state==DECODE && decoded && (decode_error || decoded_bytes!=8192 || (|decoded_address[12:0]));
    assign fault=live && (state==FAILED || (admit && token>=151936) || bad_address || bad_line || bad_reply);
    assign start_ready=live && state==IDLE;
    assign request=live && state==REQUEST;
    assign address=request ? base : '0;
    assign request_generation=request ? generation_q : '0;
    assign reply_ready=live && state==RECEIVE && !fault;
    assign valid=live && state==READ && held && !fault;
    assign word=valid ? value : '0;
    wire fetch=live && state==READ && next_word<512 && (!held || ready);
    logic [2047:0] words[0:31];
    // Zeroize (DESIGN.md Z22): the embedding row is swept while not live; value is cleared.
    logic zeroize_write; logic [4:0] zeroize_address;
    qwen_zeroize_sweep #(.DEPTH(32)) zeroize_sweep(.clk,.wipe(!live),.sweep_write(zeroize_write),.sweep_address(zeroize_address));
    always_ff @(posedge clk) begin
        if(!live) begin
            value<='0;
            if(zeroize_write) words[zeroize_address]<='0;
        end else begin
            if(state==RECEIVE && line_valid && !bad_line) words[line_index]<=line_data;
            if(fetch) value<=words[next_word[8:4]][128*next_word[3:0]+:128];
        end
    end
    always_ff @(posedge clk) begin
        if(!live) begin state<=IDLE;held<=0;end
        else if(fault) begin state<=FAILED;held<=0;end
        else case(state)
            IDLE: if(admit) begin generation_q<=generation;count<=0;state<=DECODE;end
            DECODE: if(decoded) begin base<=decoded_address;state<=REQUEST;end
            REQUEST: if(request_ready) state<=RECEIVE;
            RECEIVE: begin
                if(line_valid) count<=count+1'b1;
                if(reply_valid) begin next_word<=0;held<=0;state<=READ;end
            end
            READ: begin
                if(fetch) begin next_word<=next_word+1'b1;held<=1;end
                else if(held && ready) begin held<=0;state<=IDLE;end
            end
            default: ;
        endcase
    end
endmodule
