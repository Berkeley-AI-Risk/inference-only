// Chronological AV with two separately rounded products and two ordered
// FP32 additions in a single feedback clock. There is no pair reduction.
module qwen_av128_pair #(parameter int LANES=128) (
    input wire clk, rst_n, clear, start_valid,
    output wire start_ready,
    input wire [15:0] context_length,
    input wire in_valid,
    output wire in_ready,
    input wire [31:0] probabilities,
    input wire [LANES*32-1:0] values,
    output wire out_valid,
    input wire out_ready,
    output wire [LANES*16-1:0] result,
    output wire out_error
);
    typedef enum logic [1:0] {IDLE, FEED, DRAIN, RESULT} state_t;
    state_t state;
    reg [15:0] position, length;
    reg [1:0] valid_pipe, first_pipe, last_pipe, second_pipe;
    reg failed;
    wire live=rst_n && !clear;
    assign start_ready=live && state==IDLE;
    assign in_ready=live && state==FEED;
    assign out_valid=live && state==RESULT;
    wire take=in_valid && in_ready;
    wire second=position+16'd1<length;
    wire last=position+16'd2>=length;
    wire [32:0] probability_rec [2];
    wire [1:0] bad_probability;
    for(genvar p=0;p<2;++p) begin:prob
        wire [15:0] word=probabilities[16*p+:16];
        fNToRecFN #(8,24) decode(.in({word,16'b0}),.out(probability_rec[p]));
        assign bad_probability[p]=(word[15] && |word[14:0]) || word[14:0]>15'h3f80;
    end
    wire [LANES-1:0] errors, narrow_error;
    for(genvar i=0;i<LANES;++i) begin:lanes
        reg [32:0] sum;
        wire [32:0] product [2];
        wire [1:0] product_error;
        for(genvar p=0;p<2;++p) begin:mult
            wire [15:0] val=values[(p*LANES+i)*16+:16];
            wire [32:0] rec_value;
            fNToRecFN #(8,24) decode(.in({val,16'b0}),.out(rec_value));
            w4_qwen_fp32_mul_stage multiply(.clk(clk),.rst_n(rst_n),.advance(1'b1),.a(probability_rec[p]),.b(rec_value),
                .in_error(bad_probability[p] || (&val[14:7])),.result(product[p]),.out_error(product_error[p]));
        end
        wire [32:0] first_sum, pair_sum;
        wire [4:0] first_flags, second_flags;
        parallel_addRecFN #(8,24) add_first(.control(1'b1),.subOp(1'b0),
            .a(first_pipe[1] ? 33'b0 : sum),.b(product[0]),.roundingMode(3'b000),
            .out(first_sum),.exceptionFlags(first_flags));
        parallel_addRecFN #(8,24) add_second(.control(1'b1),.subOp(1'b0),
            .a(first_sum),.b(product[1]),.roundingMode(3'b000),.out(pair_sum),.exceptionFlags(second_flags));
        assign errors[i]=product_error[0] || (|first_flags[4:2]) ||
            (second_pipe[1] && (product_error[1] || (|second_flags[4:2])));
        always_ff @(posedge clk) if(!rst_n) sum<=0; else if(live && valid_pipe[1]) sum<=second_pipe[1] ? pair_sum : first_sum;
        wire [16:0] narrowed;
        wire [4:0] flags;
        recFNToRecFN #(8,24,8,8) narrow(.control(1'b1),.in(sum),.roundingMode(3'b000),
            .out(narrowed),.exceptionFlags(flags));
        recFNToFN #(8,8) encode(.in(narrowed),.out(result[i*16+:16]));
        assign narrow_error[i]=(|flags[4:2]) || (&result[i*16+7+:8]);
    end
    assign out_error=failed || (|narrow_error);

    always_ff @(posedge clk) begin
        if(!live) begin
            state<=IDLE; position<=0; length<=0; failed<=0;
            valid_pipe<=0; first_pipe<=0; last_pipe<=0; second_pipe<=0;
        end else begin
            valid_pipe<={valid_pipe[0],take};
            first_pipe<={first_pipe[0],position==0};
            last_pipe<={last_pipe[0],last};
            second_pipe<={second_pipe[0],second};
            if(valid_pipe[1]) failed<=failed || (|errors);
            case(state)
                IDLE: if(start_valid) begin
                    position<=0; length<=context_length;
                    failed<=context_length==0 || context_length>32768;
                    state<=context_length==0 || context_length>32768 ? RESULT : FEED;
                end
                FEED: if(take) begin
                    position<=position+(second ? 16'd2 : 16'd1);
                    if(last) state<=DRAIN;
                end
                DRAIN: if(valid_pipe[1] && last_pipe[1]) state<=RESULT;
                RESULT: if(out_ready) state<=IDLE;
            endcase
        end
    end
endmodule
