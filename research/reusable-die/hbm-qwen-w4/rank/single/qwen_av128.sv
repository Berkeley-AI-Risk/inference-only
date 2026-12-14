// One position per transfer. Each lane adds its separately rounded product
// to the previous position's FP32 sum and narrows only the completed sum.
module qwen_av128 (
    input wire clk, rst_n, clear, start_valid,
    output wire start_ready,
    input wire [15:0] context_length,
    input wire in_valid,
    output wire in_ready,
    input wire [15:0] probability,
    input wire [2047:0] values,
    output wire out_valid,
    input wire out_ready,
    output wire [2047:0] result,
    output wire out_error
);
    typedef enum logic [1:0] {IDLE, FEED, DRAIN, RESULT} state_t;
    state_t state;
    reg [15:0] position, length;
    wire live = rst_n && !clear;
    assign start_ready = state == IDLE && live;
    assign in_ready = state == FEED && live;
    assign out_valid = state == RESULT && live;

    wire take = in_valid && in_ready;
    reg [1:0] valid_pipe, first_pipe, last_pipe;
    wire last = position == length - 1'b1;
    wire [32:0] prob_rec;
    fNToRecFN #(8,24) decode_probability(.in({probability,16'b0}), .out(prob_rec));
    wire bad_probability = (probability[15] && |probability[14:0]) || probability[14:0] > 15'h3f80;
    wire [127:0] add_error, narrow_error;
    reg failed;
    for (genvar i=0; i<128; i++) begin : lanes
        wire [15:0] value = values[i*16+:16];
        wire [32:0] value_rec, product, next_sum;
        reg [32:0] sum;
        wire product_error;
        fNToRecFN #(8,24) decode_value(.in({value,16'b0}), .out(value_rec));
        qwen_fp32_mul_stage multiply(.clk(clk), .advance(1'b1), .a(prob_rec), .b(value_rec),
            .in_error(bad_probability || (&value[14:7])), .result(product), .out_error(product_error));

        // The entire FP32 RNE add is in the single-clock recurrence.
        // first_pipe also seeds a fresh operation after cancellation.
        wire [4:0] add_flags;
        addRecFN #(8,24) add(.control(1'b1), .subOp(1'b0),
            .a(first_pipe[1] ? 33'b0 : sum), .b(product), .roundingMode(3'b000),
            .out(next_sum), .exceptionFlags(add_flags));
        assign add_error[i] = product_error || |add_flags[4:2];
        always_ff @(posedge clk) if (valid_pipe[1] && live) sum <= next_sum;
        wire [16:0] narrowed;
        wire [15:0] encoded;
        wire [4:0] flags;
        recFNToRecFN #(8,24,8,8) narrow(.control(1'b1), .in(sum), .roundingMode(3'b000),
            .out(narrowed), .exceptionFlags(flags));
        recFNToFN #(8,8) encode(.in(narrowed), .out(encoded));
        assign result[i*16+:16] = encoded;
        assign narrow_error[i] = |flags[4:2] || (&encoded[14:7]);
    end
    assign out_error = failed || (|narrow_error);
    always_ff @(posedge clk) begin
        if (!live) begin
            state <= IDLE;
            position <= 0;
            length <= 0;
            valid_pipe <= 0;
            first_pipe <= 0;
            last_pipe <= 0;
            failed <= 0;
        end else begin
            valid_pipe <= {valid_pipe[0],take};
            first_pipe <= {first_pipe[0],position == 0};
            last_pipe <= {last_pipe[0],last};
            if (valid_pipe[1]) failed <= failed || (|add_error);
            case (state)
                IDLE: if (start_valid) begin
                    position <= 0;
                    length <= context_length;
                    failed <= context_length == 0 || context_length > 32768;
                    state <= (context_length == 0 || context_length > 32768) ? RESULT : FEED;
                end
                FEED: if (take) begin
                    position <= position + 1'b1;
                    if (last) state <= DRAIN;
                end
                DRAIN: if (valid_pipe[1] && last_pipe[1]) state <= RESULT;
                RESULT: if (out_ready) state <= IDLE;
            endcase
        end
    end
endmodule
