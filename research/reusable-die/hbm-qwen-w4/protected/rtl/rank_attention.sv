// Two KV heads per rank. Each verified KV word fans out to both query pairs
// for its head. A successful rank response releases all eight heads together.
module rank_attention #(parameter EXP_ROM_FILE="softmax-exp2.hex", parameter int VALUE_LANES=128) (
    input logic clk, por_n, rst_n, clear, start, query_write, query_head,
    input logic [5:0] query_index,
    input logic [63:0] query_low, query_high,
    input logic [15:0] length,
    output logic query_ready, start_ready,
    input logic [1:0] key_valid, value_valid,
    output logic [1:0] key_ready, value_ready,
    input logic [8191:0] keys,
    input logic [4*VALUE_LANES*16-1:0] values,
    input logic memory_error, memory_quiescent, out_ready,
    output logic memory_abort, out_valid, out_error,
    output logic [16383:0] results
);
    if (VALUE_LANES != 128) begin : invalid_value_width
        initial $fatal(1,"paired rank requires 128 coordinates");
    end
    typedef enum logic [1:0] {IDLE, RUN, FLUSH, ERROR_RESULT} state_t;
    state_t state;
    logic report_error;
    wire [10:0] sweep;
    q533_attention_sweep scrub(.clk(clk), .por_n(por_n), .rst_n(rst_n), .sweep(sweep));
    wire [3:0] pair_start, pair_write, pair_k, pair_v, pair_done, pair_bad, pair_abort;
    wire [16383:0] payload;
    wire live = rst_n && !clear;
    wire failed = memory_error || (|pair_abort) || (|(pair_done & pair_bad));
    assign query_ready = live && state == IDLE && (&pair_write);
    assign start_ready = live && state == IDLE && !memory_error && (&pair_start);
    assign memory_abort = !live || state == FLUSH;
    assign out_error = state == ERROR_RESULT;
    assign out_valid = live && (out_error || (state == RUN && !failed && (&pair_done)));
    assign results = out_valid && !out_error ? payload : '0;

    for (genvar h=0; h<2; h++) begin : kv
        assign key_ready[h] = live && state == RUN && !failed && (&pair_k[2*h+:2]);
        assign value_ready[h] = live && state == RUN && !failed && (&pair_v[2*h+:2]);
        for (genvar q=0; q<2; q++) begin : query_pair
            localparam int P = 2*h+q;
            qwen_attention_pair #(.EXP_ROM_FILE(EXP_ROM_FILE)) engine(
                .clk(clk), .sweep(sweep), .rst_n(rst_n), .clear(clear || state == FLUSH),
                .start_valid(start && start_ready), .start_ready(pair_start[P]), .context_length(length),
                .query_write_valid(query_write && query_ready), .query_write_ready(pair_write[P]),
                .query_write_head(query_head), .query_write_index(query_index),
                .query_write_low(query_low[P*16+:16]), .query_write_high(query_high[P*16+:16]),
                .key_valid(key_valid[h] && key_ready[h]), .key_ready(pair_k[P]),
                .key_position(), .key(keys[h*4096+:4096]),
                .value_valid(value_valid[h] && value_ready[h]), .value_ready(pair_v[P]),
                .value_position(), .value_group(), .values(values[h*VALUE_LANES*32+:VALUE_LANES*32]),
                .memory_quiescent(memory_quiescent), .memory_error(memory_error),
                .memory_abort(pair_abort[P]), .out_error(pair_bad[P]), .out_valid(pair_done[P]),
                .out_ready(out_ready && out_valid && !out_error),
                .result0(payload[P*4096+:2048]), .result1(payload[P*4096+2048+:2048]));
        end
    end
    always_ff @(posedge clk) begin
        if (!rst_n || clear) begin
            state <= FLUSH;
            report_error <= 0;
        end else case (state)
            IDLE: if (start && start_ready) state <= RUN;
            RUN: if (failed) begin
                report_error <= 1;
                state <= FLUSH;
            end else if (out_valid && out_ready) state <= IDLE;
            FLUSH: if (memory_quiescent) state <= report_error ? ERROR_RESULT : IDLE;
            ERROR_RESULT: if (out_ready) begin
                report_error <= 0;
                state <= IDLE;
            end
        endcase
    end
endmodule

module q533_attention_sweep(
    input logic clk, por_n, rst_n,
    output logic [10:0] sweep
);
    always_ff @(posedge clk) begin
        if (!por_n || rst_n) sweep <= 0;
        else sweep <= sweep + 1'b1;
    end
endmodule
