// One BF16 activation vector and one positive FP32 scale per rank. All eight
// banks must consume every code word exactly once, regardless of readiness.
module rank_quantizer import qwen_card_shape::*; (
    input logic clk, rst_n, clear, start, long_vector,
    input logic in_valid, output logic in_ready, input logic [127:0] in_word,
    output logic scale_valid, output logic [31:0] factor,
    output logic [CARD_BANKS-1:0] code_valid, input logic [CARD_BANKS-1:0] code_ready,
    output logic [127:0] code_word, output logic done, fault
);
    typedef enum logic [2:0] {IDLE, LOAD, DIVIDE, WAIT_SCALE, STREAM, FAILED} state_t;
    state_t state;
    wire live = rst_n && !clear;
    logic [10:0] last, load_index, read_index, retired;
    logic [127:0] values[0:1535], sample;
    logic [14:0] maximum;
    function automatic logic [14:0] larger(input logic [14:0] a,b);
        larger = a>b ? a : b;
    endfunction
    wire [14:0] pairs[4];
    logic [7:0] nonfinite;
    for (genvar i=0;i<4;i++) assign pairs[i]=larger(in_word[32*i+:15],in_word[32*i+16+:15]);
    for (genvar i=0;i<8;i++) assign nonfinite[i]=&in_word[16*i+7+:8];
    wire [14:0] next_max=larger(maximum,larger(larger(pairs[0],pairs[1]),larger(pairs[2],pairs[3])));
    assign in_ready=live && state==LOAD;

    logic [32:0] rec_max, rec_denom, rec_scale;
    logic div_ready, div_valid;
    logic [4:0] flags;
    logic [31:0] new_scale;
    fNToRecFN #(8,24) decode_max(.in({1'b0,maximum,16'b0}),.out(rec_max));
    fNToRecFN #(8,24) decode_denom(.in(32'h46fffe00),.out(rec_denom));
    divSqrtRecFN_small #(8,24,0) divider(.nReset(live),.clock(clk),.control(1'b1),
        .inReady(div_ready),.inValid(state==DIVIDE && live),.sqrtOp(1'b0),
        .a(rec_max),.b(rec_denom),.roundingMode(3'b000),.outValid(div_valid),
        .sqrtOpOut(),.out(rec_scale),.exceptionFlags(flags));
    recFNToFN #(8,24) encode_scale(.in(rec_scale),.out(new_scale));

    // Reservations include the synchronous SRAM read, all arithmetic stages
    // and the buffered words, including a head consumed by only some banks.
    logic [5:0] reserved, buffered;
    logic [4:0] rd, wr;
    logic [CARD_BANKS-1:0] accepted;
    logic sample_valid, reads_finished;
    logic [7:0] result_valid;
    logic [127:0] result, fifo[0:31];
    assign scale_valid=live && state==STREAM;
    wire issue=scale_valid && !reads_finished && reserved<32;
    for (genvar i=0;i<8;i++) begin: convert
        qwen_exact_activation_pipeline pipe(.clk,.rst_n,.clear(clear || state!=STREAM),
            .in_valid(sample_valid),.activation(sample[16*i+:16]),.vector_scale(factor),
            .out_valid(result_valid[i]),.code(result[16*i+:16]));
    end
    wire push=scale_valid && result_valid[0];
    assign code_valid=(scale_valid && buffered!=0) ? ~accepted : '0;
    assign code_word=(|code_valid) ? fifo[rd] : '0;
    wire pop=scale_valid && buffered!=0 && (&(accepted | code_ready));
    assign fault=live && state==FAILED;
    // Zeroize (analysis/zeroize/DESIGN.md, Z9): values (activations) and fifo (activation codes)
    // are swept with one pass of 1536 clocks while !live; sample is cleared.
    logic sweep_write;
    logic [10:0] sweep_address;
    qwen_zeroize_sweep #(.DEPTH(1536)) value_sweep(.clk,.wipe(!live),.sweep_write,.sweep_address);
    always_ff @(posedge clk) begin
        if (!live) begin
            sample<='0;
            if (sweep_write) begin values[sweep_address]<='0; fifo[sweep_address[4:0]]<='0; end
        end else begin
            if (in_valid && in_ready && !(|nonfinite)) values[load_index]<=in_word;
            if (issue) sample<=values[read_index];
            if (push) fifo[wr]<=result;
        end
        done<=0;
        if (!live) begin
            state<=IDLE;
            sample_valid<=0;
            maximum<='0; factor<='0; // zeroize (DESIGN.md Z38)
        end else begin
            sample_valid<=issue;
            case (state)
                IDLE: if (start) begin
                    last<=long_vector ? 1535 : 511;
                    load_index<=0; maximum<=0; read_index<=0; reads_finished<=0;
                    accepted<=0; retired<=0; rd<=0; wr<=0; reserved<=0; buffered<=0;
                    state<=LOAD;
                end
                LOAD: if (in_valid) begin
                    maximum<=next_max;
                    load_index<=load_index+1'b1;
                    if (|nonfinite) state<=FAILED;
                    else if (load_index==last) begin
                        if (next_max==0) begin factor<=32'h3f800000; state<=STREAM; end
                        else state<=DIVIDE;
                    end
                end
                DIVIDE: if (div_ready) state<=WAIT_SCALE;
                WAIT_SCALE: if (div_valid) begin
                    if (|flags[4:2] || new_scale[31] || !(|new_scale[30:0]) || (&new_scale[30:23])) state<=FAILED;
                    else begin factor<=new_scale; state<=STREAM; end
                end
                STREAM: begin
                    if (issue) begin
                        if (read_index==last) reads_finished<=1;
                        else read_index<=read_index+1'b1;
                    end
                    if (push) wr<=wr+1'b1;
                    if (pop) begin
                        rd<=rd+1'b1; accepted<=0; retired<=retired+1'b1;
                        if (retired==last) begin done<=1; state<=IDLE; end
                    end else accepted<=accepted | (code_valid & code_ready);
                    case ({issue,pop})
                        2'b10: reserved<=reserved+1'b1;
                        2'b01: reserved<=reserved-1'b1;
                        default: ;
                    endcase
                    case ({push,pop})
                        2'b10: buffered<=buffered+1'b1;
                        2'b01: buffered<=buffered-1'b1;
                        default: ;
                    endcase
                end
                default: ;
            endcase
        end
    end
`ifdef VERILATOR
    always @(posedge clk) if (scale_valid) begin
        if (buffered>reserved || reserved>32 || (|result_valid && !(&result_valid)))
            $fatal(1,"quantizer reservation or lane mismatch");
        if (pop && retired==last && reserved!=1) $fatal(1,"imprecise quantizer completion");
    end
`endif
endmodule
