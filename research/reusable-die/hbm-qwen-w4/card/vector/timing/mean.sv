// Register-bounded RMS tail. Capture the ordered sum and vector shape,
// then execute the norm unit's mean, square root and reciprocal phases.
// This slice excludes accumulation, the product lanes and their memories.
module av_lane(
    input logic clk, live, start, head,
    input logic [31:0] sum,
    output logic done, fault,
    output wire [31:0] division
);
    typedef enum logic [3:0] {IDLE, SUM, MEAN, ROOT, ROOT_WAIT, RECIP, RECIP_WAIT,
                              SCALE, DRAIN} state_t;
    state_t state;
    logic short_vector;
    logic [31:0] total;

    wire [32:0] rec_total, rec_factor, rec_mean, rec_eps, rec_arg;
    wire [31:0] argument;
    wire [4:0] mul_flags, add_flags;
    fNToRecFN #(8,24) ct(.in(total),.out(rec_total));
    fNToRecFN #(8,24) cf(.in(short_vector ? 32'h3c000000 : 32'h39800000),.out(rec_factor));
    fNToRecFN #(8,24) ce(.in(32'h358637bd),.out(rec_eps));
    mulRecFN #(8,24) mean(.control(1'b1),.a(rec_total),.b(rec_factor),.roundingMode(3'b0),
        .out(rec_mean),.exceptionFlags(mul_flags));
    addRecFN #(8,24) epsilon(.control(1'b1),.subOp(1'b0),.a(rec_mean),.b(rec_eps),.roundingMode(3'b0),
        .out(rec_arg),.exceptionFlags(add_flags));
    recFNToFN #(8,24) carg(.in(rec_arg),.out(argument));
    wire div_done, div_error;
    logic [31:0] root;
    q533_div divide(.clk,.live,.start(state==ROOT || state==RECIP),.sqrt(state==ROOT),
        .a(state==ROOT ? argument : 32'h3f800000),.b(root),.value(division),.done(div_done),.fault(div_error));

    always_ff @(posedge clk) begin
        if(!live) begin
            state<=IDLE; fault<=0; short_vector<=0;
            root<=0; total<=0; done<=0;
        end else begin
            done<=0;
            if(div_error || (start && state!=IDLE)) fault<=1;
            case(state)
                IDLE: if(start) begin
                    total<=sum; short_vector<=head; state<=MEAN;
                end
                MEAN: begin
                    if(|mul_flags[4:2] || |add_flags[4:2]) fault<=1;
                    state<=ROOT;
                end
                ROOT: state<=ROOT_WAIT;
                ROOT_WAIT: if(div_done) begin root<=division; state<=RECIP; end
                RECIP: state<=RECIP_WAIT;
                RECIP_WAIT: if(div_done) begin done<=1; state<=IDLE; end
                default: fault<=1;
            endcase
        end
    end
endmodule
