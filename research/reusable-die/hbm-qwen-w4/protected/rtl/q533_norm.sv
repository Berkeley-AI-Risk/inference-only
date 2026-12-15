// RMSNorm for Qwen hidden vectors (4096) and Q/K heads (128). Arithmetic
// order matches the independent scalar model, including the BF16 rounding
// between applying the inverse RMS and multiplying by the norm weight.
module q533_norm(
    input logic clk, live, start, head, add_residual,
    // During a hidden-vector scale the paired head engine is idle.
    // Lend its two product stages the upper half of the same residual.
    input logic sync_upper, upper_valid,
    input logic [32:0] upper_inverse,
    output logic lower_valid,
    output logic [32:0] lower_inverse,
    output logic [8:0] index,
    input logic [127:0] x, residual, weight,
    output logic [8:0] res_idx, out_idx,
    output logic res_valid, out_valid,
    output logic [127:0] res_data, out_data,
    output logic fault
);
    typedef enum logic [3:0] {IDLE, SUM, MEAN, ROOT, ROOT_WAIT, RECIP, RECIP_WAIT,
                              SCALE, DRAIN} state_t;
    state_t state;
    logic short_vector, add_mode;
    logic [10:0] elapsed;
    logic [9:0] issued, squared, consumed;
    logic [2:0] offset;
    logic [31:0] total;
    wire [9:0] groups=short_vector ? 10'd16 : 10'd512;
    wire load=state==SUM && issued<groups;
    wire scale=state==SCALE;
    wire applying=scale || state==DRAIN;
    assign index=(load || scale) ? issued[8:0] : '0;
    logic [5:0] valid;
    logic [3:0] stream;
    logic [127:0] delayed [0:3];
    logic [127:0] weight1, weight2;
    logic [255:0] squares[0:511];
    logic [127:0] values[0:511];
    wire [127:0] added;
    wire [255:0] sq_data;
    wire [7:0] bad_add, bad_square, bad_first, bad_second, add_valid;
    wire [32:0] inverse;
    wire [31:0] division;
    assign lower_valid=scale && !short_vector;
    assign lower_inverse=inverse;
    wire [32:0] multiplier=upper_valid ? upper_inverse : inverse;
    wire run_scale=scale || upper_valid;
    fNToRecFN #(8,24) rec_inverse(.in(division),.out(inverse));
    assign res_valid=live && valid[3];
    assign res_data=add_mode ? added : delayed[3];
    assign out_valid=live && stream[3];
    wire [127:0] sample=upper_valid ? x : applying ? values[index] : res_data;
    for(genvar i=0;i<8;i++) begin: lanes
        qwen_bf16_elementwise plus(.clk,.rst_n(live),.clear(1'b0),.multiply(1'b0),
            .in_valid(load),.in_ready(),.out_ready(1'b1),.a(x[16*i+:16]),.b(residual[16*i+:16]),
            .out_valid(add_valid[i]),.result(added[16*i+:16]),.out_error(bad_add[i]));
        wire [32:0] r, fp_square, rec_bf, w;
        wire [15:0] normalized;
        fNToRecFN #(8,24) cr(.in({sample[16*i+:16],16'd0}),.out(r));
        q533_product first(.clk,.live,.a(r),.b((applying || upper_valid) ? multiplier : r),
            .out_rec(fp_square),.bf(normalized),.fp_error(bad_square[i]),.bf_error(bad_first[i]));
        recFNToFN #(8,24) cs(.in(fp_square),.out(sq_data[32*i+:32]));
        fNToRecFN #(8,24) cn(.in({normalized,16'b0}),.out(rec_bf));
        fNToRecFN #(8,24) cw(.in({weight2[16*i+:16],16'b0}),.out(w));
        q533_product second(.clk,.live,.a(rec_bf),.b(w),.out_rec(),
            .bf(out_data[16*i+:16]),.fp_error(),.bf_error(bad_second[i]));
    end

    logic [8:0] wipe_idx;
    qwen_zeroize_sweep #(.DEPTH(512)) sweep(.clk,.wipe(!live),.sweep_write(),.sweep_address(wipe_idx));
    always_ff @(posedge clk) begin
        if(!live) begin
            values[wipe_idx]<=0; squares[wipe_idx]<=0;
        end else begin
            if(res_valid) values[res_idx]<=res_data;
            if(valid[5]) squares[squared[8:0]]<=sq_data;
        end
    end

    wire [31:0] next_sum;
    wire [3:0] next_offset;
    wire sum_error;
    q533_ordered8 reduce(.acc(total),.terms(squares[consumed[8:0]]),.offset,
        .next_sum,.next_offset,.fault(sum_error));

    wire [32:0] rec_total, rec_factor, rec_mean, rec_eps, rec_arg;
    wire [31:0] argument;

    logic [32:0] saved_mean;
    logic [31:0] saved_argument;
    always_ff @(posedge clk) begin
        if(!live) begin saved_mean<=0; saved_argument<=0; end
        else begin
            if(state==SUM) saved_mean<=rec_mean;
            if(state==MEAN) saved_argument<=argument;
        end
    end
    wire [4:0] mul_flags, add_flags;
    fNToRecFN #(8,24) ct(.in(total),.out(rec_total));
    fNToRecFN #(8,24) cf(.in(short_vector ? 32'h3c000000 : 32'h39800000),.out(rec_factor));
    fNToRecFN #(8,24) ce(.in(32'h358637bd),.out(rec_eps));
    mulRecFN #(8,24) mean(.control(1'b1),.a(rec_total),.b(rec_factor),.roundingMode(3'b0),
        .out(rec_mean),.exceptionFlags(mul_flags));
    addRecFN #(8,24) epsilon(.control(1'b1),.subOp(1'b0),.a(saved_mean),.b(rec_eps),.roundingMode(3'b0),
        .out(rec_arg),.exceptionFlags(add_flags));
    recFNToFN #(8,24) carg(.in(rec_arg),.out(argument));
    wire div_done, div_error;
    logic [31:0] root;
    q533_div divide(.clk,.live,.start(state==ROOT || state==RECIP),.sqrt(state==ROOT),
        .a(state==ROOT ? saved_argument : 32'h3f800000),.b(root),.value(division),.done(div_done),.fault(div_error));

    // A non-final visit to a group either crosses an exponent boundary
    // or ends immediately before one. A finite nonnegative FP32 sum can
    // increase its effective exponent at most 253 times. Thus 512+2*253
    // clocks suffice for 512 groups. A 128-word head takes at most 128
    // clocks even with no batching. Reserve fixed slots in both cases.
    always_ff @(posedge clk) begin
        if(!live) begin
            state<=IDLE; fault<=0; short_vector<=0; add_mode<=0; root<=0;
            issued<=0; squared<=0; consumed<=0; elapsed<=0; offset<=0;
            res_idx<=0; out_idx<=0; valid<=0; stream<=0; total<=0;
            weight1<=0; weight2<=0;
            for(int i=0;i<4;i++) delayed[i]<=0;
        end else begin
            valid<={valid[4:0],load};
            stream<={stream[2:0],run_scale};
            delayed[0]<=load ? x : '0;
            for(int i=1;i<4;i++) delayed[i]<=delayed[i-1];
            weight1<=run_scale ? weight : '0;
            weight2<=weight1;
            if(div_error || (res_valid && add_mode && (|bad_add || !(&add_valid))) ||
               (valid[5] && |bad_square) || (stream[1] && |bad_first) ||
               (stream[3] && |bad_second) || (start && state!=IDLE)) fault<=1;
            if(res_valid) res_idx<=res_idx+1'b1;
            if(valid[5]) squared<=squared+1'b1;
            if((sync_upper || upper_valid) && (state!=IDLE || start)) fault<=1;
            if(sync_upper) out_idx<=0;
            else if(out_valid) out_idx<=out_idx+1'b1;
            case(state)
                IDLE: if(start) begin
                    short_vector<=head; add_mode<=add_residual;
                    issued<=0; squared<=0; consumed<=0; elapsed<=0; offset<=0;
                    res_idx<=0; out_idx<=0; total<=0; state<=SUM;
                end
                SUM: begin
                    if(load) issued<=issued+1'b1;
                    if(consumed<squared) begin
                        if(sum_error) fault<=1;
                        total<=next_sum;
                        if(next_offset==8) begin
                            consumed<=consumed+1'b1; offset<=0;
                        end else offset<=next_offset[2:0];
                    end
                    elapsed<=elapsed+1'b1;
                    if(elapsed==(short_vector ? 11'd136 : 11'd1032)) begin
                        if(consumed!=groups) fault<=1;
                        state<=MEAN;
                    end
                end
                MEAN: begin
                    if(|mul_flags[4:2] || |add_flags[4:2]) fault<=1;
                    state<=ROOT;
                end
                ROOT: state<=ROOT_WAIT;
                ROOT_WAIT: if(div_done) begin root<=division; state<=RECIP; end
                RECIP: state<=RECIP_WAIT;
                RECIP_WAIT: if(div_done) begin issued<=0; state<=SCALE; end
                SCALE: begin
                    issued<=issued+1'b1;
                    if(issued+1'b1==(short_vector ? groups : 10'd256)) state<=DRAIN;
                end
                DRAIN: if(out_valid && out_idx==(short_vector ? 9'd15 : 9'd255)) state<=IDLE;
                default: fault<=1;
            endcase
        end
    end
endmodule
