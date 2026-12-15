// PRIVATE single-head softmax for a sequencer-owned length 1..32768.
// Three streaming passes: finite BF16 scores/max, exp/max-distance plus exact
// carry-save sum, then FP32 reciprocal scaling and BF16 probabilities.
// No host addresses, logits or configurable arithmetic operation is exposed.
module qwen_softmax #(
    parameter EXP_ROM_FILE="softmax-exp2.hex",
    parameter PRIVATE_READY_STATE_ONLY=1,
    parameter PRIVATE_STREAM_STATE_ONLY=1
) (
    input wire clk, input wire [10:0] sweep,
    input wire rst_n,
    input wire clear,
    input wire start_valid,
    output wire start_ready,
    input wire [15:0] context_length,
    input wire in_valid,
    output wire in_ready,
    input wire [31:0] score,
    output wire out_valid,
    input wire out_ready,
    output wire [14:0] out_index,
    output wire out_last,
    output wire [31:0] probability,
    output wire out_error
);
    localparam [3:0] IDLE=0,LOAD=1,EXP_READ=2,EXP_DRAIN=3,SUM_LOW=4,SUM_HIGH=5,
        SUM_ROUND=6,RECIP_START=7,RECIP_WAIT=8,PROB_READ=9,PROB_DRAIN=10,ERROR=11;
    reg [3:0] state;
    reg [15:0] length,load_count,prob_read_count;
    reg [15:0] maximum;
    reg [15:0] arrival_count, tracked_maximum, pending_maximum;
    reg [31:0] pending_score;
    reg pending_second;
    reg pending_valid, pending_nonfinite, pending_new_maximum;
    wire alive=rst_n && !clear;
    // PRIVATE readiness cofactor: the attention parent already gates
    // START by reset/CLEAR. Only its fixed instantiation selects this.
    assign start_ready=state==IDLE && (PRIVATE_READY_STATE_ONLY || alive);
    // PRIVATE stream cofactor: the fixed parent gates RUN transfers
    // by reset/CLEAR; synchronous child reset still dominates updates.
    assign in_ready=state==LOAD && arrival_count<length &&
        !(pending_valid && pending_nonfinite) && (PRIVATE_STREAM_STATE_ONLY || alive);
    wire arrival=in_valid && in_ready;
    // Compare against the newest accepted maximum, including the previous
    // score while it commits. The bank write and replay use registered flags.
    function automatic bit greater(input [15:0] a,b);
        greater=(a[15]!=b[15]) ? !a[15] : (a[15] ? a[14:0]<b[14:0] : a[14:0]>b[14:0]);
    endfunction
    wire arrival_second=arrival_count!=0 && arrival_count+16'd1<length;
    wire first_raises=arrival_count==0 || greater(score[15:0],tracked_maximum);
    wire [15:0] first_maximum=first_raises ? score[15:0] : tracked_maximum;
    // Compare the second slot to both possible winners concurrently.
    // Strict comparisons keep the original tie rule, including signed zero.
    wire second_beats_first=greater(score[31:16],score[15:0]);
    wire second_beats_old=greater(score[31:16],tracked_maximum);
    wire second_raises=arrival_second && (first_raises ? second_beats_first : second_beats_old);
    wire [15:0] arrival_maximum=second_raises ? score[31:16] : first_maximum;
    wire arrival_new_maximum=first_raises || second_raises;
    wire input_accept=state==LOAD && pending_valid;
    wire score_nonfinite=pending_nonfinite;

    always @(posedge clk) begin
        if(!alive || state!=LOAD) begin
            arrival_count<=0;
            pending_valid<=0;
        end else begin
            pending_valid<=arrival;
            if(arrival) begin
                arrival_count<=arrival_count+(arrival_second ? 16'd2 : 16'd1);
                if(arrival_new_maximum) tracked_maximum<=arrival_maximum;
            end
        end
        if(!rst_n) begin
            tracked_maximum<=0;pending_maximum<=0;pending_score<=0;
            pending_second<=0;pending_nonfinite<=0;pending_new_maximum<=0;
        end else if(arrival && alive) begin
            pending_score<=score;
            pending_nonfinite<=(&score[14:7]) || (arrival_second && (&score[30:23]));
            pending_second<=arrival_second;
            pending_maximum<=arrival_maximum;
            pending_new_maximum<=arrival_new_maximum;
        end
    end

    // Each bank owns one parity of the original position index. Score load
    // and probability output are still scalar. Only the middle pass is wide.
    reg [13:0] exp_read_pair, sample_pair;
    wire [15:0] last_position = length - 16'd1;
    wire [13:0] last_pair = last_position[14:1];
    // Replay from score zero whenever a newly accepted score changes the maximum.
    // Only previously written pairs can issue while the score store is loading.
    wire new_maximum = input_accept && pending_new_maximum;
    // Receive final position first, followed by chronological history.
    // The early sweep can read only the contiguous history already written.
    wire [15:0] history_loaded = load_count==0 ? 0 : load_count-16'd1;
    wire [15:0] score_position = load_count==0 ? last_position : history_loaded;
    wire prefix_ready = {2'b0,exp_read_pair} < (history_loaded >> 1);
    wire exp_issue = alive && (state==EXP_READ ||
        (state==LOAD && !new_maximum && prefix_ready));
    reg score_sample_valid;
    reg [1:0] distance_valid;
    reg [13:0] distance_pair [0:1];
    reg [13:0] exp_pair [0:8];
    wire [32:0] maximum_rec;
    fNToRecFN #(8,24) decode_maximum(.in({maximum,16'b0}),.out(maximum_rec));
    wire [1:0] exp_ready, exp_valid, exp_fault, distance_fault;
    wire [164:0] exp_integer [0:1];
    wire [31:0] probability_word [0:1];
    wire probability_issue;

    wire middle_pass = (state==LOAD || state==EXP_READ || state==EXP_DRAIN) && alive;
    reg provisional_fault;
    wire arithmetic_fault = (|exp_fault) || (|distance_fault);
    for (genvar bank=0; bank<2; bank++) begin : exp_bank
        reg [15:0] score_sample;
        reg [31:0] read_word;
        wire [32:0] negative_score_rec, distance_rec;
        wire [31:0] distance_bits, exp_bits;
        wire distance_error, exp_error;
        // An odd-length context has only its even position in the last pair.
        wire occupied = bank==0 || distance_pair[1]!=last_pair || last_position[0];
        wire issue_distance = distance_valid[1] && occupied;
        fNToRecFN #(8,24) decode_score(.in({!score_sample[15],score_sample[14:0],16'b0}),.out(negative_score_rec));
        qwen_fp32_add_stage distance(.clk(clk),.rst_n(rst_n),.advance(alive),.a(maximum_rec),.b(negative_score_rec),
            .in_error(1'b0),.result(distance_rec),.out_error(distance_error));
        recFNToFN #(8,24) encode_distance(.in(distance_rec),.out(distance_bits));
        qwen_exp_negative #(.ROM_FILE(EXP_ROM_FILE)) exponential(
            .clk(clk),.rst_n(rst_n),.clear(clear || new_maximum || state==IDLE || state==ERROR),
            .in_valid(issue_distance),.in_ready(exp_ready[bank]),.distance(distance_bits),
            .out_valid(exp_valid[bank]),.out_ready(1'b1),.result(exp_bits),.out_error(exp_error));
        assign distance_fault[bank] = issue_distance && distance_error && distance_bits!=32'h7f800000;
        assign exp_fault[bank] = exp_valid[bank] && (exp_error || exp_bits>32'h3f800000);
        assign exp_integer[bank] = !exp_valid[bank] ? 165'b0 :
            exp_bits[30:23]==0 ? {142'b0,exp_bits[22:0]} :
            ({141'b0,1'b1,exp_bits[22:0]} << (exp_bits[30:23]-1'b1));
        // The current score arrives alone. Each subsequent full transfer
        // writes one chronological score to each parity bank.
        wire first_slot=score_position[0]==1'(bank);
        overlap_score_store score_store(.wipe(!rst_n),.sweep(sweep),.clk(clk),.flush(!alive || state==IDLE || state==ERROR),
            .wr(alive && input_accept && (first_slot || pending_second)),.rd(exp_issue),
            .wa(score_position[14:1]),.ra(exp_read_pair),
            .din(first_slot ? pending_score[15:0] : pending_score[31:16]),.dout(score_sample));
        softmax_store #(32,14) exp_store(.wipe(!rst_n),.sweep(sweep),.clk(clk),.wr(middle_pass && exp_valid[bank]),.rd(probability_issue && (bank==0 || prob_read_count+16'd1<length)),
            .wa(exp_pair[8]),.ra(prob_read_count[14:1]),.din(exp_bits),.dout(read_word));
        assign probability_word[bank] = read_word;
    end

    // Two 3:2 compressors add both exact multiples of 2^-149 to the
    // existing carry-save state. There is still just one denominator round.
    reg [164:0] sum_bits,carry_bits;
    function automatic [164:0] majority(input [164:0] a,b,c);
        majority=(a & b) | (a & c) | (b & c);
    endfunction
    wire [164:0] partial_sum=sum_bits ^ carry_bits ^ exp_integer[0];
    wire [164:0] partial_carry=majority(sum_bits,carry_bits,exp_integer[0]) << 1;
    reg [96:0] low_sum;
    wire [69:0] high_sum={1'b0,sum_bits[164:96]}+{1'b0,carry_bits[164:96]}+{{69{1'b0}},low_sum[96]};
    reg [164:0] exact_total;
    reg [31:0] denominator;
    function automatic [31:0] round_total(input [164:0] total);
        integer i;
        reg [3:0] exponent;
        reg [164:0] shifted;
        reg [24:0] window,rounded;
        reg sticky;
        reg [7:0] biased;
        begin
            exponent=0;
            for(i=0;i<16;i=i+1)if(total[149+i])exponent=4'(i);
            shifted=total >> (8'd125+{4'b0,exponent});window=shifted[24:0];
            shifted=total << (8'd40-{4'b0,exponent});sticky=|shifted;
            rounded={1'b0,window[24:1]}+{{24{1'b0}},(window[0] && (sticky || window[1]))};
            biased=8'd127+{4'b0,exponent}+{7'b0,rounded[24]};
            round_total={1'b0,biased,(rounded[24] ? rounded[23:1] : rounded[22:0])};
        end
    endfunction
    wire [32:0] denominator_rec,one_rec,quotient;
    reg [32:0] inverse;
    wire divide_ready,divide_valid,unused_sqrt;
    wire [4:0] divide_flags;
    // HardFloat uses an asynchronous reset. Never drive it directly from a
    // multi-bit state decode: RECIP_START (7) -> RECIP_WAIT (8) can momentarily
    // decode IDLE/ERROR after routing and cancel an accepted division. The
    // registered level is released well before RECIP_START; CLEAR withdraws
    // public validity immediately and resets the divider at the next edge.
    (* DONT_TOUCH="yes" *) reg divide_reset_n_q;
    always @(posedge clk)
        divide_reset_n_q<=alive && state!=IDLE && state!=ERROR;
    fNToRecFN #(8,24) decode_denominator(.in(denominator),.out(denominator_rec));
    fNToRecFN #(8,24) decode_one(.in(32'h3f800000),.out(one_rec));
    w4_divSqrtRecFN_small #(8,24,0) divide(
        .nReset(divide_reset_n_q),.clock(clk),.control(1'b1),.inReady(divide_ready),
        .inValid(state==RECIP_START && alive),.sqrtOp(1'b0),.a(one_rec),.b(denominator_rec),
        .roundingMode(3'b000),.outValid(divide_valid),.sqrtOpOut(unused_sqrt),
        .out(quotient),.exceptionFlags(divide_flags));

    reg [3:0] probability_valid;
    reg [14:0] probability_index [0:3];
    reg [31:0] output_probability;
    reg [1:0] probability_error;
    wire probability_state=state==PROB_READ || state==PROB_DRAIN;
    wire probability_advance=probability_state && (!probability_valid[3] || out_ready) && alive;
    assign probability_issue=state==PROB_READ && probability_advance;
    wire [31:0] product_bf16;
    wire [1:0] probability_bad;
    for(genvar p=0;p<2;++p) begin:scale
        wire [32:0] exp_sample_rec,product;
        wire product_error;
        wire [16:0] rec_probability;
        wire [4:0] flags;
        fNToRecFN #(8,24) decode(.in(probability_word[p]),.out(exp_sample_rec));
        w4_qwen_fp32_mul_stage multiply(.clk(clk),.rst_n(rst_n),.advance(probability_advance),.a(exp_sample_rec),
            .b(inverse),.in_error(1'b0),.result(product),.out_error(product_error));
        recFNToRecFN #(8,24,8,8) narrow(.control(1'b1),.in(product),.roundingMode(3'b000),
            .out(rec_probability),.exceptionFlags(flags));
        recFNToFN #(8,8) encode(.in(rec_probability),.out(product_bf16[p*16+:16]));
        assign probability_bad[p]=product_error || (|flags[4:2]) || product_bf16[p*16+:16]>16'h3f80;
    end
    assign out_valid=(PRIVATE_STREAM_STATE_ONLY || alive) && ((probability_state && probability_valid[3]) || state==ERROR);
    assign out_index=state==ERROR ? 15'b0 : probability_index[3];
    wire has_second={1'b0,out_index}+16'd1<length;
    assign out_last=state==ERROR || {1'b0,out_index}+16'd2>=length;
    assign probability=state==ERROR ? 32'b0 : {has_second ? output_probability[31:16] : 16'b0,output_probability[15:0]};
    assign out_error=state==ERROR || probability_error[0] || (has_second && probability_error[1]);

    integer i;
    always @(posedge clk) begin
        if(!rst_n || clear)begin
            state<=IDLE;length<=0;load_count<=0;exp_read_pair<=0;prob_read_count<=0;maximum<=0;
            score_sample_valid<=0;distance_valid<=0;probability_valid<=0;
            sum_bits<=0;carry_bits<=0;low_sum<=0;exact_total<=0;denominator<=0;inverse<=0;
            output_probability<=0;probability_error<=0;provisional_fault<=0;
            sample_pair<=0;
            for(i=0;i<2;i=i+1)distance_pair[i]<=0;
            for(i=0;i<9;i=i+1)exp_pair[i]<=0;
            for(i=0;i<4;i=i+1)probability_index[i]<=0;
        end else begin
            score_sample_valid<=exp_issue;sample_pair<=exp_read_pair;
            distance_valid<={distance_valid[0],score_sample_valid};
            distance_pair[0]<=sample_pair;distance_pair[1]<=distance_pair[0];
            if(&exp_ready)begin
                exp_pair[0]<=distance_pair[1];
                for(i=1;i<9;i=i+1)exp_pair[i]<=exp_pair[i-1];
            end
            if(probability_advance)begin
                probability_valid<={probability_valid[2:0],probability_issue};
                probability_index[0]<=prob_read_count[14:0];
                for(i=1;i<4;i=i+1)probability_index[i]<=probability_index[i-1];
                output_probability<=product_bf16;
                probability_error<=probability_bad;
            end
            if(exp_issue)exp_read_pair<=exp_read_pair+1'b1;
            if(middle_pass && exp_valid[0])begin
                sum_bits<=partial_sum ^ partial_carry ^ exp_integer[1];
                carry_bits<=majority(partial_sum,partial_carry,exp_integer[1]) << 1;
            end
            if((input_accept && score_nonfinite) ||
               ((state==EXP_READ || state==EXP_DRAIN) && (arithmetic_fault || provisional_fault)))
                state<=ERROR;
            else case(state)
                IDLE: begin
                    score_sample_valid<=0;distance_valid<=0;probability_valid<=0;probability_error<=0;
                    if(start_valid)begin
                        length<=context_length;load_count<=0;exp_read_pair<=0;prob_read_count<=0;
                        sum_bits<=0;carry_bits<=0;maximum<=0;provisional_fault<=0;
                        state<=context_length==0 || context_length>16'd32768 ? ERROR : LOAD;
                    end
                end
                LOAD:begin
                    if(new_maximum)begin
                        maximum<=pending_maximum;
                        exp_read_pair<=0;score_sample_valid<=0;distance_valid<=0;
                        sum_bits<=0;carry_bits<=0;provisional_fault<=0;
                    end else if(arithmetic_fault)provisional_fault<=1;
                    if(input_accept)begin
                        load_count<=load_count+(pending_second ? 16'd2 : 16'd1);
                        if(load_count+(pending_second ? 16'd2 : 16'd1)==length)state<=EXP_READ;
                    end
                end
                EXP_READ,EXP_DRAIN:begin
                    if(exp_issue && exp_read_pair==last_pair)state<=EXP_DRAIN;
                    if(exp_valid[0] && exp_pair[8]==last_pair)state<=SUM_LOW;
                end
                SUM_LOW:begin low_sum<={1'b0,sum_bits[95:0]}+{1'b0,carry_bits[95:0]};state<=SUM_HIGH;end
                SUM_HIGH:begin
                    exact_total<={high_sum[68:0],low_sum[95:0]};state<=high_sum[69] ? ERROR : SUM_ROUND;
                end
                SUM_ROUND:begin
                    denominator<=round_total(exact_total);
                    state<=exact_total[164:149]==0 || (exact_total[164] && |exact_total[163:0]) ? ERROR : RECIP_START;
                end
                RECIP_START:if(divide_ready)state<=RECIP_WAIT;
                RECIP_WAIT:if(divide_valid)begin
                    inverse<=quotient;state<=|divide_flags[4:2] ? ERROR : PROB_READ;
                end
                PROB_READ,PROB_DRAIN:begin
                    if(probability_issue)begin
                        prob_read_count<=prob_read_count+16'd2;
                        if(prob_read_count+16'd2>=length)state<=PROB_DRAIN;
                    end
                    if(out_valid && out_ready && out_last)state<=IDLE;
                end
                ERROR:if(out_ready)state<=IDLE;
                default:state<=ERROR;
            endcase
        end
    end
    wire unused_flags=^divide_flags[1:0];
endmodule
