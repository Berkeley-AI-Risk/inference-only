package qwen_vocabulary_order;
    typedef struct packed {logic [15:0] score; logic [17:0] token;} candidate_t;
    // Normalize signed zero for comparison. For finite BF16, reversing the
    // magnitude bits on negative numbers yields unsigned numeric ordering.
    function automatic logic [15:0] order_key(input logic [15:0] b);
        if (b[14:0]=='0) return 16'h8000;
        return b[15] ? ~b : (b ^ 16'h8000);
    endfunction
    function automatic candidate_t better(input candidate_t a,b);
        logic [15:0] ka,kb;
        ka=order_key(a.score); kb=order_key(b.score);
        if (ka==kb) return a.token<=b.token ? a : b;
        return ka>kb ? a : b;
    endfunction
endpackage

// Local greedy reduction of a completed rank's ordered vocabulary rows.
module vocabulary_winner(
    input logic clk,rst_n,clear,permit,start,
    input logic accepted,last,completed, input logic [17:0] first_row, input logic [127:0] scores,
    output logic valid, input logic ready, output logic [17:0] token, output logic [15:0] score,
    output logic fault
);
    import qwen_vocabulary_order::*;
    candidate_t lanes[8], pairs[4], halves[2], group_best, best;
    logic [7:0] nonfinite;
    for (genvar i=0;i<8;i++) begin
        assign lanes[i].token=first_row+18'(i);
        assign lanes[i].score=scores[i*16+:16];
        assign nonfinite[i]=&lanes[i].score[14:7];
    end
    for (genvar i=0;i<4;i++) assign pairs[i]=better(lanes[2*i],lanes[2*i+1]);
    for (genvar i=0;i<2;i++) assign halves[i]=better(pairs[2*i],pairs[2*i+1]);
    assign group_best=better(halves[0],halves[1]);
    logic collecting,seen,seen_last,offering,failed;
    wire live=rst_n && permit && !clear;
    wire invalid_word=accepted && (!collecting || seen_last || (|nonfinite));
    wire invalid_finish=completed && (!collecting || !(seen_last || (accepted && last)));
    assign fault=live && (failed || invalid_word || invalid_finish);
    assign valid=live && !fault && offering;
    assign token=valid ? best.token : '0;
    assign score=valid ? best.score : '0;
    always_ff @(posedge clk) begin
        if (!live) begin
            collecting<=0; seen<=0; seen_last<=0; offering<=0; failed<=0;
            best<='0; // zeroize (DESIGN.md Z20)
        end else if (fault) begin
            failed<=1; collecting<=0; offering<=0;
        end else begin
            if (valid && ready) offering<=0;
            if (start) begin
                collecting<=1; seen<=0; seen_last<=0; offering<=0;
            end
            if (accepted) begin
                best<=seen ? better(best,group_best) : group_best;
                seen<=1; seen_last<=last;
            end
            if (completed) begin collecting<=0; offering<=1; end
        end
    end
endmodule
