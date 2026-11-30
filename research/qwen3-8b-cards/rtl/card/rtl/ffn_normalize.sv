// Local ordered Qwen post-attention RMSNorm. Bank zero supplies exactly 32
// authenticated model lines. Their indices and completion are checked before
// any residual enters the arithmetic. One input group holds eight BF16s.
module ffn_normalize(
    input logic clk,rst_n,clear,start,
    input logic weight_valid,weight_complete,input logic [4:0] weight_index,
    input logic [2047:0] weight_data,
    input logic in_valid,output logic in_ready,input logic [127:0] residual,
    output logic out_valid,input logic out_ready,output logic [127:0] normalized,
    output logic fault
);
    typedef enum logic [1:0] {IDLE,WEIGHTS,RUN,FAILED} state_t;
    state_t state;
    wire live=rst_n && !clear;
    logic [5:0] written;
    wire bad_line=weight_valid && (written>=32 || weight_index!=written[4:0]);
    wire bad_count=weight_complete && (written+6'(weight_valid)!=32);
    logic [9:0] groups;
    logic [2:0] lane;
    logic held;
    logic [127:0] activations,weights;
    logic scalar_ready,scalar_valid,scalar_error;
    logic [11:0] scalar_index;
    logic [15:0] scalar_result;
    logic [12:0] produced;
    logic [127:0] packed_result;
    logic packed_valid;
    wire bad_result=scalar_valid && (scalar_error || produced>=4096 || scalar_index!=produced[11:0]);
    assign fault=live && (state==FAILED || (state==WEIGHTS && (bad_line || bad_count)) ||
                          (state==RUN && bad_result));
    wire running=live && state==RUN && !fault;
    assign in_ready=running && groups<512 && (!held || (scalar_ready && (&lane)));
    wire accept=in_valid && in_ready;
    // Read only the selected group on the input edge. The model stream writes
    // one 256-byte line per transfer and the arithmetic consumes 16 bytes at a time.
    logic [2047:0] weight_mem[0:31];
    // Zeroize (DESIGN.md Z24)
    logic zeroize_write; logic [4:0] zeroize_address;
    qwen_zeroize_sweep #(.DEPTH(32)) zeroize_sweep(.clk,.wipe(!live),.sweep_write(zeroize_write),.sweep_address(zeroize_address));
    always_ff @(posedge clk) begin
        if (!live) begin
            activations<='0; weights<='0;
            if (zeroize_write) weight_mem[zeroize_address]<='0;
        end else begin
            if (state==WEIGHTS && weight_valid && !bad_line)
                weight_mem[weight_index]<=weight_data;
            if (accept) begin
                activations<=residual;
                weights<=weight_mem[groups[8:4]][128*groups[3:0]+:128];
            end
        end
    end
    assign out_valid=running && packed_valid;
    assign normalized=out_valid ? packed_result : '0;
    wire take_scalar=running && (!packed_valid || out_ready);
    qwen_rms_norm arithmetic(.clk,.rst_n,.clear(clear || state==FAILED),
        .start(state==WEIGHTS && weight_complete && !fault),.head_mode(1'b0),
        .in_valid(held && state==RUN),.in_ready(scalar_ready),
        .activation(activations[16*lane+:16]),.norm_weight(weights[16*lane+:16]),
        .out_valid(scalar_valid),.out_ready(take_scalar),.out_index(scalar_index),
        .result(scalar_result),.out_error(scalar_error),.busy());
    always_ff @(posedge clk) begin
        if (!live) begin state<=IDLE; held<=0; packed_valid<=0; packed_result<='0; end
        else if (fault) begin state<=FAILED; held<=0; packed_valid<=0; end
        else case (state)
            IDLE: if (start) begin
                state<=WEIGHTS; written<=0; groups<=0; lane<=0; held<=0;
                produced<=0; packed_valid<=0;
            end
            WEIGHTS: begin
                if (weight_valid) written<=written+1'b1;
                if (weight_complete) state<=RUN;
            end
            RUN: begin
                if (held && scalar_ready) begin
                    lane<=lane+1'b1;
                    if (&lane) held<=0;
                end
                if (accept) begin held<=1; lane<=0; groups<=groups+1'b1; end
                if (out_valid && out_ready) begin
                    packed_valid<=0;
                    if (produced==4096) state<=IDLE;
                end
                if (scalar_valid && take_scalar) begin
                    packed_result[16*produced[2:0]+:16]<=scalar_result;
                    produced<=produced+1'b1;
                    if (&produced[2:0]) packed_valid<=1;
                end
            end
            default: ;
        endcase
    end
endmodule
