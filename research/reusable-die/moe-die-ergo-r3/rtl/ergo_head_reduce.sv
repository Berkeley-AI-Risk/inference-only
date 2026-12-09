// ergo_head_reduce: the board-level reduction of the eight head candidates, done on every die (revision 3, worker
// the design team; DESIGN.md section 2, "After the last layer", stage 3).
//
// After the head region each die holds one candidate: its largest accumulator (lower local index on ties), the
// head region's bound on that die, and the local index. The stage-3 collective gathers ONE WORD per die:
//     word[47:0]   accumulator, 48-bit two's complement
//     word[63:48]  the region bound (the "mat" header MSB over the rows the die holds), 16-bit two's complement
//     word[78:64]  local index, 0 .. 32,767
//     word[255:79] zero (ignored here)
// (golden/die_model.py packs it so: `cw`.) The value of die d's candidate is acc_d * 2^(bound_d + c) with the same
// c on every die (the token's exponent and the accumulator width), so the candidates are compared as
// acc_d * 2^bound_d: EXACTLY, for any two bounds (a difference of 48 or more is decided by the sign of the
// accumulator with the larger bound, which a shift by 48 against a 48-bit number reproduces). The winner is the
// largest value, the lower rank on ties; the token id is rank * 32,768 + index.
//
// The unit reads the eight words itself from ergo_gather_seq's read port: on `start` (one clock, after the
// stage-3 collective's `done`) it is busy for 8 * (RD_LAT + 4) clocks and drives rd_origin = 0 .. 7, rd_idx = 0;
// the die top must give it the sequencer's read port while busy is high. RD_LAT is the read latency in clocks
// (ergo_gather_seq: 2). tok_valid stays high with tok until the next start or clear.
// `clear` (the die top: !run_enable) drops everything. Single-rail: one upset in the best-so-far registers or the
// state changes the token; the egress gate in ergo_controls is the only control after this unit.
module ergo_head_reduce #(parameter int RD_LAT = 2) (
    input  logic clk, rst_n, clear,
    input  logic start,
    output logic busy,
    output logic [2:0] rd_origin, output logic [6:0] rd_idx,
    /* verilator lint_off UNUSEDSIGNAL */
    input  logic [255:0] rd_data,                 // bits 255:79 are not used
    /* verilator lint_on UNUSEDSIGNAL */
    output logic tok_valid, output logic [17:0] tok,
    // the winner, for the testbench and the die top's records
    output logic [2:0] win_rank, output logic signed [47:0] win_acc, output logic signed [15:0] win_bound
);
    if (RD_LAT < 1 || RD_LAT > 7) begin: bad_lat $fatal(1, "ergo_head_reduce: RD_LAT 1..7"); end
    typedef enum logic [2:0] {H_IDLE, H_READ, H_CAP, H_SHIFT, H_CMP, H_NEXT} state_t;
    state_t state;
    logic [2:0] r, wait_n;
    logic have;
    logic signed [47:0] c_acc, b_acc;
    logic signed [15:0] c_bound, b_bound;
    logic [14:0] c_idx, b_idx;
    logic [2:0] b_rank;
    logic signed [16:0] diff;                      // c_bound - b_bound
    logic signed [95:0] x, y;                      // the candidate and the best so far at a common exponent
    wire diff_neg = diff[16];
    wire [16:0] diff_abs = diff_neg ? 17'(-diff) : 17'(diff);
    wire [5:0] sh = diff_abs > 17'd48 ? 6'd48 : diff_abs[5:0];
    wire signed [95:0] c_ext = 96'(c_acc), b_ext = 96'(b_acc);
    wire gt = x > y, eq = x == y;
    assign busy = state != H_IDLE;
    assign rd_origin = r;
    assign rd_idx = 7'd0;
    assign tok = tok_valid ? {b_rank, b_idx} : '0;
    assign win_rank = b_rank; assign win_acc = b_acc; assign win_bound = b_bound;
    always_ff @(posedge clk) begin
        if (!rst_n || clear) begin
            state <= H_IDLE; tok_valid <= 1'b0; have <= 1'b0; r <= '0; wait_n <= '0;
            b_acc <= '0; b_bound <= '0; b_idx <= '0; b_rank <= '0; c_acc <= '0; c_bound <= '0; c_idx <= '0;
            diff <= '0; x <= '0; y <= '0;
        end else case (state)
            H_IDLE: if (start) begin tok_valid <= 1'b0; have <= 1'b0; r <= '0; wait_n <= '0; state <= H_READ; end
            H_READ: if (int'(wait_n) == RD_LAT - 1) state <= H_CAP; else wait_n <= wait_n + 1'b1;   // rd_data is valid in H_CAP
            H_CAP: begin
                c_acc <= rd_data[47:0]; c_bound <= rd_data[63:48]; c_idx <= rd_data[78:64];
                diff <= 17'($signed(rd_data[63:48])) - 17'(b_bound);
                state <= H_SHIFT;
            end
            H_SHIFT: begin
                x <= diff_neg ? c_ext : c_ext <<< sh;
                y <= diff_neg ? b_ext <<< sh : b_ext;
                state <= H_CMP;
            end
            H_CMP: begin
                if (!have || gt || (eq && r < b_rank)) begin b_acc <= c_acc; b_bound <= c_bound; b_idx <= c_idx; b_rank <= r; end
                have <= 1'b1;
                state <= H_NEXT;
            end
            H_NEXT: begin
                wait_n <= '0;
                if (r == 3'd7) begin tok_valid <= 1'b1; state <= H_IDLE; end
                else begin r <= r + 1'b1; state <= H_READ; end
            end
            default: state <= H_IDLE;
        endcase
    end
endmodule
