`timescale 1ns/1ps
// The core writes each completed signed Q16 logit in ascending token order.
// Only the final selected token can advance the committed generator state.
module stories260k_sampler (
    input  wire clk, rst_n, clear, seed_write,
    input  wire [127:0] seed_in,
    input  wire score_write,
    input  wire [8:0] score_index,
    input  wire signed [39:0] score,
    output wire busy, done,
    output wire [8:0] token
);
    localparam [3:0] IDLE=0, READ_SCORE=1, GAP=2, LOOKUP=3, SUM=4,
                     DRAW_SUM=5, DRAW_ROT=6, MULTIPLY=7, READ_MASS=8, CROSS=9;
    reg [3:0] phase;
    reg [8:0] row, selected;
    reg signed [39:0] maximum;
    // After visiting a row in the mass pass its entry contains the Q30 mass.
    reg [39:0] rows [0:511];
    reg [39:0] row_data, difference, total, prefix, target_work;
    // The immutable initializer uses eight hex digits. Its masses fit in 31 bits.
    reg [31:0] exp_rom [0:4095];
    initial $readmemh("sample-exp.hex", exp_rom);
    reg [30:0] mass;
    reg [63:0] seed_lo, seed_hi, state_lo, state_hi, sum_words, draw_bits;
    reg [5:0] bit_index;

    wire live = rst_n && !clear;
    assign busy = phase != IDLE;
    assign done = live && phase == CROSS && row == 9'd511;
    wire [39:0] next_prefix = prefix + row_data;
    wire crosses = prefix <= target_work && next_prefix > target_work;
    assign token = crosses ? row : selected;
    wire [63:0] mix = state_hi ^ state_lo;
    wire [40:0] product_step = {1'b0,target_work} +
                                (draw_bits[0] ? {1'b0,total} : 41'd0);
    wire [63:0] new_lo = seed_in == 128'd0 ? 64'd1 : seed_in[63:0];

    always @(posedge clk) begin
        if (live && (phase == READ_SCORE || phase == READ_MASS))
            row_data <= rows[row];
        if (live && score_write)
            rows[score_index] <= score;
        else if (live && phase == SUM)
            rows[row] <= {9'd0,mass};
        if (live && phase == LOOKUP) begin
            if (difference[39:20] == 0)
                mass <= exp_rom[difference[19:8]][30:0];
            else
                mass <= 0;
        end
    end

    always @(posedge clk) begin
        if (!rst_n) begin
            seed_lo <= 1; seed_hi <= 0;
            state_lo <= 1; state_hi <= 0;
        end else if (clear) begin
            state_lo <= seed_lo; state_hi <= seed_hi;
        end else if (seed_write) begin
            seed_lo <= new_lo; seed_hi <= seed_in[127:64];
            state_lo <= new_lo; state_hi <= seed_in[127:64];
        end else if (done) begin
            state_lo <= {state_lo[14:0],state_lo[63:15]} ^ mix ^ (mix << 21);
            state_hi <= {mix[35:0],mix[63:36]};
        end
    end

    always @(posedge clk) begin
        if (!live) begin
            phase <= IDLE;
        end else case (phase)
            IDLE: if (score_write) begin
                if (score_index == 0 || score > maximum) maximum <= score;
                if (score_index == 511) begin
                    row <= 0; total <= 0; phase <= READ_SCORE;
                end
            end
            READ_SCORE: phase <= GAP;
            GAP: begin difference <= maximum - $signed(row_data); phase <= LOOKUP; end
            LOOKUP: phase <= SUM;
            SUM: begin
                total <= total + {9'd0,mass};
                row <= row + 1'b1;
                phase <= row == 511 ? DRAW_SUM : READ_SCORE;
            end
            DRAW_SUM: begin sum_words <= state_lo + state_hi; phase <= DRAW_ROT; end
            DRAW_ROT: begin
                draw_bits <= {sum_words[46:0],sum_words[63:47]} + state_lo;
                bit_index <= 0; target_work <= 0; phase <= MULTIPLY;
            end
            MULTIPLY: begin
                // After k low bits, work = floor((draw mod 2^k) * total / 2^k).
                target_work <= product_step[40:1];
                draw_bits <= draw_bits >> 1; bit_index <= bit_index + 1'b1;
                if (bit_index == 63) begin
                    prefix <= 0; row <= 0; selected <= 0; phase <= READ_MASS;
                end
            end
            READ_MASS: phase <= CROSS;
            CROSS: begin
                prefix <= next_prefix;
                if (crosses) selected <= row;
                row <= row + 1'b1;
                phase <= row == 511 ? IDLE : READ_MASS;
            end
            default: phase <= IDLE;
        endcase
    end
endmodule
