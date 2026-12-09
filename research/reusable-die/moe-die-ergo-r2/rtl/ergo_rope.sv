// Revision-2 RoPE angle unit (revision 2).
//
// For one position, computes Ergo's 64 interleaved-RoPE pairs (theta = 1e6, head dim 128) exactly
// as E2c's golden model (stream64.rope_tables) gets them from numpy:
//   cos_j, sin_j = bf16(float32(cos / sin(float64(pos) * inv_j)))
// with no table of positions. Bit-exact model: golden/rope_fx.py (checked against numpy at every
// position below 32,768, all 64 frequencies). Per pair:
//   S_ANG  ang = pos * M_j rounded to 53 bits (ties to even) = A * 2^ea, as float64 multiplies.
//   S_MUL  A * round(2^100 / 2pi), one bit of A per clock (53 clocks, one 154-bit adder).
//   S_COR  phase = 64 fraction bits of ang / 2pi; quadrant from the top 2 bits; 62 CORDIC
//          iterations in turns (x, y: 64 fraction bits, truncating arithmetic shifts).
//   S_OUT  round x and y once to float32 (ties to even), then to bf16 (ties to even); write pair j.
// About 120 clocks per pair, 7,700 per position: the next token's position is known a whole token
// ahead, so this runs in the shadow of the current token (one unit per die; at B > 1 one table of
// 64 pairs per user, 4 Kbit each).
module ergo_rope_angle (
    input  logic        clk, rst_n,
    input  logic        start,
    input  logic [15:0] pos,
    output logic        busy, done,
    output logic        we,
    output logic [5:0]  widx,
    output logic [15:0] wcos, wsin
);
`include "ergo_rope_consts.svh"
    typedef enum logic [2:0] {S_IDLE, S_ANG, S_MUL, S_COR, S_OUT} st_t;
    st_t st;
    logic [15:0] p_r;
    logic [5:0]  j;
    logic [52:0] A;
    int          ea;
    logic [153:0] prod;
    logic [5:0]  mi;
    logic signed [66:0] x, y;
    logic signed [65:0] z;
    logic [1:0]  quad;
    logic        zero_ph;
    logic [5:0]  it;

    // float64 product pos * M_j, rounded to 53 bits
    logic [68:0] pm;
    logic [52:0] a_rnd;
    int          e_rnd;
    always_comb begin
        int n, sh;
        logic [68:0] q, rem, half;
        pm = 69'(p_r) * 69'(ROPE_M[j]);
        n = 0; sh = 0; q = '0; rem = '0; half = '0;
        for (int k = 0; k < 69; k++) if (pm[k]) n = k + 1;
        a_rnd = 53'(pm); e_rnd = ROPE_E[j];
        if (n > 53) begin
            sh = n - 53;
            q = pm >> sh;
            rem = pm & ((69'd1 << sh) - 69'd1);
            half = 69'd1 << (sh - 1);
            if (rem > half || (rem == half && q[0])) q = q + 69'd1;
            if (q[53]) begin q = q >> 1; sh = sh + 1; end
            a_rnd = 53'(q); e_rnd = ROPE_E[j] + sh;
        end
    end

    // phase = (prod >> (36 - ea)) mod 2^64
    logic [63:0] ph;
    always_comb begin
        int r;
        r = 36 - ea;
        ph = (r >= 0) ? 64'(prod >> r) : 64'(prod << (-r));
    end

    // fixed-point (64 fraction bits, signed) -> float32 (RNE) -> bf16 (RNE)
    function automatic logic [15:0] to_bf16(input logic signed [66:0] v);
        logic s;
        logic [66:0] a, q, rem, half;
        logic [31:0] f;
        int n, sh, be;
        s = v[66];
        a = s ? 67'(-v) : 67'(v);
        n = 0;
        for (int k = 0; k < 67; k++) if (a[k]) n = k + 1;
        if (n == 0) return 16'h0000;
        sh = n - 24;
        if (sh > 0) begin
            q = a >> sh;
            rem = a & ((67'd1 << sh) - 67'd1);
            half = 67'd1 << (sh - 1);
            if (rem > half || (rem == half && q[0])) q = q + 67'd1;
            if (q[24]) begin q = q >> 1; sh = sh + 1; end
        end else q = a << (-sh);
        be = 127 + sh + 23 - 64;                                   // value = q * 2^(sh - 64), q in [2^23, 2^24)
        f = {s, 8'(be), q[22:0]};
        return 16'((f + 32'h0000_7FFF + {31'b0, f[16]}) >> 16);
    endfunction

    always_ff @(posedge clk) begin
        we <= 0; done <= 0;
        if (!rst_n) begin st <= S_IDLE; busy <= 0; end
        else case (st)
            S_IDLE: if (start) begin p_r <= pos; j <= 0; busy <= 1; st <= S_ANG; end
            S_ANG: begin
                A <= a_rnd; ea <= e_rnd;
                prod <= '0; mi <= 0; st <= S_MUL;
            end
            S_MUL: begin
                if (A[mi]) prod <= prod + (154'(ROPE_INV2PI) << mi);
                mi <= mi + 1;
                if (mi == 6'd52) st <= S_COR;
                it <= 0;
            end
            S_COR: begin
                if (it == 0) begin
                    quad <= ph[63:62]; zero_ph <= (ph == 64'd0);
                    z <= $signed({4'b0, ph[61:0]}) - $signed(66'(ROPE_T[0]));
                    x <= 67'(ROPE_X0);
                    y <= 67'(ROPE_X0);                              // iteration 0 (d = +1): y = 0 + x0
                    it <= 1;
                end else begin
                    if (!z[65]) begin x <= x - (y >>> it); y <= y + (x >>> it); z <= z - $signed(66'(ROPE_T[it])); end
                    else        begin x <= x + (y >>> it); y <= y - (x >>> it); z <= z + $signed(66'(ROPE_T[it])); end
                    it <= it + 1;
                    if (it == 6'(ROPE_NIT - 1)) st <= S_OUT;
                end
            end
            S_OUT: begin
                logic signed [66:0] c, s;
                case (quad)
                    2'd0: begin c = x;  s = y;  end
                    2'd1: begin c = -y; s = x;  end
                    2'd2: begin c = -x; s = -y; end
                    default: begin c = y; s = -x; end
                endcase
                we <= 1; widx <= j;
                wcos <= zero_ph ? 16'h3F80 : to_bf16(c);
                wsin <= zero_ph ? 16'h0000 : to_bf16(s);
                j <= j + 1;
                if (j == 6'd63) begin st <= S_IDLE; busy <= 0; done <= 1; end
                else st <= S_ANG;
            end
            default: st <= S_IDLE;
        endcase
    end
endmodule
