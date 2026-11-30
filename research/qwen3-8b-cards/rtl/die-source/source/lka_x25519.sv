// internal review. X25519 (RFC 7748 section 5) on 256-bit integers: result = X25519(scalar, u).
// The scalar is clamped and bit 255 of u is masked here, as RFC 7748 decodes them.
// Field arithmetic mod p = 2^255-19 on partially reduced values below 2^256:
//   add: a+b folded; sub: a+4p-b folded; mul: MSB-first Horner over DIGIT-bit digits of b,
//   folding 2^255 = 19 after every digit (acc < 2^256 is kept as an invariant), so one
//   multiplication takes 256/DIGIT+1 clocks on one 256 x DIGIT multiplier.
// The ladder is the RFC's 18-operation step; inversion is z^(p-2) by square-and-multiply.
// The result is canonical (below p). done pulses for one clock with result valid; all field
// registers, the clamped scalar and the multiplier state are zeroed in that clock, on clear
// and on reset, so no ephemeral scalar or shared secret stays in the engine.
module lka_x25519 #(parameter int DIGIT = 32) (
    input  logic clk, rst_n, clear,
    input  logic start,
    input  logic [255:0] scalar, u,
    output logic busy, done,
    output logic [255:0] result
);
    localparam int ND = 256 / DIGIT;
    localparam logic [255:0] P = 256'h7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed;
    localparam logic [255:0] PM2 = P - 256'd2;
    localparam logic [255:0] A24 = 256'd121665;
    localparam logic [257:0] P4 = {P, 2'b00};
    if (ND * DIGIT != 256 || DIGIT < 8 || DIGIT > 128) initial $fatal(1, "DIGIT must divide 256");

    // Register file: 0 x1, 1 x2, 2 z2, 3 x3, 4 z3, 5 t0, 6 t1, 7 t2, 8 t3; source 9 is a24.
    localparam logic [3:0] X1=0, X2=1, Z2=2, X3=3, Z3=4, T0=5, T1=6, T2=7, T3=8, KA24=9;
    localparam logic [1:0] ADD=0, SUB=1, MUL=2;
    logic [255:0] rf [0:8];
    typedef enum logic [2:0] {IDLE, STEP, INV_COPY, INV, LAST, CANON, FIN} phase_t;
    phase_t phase;
    logic [255:0] k;
    logic [7:0] t;
    logic [4:0] pc;      // STEP: 0 = conditional swap, 1..18 = ladder operations
    logic inv_mul;       // INV: 0 = square, 1 = multiply by z2
    logic swap;
    logic mul_busy;
    logic [255:0] ma, mb, acc;
    logic [3:0] mdst;
    localparam int JW = $clog2(ND+1);
    logic [JW-1:0] j;

    function automatic logic [255:0] fold260(input logic [259:0] x);
        return 256'(x[254:0]) + 256'(x[259:255]) * 256'd19;
    endfunction
    function automatic logic [255:0] horner(input logic [255:0] a_acc, a, input logic [DIGIT-1:0] d);
        logic [256+DIGIT:0] tt;
        tt = {1'b0, a_acc, {DIGIT{1'b0}}} + (257+DIGIT)'(a * d);
        return 256'(tt[254:0]) + 256'(tt[256+DIGIT:255]) * 256'd19;
    endfunction
    function automatic logic [255:0] canon(input logic [255:0] x);
        logic [255:0] y;
        y = x >= P ? x - P : x;
        return y >= P ? y - P : y;
    endfunction

    // Current operation.
    logic [1:0] op;
    logic [3:0] dst, sa, sb;
    always_comb begin
        op = ADD; dst = T0; sa = X2; sb = Z2;
        case (phase)
            STEP: case (pc)
                5'd1:  begin op=ADD; dst=T0; sa=X2; sb=Z2; end   // A
                5'd2:  begin op=SUB; dst=T1; sa=X2; sb=Z2; end   // B
                5'd3:  begin op=ADD; dst=T2; sa=X3; sb=Z3; end   // C
                5'd4:  begin op=SUB; dst=T3; sa=X3; sb=Z3; end   // D
                5'd5:  begin op=MUL; dst=T3; sa=T3; sb=T0; end   // DA
                5'd6:  begin op=MUL; dst=T2; sa=T2; sb=T1; end   // CB
                5'd7:  begin op=ADD; dst=X3; sa=T3; sb=T2; end
                5'd8:  begin op=SUB; dst=Z3; sa=T3; sb=T2; end
                5'd9:  begin op=MUL; dst=X3; sa=X3; sb=X3; end   // x3 = (DA+CB)^2
                5'd10: begin op=MUL; dst=Z3; sa=Z3; sb=Z3; end
                5'd11: begin op=MUL; dst=Z3; sa=Z3; sb=X1; end   // z3 = x1 (DA-CB)^2
                5'd12: begin op=MUL; dst=T0; sa=T0; sb=T0; end   // AA
                5'd13: begin op=MUL; dst=T1; sa=T1; sb=T1; end   // BB
                5'd14: begin op=MUL; dst=X2; sa=T0; sb=T1; end   // x2 = AA BB
                5'd15: begin op=SUB; dst=T1; sa=T0; sb=T1; end   // E
                5'd16: begin op=MUL; dst=T2; sa=T1; sb=KA24; end
                5'd17: begin op=ADD; dst=T2; sa=T2; sb=T0; end   // AA + a24 E
                5'd18: begin op=MUL; dst=Z2; sa=T1; sb=T2; end   // z2 = E (AA + a24 E)
                default: ;
            endcase
            INV:  begin op=MUL; dst=T0; sa=T0; sb=inv_mul ? Z2 : T0; end
            LAST: begin op=MUL; dst=X2; sa=X2; sb=T0; end
            default: ;
        endcase
    end
    wire [255:0] va = rf[sa];
    wire [255:0] vb = sb == KA24 ? A24 : rf[sb];
    wire [255:0] sum = fold260({3'b0, va} + {3'b0, vb});
    wire [255:0] diff = fold260({2'b0, P4} + {4'b0, va} - {4'b0, vb});
    wire issue = !mul_busy && ((phase == STEP && pc != 0) || phase == INV || phase == LAST);
    wire [255:0] mul_next = horner(acc, ma, mb[DIGIT*(int'(j)-1) +: DIGIT]);
    wire op_done = (issue && op != MUL) || (mul_busy && j == 1);
    wire kt = k[t];
    wire live = rst_n && !clear;
    assign busy = phase != IDLE;

    always_ff @(posedge clk) begin
        if (!live || done) begin
            phase <= IDLE; done <= 0; result <= '0; k <= '0; t <= 0; pc <= 0; inv_mul <= 0; swap <= 0;
            mul_busy <= 0; ma <= '0; mb <= '0; acc <= '0; mdst <= 0; j <= 0;
            for (int i=0;i<9;i++) rf[i] <= '0;
        end else begin
            // Arithmetic.
            if (issue && op == ADD) rf[dst] <= sum;
            if (issue && op == SUB) rf[dst] <= diff;
            if (issue && op == MUL) begin
                ma <= va; mb <= vb; acc <= '0; mdst <= dst; j <= JW'(ND); mul_busy <= 1;
            end
            if (mul_busy) begin
                acc <= mul_next; j <= j - 1'b1;
                if (j == 1) begin rf[mdst] <= mul_next; mul_busy <= 0; acc <= '0; ma <= '0; mb <= '0; end
            end
            // Sequencing.
            case (phase)
                IDLE: if (start) begin
                    k <= {1'b0, 1'b1, scalar[253:3], 3'b000};
                    rf[X1] <= {1'b0, u[254:0]}; rf[X2] <= 256'd1; rf[Z2] <= '0;
                    rf[X3] <= {1'b0, u[254:0]}; rf[Z3] <= 256'd1;
                    t <= 8'd254; pc <= 0; swap <= 0; phase <= STEP;
                end
                STEP: if (pc == 0) begin
                    if (swap ^ kt) begin
                        rf[X2] <= rf[X3]; rf[X3] <= rf[X2]; rf[Z2] <= rf[Z3]; rf[Z3] <= rf[Z2];
                    end
                    swap <= kt; pc <= 1;
                end else if (op_done) begin
                    if (pc == 18) begin
                        pc <= 0;
                        if (t == 0) begin
                            if (swap) begin
                                rf[X2] <= rf[X3]; rf[X3] <= rf[X2]; rf[Z2] <= rf[Z3]; rf[Z3] <= rf[Z2];
                            end
                            phase <= INV_COPY;
                        end else t <= t - 1'b1;
                    end else pc <= pc + 1'b1;
                end
                INV_COPY: begin rf[T0] <= rf[Z2]; t <= 8'd253; inv_mul <= 0; phase <= INV; end
                INV: if (op_done) begin
                    if (!inv_mul && PM2[t]) inv_mul <= 1;
                    else begin
                        inv_mul <= 0;
                        if (t == 0) phase <= LAST; else t <= t - 1'b1;
                    end
                end
                LAST: if (op_done) phase <= CANON;
                CANON: begin result <= canon(rf[X2]); phase <= FIN; end
                FIN: done <= 1;
                default: phase <= IDLE;
            endcase
        end
    end
`ifdef LKA_TEST
    wire residue = |{k, ma, mb, acc, rf[0], rf[1], rf[2], rf[3], rf[4], rf[5], rf[6], rf[7], rf[8]};
`endif
endmodule
