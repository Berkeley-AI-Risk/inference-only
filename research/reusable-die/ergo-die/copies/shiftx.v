// Yosys's own rule for `$shiftx` (reading a part of a vector at a variable place) builds a full shifter for every index bit. For a table
// of 256 bytes that is 65,536 multiplexers. This rule halves the vector with each index bit. Places outside the vector are undefined in
// both. shiftx.ys proves the two equal for places inside it.
(* techmap_celltype = "$shiftx" *)
module shiftx_by_halves (A, B, Y);
    parameter A_SIGNED = 0, B_SIGNED = 0, A_WIDTH = 1, B_WIDTH = 1, Y_WIDTH = 1;
    input [A_WIDTH-1:0] A;
    input [B_WIDTH-1:0] B;
    output [Y_WIDTH-1:0] Y;
    localparam K = A_WIDTH > 1 ? $clog2(A_WIDTH) : 1;
    wire _TECHMAP_FAIL_ = A_WIDTH < 64 || B_WIDTH < K;
    genvar k;
    generate
        for (k = K; k >= 0; k = k - 1) begin : half
            wire [(1 << k) + Y_WIDTH - 2:0] v;
            if (k == K) assign v = {{((1 << K) + Y_WIDTH - 1 - A_WIDTH){1'bx}}, A};
            else assign v = B[k] ? half[k+1].v[(1 << k) +: (1 << k) + Y_WIDTH - 1] : half[k+1].v[0 +: (1 << k) + Y_WIDTH - 1];
        end
    endgenerate
    assign Y = half[0].v;
endmodule
