module table_test #(parameter W = 64, Y = 3) (input [W-1:0] a, input [5:0] i, output [Y-1:0] y);
    assign y = a[i +: Y];
endmodule
