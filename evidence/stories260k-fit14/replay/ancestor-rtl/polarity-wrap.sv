module s14_polarity_leaf(input wire x,y,i3,cin, output wire sum, carry);
  ALU #(.ALU_MODE(2)) variable_adder(.I0(x),.I1(y),.I3(i3),.CIN(cin),.SUM(sum),.COUT(carry));
endmodule
