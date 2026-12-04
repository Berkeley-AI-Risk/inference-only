module s14_observer_leaf(input wire x,y,i3,cin, output wire sum, carry);
  ALU #(.ALU_MODE(1)) subtract(.I0(x),.I1(y),.I3(i3),.CIN(cin),.SUM(sum),.COUT(carry));
endmodule
