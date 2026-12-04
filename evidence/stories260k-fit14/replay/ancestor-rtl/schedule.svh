// Generated from admitted ACL2 program.lisp. Do not edit.
localparam int LAYER_START=2, LAYER_END=89,
               HEAD_START=90, FINISH=103;
localparam logic [3:0] OP_COPY=4'd0;
localparam logic [3:0] OP_EMBED=4'd1;
localparam logic [3:0] OP_LUT=4'd2;
localparam logic [3:0] OP_ADD=4'd3;
localparam logic [3:0] OP_SUB=4'd4;
localparam logic [3:0] OP_MUL=4'd5;
localparam logic [3:0] OP_MAC=4'd6;
localparam logic [3:0] OP_MSUB=4'd7;
localparam logic [3:0] OP_ABS=4'd8;
localparam logic [3:0] OP_DIV=4'd9;
localparam logic [3:0] OP_SAT=4'd10;
localparam logic [3:0] OP_ISQRT=4'd11;
localparam logic [3:0] OP_MAX=4'd12;
localparam logic [3:0] OP_SIGN_SELECT=4'd13;
localparam logic [3:0] OP_WINNER=4'd14;
logic [3:0] op;
logic [7:0] block_first;
logic block_last, use_w10;
logic [9:0] ni, nj, nk;
logic [17:0] weight_addr;
logic weight_read;
logic signed [63:0] arg0, arg1, arg2, arg3;
(* rom_style="block" *) logic [9:0] weight_rom [0:260031];
initial $readmemh("weights.hex", weight_rom);
logic signed [9:0] weight_q;
always_ff @(posedge clk) if (weight_read)
    weight_q <= weight_rom[weight_addr];
wire signed [15:0] cos_q;
wire signed [15:0] sin_q;
logic signed [9:0] token_q;
wire signed [9:0] token_operand;
logic token_fetch;
always_comb begin
  case (pc)
    8'd1: token_fetch = live && age == 0;
    default: token_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=9; bitplane++) begin : token_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(token_fetch),
      .D(token_q[bitplane]), .Q(token_operand[bitplane]));
end
logic signed [47:0] ss_q;
wire signed [47:0] ss_operand;
logic ss_fetch;
always_comb begin
  case (pc)
    8'd3, 8'd4, 8'd60, 8'd61, 8'd91, 8'd92: ss_fetch = live && age == 0;
    default: ss_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=47; bitplane++) begin : ss_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(ss_fetch),
      .D(ss_q[bitplane]), .Q(ss_operand[bitplane]));
end
logic signed [47:0] den_q;
wire signed [47:0] den_operand;
logic den_fetch;
always_comb begin
  case (pc)
    8'd5, 8'd8, 8'd62, 8'd65, 8'd93, 8'd96: den_fetch = live && age == 0;
    default: den_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=47; bitplane++) begin : den_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(den_fetch),
      .D(den_q[bitplane]), .Q(den_operand[bitplane]));
end
logic signed [63:0] a_q;
wire signed [63:0] a_operand;
logic a_fetch;
always_comb begin
  case (pc)
    8'd7, 8'd8, 8'd9, 8'd13, 8'd17, 8'd21, 8'd23, 8'd25, 8'd31, 8'd33, 8'd45, 8'd48, 8'd56, 8'd58, 8'd64, 8'd65, 8'd66, 8'd70, 8'd74, 8'd76, 8'd79, 8'd81, 8'd82, 8'd87, 8'd89, 8'd95, 8'd96, 8'd97: a_fetch = live && age == 0;
    default: a_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=63; bitplane++) begin : a_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(a_fetch),
      .D(a_q[bitplane]), .Q(a_operand[bitplane]));
end
logic signed [63:0] b_q;
wire signed [63:0] b_operand;
logic b_fetch;
always_comb begin
  case (pc)
    8'd26, 8'd28, 8'd34, 8'd36, 8'd79, 8'd82, 8'd83: b_fetch = live && age == 0;
    default: b_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=63; bitplane++) begin : b_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(b_fetch),
      .D(b_q[bitplane]), .Q(b_operand[bitplane]));
end
logic signed [63:0] c_q;
wire signed [63:0] c_operand;
logic c_fetch;
always_comb begin
  case (pc)
    8'd27, 8'd29, 8'd35, 8'd37: c_fetch = live && age == 0;
    default: c_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=63; bitplane++) begin : c_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(c_fetch),
      .D(c_q[bitplane]), .Q(c_operand[bitplane]));
end
logic signed [31:0] e_q;
wire signed [31:0] e_operand;
logic e_fetch;
always_comb begin
  case (pc)
    8'd77, 8'd80: e_fetch = live && age == 0;
    default: e_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=31; bitplane++) begin : e_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(e_fetch),
      .D(e_q[bitplane]), .Q(e_operand[bitplane]));
end
logic signed [47:0] best_q;
wire signed [47:0] best_operand;
logic best_fetch;
always_comb begin
  case (pc)
    8'd102, 8'd103: best_fetch = live && age == 0;
    default: best_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=47; bitplane++) begin : best_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(best_fetch),
      .D(best_q[bitplane]), .Q(best_operand[bitplane]));
end
logic signed [9:0] winner_q;
wire signed [9:0] winner_operand;
logic winner_fetch;
always_comb begin
  case (pc)
    8'd102: winner_fetch = live && age == 0;
    default: winner_fetch = 1'b0;
  endcase
end
for (genvar bitplane=0; bitplane<=9; bitplane++) begin : winner_operand_bit
  (* syn_preserve=1 *) DFFRE fetch_reg (
      .CLK(clk), .RESET(1'b0), .CE(winner_fetch),
      .D(winner_q[bitplane]), .Q(winner_operand[bitplane]));
end
logic signed [15:0] x_mem [0:63];
logic signed [15:0] x_q;
logic signed [15:0] n_mem [0:63];
logic signed [15:0] n_q;
logic signed [39:0] q_mem [0:63];
logic signed [39:0] q_q;
logic signed [39:0] k_mem [0:31];
logic signed [39:0] k_q;
logic signed [39:0] v_mem [0:31];
logic signed [39:0] v_q;
logic signed [39:0] out_mem [0:63];
logic signed [39:0] out_q;

logic signed [15:0] kc_q;

logic signed [15:0] vc_q;
logic signed [39:0] score_mem [0:1023];
logic signed [39:0] score_q;
logic signed [31:0] prob_mem [0:1023];
logic signed [31:0] prob_q;
logic signed [47:0] max_mem [0:7];
logic signed [47:0] max_q;
logic signed [39:0] sum_mem [0:7];
logic signed [39:0] sum_q;
logic signed [55:0] att_mem [0:63];
logic signed [55:0] att_q;
logic signed [39:0] gate_mem [0:171];
logic signed [39:0] gate_q;
logic signed [39:0] up_mem [0:171];
logic signed [39:0] up_q;
logic signed [39:0] logit_mem [0:511];
logic signed [39:0] logit_q;
assign winner = winner_q[8:0];
always_comb begin
  op=OP_COPY; block_first=0; block_last=0; ni=1; nj=1; nk=1;
  use_w10=0; arg0=0; arg1=0; arg2=0; arg3=0;
  case (pc)
  8'd0: begin // copy => token
    op=OP_COPY; block_first=8'd0;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=tape_data;
  end
  8'd1: begin // embed => x
    op=OP_EMBED; block_first=8'd1;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=token_operand; arg1=$signed({1'b0,ii});
  end
  8'd2: begin // copy => ss
    op=OP_COPY; block_first=8'd2;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd3: begin // mac => ss
    op=OP_MAC; block_first=8'd3;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=ss_operand; arg1=x_q; arg2=x_q;
  end
  8'd4: begin // mac => den
    op=OP_MAC; block_first=8'd4;
    block_last=1'b0; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd10737; arg1=ss_operand; arg2=64'sd256;
  end
  8'd5: begin // isqrt => den
    op=OP_ISQRT; block_first=8'd4;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=den_operand;
  end
  8'd6: begin // mul => a
    op=OP_MUL; block_first=8'd6;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=weight_q;
  end
  8'd7: begin // mul => a
    op=OP_MUL; block_first=8'd6;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=64'sd512;
  end
  8'd8: begin // div => a
    op=OP_DIV; block_first=8'd6;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=den_operand;
  end
  8'd9: begin // sat => n
    op=OP_SAT; block_first=8'd6;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd10: begin // copy => q
    op=OP_COPY; block_first=8'd10;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd11: begin // mac => q
    op=OP_MAC; block_first=8'd11;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd64, 10'd1};
    use_w10=1'b1; arg0=q_q; arg1=weight_q; arg2=n_q;
  end
  8'd12: begin // div => a
    op=OP_DIV; block_first=8'd12;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=q_q; arg1=64'sd256;
  end
  8'd13: begin // sat => q
    op=OP_SAT; block_first=8'd12;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd14: begin // copy => k
    op=OP_COPY; block_first=8'd14;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd15: begin // mac => k
    op=OP_MAC; block_first=8'd15;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd64, 10'd1};
    use_w10=1'b1; arg0=k_q; arg1=weight_q; arg2=n_q;
  end
  8'd16: begin // div => a
    op=OP_DIV; block_first=8'd16;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=k_q; arg1=64'sd256;
  end
  8'd17: begin // sat => k
    op=OP_SAT; block_first=8'd16;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd18: begin // copy => v
    op=OP_COPY; block_first=8'd18;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd19: begin // mac => v
    op=OP_MAC; block_first=8'd19;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd64, 10'd1};
    use_w10=1'b1; arg0=v_q; arg1=weight_q; arg2=n_q;
  end
  8'd20: begin // div => a
    op=OP_DIV; block_first=8'd20;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=v_q; arg1=64'sd512;
  end
  8'd21: begin // sat => v
    op=OP_SAT; block_first=8'd20;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd22: begin // mul => a
    op=OP_MUL; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=q_q; arg1=cos_q;
  end
  8'd23: begin // msub => b
    op=OP_MSUB; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=q_q; arg2=sin_q;
  end
  8'd24: begin // mul => a
    op=OP_MUL; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=q_q; arg1=sin_q;
  end
  8'd25: begin // mac => c
    op=OP_MAC; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=q_q; arg2=cos_q;
  end
  8'd26: begin // div => b
    op=OP_DIV; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_operand; arg1=64'sd16384;
  end
  8'd27: begin // div => c
    op=OP_DIV; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_operand; arg1=64'sd16384;
  end
  8'd28: begin // sat => q
    op=OP_SAT; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_operand;
  end
  8'd29: begin // sat => q
    op=OP_SAT; block_first=8'd22;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_operand;
  end
  8'd30: begin // mul => a
    op=OP_MUL; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=k_q; arg1=cos_q;
  end
  8'd31: begin // msub => b
    op=OP_MSUB; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=k_q; arg2=sin_q;
  end
  8'd32: begin // mul => a
    op=OP_MUL; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=k_q; arg1=sin_q;
  end
  8'd33: begin // mac => c
    op=OP_MAC; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=k_q; arg2=cos_q;
  end
  8'd34: begin // div => b
    op=OP_DIV; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_operand; arg1=64'sd16384;
  end
  8'd35: begin // div => c
    op=OP_DIV; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_operand; arg1=64'sd16384;
  end
  8'd36: begin // sat => k
    op=OP_SAT; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_operand;
  end
  8'd37: begin // sat => k
    op=OP_SAT; block_first=8'd30;
    block_last=1'b1; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_operand;
  end
  8'd38: begin // copy => kc
    op=OP_COPY; block_first=8'd38;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=k_q;
  end
  8'd39: begin // copy => vc
    op=OP_COPY; block_first=8'd38;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=v_q;
  end
  8'd40: begin // copy => max
    op=OP_COPY; block_first=8'd40;
    block_last=1'b0; {ni,nj,nk}={10'd8, 10'd1, 10'd1};
    use_w10=1'b0; arg0=-64'sd1099511627776;
  end
  8'd41: begin // copy => sum
    op=OP_COPY; block_first=8'd40;
    block_last=1'b1; {ni,nj,nk}={10'd8, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd42: begin // copy => score
    op=OP_COPY; block_first=8'd42;
    block_last=1'b1; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd43: begin // mac => score
    op=OP_MAC; block_first=8'd43;
    block_last=1'b1; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd8};
    use_w10=1'b0; arg0=score_q; arg1=q_q; arg2=kc_q;
  end
  8'd44: begin // mul => a
    op=OP_MUL; block_first=8'd44;
    block_last=1'b0; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd1};
    use_w10=1'b0; arg0=score_q; arg1=64'sd11585;
  end
  8'd45: begin // div => score
    op=OP_DIV; block_first=8'd44;
    block_last=1'b0; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=64'sd8388608;
  end
  8'd46: begin // max => max
    op=OP_MAX; block_first=8'd44;
    block_last=1'b1; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd1};
    use_w10=1'b0; arg0=max_q; arg1=score_q;
  end
  8'd47: begin // sub => a
    op=OP_SUB; block_first=8'd47;
    block_last=1'b0; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd1};
    use_w10=1'b0; arg0=max_q; arg1=score_q;
  end
  8'd48: begin // lut => prob
    op=OP_LUT; block_first=8'd47;
    block_last=1'b0; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd49: begin // add => sum
    op=OP_ADD; block_first=8'd47;
    block_last=1'b1; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd1};
    use_w10=1'b0; arg0=sum_q; arg1=prob_q;
  end
  8'd50: begin // copy => att
    op=OP_COPY; block_first=8'd50;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd51: begin // mac => att
    op=OP_MAC; block_first=8'd51;
    block_last=1'b1; {ni,nj,nk}={10'd8, ({1'b0,pos}+10'd1), 10'd8};
    use_w10=1'b0; arg0=att_q; arg1=prob_q; arg2=vc_q;
  end
  8'd52: begin // div => att
    op=OP_DIV; block_first=8'd52;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=att_q; arg1=sum_q;
  end
  8'd53: begin // copy => out
    op=OP_COPY; block_first=8'd53;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd54: begin // mac => out
    op=OP_MAC; block_first=8'd54;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd64, 10'd1};
    use_w10=1'b1; arg0=out_q; arg1=weight_q; arg2=att_q;
  end
  8'd55: begin // div => a
    op=OP_DIV; block_first=8'd55;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=out_q; arg1=64'sd512;
  end
  8'd56: begin // sat => out
    op=OP_SAT; block_first=8'd55;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd57: begin // add => a
    op=OP_ADD; block_first=8'd57;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=out_q;
  end
  8'd58: begin // sat => x
    op=OP_SAT; block_first=8'd57;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd59: begin // copy => ss
    op=OP_COPY; block_first=8'd59;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd60: begin // mac => ss
    op=OP_MAC; block_first=8'd60;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=ss_operand; arg1=x_q; arg2=x_q;
  end
  8'd61: begin // mac => den
    op=OP_MAC; block_first=8'd61;
    block_last=1'b0; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd10737; arg1=ss_operand; arg2=64'sd256;
  end
  8'd62: begin // isqrt => den
    op=OP_ISQRT; block_first=8'd61;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=den_operand;
  end
  8'd63: begin // mul => a
    op=OP_MUL; block_first=8'd63;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=weight_q;
  end
  8'd64: begin // mul => a
    op=OP_MUL; block_first=8'd63;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=64'sd512;
  end
  8'd65: begin // div => a
    op=OP_DIV; block_first=8'd63;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=den_operand;
  end
  8'd66: begin // sat => n
    op=OP_SAT; block_first=8'd63;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd67: begin // copy => gate
    op=OP_COPY; block_first=8'd67;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd68: begin // mac => gate
    op=OP_MAC; block_first=8'd68;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd64, 10'd1};
    use_w10=1'b1; arg0=gate_q; arg1=weight_q; arg2=n_q;
  end
  8'd69: begin // div => a
    op=OP_DIV; block_first=8'd69;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=gate_q; arg1=64'sd512;
  end
  8'd70: begin // sat => gate
    op=OP_SAT; block_first=8'd69;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd71: begin // copy => up
    op=OP_COPY; block_first=8'd71;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd72: begin // mac => up
    op=OP_MAC; block_first=8'd72;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd64, 10'd1};
    use_w10=1'b1; arg0=up_q; arg1=weight_q; arg2=n_q;
  end
  8'd73: begin // div => a
    op=OP_DIV; block_first=8'd73;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=up_q; arg1=64'sd512;
  end
  8'd74: begin // sat => up
    op=OP_SAT; block_first=8'd73;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd75: begin // abs => a
    op=OP_ABS; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=gate_q;
  end
  8'd76: begin // lut => e
    op=OP_LUT; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd77: begin // sign-select => a
    op=OP_SIGN_SELECT; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=gate_q; arg1=e_operand; arg2=64'sd1073741824;
  end
  8'd78: begin // mul => b
    op=OP_MUL; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=gate_q; arg1=up_q;
  end
  8'd79: begin // mul => b
    op=OP_MUL; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_operand; arg1=a_operand;
  end
  8'd80: begin // add => a
    op=OP_ADD; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd1073741824; arg1=e_operand;
  end
  8'd81: begin // mul => a
    op=OP_MUL; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=64'sd256;
  end
  8'd82: begin // div => b
    op=OP_DIV; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_operand; arg1=a_operand;
  end
  8'd83: begin // sat => gate
    op=OP_SAT; block_first=8'd75;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_operand;
  end
  8'd84: begin // copy => out
    op=OP_COPY; block_first=8'd84;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd85: begin // mac => out
    op=OP_MAC; block_first=8'd85;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd172, 10'd1};
    use_w10=1'b1; arg0=out_q; arg1=weight_q; arg2=gate_q;
  end
  8'd86: begin // div => a
    op=OP_DIV; block_first=8'd86;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=out_q; arg1=64'sd512;
  end
  8'd87: begin // sat => out
    op=OP_SAT; block_first=8'd86;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd88: begin // add => a
    op=OP_ADD; block_first=8'd88;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=out_q;
  end
  8'd89: begin // sat => x
    op=OP_SAT; block_first=8'd88;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd90: begin // copy => ss
    op=OP_COPY; block_first=8'd90;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd91: begin // mac => ss
    op=OP_MAC; block_first=8'd91;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=ss_operand; arg1=x_q; arg2=x_q;
  end
  8'd92: begin // mac => den
    op=OP_MAC; block_first=8'd92;
    block_last=1'b0; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd10737; arg1=ss_operand; arg2=64'sd256;
  end
  8'd93: begin // isqrt => den
    op=OP_ISQRT; block_first=8'd92;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=den_operand;
  end
  8'd94: begin // mul => a
    op=OP_MUL; block_first=8'd94;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=weight_q;
  end
  8'd95: begin // mul => a
    op=OP_MUL; block_first=8'd94;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=64'sd512;
  end
  8'd96: begin // div => a
    op=OP_DIV; block_first=8'd94;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand; arg1=den_operand;
  end
  8'd97: begin // sat => n
    op=OP_SAT; block_first=8'd94;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_operand;
  end
  8'd98: begin // copy => logit
    op=OP_COPY; block_first=8'd98;
    block_last=1'b1; {ni,nj,nk}={10'd512, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd99: begin // mac => logit
    op=OP_MAC; block_first=8'd99;
    block_last=1'b1; {ni,nj,nk}={10'd512, 10'd64, 10'd1};
    use_w10=1'b1; arg0=logit_q; arg1=weight_q; arg2=n_q;
  end
  8'd100: begin // copy => best
    op=OP_COPY; block_first=8'd100;
    block_last=1'b0; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=logit_q;
  end
  8'd101: begin // copy => winner
    op=OP_COPY; block_first=8'd100;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd102: begin // winner => winner
    op=OP_WINNER; block_first=8'd102;
    block_last=1'b0; {ni,nj,nk}={10'd512, 10'd1, 10'd1};
    use_w10=1'b0; arg0=logit_q; arg1=best_operand; arg2=$signed({1'b0,ii}); arg3=winner_operand;
  end
  8'd103: begin // max => best
    op=OP_MAX; block_first=8'd102;
    block_last=1'b1; {ni,nj,nk}={10'd512, 10'd1, 10'd1};
    use_w10=1'b0; arg0=best_operand; arg1=logit_q;
  end
  default: ;
  endcase
end
(* syn_keep=1 *) wire [17:0] weight_ii = {8'd0,ii};
(* syn_keep=1 *) wire [17:0] weight_jj = {8'd0,jj};
(* syn_keep=1 *) logic [17:0] weight_base, weight_row, weight_col;
assign weight_addr = weight_base + weight_row + weight_col;
always_comb begin
  weight_read=0; weight_base=0; weight_row=0; weight_col=0;
  case (pc)
    8'd1: begin
      weight_row={2'b00,token_operand[9:0],6'b000000};
      weight_col=weight_ii;
      weight_read=live && age==7'd1;
    end
    8'd6: begin
      case(ell)
        3'd0: weight_base=18'd32768;
        3'd1: weight_base=18'd32832;
        3'd2: weight_base=18'd32896;
        3'd3: weight_base=18'd32960;
        3'd4: weight_base=18'd33024;
        3'd5: weight_base=18'd33088;
        3'd6: weight_base=18'd33152;
        3'd7: weight_base=18'd33216;
        default: weight_base=0;
      endcase
      weight_col=weight_ii;
      weight_read=live && age==7'd0;
    end
    8'd11: begin
      case(ell)
        3'd0: weight_base=18'd33088;
        3'd1: weight_base=18'd37184;
        3'd2: weight_base=18'd41280;
        3'd3: weight_base=18'd45376;
        3'd4: weight_base=18'd49472;
        3'd5: weight_base=18'd53568;
        3'd6: weight_base=18'd57664;
        3'd7: weight_base=18'd61760;
        default: weight_base=0;
      endcase
      weight_row=weight_ii * 18'd64;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    8'd15: begin
      case(ell)
        3'd0: weight_base=18'd53568;
        3'd1: weight_base=18'd55616;
        3'd2: weight_base=18'd57664;
        3'd3: weight_base=18'd59712;
        3'd4: weight_base=18'd61760;
        3'd5: weight_base=18'd63808;
        3'd6: weight_base=18'd65856;
        3'd7: weight_base=18'd67904;
        default: weight_base=0;
      endcase
      weight_row=weight_ii * 18'd64;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    8'd19: begin
      case(ell)
        3'd0: weight_base=18'd63808;
        3'd1: weight_base=18'd65856;
        3'd2: weight_base=18'd67904;
        3'd3: weight_base=18'd69952;
        3'd4: weight_base=18'd72000;
        3'd5: weight_base=18'd74048;
        3'd6: weight_base=18'd76096;
        3'd7: weight_base=18'd78144;
        default: weight_base=0;
      endcase
      weight_row=weight_ii * 18'd64;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    8'd54: begin
      case(ell)
        3'd0: weight_base=18'd74048;
        3'd1: weight_base=18'd78144;
        3'd2: weight_base=18'd82240;
        3'd3: weight_base=18'd86336;
        3'd4: weight_base=18'd90432;
        3'd5: weight_base=18'd94528;
        3'd6: weight_base=18'd98624;
        3'd7: weight_base=18'd102720;
        default: weight_base=0;
      endcase
      weight_row=weight_ii * 18'd64;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    8'd63: begin
      case(ell)
        3'd0: weight_base=18'd94528;
        3'd1: weight_base=18'd94592;
        3'd2: weight_base=18'd94656;
        3'd3: weight_base=18'd94720;
        3'd4: weight_base=18'd94784;
        3'd5: weight_base=18'd94848;
        3'd6: weight_base=18'd94912;
        3'd7: weight_base=18'd94976;
        default: weight_base=0;
      endcase
      weight_col=weight_ii;
      weight_read=live && age==7'd0;
    end
    8'd68: begin
      case(ell)
        3'd0: weight_base=18'd94848;
        3'd1: weight_base=18'd105856;
        3'd2: weight_base=18'd116864;
        3'd3: weight_base=18'd127872;
        3'd4: weight_base=18'd138880;
        3'd5: weight_base=18'd149888;
        3'd6: weight_base=18'd160896;
        3'd7: weight_base=18'd171904;
        default: weight_base=0;
      endcase
      weight_row=weight_ii * 18'd64;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    8'd72: begin
      case(ell)
        3'd0: weight_base=18'd204928;
        3'd1: weight_base=18'd215936;
        3'd2: weight_base=18'd226944;
        3'd3: weight_base=18'd237952;
        3'd4: weight_base=18'd248960;
        3'd5: weight_base=18'd259968;
        3'd6: weight_base=18'd8832;
        3'd7: weight_base=18'd19840;
        default: weight_base=0;
      endcase
      weight_row=weight_ii * 18'd64;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    8'd85: begin
      case(ell)
        3'd0: weight_base=18'd149888;
        3'd1: weight_base=18'd160896;
        3'd2: weight_base=18'd171904;
        3'd3: weight_base=18'd182912;
        3'd4: weight_base=18'd193920;
        3'd5: weight_base=18'd204928;
        3'd6: weight_base=18'd215936;
        3'd7: weight_base=18'd226944;
        default: weight_base=0;
      endcase
      weight_row=weight_ii * 18'd172;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    8'd94: begin
      case(ell)
        3'd0: weight_base=18'd259968;
        3'd1: weight_base=18'd260032;
        3'd2: weight_base=18'd260096;
        3'd3: weight_base=18'd260160;
        3'd4: weight_base=18'd260224;
        3'd5: weight_base=18'd260288;
        3'd6: weight_base=18'd260352;
        3'd7: weight_base=18'd260416;
        default: weight_base=0;
      endcase
      weight_col=weight_ii;
      weight_read=live && age==7'd0;
    end
    8'd99: begin
      weight_base=18'd0;
      weight_row=weight_ii * 18'd64;
      weight_col=weight_jj;
      weight_read=live && age==7'd0;
    end
    default: ;
  endcase
end


always_ff @(posedge clk) if (store) case(pc)
  8'd0: token_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd2: ss_q <= result;
  8'd3: ss_q <= result;
  8'd59: ss_q <= result;
  8'd60: ss_q <= result;
  8'd90: ss_q <= result;
  8'd91: ss_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd4: den_q <= result;
  8'd5: den_q <= result;
  8'd61: den_q <= result;
  8'd62: den_q <= result;
  8'd92: den_q <= result;
  8'd93: den_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd6: a_q <= result;
  8'd7: a_q <= result;
  8'd8: a_q <= result;
  8'd12: a_q <= result;
  8'd16: a_q <= result;
  8'd20: a_q <= result;
  8'd22: a_q <= result;
  8'd24: a_q <= result;
  8'd30: a_q <= result;
  8'd32: a_q <= result;
  8'd44: a_q <= result;
  8'd47: a_q <= result;
  8'd55: a_q <= result;
  8'd57: a_q <= result;
  8'd63: a_q <= result;
  8'd64: a_q <= result;
  8'd65: a_q <= result;
  8'd69: a_q <= result;
  8'd73: a_q <= result;
  8'd75: a_q <= result;
  8'd77: a_q <= result;
  8'd80: a_q <= result;
  8'd81: a_q <= result;
  8'd86: a_q <= result;
  8'd88: a_q <= result;
  8'd94: a_q <= result;
  8'd95: a_q <= result;
  8'd96: a_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd23: b_q <= result;
  8'd26: b_q <= result;
  8'd31: b_q <= result;
  8'd34: b_q <= result;
  8'd78: b_q <= result;
  8'd79: b_q <= result;
  8'd82: b_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd25: c_q <= result;
  8'd27: c_q <= result;
  8'd33: c_q <= result;
  8'd35: c_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd76: e_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd100: best_q <= result;
  8'd103: best_q <= result;
  default: ;
endcase
always_ff @(posedge clk) if (store) case(pc)
  8'd101: winner_q <= result;
  8'd102: winner_q <= result;
  default: ;
endcase
logic x_re, x_we;
logic [5:0] x_ra, x_wa;
always_comb begin
  x_re=0; x_ra=0; case(pc)
    8'd3: begin x_re=live && age==0; x_ra=ii; end
    8'd6: begin x_re=live && age==0; x_ra=ii; end
    8'd57: begin x_re=live && age==0; x_ra=ii; end
    8'd60: begin x_re=live && age==0; x_ra=ii; end
    8'd63: begin x_re=live && age==0; x_ra=ii; end
    8'd88: begin x_re=live && age==0; x_ra=ii; end
    8'd91: begin x_re=live && age==0; x_ra=ii; end
    8'd94: begin x_re=live && age==0; x_ra=ii; end
    default: ; endcase
  x_we=0; x_wa=0; case(pc)
    8'd1: begin x_we=store; x_wa=ii; end
    8'd58: begin x_we=store; x_wa=ii; end
    8'd89: begin x_we=store; x_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (x_re) x_q <= x_mem[x_ra];
  if (x_we) x_mem[x_wa] <= result;
end
logic n_re, n_we;
logic [5:0] n_ra, n_wa;
always_comb begin
  n_re=0; n_ra=0; case(pc)
    8'd11: begin n_re=live && age==0; n_ra=jj; end
    8'd15: begin n_re=live && age==0; n_ra=jj; end
    8'd19: begin n_re=live && age==0; n_ra=jj; end
    8'd68: begin n_re=live && age==0; n_ra=jj; end
    8'd72: begin n_re=live && age==0; n_ra=jj; end
    8'd99: begin n_re=live && age==0; n_ra=jj; end
    default: ; endcase
  n_we=0; n_wa=0; case(pc)
    8'd9: begin n_we=store; n_wa=ii; end
    8'd66: begin n_we=store; n_wa=ii; end
    8'd97: begin n_we=store; n_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (n_re) n_q <= n_mem[n_ra];
  if (n_we) n_mem[n_wa] <= result;
end
logic q_re, q_we;
logic [5:0] q_ra, q_wa;
always_comb begin
  q_re=0; q_ra=0; case(pc)
    8'd11: begin q_re=live && age==0; q_ra=ii; end
    8'd12: begin q_re=live && age==0; q_ra=ii; end
    8'd22: begin q_re=live && age==0; q_ra=(2*ii); end
    8'd23: begin q_re=live && age==0; q_ra=(2*ii+1); end
    8'd24: begin q_re=live && age==0; q_ra=(2*ii); end
    8'd25: begin q_re=live && age==0; q_ra=(2*ii+1); end
    8'd43: begin q_re=live && age==0; q_ra=(8*ii+kk); end
    default: ; endcase
  q_we=0; q_wa=0; case(pc)
    8'd10: begin q_we=store; q_wa=ii; end
    8'd11: begin q_we=store; q_wa=ii; end
    8'd13: begin q_we=store; q_wa=ii; end
    8'd28: begin q_we=store; q_wa=(2*ii); end
    8'd29: begin q_we=store; q_wa=(2*ii+1); end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (q_re) q_q <= q_mem[q_ra];
  if (q_we) q_mem[q_wa] <= result;
end
logic k_re, k_we;
logic [4:0] k_ra, k_wa;
always_comb begin
  k_re=0; k_ra=0; case(pc)
    8'd15: begin k_re=live && age==0; k_ra=ii; end
    8'd16: begin k_re=live && age==0; k_ra=ii; end
    8'd30: begin k_re=live && age==0; k_ra=(2*ii); end
    8'd31: begin k_re=live && age==0; k_ra=(2*ii+1); end
    8'd32: begin k_re=live && age==0; k_ra=(2*ii); end
    8'd33: begin k_re=live && age==0; k_ra=(2*ii+1); end
    8'd38: begin k_re=live && age==0; k_ra=ii; end
    default: ; endcase
  k_we=0; k_wa=0; case(pc)
    8'd14: begin k_we=store; k_wa=ii; end
    8'd15: begin k_we=store; k_wa=ii; end
    8'd17: begin k_we=store; k_wa=ii; end
    8'd36: begin k_we=store; k_wa=(2*ii); end
    8'd37: begin k_we=store; k_wa=(2*ii+1); end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (k_re) k_q <= k_mem[k_ra];
  if (k_we) k_mem[k_wa] <= result;
end
logic v_re, v_we;
logic [4:0] v_ra, v_wa;
always_comb begin
  v_re=0; v_ra=0; case(pc)
    8'd19: begin v_re=live && age==0; v_ra=ii; end
    8'd20: begin v_re=live && age==0; v_ra=ii; end
    8'd39: begin v_re=live && age==0; v_ra=ii; end
    default: ; endcase
  v_we=0; v_wa=0; case(pc)
    8'd18: begin v_we=store; v_wa=ii; end
    8'd19: begin v_we=store; v_wa=ii; end
    8'd21: begin v_we=store; v_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (v_re) v_q <= v_mem[v_ra];
  if (v_we) v_mem[v_wa] <= result;
end
logic out_re, out_we;
logic [5:0] out_ra, out_wa;
always_comb begin
  out_re=0; out_ra=0; case(pc)
    8'd54: begin out_re=live && age==0; out_ra=ii; end
    8'd55: begin out_re=live && age==0; out_ra=ii; end
    8'd57: begin out_re=live && age==0; out_ra=ii; end
    8'd85: begin out_re=live && age==0; out_ra=ii; end
    8'd86: begin out_re=live && age==0; out_ra=ii; end
    8'd88: begin out_re=live && age==0; out_ra=ii; end
    default: ; endcase
  out_we=0; out_wa=0; case(pc)
    8'd53: begin out_we=store; out_wa=ii; end
    8'd54: begin out_we=store; out_wa=ii; end
    8'd56: begin out_we=store; out_wa=ii; end
    8'd84: begin out_we=store; out_wa=ii; end
    8'd85: begin out_we=store; out_wa=ii; end
    8'd87: begin out_we=store; out_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (out_re) out_q <= out_mem[out_ra];
  if (out_we) out_mem[out_wa] <= result;
end
logic kc_re, kc_we;
logic [14:0] kc_ra, kc_wa;
always_comb begin
  kc_re=0; kc_ra=0; case(pc)
    8'd43: begin kc_re=live && age==0; kc_ra=(ell*4096+jj*32+(8*(ii>>1)+kk)); end
    default: ; endcase
  kc_we=0; kc_wa=0; case(pc)
    8'd38: begin kc_we=store; kc_wa=(ell*4096+pos*32+ii); end
    default: ; endcase
end
wire [15:0] kc_words [0:1];
logic kc_selected;
always_ff @(posedge clk)
  if (kc_re) kc_selected <= kc_ra[14];
assign kc_q = kc_words[kc_selected];
for (genvar bank=0; bank<2; bank++) begin : kc_mem_bank
  wire read_enable = kc_re && kc_ra[14] == bank;
  wire write_enable = kc_we && kc_wa[14] == bank;
  for (genvar bitplane=0; bitplane<16; bitplane++) begin : plane
    wire [31:0] data;
    SDPB #(.BIT_WIDTH_0(1), .BIT_WIDTH_1(1), .READ_MODE(1'b0),
           .RESET_MODE("SYNC"), .BLK_SEL_0(3'b0), .BLK_SEL_1(3'b0)) cell_ram (
      .CLKA(clk), .CEA(write_enable), .ADA(kc_wa[13:0]),
      .DI({31'b0,result[bitplane]}), .BLKSELA(3'b0),
      .CLKB(clk), .CEB(read_enable), .ADB(kc_ra[13:0]),
      .DO(data), .BLKSELB(3'b0), .OCE(1'b0), .RESET(1'b0)
    );
    assign kc_words[bank][bitplane] = data[0];
  end
end
logic vc_re, vc_we;
logic [14:0] vc_ra, vc_wa;
always_comb begin
  vc_re=0; vc_ra=0; case(pc)
    8'd51: begin vc_re=live && age==0; vc_ra=(ell*4096+jj*32+(8*(ii>>1)+kk)); end
    default: ; endcase
  vc_we=0; vc_wa=0; case(pc)
    8'd39: begin vc_we=store; vc_wa=(ell*4096+pos*32+ii); end
    default: ; endcase
end
wire [15:0] vc_words [0:1];
logic vc_selected;
always_ff @(posedge clk)
  if (vc_re) vc_selected <= vc_ra[14];
assign vc_q = vc_words[vc_selected];
for (genvar bank=0; bank<2; bank++) begin : vc_mem_bank
  wire read_enable = vc_re && vc_ra[14] == bank;
  wire write_enable = vc_we && vc_wa[14] == bank;
  for (genvar bitplane=0; bitplane<16; bitplane++) begin : plane
    wire [31:0] data;
    SDPB #(.BIT_WIDTH_0(1), .BIT_WIDTH_1(1), .READ_MODE(1'b0),
           .RESET_MODE("SYNC"), .BLK_SEL_0(3'b0), .BLK_SEL_1(3'b0)) cell_ram (
      .CLKA(clk), .CEA(write_enable), .ADA(vc_wa[13:0]),
      .DI({31'b0,result[bitplane]}), .BLKSELA(3'b0),
      .CLKB(clk), .CEB(read_enable), .ADB(vc_ra[13:0]),
      .DO(data), .BLKSELB(3'b0), .OCE(1'b0), .RESET(1'b0)
    );
    assign vc_words[bank][bitplane] = data[0];
  end
end
logic score_re, score_we;
logic [9:0] score_ra, score_wa;
always_comb begin
  score_re=0; score_ra=0; case(pc)
    8'd43: begin score_re=live && age==0; score_ra=(ii*128+jj); end
    8'd44: begin score_re=live && age==0; score_ra=(ii*128+jj); end
    8'd46: begin score_re=live && age==0; score_ra=(ii*128+jj); end
    8'd47: begin score_re=live && age==0; score_ra=(ii*128+jj); end
    default: ; endcase
  score_we=0; score_wa=0; case(pc)
    8'd42: begin score_we=store; score_wa=(ii*128+jj); end
    8'd43: begin score_we=store; score_wa=(ii*128+jj); end
    8'd45: begin score_we=store; score_wa=(ii*128+jj); end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (score_re) score_q <= score_mem[score_ra];
  if (score_we) score_mem[score_wa] <= result;
end
logic prob_re, prob_we;
logic [9:0] prob_ra, prob_wa;
always_comb begin
  prob_re=0; prob_ra=0; case(pc)
    8'd49: begin prob_re=live && age==0; prob_ra=(ii*128+jj); end
    8'd51: begin prob_re=live && age==0; prob_ra=(ii*128+jj); end
    default: ; endcase
  prob_we=0; prob_wa=0; case(pc)
    8'd48: begin prob_we=store; prob_wa=(ii*128+jj); end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (prob_re) prob_q <= prob_mem[prob_ra];
  if (prob_we) prob_mem[prob_wa] <= result;
end
logic max_re, max_we;
logic [2:0] max_ra, max_wa;
always_comb begin
  max_re=0; max_ra=0; case(pc)
    8'd46: begin max_re=live && age==0; max_ra=ii; end
    8'd47: begin max_re=live && age==0; max_ra=ii; end
    default: ; endcase
  max_we=0; max_wa=0; case(pc)
    8'd40: begin max_we=store; max_wa=ii; end
    8'd46: begin max_we=store; max_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (max_re) max_q <= max_mem[max_ra];
  if (max_we) max_mem[max_wa] <= result;
end
logic sum_re, sum_we;
logic [2:0] sum_ra, sum_wa;
always_comb begin
  sum_re=0; sum_ra=0; case(pc)
    8'd49: begin sum_re=live && age==0; sum_ra=ii; end
    8'd52: begin sum_re=live && age==0; sum_ra=(ii>>3); end
    default: ; endcase
  sum_we=0; sum_wa=0; case(pc)
    8'd41: begin sum_we=store; sum_wa=ii; end
    8'd49: begin sum_we=store; sum_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (sum_re) sum_q <= sum_mem[sum_ra];
  if (sum_we) sum_mem[sum_wa] <= result;
end
logic att_re, att_we;
logic [5:0] att_ra, att_wa;
always_comb begin
  att_re=0; att_ra=0; case(pc)
    8'd51: begin att_re=live && age==0; att_ra=(8*ii+kk); end
    8'd52: begin att_re=live && age==0; att_ra=ii; end
    8'd54: begin att_re=live && age==0; att_ra=jj; end
    default: ; endcase
  att_we=0; att_wa=0; case(pc)
    8'd50: begin att_we=store; att_wa=ii; end
    8'd51: begin att_we=store; att_wa=(8*ii+kk); end
    8'd52: begin att_we=store; att_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (att_re) att_q <= att_mem[att_ra];
  if (att_we) att_mem[att_wa] <= result;
end
logic gate_re, gate_we;
logic [7:0] gate_ra, gate_wa;
always_comb begin
  gate_re=0; gate_ra=0; case(pc)
    8'd68: begin gate_re=live && age==0; gate_ra=ii; end
    8'd69: begin gate_re=live && age==0; gate_ra=ii; end
    8'd75: begin gate_re=live && age==0; gate_ra=ii; end
    8'd77: begin gate_re=live && age==0; gate_ra=ii; end
    8'd78: begin gate_re=live && age==0; gate_ra=ii; end
    8'd85: begin gate_re=live && age==0; gate_ra=jj; end
    default: ; endcase
  gate_we=0; gate_wa=0; case(pc)
    8'd67: begin gate_we=store; gate_wa=ii; end
    8'd68: begin gate_we=store; gate_wa=ii; end
    8'd70: begin gate_we=store; gate_wa=ii; end
    8'd83: begin gate_we=store; gate_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (gate_re) gate_q <= gate_mem[gate_ra];
  if (gate_we) gate_mem[gate_wa] <= result;
end
logic up_re, up_we;
logic [7:0] up_ra, up_wa;
always_comb begin
  up_re=0; up_ra=0; case(pc)
    8'd72: begin up_re=live && age==0; up_ra=ii; end
    8'd73: begin up_re=live && age==0; up_ra=ii; end
    8'd78: begin up_re=live && age==0; up_ra=ii; end
    default: ; endcase
  up_we=0; up_wa=0; case(pc)
    8'd71: begin up_we=store; up_wa=ii; end
    8'd72: begin up_we=store; up_wa=ii; end
    8'd74: begin up_we=store; up_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (up_re) up_q <= up_mem[up_ra];
  if (up_we) up_mem[up_wa] <= result;
end
logic logit_re, logit_we;
logic [8:0] logit_ra, logit_wa;
always_comb begin
  logit_re=0; logit_ra=0; case(pc)
    8'd99: begin logit_re=live && age==0; logit_ra=ii; end
    8'd100: begin logit_re=live && age==0; logit_ra=0; end
    8'd102: begin logit_re=live && age==0; logit_ra=ii; end
    8'd103: begin logit_re=live && age==0; logit_ra=ii; end
    default: ; endcase
  logit_we=0; logit_wa=0; case(pc)
    8'd98: begin logit_we=store; logit_wa=ii; end
    8'd99: begin logit_we=store; logit_wa=ii; end
    default: ; endcase
end
always_ff @(posedge clk) begin
  if (logit_re) logit_q <= logit_mem[logit_ra];
  if (logit_we) logit_mem[logit_wa] <= result;
end

logic rotary_read, rotary_sine;
always_comb begin
  rotary_read=0; rotary_sine=0;
  case (pc)
    8'd22, 8'd25, 8'd30, 8'd33: begin rotary_read=live && age==0; rotary_sine=1'b0; end
    8'd23, 8'd24, 8'd31, 8'd32: begin rotary_read=live && age==0; rotary_sine=1'b1; end
    default: ;
  endcase
end
wire [31:0] rotary_data;
pROM #(.BIT_WIDTH(16), .READ_MODE(1'b0), .RESET_MODE("SYNC"),
  .INIT_RAM_00(256'h40003FF93D24C0A440003FFD3EB9E55E40003FFF3FAE22944000400040004000),
  .INIT_RAM_01(256'h40003FD830F3304040003FE334D23D7340003FEC382A122840003FF33AF3D62B),
  .INIT_RAM_02(256'h3FFF3F9D1D0800493FFF3FAE2294CA4D3FFF3FBE27C8C5B03FFF3FCC2C97F6B0),
  .INIT_RAM_03(256'h3FFE3F480487CF613FFE3F600AE108C03FFF3F76111F3A143FFF3F8A17313602),
  .INIT_RAM_04(256'h3FFD3ED9EB4F3F473FFD3EF7F1762A433FFE3F14F7C1EE643FFE3F2FFE22C2B6),
  .INIT_RAM_05(256'h3FFC3E51D55CDDE63FFC3E75DA56C0013FFC3E98DFB1DCF23FFD3EB9E55E1A1E),
  .INIT_RAM_06(256'h3FFA3DAEC624ED4E3FFA3DD9C92929673FFB3E03CCBA3F703FFB3E2AD0CF1B26),
  .INIT_RAM_07(256'h3FF83CF3C00E3A8B3FF93D24C0A409DF3FF93D54C1DCD0203FFA3D82C3B3C265),
  .INIT_RAM_08(256'h3FF63C1FC411C62A3FF73C56C220C9B13FF73C8CC0CDFF263FF83CC0C01C3564),
  .INIT_RAM_09(256'h3FF43B32D18A11113FF43B6FCD613D203FF53BABC9B930FD3FF53BE6C69CF7CF),
  .INIT_RAM_0A(256'h3FF13A2CE65923873FF23A70E0A0E6673FF23AB2DB36C0CF3FF33AF3D62BD551),
  .INIT_RAM_0B(256'h3FEE390FFF35C07E3FEF3959F8D2E4573FEF39A1F282219F3FF039E7EC553FFD),
  .INIT_RAM_0C(256'h3FEB37DB18312F7F3FEC382A12283DC23FEC38780BF0133D3FED38C5059AD708),
  .INIT_RAM_0D(256'h3FE736902D5B016B3FE836E5289FCAED3FE93738237BC53B3FEA378A1DFCF592),
  .INIT_RAM_0E(256'h3FE3352E3B5CCEA73FE4358938AC07A13FE535E2356C39973FE6363931A3369B),
  .INIT_RAM_0F(256'h3FDF33B73FFE3F193FE134173FC72B1B3FE234753EEEEF7B3FE334D23D73C30C),
  .INIT_RAM_10(256'h3FDB322A3A85DEDD3FDC328F3CD1C0063FDD32F33E80DC013FDE33563F901914),
  .INIT_RAM_11(256'h3FD730892BD0EC393FD830F3304028883FD9315C34353F943FDA31C437A41C2B),
  .INIT_RAM_12(256'h3FD22ED4162F3AFE3FD32F431C110AFD3FD42FB121ABD0E23FD6301E26EFC219),
  .INIT_RAM_13(256'h3FCD2D0CFD0EC6A83FCE2D800374C91A3FCF2DF209D1FE053FD12E64101534C2),
  .INIT_RAM_14(256'h3FC82B31E4640FF83FC92BAAEA4B3CC83FCA2C21F06A31B53FCC2C97F6B0F8EF),
  .INIT_RAM_15(256'h3FC22945D01624773FC329C2D490E7713FC52A3DD979C1003FC62AB8DEC4D47A),
  .INIT_RAM_16(256'h3FBC2748C359C05C3FBE27C8C5B0E3533FBF2848C89D20A73FC128C7CC173FF6),
  .INIT_RAM_17(256'h3FB6253AC02E2EBB3FB825BFC0053E0C3FB92643C07F14513FBB26C6C19CD7E8),
  .INIT_RAM_18(256'h3FB0231EC717028C3FB123A6C474CB913FB3242EC269C4CA3FB524B5C0FBF474),
  .INIT_RAM_19(256'h3FA920F3D6FDCDF03FAB217FD24906803FAD220ACE0B39173FAE2294CA4D3730),
  .INIT_RAM_1A(256'h3FA21EBAED5C3EE63FA41F4AE7572BEF3FA61FD8E191F0943FA72066DC19C367),
  .INIT_RAM_1B(256'h3F9B1C7506ACDFD63F9D1D080049C0103F9F1D99F9E5DB123FA11E2AF3901808),
  .INIT_RAM_1C(256'h3F941A251EEEEB263F961ABA192F27A63F981B4E132F3FB23F991BE20CFE1D2F),
  .INIT_RAM_1D(256'h3F8C17C9324F3B6C3F8E18612E1C0C1B3F9018F82972D1A83F92198F245FC1D1),
  .INIT_RAM_1E(256'h3F8415643DBEC72C3F8615FE3BC1C8873F881698392AFCE33F8A17313602341C),
  .INIT_RAM_1F(256'h3F7C12F63F6E0EDF3F7E13933FF73C6A3F80142E3FDC326A3F8214C93F1EFA10),
  .INIT_RAM_20(256'h003101EB12EA0908002101480CB73A32001000A4066435DB0000000000000000),
  .INIT_RAM_21(256'h0073047A293B2A0C006203D62423EE1E005203331EAFC2A10042028F18ECCF91),
  .INIT_RAM_22(256'h00B40707390AC00000A4066435DBDD2F009305C132221A600083051D2DE93F52),
  .INIT_RAM_23(256'h00F609903FD7299E00E508EE3F123F6600D5084C3DAB1AE400C507A93BA7DDA9),
  .INIT_RAM_24(256'h01370C163C90099801270B753E54CFF001170AD43F77C27801060A323FF9ED93),
  .INIT_RAM_25(256'h01790E972FBAC9D801680DF733BEFF6F01580D57373F358C01480CB73A323A6E),
  .INIT_RAM_26(256'h01BA11121B5A3D3501AA107420FE30CE019A0FD5264DF78801890F372B3BC60B),
  .INIT_RAM_27(256'h01FC138602A9E62401EB12EA0908C0C401DB124D0F50D58701CB11B015701157),
  .INIT_RAM_28(256'h023D15F2E98DE499022D1558EFA521DC021D14BDF5E73FFF020C1422FC44234B),
  .INIT_RAM_29(256'h027F1855D3FC3DAF026E17BDD8D712F8025E1725DE17D6D0024E168CE3AEC087),
  .INIT_RAM_2A(256'h02C01AAEC55ECAC402B01A19C838C55802A01983CBA1F5D9028F18ECCF912FB0),
  .INIT_RAM_2B(256'h03021CFCC00107E902F11C6AC06739B702E11BD6C170367502D11B43C3190122),
  .INIT_RAM_2C(256'h03431F3EC4BF2AE503331EAFC2A1EF3503221E1FC11FC2F603121D8EC03FCED5),
  .INIT_RAM_2D(256'h03852174D2D8C004037420E8CE8BDC3D0364205BCABC195703541FCDC7753F25),
  .INIT_RAM_2E(256'h03C6239BE81228C003B62313E2443F8B03A52289DCC21BEA039521FFD799DE9F),
  .INIT_RAM_2F(256'h040825B501130AB603F72530FAAFD0B103E724AAF457C22B03D62423EE1EEC7E),
  .INIT_RAM_30(256'h044927BE19E9C93F0439273D13F0FE4D042826BB0DC534EB0418263807763AE2),
  .INIT_RAM_31(256'h048A29B82EA73CDE047A293B2A0C3187046A28BD2505F8A70459283E1FA0C688),
  .INIT_RAM_32(256'h04CC2BA03C08E72F04BB2B283984C0F304AB2AAE366ED4B0049B2A3332CB103F),
  .INIT_RAM_33(256'h050D2D763FEFE39404FD2D033FE820E504EC2C8D3F3E3FF804DC2C173DF2243B),
  .INIT_RAM_34(256'h054E2F3A39BD3DFA053E2ECB3C35140C052E2E5B3E13D7B0051D2DE93F52C064),
  .INIT_RAM_35(256'h059030EB2A6ECB67057F30802F00C4E6056F3015331AF4BB055F2FA836B22EED),
  .INIT_RAM_36(256'h05D13287146C06C805C132221A60393705B031BC2011370B05A03154256F0244),
  .INIT_RAM_37(256'h0612340FFB312BBB060233AF0196F04E05F2334E07F7C34F05E132EB0E44CE1D),
  .INIT_RAM_38(256'h06533581E2B8C00D06433527E88CDB4E063334CBEE9B184B0622346EF4D83EF3),
  .INIT_RAM_39(256'h069536DECEDE27DF06843689D3353FAB06743632D7FF1CEE066435DBDD2FDF98),
  .INIT_RAM_3A(256'h06D63824C2C60BD306C537D5C4F1D17606B53784C7B3C1E306A53732CB05EB6B),
  .INIT_RAM_3B(256'h07173953C059C8AB0707390AC000FD2B06F638BEC04B344606E63872C1383B51),
  .INIT_RAM_3C(256'h07583A6BC7F93C8207483A27C52A323D073739E2C2F1F9C80727399BC155C70A),
  .INIT_RAM_3D(256'h07993B6AD870E83B07893B2DD39DC12807793AEECF3CD3DC07683AADCB570F25),
  .INIT_RAM_3E(256'h07DA3C52EF27E29107CA3C1AE9131FEB07BA3BE1E3393FED07A93BA7DDA92529),
  .INIT_RAM_3F(256'h081B3D2008873E40080B3CEF0227151F07FB3CBCFBC1D89307EA3C88F567C047)
) rotary_rom (
  .DO(rotary_data), .AD({rotary_sine,pos,ii[1:0],4'b0000}),
  .CLK(clk), .CE(rotary_read), .OCE(1'b0), .RESET(1'b0));
assign cos_q = rotary_data[15:0];
assign sin_q = rotary_data[15:0];
