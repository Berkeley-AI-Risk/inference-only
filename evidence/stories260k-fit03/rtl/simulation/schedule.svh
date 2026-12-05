// Generated from admitted ACL2 program.lisp. Do not edit.
localparam int LAYER_START=2, LAYER_END=89,
               HEAD_START=90, FINISH=99;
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
(* rom_style="block" *) logic [8:0] weight_lo [0:260031];
(* rom_style="block" *) logic weight_hi [0:260031];
initial begin $readmemh("weights-lo.hex",weight_lo); $readmemh("weights-hi.hex",weight_hi); end
logic signed [9:0] weight_q;
always_ff @(posedge clk) if (weight_read)
    weight_q <= {weight_hi[weight_addr],weight_lo[weight_addr]};
logic signed [15:0] cos_mem [0:511], cos_q;
initial $readmemh("cos.hex",cos_mem);
logic signed [15:0] sin_mem [0:511], sin_q;
initial $readmemh("sin.hex",sin_mem);
logic signed [9:0] token_q;
logic signed [47:0] ss_q;
logic signed [47:0] den_q;
logic signed [63:0] a_q;
logic signed [63:0] b_q;
logic signed [63:0] c_q;
logic signed [31:0] e_q;
logic signed [47:0] best_q;
logic signed [9:0] winner_q;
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
logic signed [15:0] kc_mem [0:20479];
logic signed [15:0] kc_q;
logic signed [15:0] vc_mem [0:20479];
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
    use_w10=1'b0; arg0=token_q; arg1=$signed({1'b0,ii});
  end
  8'd2: begin // copy => ss
    op=OP_COPY; block_first=8'd2;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd3: begin // mac => ss
    op=OP_MAC; block_first=8'd3;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=ss_q; arg1=x_q; arg2=x_q;
  end
  8'd4: begin // mac => den
    op=OP_MAC; block_first=8'd4;
    block_last=1'b0; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd10737; arg1=ss_q; arg2=64'sd256;
  end
  8'd5: begin // isqrt => den
    op=OP_ISQRT; block_first=8'd4;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=den_q;
  end
  8'd6: begin // mul => a
    op=OP_MUL; block_first=8'd6;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=weight_q;
  end
  8'd7: begin // mul => a
    op=OP_MUL; block_first=8'd6;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=64'sd512;
  end
  8'd8: begin // div => a
    op=OP_DIV; block_first=8'd6;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=den_q;
  end
  8'd9: begin // sat => n
    op=OP_SAT; block_first=8'd6;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q;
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
    use_w10=1'b0; arg0=a_q;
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
    use_w10=1'b0; arg0=a_q;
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
    use_w10=1'b0; arg0=a_q;
  end
  8'd22: begin // mul => a
    op=OP_MUL; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=q_q; arg1=cos_q;
  end
  8'd23: begin // msub => b
    op=OP_MSUB; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=q_q; arg2=sin_q;
  end
  8'd24: begin // mul => a
    op=OP_MUL; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=q_q; arg1=sin_q;
  end
  8'd25: begin // mac => c
    op=OP_MAC; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=q_q; arg2=cos_q;
  end
  8'd26: begin // div => b
    op=OP_DIV; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_q; arg1=64'sd16384;
  end
  8'd27: begin // div => c
    op=OP_DIV; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_q; arg1=64'sd16384;
  end
  8'd28: begin // sat => q
    op=OP_SAT; block_first=8'd22;
    block_last=1'b0; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_q;
  end
  8'd29: begin // sat => q
    op=OP_SAT; block_first=8'd22;
    block_last=1'b1; {ni,nj,nk}={10'd32, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_q;
  end
  8'd30: begin // mul => a
    op=OP_MUL; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=k_q; arg1=cos_q;
  end
  8'd31: begin // msub => b
    op=OP_MSUB; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=k_q; arg2=sin_q;
  end
  8'd32: begin // mul => a
    op=OP_MUL; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=k_q; arg1=sin_q;
  end
  8'd33: begin // mac => c
    op=OP_MAC; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=k_q; arg2=cos_q;
  end
  8'd34: begin // div => b
    op=OP_DIV; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_q; arg1=64'sd16384;
  end
  8'd35: begin // div => c
    op=OP_DIV; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_q; arg1=64'sd16384;
  end
  8'd36: begin // sat => k
    op=OP_SAT; block_first=8'd30;
    block_last=1'b0; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_q;
  end
  8'd37: begin // sat => k
    op=OP_SAT; block_first=8'd30;
    block_last=1'b1; {ni,nj,nk}={10'd16, 10'd1, 10'd1};
    use_w10=1'b0; arg0=c_q;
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
    use_w10=1'b0; arg0=a_q; arg1=64'sd8388608;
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
    use_w10=1'b0; arg0=a_q;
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
    use_w10=1'b0; arg0=a_q;
  end
  8'd57: begin // add => a
    op=OP_ADD; block_first=8'd57;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=out_q;
  end
  8'd58: begin // sat => x
    op=OP_SAT; block_first=8'd57;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q;
  end
  8'd59: begin // copy => ss
    op=OP_COPY; block_first=8'd59;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd60: begin // mac => ss
    op=OP_MAC; block_first=8'd60;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=ss_q; arg1=x_q; arg2=x_q;
  end
  8'd61: begin // mac => den
    op=OP_MAC; block_first=8'd61;
    block_last=1'b0; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd10737; arg1=ss_q; arg2=64'sd256;
  end
  8'd62: begin // isqrt => den
    op=OP_ISQRT; block_first=8'd61;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=den_q;
  end
  8'd63: begin // mul => a
    op=OP_MUL; block_first=8'd63;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=weight_q;
  end
  8'd64: begin // mul => a
    op=OP_MUL; block_first=8'd63;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=64'sd512;
  end
  8'd65: begin // div => a
    op=OP_DIV; block_first=8'd63;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=den_q;
  end
  8'd66: begin // sat => n
    op=OP_SAT; block_first=8'd63;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q;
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
    use_w10=1'b0; arg0=a_q;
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
    use_w10=1'b0; arg0=a_q;
  end
  8'd75: begin // abs => a
    op=OP_ABS; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=gate_q;
  end
  8'd76: begin // lut => e
    op=OP_LUT; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q;
  end
  8'd77: begin // sign-select => a
    op=OP_SIGN_SELECT; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=gate_q; arg1=e_q; arg2=64'sd1073741824;
  end
  8'd78: begin // mul => b
    op=OP_MUL; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=gate_q; arg1=up_q;
  end
  8'd79: begin // mul => b
    op=OP_MUL; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_q; arg1=a_q;
  end
  8'd80: begin // add => a
    op=OP_ADD; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd1073741824; arg1=e_q;
  end
  8'd81: begin // mul => a
    op=OP_MUL; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=64'sd256;
  end
  8'd82: begin // div => b
    op=OP_DIV; block_first=8'd75;
    block_last=1'b0; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_q; arg1=a_q;
  end
  8'd83: begin // sat => gate
    op=OP_SAT; block_first=8'd75;
    block_last=1'b1; {ni,nj,nk}={10'd172, 10'd1, 10'd1};
    use_w10=1'b0; arg0=b_q;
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
    use_w10=1'b0; arg0=a_q;
  end
  8'd88: begin // add => a
    op=OP_ADD; block_first=8'd88;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=out_q;
  end
  8'd89: begin // sat => x
    op=OP_SAT; block_first=8'd88;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q;
  end
  8'd90: begin // copy => ss
    op=OP_COPY; block_first=8'd90;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd0;
  end
  8'd91: begin // mac => ss
    op=OP_MAC; block_first=8'd91;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=ss_q; arg1=x_q; arg2=x_q;
  end
  8'd92: begin // mac => den
    op=OP_MAC; block_first=8'd92;
    block_last=1'b0; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=64'sd10737; arg1=ss_q; arg2=64'sd256;
  end
  8'd93: begin // isqrt => den
    op=OP_ISQRT; block_first=8'd92;
    block_last=1'b1; {ni,nj,nk}={10'd1, 10'd1, 10'd1};
    use_w10=1'b0; arg0=den_q;
  end
  8'd94: begin // mul => a
    op=OP_MUL; block_first=8'd94;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=x_q; arg1=weight_q;
  end
  8'd95: begin // mul => a
    op=OP_MUL; block_first=8'd94;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=64'sd512;
  end
  8'd96: begin // div => a
    op=OP_DIV; block_first=8'd94;
    block_last=1'b0; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q; arg1=den_q;
  end
  8'd97: begin // sat => n
    op=OP_SAT; block_first=8'd94;
    block_last=1'b1; {ni,nj,nk}={10'd64, 10'd1, 10'd1};
    use_w10=1'b0; arg0=a_q;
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
    use_w10=1'b0; arg0=logit_q; arg1=best_q; arg2=$signed({1'b0,ii}); arg3=winner_q;
  end
  8'd103: begin // max => best
    op=OP_MAX; block_first=8'd102;
    block_last=1'b1; {ni,nj,nk}={10'd512, 10'd1, 10'd1};
    use_w10=1'b0; arg0=best_q; arg1=logit_q;
  end
  default: ;
  endcase
end
always_comb begin
  weight_read=0; weight_addr=0;
  case(pc)
    8'd1: begin weight_addr=token_q*64+ii; weight_read=live && age==1; end
    8'd6: begin weight_addr=32768+ell*64+0*64+ii; weight_read=live && age==0; end
    8'd11: begin weight_addr=33088+ell*4096+ii*64+jj; weight_read=live && age==0; end
    8'd15: begin weight_addr=53568+ell*2048+ii*64+jj; weight_read=live && age==0; end
    8'd19: begin weight_addr=63808+ell*2048+ii*64+jj; weight_read=live && age==0; end
    8'd54: begin weight_addr=74048+ell*4096+ii*64+jj; weight_read=live && age==0; end
    8'd63: begin weight_addr=94528+ell*64+0*64+ii; weight_read=live && age==0; end
    8'd68: begin weight_addr=94848+ell*11008+ii*64+jj; weight_read=live && age==0; end
    8'd72: begin weight_addr=204928+ell*11008+ii*64+jj; weight_read=live && age==0; end
    8'd85: begin weight_addr=149888+ell*11008+ii*172+jj; weight_read=live && age==0; end
    8'd94: begin weight_addr=259968+ell*64+0*64+ii; weight_read=live && age==0; end
    8'd99: begin weight_addr=0+0*32768+ii*64+jj; weight_read=live && age==0; end
    default: ;
  endcase
end
always_ff @(posedge clk) if (live && age==0) case(pc)
  8'd22: cos_q <= cos_mem[(pos*4+(ii&3))];
  8'd25: cos_q <= cos_mem[(pos*4+(ii&3))];
  8'd30: cos_q <= cos_mem[(pos*4+(ii&3))];
  8'd33: cos_q <= cos_mem[(pos*4+(ii&3))];
  default: ;
endcase
always_ff @(posedge clk) if (live && age==0) case(pc)
  8'd23: sin_q <= sin_mem[(pos*4+(ii&3))];
  8'd24: sin_q <= sin_mem[(pos*4+(ii&3))];
  8'd31: sin_q <= sin_mem[(pos*4+(ii&3))];
  8'd32: sin_q <= sin_mem[(pos*4+(ii&3))];
  default: ;
endcase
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
always_ff @(posedge clk) begin
  if (kc_re) kc_q <= kc_mem[kc_ra];
  if (kc_we) kc_mem[kc_wa] <= result;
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
always_ff @(posedge clk) begin
  if (vc_re) vc_q <= vc_mem[vc_ra];
  if (vc_we) vc_mem[vc_wa] <= result;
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
