(in-package "ACL2")
(defconst *s14-scratch-addr-gates* '(
("ss_q_47_14" 4096 "pc[6]" "pc[7]" "pc[4]" "pc[5]")
("b_q_63_10" 32768 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("rotary_sine_8" 16384 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("ss_q_47_15" 4096 "pc[5]" "pc[7]" "pc[6]" "pc[4]")
("n15740_6" 1 "pc[4]" "pc[5]" "pc[6]" "pc[7]")
("\\kc_mem_bank[0].write_enable_5" 4096 "pc[0]" "pc[3]" "pc[2]" "pc[1]")
("weight_base_15_16" 1911 "rotary_sine_8" "ss_q_47_15" "n15740_6" "\\kc_mem_bank[0].write_enable_5")
("sum_wa_0_9" 4096 "pc[1]" "pc[2]" "pc[0]" "pc[3]")
("rotary_sine_4" 256 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("out_re_15" 1911 "ss_q_47_14" "sum_wa_0_9" "rotary_sine_4" "ss_q_47_15")
("x_re_18" 28672 "ss_q_47_14" "b_q_63_10" "weight_base_15_16" "out_re_15")
("ss_q_47_17" 1 "pc[6]" "pc[7]")
("n16325_5" 4096 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("ss_q_47_11" 32768 "pc[4]" "pc[5]" "ss_q_47_17" "n16325_5")
("ss_q_47_13" 16384 "pc[2]" "pc[1]" "pc[0]" "pc[3]")
("att_ra_3_14" 4096 "pc[2]" "pc[3]" "pc[0]" "pc[1]")
("ss_q_47_12" 1911 "ss_q_47_15" "ss_q_47_13" "n15740_6" "att_ra_3_14")
("x_ra[0]" 57088 "x_re_18" "ss_q_47_11" "ss_q_47_12" "weight_ii[0]")
("x_ra[1]" 57088 "x_re_18" "ss_q_47_11" "ss_q_47_12" "weight_ii[1]")
("x_ra[2]" 57088 "x_re_18" "ss_q_47_11" "ss_q_47_12" "weight_ii[2]")
("x_ra[3]" 57088 "x_re_18" "ss_q_47_11" "ss_q_47_12" "weight_ii[3]")
("x_ra[4]" 57088 "x_re_18" "ss_q_47_11" "ss_q_47_12" "weight_ii[4]")
("x_ra[5]" 57088 "x_re_18" "ss_q_47_11" "ss_q_47_12" "weight_ii[5]")
("ss_q_47_19" 1024 "pc[0]" "pc[3]" "pc[2]" "pc[1]")
("ell_2_9" 8 "ss_q_47_15" "sum_wa_0_9")
("weight_row_15_14" 256 "pc[1]" "pc[2]" "pc[3]" "pc[0]")
("token_fetch_7" 8 "n15740_6" "weight_row_15_14")
("x_mem_7" 7 "ss_q_47_19" "ss_q_47_14" "ell_2_9" "token_fetch_7")
("x_wa[0]" 4 "x_mem_7" "weight_ii[0]")
("x_wa[1]" 4 "x_mem_7" "weight_ii[1]")
("x_wa[2]" 4 "x_mem_7" "weight_ii[2]")
("x_wa[3]" 4 "x_mem_7" "weight_ii[3]")
("x_wa[4]" 4 "x_mem_7" "weight_ii[4]")
("x_wa[5]" 4 "x_mem_7" "weight_ii[5]")
("n16325_4" 256 "pc[4]" "pc[5]" "pc[7]" "pc[6]")
("winner_q_9_7" 4096 "pc[4]" "pc[7]" "pc[6]" "pc[5]")
("n16671_7" 65255 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("n16671_5" 3082 "n16325_4" "winner_q_9_7" "n16671_7" "pc[0]")
("rotary_sine_7" 256 "pc[5]" "pc[6]" "pc[7]" "pc[4]")
("weight_base_15_19" 128 "pc[0]" "pc[1]" "pc[3]")
("n16671_6" 1911 "rotary_sine_7" "att_ra_3_14" "n15740_6" "weight_base_15_19")
("n_ra[0]" 176 "n16671_5" "n16671_6" "weight_jj[0]")
("n_ra[1]" 176 "n16671_5" "n16671_6" "weight_jj[1]")
("n_ra[2]" 176 "n16671_5" "n16671_6" "weight_jj[2]")
("n_ra[3]" 176 "n16671_5" "n16671_6" "weight_jj[3]")
("n_ra[4]" 176 "n16671_5" "n16671_6" "weight_jj[4]")
("n_ra[5]" 176 "n16671_5" "n16671_6" "weight_jj[5]")
("ss_q_47_10" 256 "pc[0]" "pc[2]" "pc[3]" "pc[1]")
("n_mem_10" 1911 "ss_q_47_10" "n16325_4" "weight_row_15_14" "winner_q_9_7")
("n_wa[0]" 36608 "sum_wa_0_9" "n15740_6" "n_mem_10" "weight_ii[0]")
("n_wa[1]" 36608 "sum_wa_0_9" "n15740_6" "n_mem_10" "weight_ii[1]")
("n_wa[2]" 36608 "sum_wa_0_9" "n15740_6" "n_mem_10" "weight_ii[2]")
("n_wa[3]" 36608 "sum_wa_0_9" "n15740_6" "n_mem_10" "weight_ii[3]")
("n_wa[4]" 36608 "sum_wa_0_9" "n15740_6" "n_mem_10" "weight_ii[4]")
("n_wa[5]" 36608 "sum_wa_0_9" "n15740_6" "n_mem_10" "weight_ii[5]")
("q_ra_2_16" 231 "pc[0]" "pc[1]" "pc[2]")
("q_ra_2_14" 64 "q_ra_2_16" "n15740_6" "pc[3]")
("q_ra_5_16" 6144 "pc[1]" "pc[2]" "pc[3]" "rotary_sine_7")
("q_ra_0_14" 8 "pc[0]" "q_ra_5_16")
("sum_wa_0_8" 256 "pc[4]" "pc[6]" "pc[7]" "pc[5]")
("q_ra_0_16" 128 "kk[0]" "sum_wa_0_8" "ss_q_47_13")
("q_ra[0]" 65528 "q_ra_2_14" "weight_ii[0]" "q_ra_0_14" "q_ra_0_16")
("q_ra_1_14" 8 "weight_ii[0]" "q_ra_5_16")
("q_ra_1_16" 128 "kk[1]" "sum_wa_0_8" "ss_q_47_13")
("q_ra[1]" 65528 "q_ra_2_14" "weight_ii[1]" "q_ra_1_14" "q_ra_1_16")
("q_ra_2_15" 8 "weight_ii[1]" "q_ra_5_16")
("q_ra_2_18" 128 "kk[2]" "sum_wa_0_8" "ss_q_47_13")
("q_ra[2]" 65528 "q_ra_2_14" "weight_ii[2]" "q_ra_2_15" "q_ra_2_18")
("q_ra_3_12" 1911 "weight_ii[2]" "q_ra_5_16" "weight_ii[3]" "q_ra_2_14")
("q_ra[3]" 33023 "weight_ii[0]" "sum_wa_0_8" "ss_q_47_13" "q_ra_3_12")
("q_ra_4_12" 1911 "weight_ii[3]" "q_ra_5_16" "weight_ii[4]" "q_ra_2_14")
("q_ra[4]" 33023 "weight_ii[1]" "sum_wa_0_8" "ss_q_47_13" "q_ra_4_12")
("q_ra_4_14" 8 "sum_wa_0_8" "ss_q_47_13")
("q_ra_5_18" 1911 "q_ra_4_14" "weight_ii[2]" "weight_ii[5]" "q_ra_2_14")
("q_ra[5]" 143 "weight_ii[4]" "q_ra_5_16" "q_ra_5_18")
("q_wa_0_13" 16384 "pc[1]" "pc[0]" "pc[2]" "pc[3]")
("q_wa_5_15" 4 "pc[2]" "pc[1]")
("q_wa_5_13" 63488 "pc[3]" "q_wa_5_15" "q_wa_0_13" "n15740_6")
("q_wa[0]" 63624 "rotary_sine_7" "q_wa_0_13" "weight_ii[0]" "q_wa_5_13")
("q_wa_5_17" 2048 "pc[3]" "rotary_sine_7" "pc[1]" "pc[2]")
("q_wa[1]" 63624 "q_wa_5_17" "weight_ii[0]" "weight_ii[1]" "q_wa_5_13")
("q_wa[2]" 63624 "q_wa_5_17" "weight_ii[1]" "weight_ii[2]" "q_wa_5_13")
("q_wa[3]" 63624 "q_wa_5_17" "weight_ii[2]" "weight_ii[3]" "q_wa_5_13")
("q_wa[4]" 63624 "q_wa_5_17" "weight_ii[3]" "weight_ii[4]" "q_wa_5_13")
("q_wa[5]" 63624 "weight_ii[5]" "q_wa_5_13" "weight_ii[4]" "q_wa_5_17")
("n15740_7" 1 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("k_re_17" 1911 "rotary_sine_7" "n15740_7" "n15740_6" "b_q_63_10")
("k_ra_4_16" 112 "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8" "k_re_17")
("k_re_16" 1911 "b_q_63_10" "rotary_sine_7" "weight_row_15_14" "sum_wa_0_8")
("k_ra[0]" 79 "k_ra_4_16" "weight_ii[0]" "k_re_16")
("rotary_sine_6" 1911 "n15740_7" "sum_wa_0_8" "rotary_sine_8" "rotary_sine_7")
("k_ra_4_13" 8 "rotary_sine_6" "k_re_16")
("k_ra[1]" 20292 "k_ra_4_13" "weight_ii[0]" "k_ra_4_16" "weight_ii[1]")
("k_ra[2]" 20292 "k_ra_4_13" "weight_ii[1]" "k_ra_4_16" "weight_ii[2]")
("k_ra[3]" 20292 "k_ra_4_13" "weight_ii[2]" "k_ra_4_16" "weight_ii[3]")
("k_ra[4]" 20292 "k_ra_4_13" "weight_ii[3]" "k_ra_4_16" "weight_ii[4]")
("k_wa_4_15" 248 "pc[0]" "rotary_sine_7" "pc[2]" "pc[1]")
("k_wa_4_14" 57331 "n15740_6" "k_wa_4_15" "pc[3]" "pc[2]")
("weight_base_17_14" 4 "pc[1]" "pc[2]")
("k_wa_0_13" 16384 "pc[3]" "pc[0]" "sum_wa_0_8" "weight_base_17_14")
("k_wa[0]" 244 "k_wa_4_14" "weight_ii[0]" "k_wa_0_13")
("k_wa_4_17" 1024 "pc[3]" "sum_wa_0_8" "pc[1]" "pc[2]")
("k_wa[1]" 36744 "k_wa_4_17" "weight_ii[0]" "k_wa_4_14" "weight_ii[1]")
("k_wa[2]" 36744 "k_wa_4_17" "weight_ii[1]" "k_wa_4_14" "weight_ii[2]")
("k_wa[3]" 36744 "k_wa_4_17" "weight_ii[2]" "k_wa_4_14" "weight_ii[3]")
("k_wa[4]" 36744 "k_wa_4_17" "weight_ii[3]" "k_wa_4_14" "weight_ii[4]")
("\\vc_mem_bank[0].write_enable_5" 16384 "pc[3]" "pc[1]" "pc[2]" "pc[0]")
("logit_re_12" 320 "pc[3]" "pc[1]" "pc[0]" "pc[2]")
("v_re_11" 1911 "\\vc_mem_bank[0].write_enable_5" "sum_wa_0_8" "rotary_sine_7" "logit_re_12")
("v_ra[0]" 4 "v_re_11" "weight_ii[0]")
("v_ra[1]" 4 "v_re_11" "weight_ii[1]")
("v_ra[2]" 4 "v_re_11" "weight_ii[2]")
("v_ra[3]" 4 "v_re_11" "weight_ii[3]")
("v_ra[4]" 4 "v_re_11" "weight_ii[4]")
("logit_mem_9" 16 "pc[2]" "pc[3]" "pc[1]")
("v_mem_10" 4096 "pc[1]" "pc[3]" "pc[2]" "pc[0]")
("v_wa[0]" 43008 "weight_ii[0]" "logit_mem_9" "v_mem_10" "rotary_sine_7")
("v_wa[1]" 43008 "weight_ii[1]" "logit_mem_9" "v_mem_10" "rotary_sine_7")
("v_wa[2]" 43008 "weight_ii[2]" "logit_mem_9" "v_mem_10" "rotary_sine_7")
("v_wa[3]" 43008 "weight_ii[3]" "logit_mem_9" "v_mem_10" "rotary_sine_7")
("v_wa[4]" 43008 "weight_ii[4]" "logit_mem_9" "v_mem_10" "rotary_sine_7")
("out_re_16" 64 "pc[3]" "pc[2]" "pc[1]")
("winner_q_9_8" 5120 "pc[3]" "pc[0]" "pc[1]" "pc[2]")
("out_re_14" 1911 "out_re_16" "ss_q_47_14" "ss_q_47_15" "winner_q_9_8")
("out_ra[0]" 112 "out_re_14" "out_re_15" "weight_ii[0]")
("out_ra[1]" 112 "out_re_14" "out_re_15" "weight_ii[1]")
("out_ra[2]" 112 "out_re_14" "out_re_15" "weight_ii[2]")
("out_ra[3]" 112 "out_re_14" "out_re_15" "weight_ii[3]")
("out_ra[4]" 112 "out_re_14" "out_re_15" "weight_ii[4]")
("out_ra[5]" 112 "out_re_14" "out_re_15" "weight_ii[5]")
("out_mem_15" 32 "ss_q_47_15" "pc[3]" "pc[2]")
("out_mem_11" 4 "pc[0]" "pc[1]")
("arg2_15_16" 8 "ss_q_47_14" "\\kc_mem_bank[0].write_enable_5")
("out_mem_12" 224 "v_mem_10" "rotary_sine_4" "ss_q_47_14")
("out_mem_9" 13 "out_mem_15" "out_mem_11" "arg2_15_16" "out_mem_12")
("out_wa[0]" 4 "out_mem_9" "weight_ii[0]")
("out_wa[1]" 4 "out_mem_9" "weight_ii[1]")
("out_wa[2]" 4 "out_mem_9" "weight_ii[2]")
("out_wa[3]" 4 "out_mem_9" "weight_ii[3]")
("out_wa[4]" 4 "out_mem_9" "weight_ii[4]")
("out_wa[5]" 4 "out_mem_9" "weight_ii[5]")
("max_re_15" 32768 "pc[1]" "pc[2]" "pc[3]" "sum_wa_0_8")
("arg0_39_37" 6144 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("score_ra[0]" 59904 "max_re_15" "sum_wa_0_8" "arg0_39_37" "weight_jj[0]")
("score_ra[1]" 59904 "max_re_15" "sum_wa_0_8" "arg0_39_37" "weight_jj[1]")
("score_ra[2]" 59904 "max_re_15" "sum_wa_0_8" "arg0_39_37" "weight_jj[2]")
("score_ra[3]" 59904 "max_re_15" "sum_wa_0_8" "arg0_39_37" "weight_jj[3]")
("score_ra[4]" 59904 "max_re_15" "sum_wa_0_8" "arg0_39_37" "weight_jj[4]")
("score_ra[5]" 59904 "max_re_15" "sum_wa_0_8" "arg0_39_37" "weight_jj[5]")
("score_ra[6]" 59904 "max_re_15" "sum_wa_0_8" "arg0_39_37" "weight_jj[6]")
("score_re_14" 21 "max_re_15" "sum_wa_0_8" "arg0_39_37")
("score_ra[7]" 20 "score_re_14" "weight_ii[0]" "weight_jj[7]")
("score_ra[8]" 1800 "weight_ii[0]" "weight_jj[7]" "score_re_14" "weight_ii[1]")
("score_ra_9_14" 8 "weight_ii[1]" "weight_ii[0]")
("score_ra[9]" 1800 "weight_jj[7]" "score_ra_9_14" "score_re_14" "weight_ii[2]")
("score_wa_9_14" 211 "pc[0]" "pc[1]" "pc[2]")
("score_wa[0]" 8192 "weight_jj[0]" "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa[1]" 8192 "weight_jj[1]" "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa[2]" 8192 "weight_jj[2]" "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa[3]" 8192 "weight_jj[3]" "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa[4]" 8192 "weight_jj[4]" "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa[5]" 8192 "weight_jj[5]" "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa[6]" 8192 "weight_jj[6]" "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa_9_13" 64 "score_wa_9_14" "pc[3]" "sum_wa_0_8")
("score_wa[7]" 96 "weight_ii[0]" "weight_jj[7]" "score_wa_9_13")
("score_wa[8]" 30720 "weight_ii[0]" "weight_jj[7]" "weight_ii[1]" "score_wa_9_13")
("score_wa[9]" 30720 "weight_jj[7]" "score_ra_9_14" "weight_ii[2]" "score_wa_9_13")
("prob_re_13" 512 "ss_q_47_14" "pc[2]" "pc[3]" "pc[0]")
("prob_ra[0]" 8 "weight_jj[0]" "prob_re_13")
("prob_ra[1]" 8 "weight_jj[1]" "prob_re_13")
("prob_ra[2]" 8 "weight_jj[2]" "prob_re_13")
("prob_ra[3]" 8 "weight_jj[3]" "prob_re_13")
("prob_ra[4]" 8 "weight_jj[4]" "prob_re_13")
("prob_ra[5]" 8 "weight_jj[5]" "prob_re_13")
("prob_ra[6]" 8 "weight_jj[6]" "prob_re_13")
("prob_ra[7]" 96 "weight_ii[0]" "weight_jj[7]" "prob_re_13")
("prob_ra[8]" 30720 "weight_ii[0]" "weight_jj[7]" "weight_ii[1]" "prob_re_13")
("prob_ra[9]" 30720 "weight_jj[7]" "score_ra_9_14" "weight_ii[2]" "prob_re_13")
("prob_wa[0]" 128 "weight_jj[0]" "ss_q_47_14" "n15740_7")
("prob_wa[1]" 128 "weight_jj[1]" "ss_q_47_14" "n15740_7")
("prob_wa[2]" 128 "weight_jj[2]" "ss_q_47_14" "n15740_7")
("prob_wa[3]" 128 "weight_jj[3]" "ss_q_47_14" "n15740_7")
("prob_wa[4]" 128 "weight_jj[4]" "ss_q_47_14" "n15740_7")
("prob_wa[5]" 128 "weight_jj[5]" "ss_q_47_14" "n15740_7")
("prob_wa[6]" 128 "weight_jj[6]" "ss_q_47_14" "n15740_7")
("prob_wa[7]" 24576 "weight_ii[0]" "weight_jj[7]" "ss_q_47_14" "n15740_7")
("prob_mem_8" 8 "ss_q_47_14" "n15740_7")
("prob_wa[8]" 30720 "weight_ii[0]" "weight_jj[7]" "weight_ii[1]" "prob_mem_8")
("prob_wa[9]" 30720 "weight_jj[7]" "score_ra_9_14" "weight_ii[2]" "prob_mem_8")
("max_ra[0]" 8 "weight_ii[0]" "max_re_15")
("max_ra[1]" 8 "weight_ii[1]" "max_re_15")
("max_ra[2]" 8 "weight_ii[2]" "max_re_15")
("max_wa[0]" 57344 "rotary_sine_4" "rotary_sine_8" "sum_wa_0_8" "weight_ii[0]")
("max_wa[1]" 57344 "rotary_sine_4" "rotary_sine_8" "sum_wa_0_8" "weight_ii[1]")
("max_wa[2]" 57344 "rotary_sine_4" "rotary_sine_8" "sum_wa_0_8" "weight_ii[2]")
("sum_re_10" 8 "ss_q_47_14" "weight_row_15_14")
("a_q_63_10" 256 "pc[0]" "pc[1]" "pc[3]" "pc[2]")
("att_ra_5_12" 8 "ss_q_47_14" "a_q_63_10")
("sum_ra[0]" 63624 "sum_re_10" "weight_ii[0]" "weight_ii[3]" "att_ra_5_12")
("sum_ra[1]" 63624 "sum_re_10" "weight_ii[1]" "weight_ii[4]" "att_ra_5_12")
("sum_ra[2]" 63624 "sum_re_10" "weight_ii[2]" "weight_ii[5]" "att_ra_5_12")
("sum_wa[0]" 63488 "sum_wa_0_8" "sum_wa_0_9" "sum_re_10" "weight_ii[0]")
("sum_wa[1]" 63488 "sum_wa_0_8" "sum_wa_0_9" "sum_re_10" "weight_ii[1]")
("sum_wa[2]" 63488 "sum_wa_0_8" "sum_wa_0_9" "sum_re_10" "weight_ii[2]")
("att_ra_0_18" 128 "weight_jj[0]" "ss_q_47_14" "\\kc_mem_bank[0].write_enable_5")
("att_ra_0_16" 128 "kk[0]" "ss_q_47_14" "att_ra_3_14")
("att_ra[0]" 65528 "att_ra_5_12" "weight_ii[0]" "att_ra_0_18" "att_ra_0_16")
("att_ra_1_18" 128 "weight_jj[1]" "ss_q_47_14" "\\kc_mem_bank[0].write_enable_5")
("att_ra_1_16" 128 "kk[1]" "ss_q_47_14" "att_ra_3_14")
("att_ra[1]" 65528 "att_ra_5_12" "weight_ii[1]" "att_ra_1_18" "att_ra_1_16")
("att_ra_2_18" 128 "weight_jj[2]" "ss_q_47_14" "\\kc_mem_bank[0].write_enable_5")
("att_ra_2_16" 128 "kk[2]" "ss_q_47_14" "att_ra_3_14")
("att_ra[2]" 65528 "att_ra_5_12" "weight_ii[2]" "att_ra_2_18" "att_ra_2_16")
("att_ra_3_12" 1911 "weight_jj[3]" "arg2_15_16" "weight_ii[3]" "att_ra_5_12")
("att_ra[3]" 33023 "weight_ii[0]" "ss_q_47_14" "att_ra_3_14" "att_ra_3_12")
("att_ra_4_15" 128 "weight_jj[4]" "ss_q_47_14" "\\kc_mem_bank[0].write_enable_5")
("att_ra_4_19" 128 "ss_q_47_14" "att_ra_3_14" "weight_ii[1]")
("att_ra[4]" 65528 "att_ra_5_12" "weight_ii[4]" "att_ra_4_15" "att_ra_4_19")
("att_ra_3_13" 8 "ss_q_47_14" "att_ra_3_14")
("att_ra_5_17" 1911 "att_ra_3_13" "weight_ii[2]" "weight_jj[5]" "arg2_15_16")
("att_ra[5]" 33023 "weight_ii[5]" "ss_q_47_14" "a_q_63_10" "att_ra_5_17")
("att_wa_5_14" 224 "ss_q_47_10" "a_q_63_10" "ss_q_47_14")
("att_wa[0]" 248 "weight_ii[0]" "att_wa_5_14" "att_ra_0_16")
("att_wa[1]" 248 "weight_ii[1]" "att_wa_5_14" "att_ra_1_16")
("att_wa[2]" 248 "weight_ii[2]" "att_wa_5_14" "att_ra_2_16")
("att_wa[3]" 63624 "weight_ii[3]" "att_wa_5_14" "weight_ii[0]" "att_ra_3_13")
("att_wa[4]" 248 "weight_ii[4]" "att_wa_5_14" "att_ra_4_19")
("att_wa[5]" 63624 "weight_ii[2]" "att_ra_3_13" "weight_ii[5]" "att_wa_5_14")
("weight_base_17_12" 16384 "pc[3]" "pc[0]" "ss_q_47_15" "weight_base_17_14")
("gate_re_15" 46927 "pc[0]" "pc[3]" "pc[2]" "pc[1]")
("gate_re_14" 4 "gate_re_15" "n16325_4")
("gate_ra[0]" 63624 "weight_base_17_12" "weight_jj[0]" "weight_ii[0]" "gate_re_14")
("gate_ra[1]" 63624 "weight_base_17_12" "weight_jj[1]" "weight_ii[1]" "gate_re_14")
("gate_ra[2]" 63624 "weight_base_17_12" "weight_jj[2]" "weight_ii[2]" "gate_re_14")
("gate_ra[3]" 63624 "weight_base_17_12" "weight_jj[3]" "weight_ii[3]" "gate_re_14")
("gate_ra[4]" 63624 "weight_base_17_12" "weight_jj[4]" "weight_ii[4]" "gate_re_14")
("gate_ra[5]" 63624 "weight_base_17_12" "weight_jj[5]" "weight_ii[5]" "gate_re_14")
("gate_ra[6]" 63624 "weight_ii[6]" "gate_re_14" "weight_jj[6]" "weight_base_17_12")
("gate_ra[7]" 63624 "weight_ii[7]" "gate_re_14" "weight_jj[7]" "weight_base_17_12")
("gate_mem_12" 512 "ss_q_47_15" "pc[2]" "pc[3]" "pc[1]")
("gate_mem_9" 61152 "\\kc_mem_bank[0].write_enable_5" "logit_re_12" "n16325_4" "gate_mem_12")
("gate_wa[0]" 8 "weight_ii[0]" "gate_mem_9")
("gate_wa[1]" 8 "weight_ii[1]" "gate_mem_9")
("gate_wa[2]" 8 "weight_ii[2]" "gate_mem_9")
("gate_wa[3]" 8 "weight_ii[3]" "gate_mem_9")
("gate_wa[4]" 8 "weight_ii[4]" "gate_mem_9")
("gate_wa[5]" 8 "weight_ii[5]" "gate_mem_9")
("gate_wa[6]" 8 "weight_ii[6]" "gate_mem_9")
("gate_wa[7]" 8 "weight_ii[7]" "gate_mem_9")
("up_re_14" 512 "pc[3]" "pc[1]" "pc[2]" "n16325_4")
("up_ra[0]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[0]")
("up_ra[1]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[1]")
("up_ra[2]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[2]")
("up_ra[3]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[3]")
("up_ra[4]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[4]")
("up_ra[5]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[5]")
("up_ra[6]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[6]")
("up_ra[7]" 59904 "up_re_14" "rotary_sine_8" "n16325_4" "weight_ii[7]")
("up_mem_10" 16 "pc[0]" "pc[2]" "pc[3]")
("up_wa[0]" 43008 "weight_ii[0]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("up_wa[1]" 43008 "weight_ii[1]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("up_wa[2]" 43008 "weight_ii[2]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("up_wa[3]" 43008 "weight_ii[3]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("up_wa[4]" 43008 "weight_ii[4]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("up_wa[5]" 43008 "weight_ii[5]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("up_wa[6]" 43008 "weight_ii[6]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("up_wa[7]" 43008 "weight_ii[7]" "up_mem_10" "\\vc_mem_bank[0].write_enable_5" "n16325_4")
("logit_re_17" 1911 "winner_q_9_7" "\\kc_mem_bank[0].write_enable_5" "winner_q_9_7" "\\vc_mem_bank[0].write_enable_5")
("logit_ra[0]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[0]")
("logit_ra[1]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[1]")
("logit_ra[2]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[2]")
("logit_ra[3]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[3]")
("logit_ra[4]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[4]")
("logit_ra[5]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[5]")
("logit_ra[6]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[6]")
("logit_ra[7]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[7]")
("logit_ra[8]" 36608 "att_ra_3_14" "winner_q_9_7" "logit_re_17" "weight_ii[8]")
("logit_mem_11" 512 "winner_q_9_7" "pc[2]" "pc[3]" "pc[1]")
("logit_wa[0]" 8 "weight_ii[0]" "logit_mem_11")
("logit_wa[1]" 8 "weight_ii[1]" "logit_mem_11")
("logit_wa[2]" 8 "weight_ii[2]" "logit_mem_11")
("logit_wa[3]" 8 "weight_ii[3]" "logit_mem_11")
("logit_wa[4]" 8 "weight_ii[4]" "logit_mem_11")
("logit_wa[5]" 8 "weight_ii[5]" "logit_mem_11")
("logit_wa[6]" 8 "weight_ii[6]" "logit_mem_11")
("logit_wa[7]" 8 "weight_ii[7]" "logit_mem_11")
("logit_wa[8]" 8 "weight_ii[8]" "logit_mem_11")
))
(defconst *s14-scratch-addr-outputs* '(
"x_ra[0]"
"x_ra[1]"
"x_ra[2]"
"x_ra[3]"
"x_ra[4]"
"x_ra[5]"
"x_wa[0]"
"x_wa[1]"
"x_wa[2]"
"x_wa[3]"
"x_wa[4]"
"x_wa[5]"
"n_ra[0]"
"n_ra[1]"
"n_ra[2]"
"n_ra[3]"
"n_ra[4]"
"n_ra[5]"
"n_wa[0]"
"n_wa[1]"
"n_wa[2]"
"n_wa[3]"
"n_wa[4]"
"n_wa[5]"
"q_ra[0]"
"q_ra[1]"
"q_ra[2]"
"q_ra[3]"
"q_ra[4]"
"q_ra[5]"
"q_wa[0]"
"q_wa[1]"
"q_wa[2]"
"q_wa[3]"
"q_wa[4]"
"q_wa[5]"
"k_ra[0]"
"k_ra[1]"
"k_ra[2]"
"k_ra[3]"
"k_ra[4]"
"k_wa[0]"
"k_wa[1]"
"k_wa[2]"
"k_wa[3]"
"k_wa[4]"
"v_ra[0]"
"v_ra[1]"
"v_ra[2]"
"v_ra[3]"
"v_ra[4]"
"v_wa[0]"
"v_wa[1]"
"v_wa[2]"
"v_wa[3]"
"v_wa[4]"
"out_ra[0]"
"out_ra[1]"
"out_ra[2]"
"out_ra[3]"
"out_ra[4]"
"out_ra[5]"
"out_wa[0]"
"out_wa[1]"
"out_wa[2]"
"out_wa[3]"
"out_wa[4]"
"out_wa[5]"
"score_ra[0]"
"score_ra[1]"
"score_ra[2]"
"score_ra[3]"
"score_ra[4]"
"score_ra[5]"
"score_ra[6]"
"score_ra[7]"
"score_ra[8]"
"score_ra[9]"
"score_wa[0]"
"score_wa[1]"
"score_wa[2]"
"score_wa[3]"
"score_wa[4]"
"score_wa[5]"
"score_wa[6]"
"score_wa[7]"
"score_wa[8]"
"score_wa[9]"
"prob_ra[0]"
"prob_ra[1]"
"prob_ra[2]"
"prob_ra[3]"
"prob_ra[4]"
"prob_ra[5]"
"prob_ra[6]"
"prob_ra[7]"
"prob_ra[8]"
"prob_ra[9]"
"prob_wa[0]"
"prob_wa[1]"
"prob_wa[2]"
"prob_wa[3]"
"prob_wa[4]"
"prob_wa[5]"
"prob_wa[6]"
"prob_wa[7]"
"prob_wa[8]"
"prob_wa[9]"
"max_ra[0]"
"max_ra[1]"
"max_ra[2]"
"max_wa[0]"
"max_wa[1]"
"max_wa[2]"
"sum_ra[0]"
"sum_ra[1]"
"sum_ra[2]"
"sum_wa[0]"
"sum_wa[1]"
"sum_wa[2]"
"att_ra[0]"
"att_ra[1]"
"att_ra[2]"
"att_ra[3]"
"att_ra[4]"
"att_ra[5]"
"att_wa[0]"
"att_wa[1]"
"att_wa[2]"
"att_wa[3]"
"att_wa[4]"
"att_wa[5]"
"gate_ra[0]"
"gate_ra[1]"
"gate_ra[2]"
"gate_ra[3]"
"gate_ra[4]"
"gate_ra[5]"
"gate_ra[6]"
"gate_ra[7]"
"gate_wa[0]"
"gate_wa[1]"
"gate_wa[2]"
"gate_wa[3]"
"gate_wa[4]"
"gate_wa[5]"
"gate_wa[6]"
"gate_wa[7]"
"up_ra[0]"
"up_ra[1]"
"up_ra[2]"
"up_ra[3]"
"up_ra[4]"
"up_ra[5]"
"up_ra[6]"
"up_ra[7]"
"up_wa[0]"
"up_wa[1]"
"up_wa[2]"
"up_wa[3]"
"up_wa[4]"
"up_wa[5]"
"up_wa[6]"
"up_wa[7]"
"logit_ra[0]"
"logit_ra[1]"
"logit_ra[2]"
"logit_ra[3]"
"logit_ra[4]"
"logit_ra[5]"
"logit_ra[6]"
"logit_ra[7]"
"logit_ra[8]"
"logit_wa[0]"
"logit_wa[1]"
"logit_wa[2]"
"logit_wa[3]"
"logit_wa[4]"
"logit_wa[5]"
"logit_wa[6]"
"logit_wa[7]"
"logit_wa[8]"
))
(defconst *s14-scratch-addr-cuts* '(
("pc[6]" "pc" 6)
("pc[7]" "pc" 7)
("pc[4]" "pc" 4)
("pc[5]" "pc" 5)
("pc[0]" "pc" 0)
("pc[1]" "pc" 1)
("pc[2]" "pc" 2)
("pc[3]" "pc" 3)
("weight_ii[0]" "i" 0)
("weight_ii[1]" "i" 1)
("weight_ii[2]" "i" 2)
("weight_ii[3]" "i" 3)
("weight_ii[4]" "i" 4)
("weight_ii[5]" "i" 5)
("weight_jj[0]" "j" 0)
("weight_jj[1]" "j" 1)
("weight_jj[2]" "j" 2)
("weight_jj[3]" "j" 3)
("weight_jj[4]" "j" 4)
("weight_jj[5]" "j" 5)
("kk[0]" "kk" 0)
("kk[1]" "kk" 1)
("kk[2]" "kk" 2)
("weight_jj[6]" "j" 6)
("weight_jj[7]" "j" 7)
("weight_ii[6]" "i" 6)
("weight_ii[7]" "i" 7)
("weight_ii[8]" "i" 8)
))
