(in-package "ACL2")
(defconst *s14-routed-simple-cuts* '(
("pc[4]" "pc" 4)
("pc[5]" "pc" 5)
("pc[6]" "pc" 6)
("pc[7]" "pc" 7)
("pc[1]" "pc" 1)
("pc[3]" "pc" 3)
("pc[2]" "pc" 2)
("pc[0]" "pc" 0)
("age[0]" "age" 0)
("age[1]" "age" 1)
("age[2]" "age" 2)
("fault" "fault" 0)
("busy_Z" "busy" 0)
("service_rst_n" "rst" 0)
("n216_7" "permit" 0)
("age[3]" "age" 3)
("age[4]" "age" 4)
("age[5]" "age" 5)
("age[6]" "age" 6)
))
(defconst *s14-routed-simple-gates* '(
("n15740_6" 1 "pc[4]" "pc[5]" "pc[6]" "pc[7]")
("v_mem_10" 4096 "pc[1]" "pc[3]" "pc[2]" "pc[0]")
("ss_q_47_14" 4096 "pc[6]" "pc[7]" "pc[4]" "pc[5]")
("rotary_sine_8" 16384 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("ss_q_47_15" 4096 "pc[5]" "pc[7]" "pc[6]" "pc[4]")
("q_wa_0_13" 16384 "pc[1]" "pc[0]" "pc[2]" "pc[3]")
("den_q_47_12" 1911 "ss_q_47_14" "rotary_sine_8" "ss_q_47_15" "q_wa_0_13")
("den_q_47_16" 112 "n15740_6" "v_mem_10" "den_q_47_12")
("age_6_9" 16384 "fault" "busy_Z" "service_rst_n" "n216_7")
("n12571_5" 1 "age[3]" "age[4]" "age[5]" "age[6]")
("n12571_4" 64 "age[2]" "age_6_9" "n12571_5")
("n16857_4" 64 "age[0]" "age[1]" "n12571_4")
("rotary_sine_4" 256 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("n15740_7" 1 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("sum_wa_0_8" 256 "pc[4]" "pc[6]" "pc[7]" "pc[5]")
("rotary_sine_7" 256 "pc[5]" "pc[6]" "pc[7]" "pc[4]")
("rotary_sine_6" 1911 "n15740_7" "sum_wa_0_8" "rotary_sine_8" "rotary_sine_7")
("n16325_4" 256 "pc[4]" "pc[5]" "pc[7]" "pc[6]")
("a_q_63_8" 1911 "n16325_4" "q_wa_0_13" "ss_q_47_15" "n15740_7")
("n12054_51" 28672 "rotary_sine_4" "n15740_6" "rotary_sine_6" "a_q_63_8")
("weight_row_15_14" 256 "pc[1]" "pc[2]" "pc[3]" "pc[0]")
("sum_re_10" 8 "ss_q_47_14" "weight_row_15_14")
("n12054_55" 2048 "pc[3]" "rotary_sine_7" "pc[2]" "pc[1]")
("max_re_11" 128 "pc[1]" "pc[2]" "pc[3]")
("weight_base_17_11" 8 "ss_q_47_15" "rotary_sine_8")
("winner_q_9_7" 4096 "pc[4]" "pc[7]" "pc[6]" "pc[5]")
("b_q_63_10" 32768 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("a_fetch_8" 1911 "n15740_7" "winner_q_9_7" "ss_q_47_15" "b_q_63_10")
("n12054_42" 1792 "n16325_4" "max_re_11" "weight_base_17_11" "a_fetch_8")
("q_ra_5_14" 231 "pc[1]" "pc[2]" "pc[3]")
("q_re_17" 16 "pc[0]" "q_ra_5_14" "rotary_sine_7")
("a_q_63_10" 256 "pc[0]" "pc[1]" "pc[3]" "pc[2]")
("\\kc_mem_bank[0].write_enable_5" 4096 "pc[0]" "pc[3]" "pc[2]" "pc[1]")
("a_q_63_7" 1911 "rotary_sine_7" "a_q_63_10" "ss_q_47_15" "\\kc_mem_bank[0].write_enable_5")
("ss_q_47_10" 256 "pc[0]" "pc[2]" "pc[3]" "pc[1]")
("b_q_63_8" 1911 "b_q_63_10" "n16325_4" "ss_q_47_15" "ss_q_47_10")
("pos_6_18" 64 "q_re_17" "a_q_63_7" "b_q_63_8")
("n12054_37" 4096 "sum_re_10" "n12054_55" "n12054_42" "pos_6_18")
("sum_wa_0_9" 4096 "pc[1]" "pc[2]" "pc[0]" "pc[3]")
("arg1_9_40" 65024 "n15740_7" "v_mem_10" "sum_wa_0_9" "n16325_4")
("logit_mem_9" 16 "pc[2]" "pc[3]" "pc[1]")
("n12054_47" 1911 "sum_wa_0_8" "logit_mem_9" "rotary_sine_7" "b_q_63_10")
("n14128_13" 1911 "q_wa_0_13" "sum_wa_0_8" "rotary_sine_4" "ss_q_47_15")
("\\vc_mem_bank[0].write_enable_5" 16384 "pc[3]" "pc[1]" "pc[2]" "pc[0]")
("n16325_5" 4096 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("n12054_48" 1911 "ss_q_47_14" "\\vc_mem_bank[0].write_enable_5" "n15740_6" "n16325_5")
("n12054_43" 16384 "arg1_9_40" "n12054_47" "n14128_13" "n12054_48")
("out_mem_13" 4 "pc[3]" "pc[2]")
("n12054_57" 21843 "n15740_6" "ss_q_47_14" "pc[0]" "pc[1]")
("arg1_0_34" 8 "sum_wa_0_8" "n16325_5")
("arg1_8_40" 1911 "rotary_sine_7" "n15740_7" "ss_q_47_15" "weight_row_15_14")
("n12054_44" 3328 "out_mem_13" "n12054_57" "arg1_0_34" "arg1_8_40")
("token_fetch_7" 8 "n15740_6" "weight_row_15_14")
("weight_base_9_13" 8 "ss_q_47_14" "b_q_63_10")
("n12054_53" 273 "token_fetch_7" "weight_base_9_13" "weight_row_15_14" "n16325_4")
("out_re_16" 64 "pc[3]" "pc[2]" "pc[1]")
("a_fetch_10" 128 "pc[0]" "rotary_sine_7" "out_re_16")
("n12054_46" 7 "sum_wa_0_9" "ss_q_47_14" "a_fetch_10")
("n12054_38" 32768 "n12054_43" "n12054_44" "n12054_53" "n12054_46")
("n12054_34" 32768 "n12054_51" "den_q_47_12" "n12054_37" "n12054_38")
("n12036_37" 8 "winner_q_9_7" "\\kc_mem_bank[0].write_enable_5")
("n12090_46" 124 "pc[2]" "pc[1]" "pc[3]")
("n12090_38" 64 "n12090_46" "pc[0]" "rotary_sine_7")
("rotary_read_12" 1911 "rotary_sine_7" "sum_wa_0_9" "weight_row_15_14" "sum_wa_0_8")
("q_wa_5_17" 2048 "pc[3]" "rotary_sine_7" "pc[1]" "pc[2]")
("k_wa_4_17" 1024 "pc[3]" "sum_wa_0_8" "pc[1]" "pc[2]")
("out_mem_11" 4 "pc[0]" "pc[1]")
("arg0_6_46" 24576 "pc[2]" "pc[3]" "out_mem_11" "n16325_4")
("n12090_47" 7 "n16325_5" "ss_q_47_15" "k_wa_4_17" "arg0_6_46")
("n12090_39" 16384 "q_wa_5_17" "den_q_47_12" "n12054_46" "n12090_47")
("att_ra_3_14" 4096 "pc[2]" "pc[3]" "pc[0]" "pc[1]")
("n12090_48" 8 "winner_q_9_7" "att_ra_3_14")
("ss_q_47_13" 16384 "pc[2]" "pc[1]" "pc[0]" "pc[3]")
("q_ra_4_14" 8 "sum_wa_0_8" "ss_q_47_13")
("prob_mem_8" 8 "ss_q_47_14" "n15740_7")
("n12090_40" 1 "n12090_48" "sum_re_10" "q_ra_4_14" "prob_mem_8")
("n12090_32" 16384 "n12090_38" "rotary_read_12" "n12090_39" "n12090_40")
("up_mem_10" 16 "pc[0]" "pc[2]" "pc[3]")
("n12090_41" 64 "pc[1]" "pc[0]" "pc[3]")
("n12090_33" 1911 "up_mem_10" "ss_q_47_14" "n15740_6" "n12090_41")
("att_ra_3_13" 8 "ss_q_47_14" "att_ra_3_14")
("weight_base_17_14" 4 "pc[1]" "pc[2]")
("weight_base_15_19" 128 "pc[0]" "pc[1]" "pc[3]")
("n16671_6" 1911 "rotary_sine_7" "att_ra_3_14" "n15740_6" "weight_base_15_19")
("n12090_42" 32930 "pc[3]" "ss_q_47_14" "weight_base_17_14" "n16671_6")
("weight_base_8_17" 1 "pc[0]" "pc[1]")
("weight_base_16_20" 256 "pc[5]" "pc[6]" "pc[7]" "att_ra_3_14")
("n14127_13" 191 "pc[2]" "ss_q_47_15" "weight_base_8_17" "weight_base_16_20")
("n12090_56" 32512 "pc[3]" "n16325_4" "weight_base_8_17" "n14127_13")
("n14127_12" 8 "pc[0]" "pc[1]")
("n12090_50" 28672 "pc[3]" "pc[2]" "ss_q_47_15" "n14127_12")
("arg2_15_16" 8 "ss_q_47_14" "\\kc_mem_bank[0].write_enable_5")
("n_mem_10" 1911 "ss_q_47_10" "n16325_4" "weight_row_15_14" "winner_q_9_7")
("n12090_58" 1024 "pc[3]" "n15740_6" "pc[1]" "pc[2]")
("weight_base_17_12" 16384 "pc[3]" "pc[0]" "ss_q_47_15" "weight_base_17_14")
("weight_base_11_15" 8 "n16325_4" "a_q_63_10")
("ell_2_9" 8 "ss_q_47_15" "sum_wa_0_9")
("n12090_51" 1 "n12090_58" "weight_base_17_12" "weight_base_11_15" "ell_2_9")
("n12090_44" 4096 "n12090_50" "arg2_15_16" "n_mem_10" "n12090_51")
("n12090_34" 4096 "att_ra_3_13" "n12090_42" "n12090_56" "n12090_44")
("n12090_29" 16384 "n12036_37" "n12090_32" "n12090_33" "n12090_34")
("den_q_47_9" 8 "n15740_6" "a_q_63_10")
("n12091_71" 5461 "n16325_5" "pc[0]" "pc[1]" "pc[3]")
("k_re_16" 1911 "b_q_63_10" "rotary_sine_7" "weight_row_15_14" "sum_wa_0_8")
("k_ra_4_13" 8 "rotary_sine_6" "k_re_16")
("n12091_60" 50432 "den_q_47_9" "n12091_71" "ss_q_47_15" "k_ra_4_13")
("n12091_48" 7936 "\\kc_mem_bank[0].write_enable_5" "att_ra_3_14" "n15740_6" "n12091_60")
("a_fetch_7" 8 "ss_q_47_15" "weight_row_15_14")
("n12091_61" 7 "\\vc_mem_bank[0].write_enable_5" "n15740_6" "weight_base_9_13" "weight_base_17_12")
("b_q_63_7" 8 "rotary_sine_8" "n16325_4")
("weight_base_8_15" 24576 "pc[2]" "pc[3]" "weight_base_8_17" "n16325_4")
("n12091_62" 1 "att_ra_3_13" "arg2_15_16" "b_q_63_7" "weight_base_8_15")
("n12091_49" 4096 "weight_base_17_11" "a_fetch_7" "n12091_61" "n12091_62")
("arg0_39_37" 6144 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("arg0_32_32" 8 "sum_wa_0_8" "arg0_39_37")
("a_fetch_16" 1 "rotary_sine_4" "sum_wa_0_9" "\\vc_mem_bank[0].write_enable_5")
("n12091_69" 16 "\\kc_mem_bank[0].write_enable_5" "att_ra_3_14" "a_fetch_16")
("n12091_63" 28791 "b_q_63_10" "n16325_4" "n12091_69" "rotary_sine_7")
("logit_re_17" 1911 "winner_q_9_7" "\\kc_mem_bank[0].write_enable_5" "winner_q_9_7" "\\vc_mem_bank[0].write_enable_5")
("logit_ra_0_10" 112 "att_ra_3_14" "winner_q_9_7" "logit_re_17")
("max_re_15" 32768 "pc[1]" "pc[2]" "pc[3]" "sum_wa_0_8")
("n12091_64" 31 "q_wa_0_13" "n15740_7" "n16325_4" "max_re_15")
("n12091_50" 16384 "arg0_32_32" "n12091_63" "logit_ra_0_10" "n12091_64")
("n12091_39" 8192 "n12091_48" "n12090_42" "n12091_49" "n12091_50")
("n12091_54" 8 "weight_row_15_14" "n16325_4")
("c_q_63_7" 53 "sum_wa_0_8" "rotary_sine_7" "pc[3]")
("b_q_63_13" 4 "pc[2]" "pc[1]" "c_q_63_7")
("a_fetch_18" 512 "ss_q_47_14" "pc[0]" "pc[2]" "pc[3]")
("n12091_66" 224 "v_mem_10" "ss_q_47_10" "n16325_4")
("n12091_55" 61627 "n12091_66" "a_q_63_8" "\\kc_mem_bank[0].write_enable_5" "ss_q_47_15")
("n12091_44" 1 "n12091_54" "b_q_63_13" "a_fetch_18" "n12091_55")
("n12054_40" 8 "rotary_sine_4" "n15740_6")
("gate_mem_12" 512 "ss_q_47_15" "pc[2]" "pc[3]" "pc[1]")
("n12091_56" 7 "sum_wa_0_8" "q_wa_0_13" "q_wa_5_17" "gate_mem_12")
("arg0_6_48" 64 "q_ra_5_14" "ss_q_47_15" "pc[0]")
("n12091_57" 7 "sum_wa_0_9" "n15740_6" "arg0_6_48")
("n12091_45" 16384 "n12054_40" "n12091_56" "n12091_57" "logit_re_17")
("att_ra_5_12" 8 "ss_q_47_14" "a_q_63_10")
("n12091_73" 2048 "pc[3]" "n15740_6" "pc[1]" "pc[2]")
("n12091_58" 239 "pc[3]" "pc[1]" "rotary_sine_7" "n12091_73")
("n12091_46" 3328 "max_re_15" "pc[0]" "att_ra_5_12" "n12091_58")
("den_fetch_8" 8 "n15740_7" "winner_q_9_7")
("n12091_59" 7 "\\vc_mem_bank[0].write_enable_5" "ss_q_47_14" "k_wa_4_17" "arg0_6_46")
("n12090_49" 8 "pc[3]" "n16325_4")
("a_fetch_12" 8 "weight_row_15_14" "winner_q_9_7")
("n14123_12" 191 "pc[2]" "n12090_49" "pc[0]" "a_fetch_12")
("n12091_47" 16384 "den_fetch_8" "n12091_59" "den_q_47_16" "n14123_12")
("n12091_38" 32768 "n12091_44" "n12091_45" "n12091_46" "n12091_47")
("n16857_12" 1792 "n12054_34" "n12090_29" "n12091_39" "n12091_38")
("response_valid_o_12" 1024 "n12091_38" "n12091_39" "n12054_34" "n12090_29")
("simple_value_63_12" 8 "den_q_47_16" "n16857_4" "n16857_12" "response_valid_o_12")
("GND" 0)
))
(defconst *s14-routed-simple-controls* '(
"simple_value_63_12"
"GND"
))
(defconst *s14-routed-simple-data* '(
"n12098_27"
"n12097_27"
"n12096_27"
"n12095_27"
"n12094_27"
"n12093_27"
"n12092_27"
"n12091_27"
"n12090_27"
"n12089_27"
"n12088_27"
"n12087_27"
"n12086_27"
"n12085_27"
"n12084_27"
"n12083_27"
"n12082_27"
"n12081_27"
"n12080_27"
"n12079_27"
"n12078_27"
"n12077_27"
"n12076_27"
"n12075_27"
"n12074_27"
"n12073_27"
"n12072_27"
"n12071_27"
"n12070_27"
"n12069_27"
"n12068_27"
"n12067_30"
"n12066_30"
"n12065_30"
"n12064_30"
"n12063_30"
"n12062_30"
"n12061_30"
"n12060_30"
"n12059_30"
"n12058_30"
"n12057_30"
"n12056_30"
"n12055_30"
"n12054_30"
"n12053_30"
"n12052_30"
"n12051_30"
"n12050_30"
"n12049_30"
"n12048_30"
"n12047_30"
"n12046_30"
"n12045_30"
"n12044_30"
"n12043_30"
"n12042_30"
"n12041_30"
"n12040_30"
"n12039_30"
"n12038_30"
"n12037_30"
"n12036_30"
"n12035_37"
))
(defconst *s14-routed-simple-q* '(
"simple_value[0]"
"simple_value[1]"
"simple_value[2]"
"simple_value[3]"
"simple_value[4]"
"simple_value[5]"
"simple_value[6]"
"simple_value[7]"
"simple_value[8]"
"simple_value[9]"
"simple_value[10]"
"simple_value[11]"
"simple_value[12]"
"simple_value[13]"
"simple_value[14]"
"simple_value[15]"
"simple_value[16]"
"simple_value[17]"
"simple_value[18]"
"simple_value[19]"
"simple_value[20]"
"simple_value[21]"
"simple_value[22]"
"simple_value[23]"
"simple_value[24]"
"simple_value[25]"
"simple_value[26]"
"simple_value[27]"
"simple_value[28]"
"simple_value[29]"
"simple_value[30]"
"simple_value[31]"
"simple_value[32]"
"simple_value[33]"
"simple_value[34]"
"simple_value[35]"
"simple_value[36]"
"simple_value[37]"
"simple_value[38]"
"simple_value[39]"
"simple_value[40]"
"simple_value[41]"
"simple_value[42]"
"simple_value[43]"
"simple_value[44]"
"simple_value[45]"
"simple_value[46]"
"simple_value[47]"
"simple_value[48]"
"simple_value[49]"
"simple_value[50]"
"simple_value[51]"
"simple_value[52]"
"simple_value[53]"
"simple_value[54]"
"simple_value[55]"
"simple_value[56]"
"simple_value[57]"
"simple_value[58]"
"simple_value[59]"
"simple_value[60]"
"simple_value[61]"
"simple_value[62]"
"simple_value[63]"
))
