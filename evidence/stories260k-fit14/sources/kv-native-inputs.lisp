(in-package "ACL2")
(defconst *m5d-kv-gates* '(
("GND" 0)
("n6813_2" 232 "tape_addr[0]" "weight_ii[5]" "GND")
("n6812_2" 232 "tape_addr[1]" "weight_ii[6]" "n6813_2")
("n6811_2" 232 "tape_addr[2]" "weight_ii[7]" "n6812_2")
("n6810_2" 232 "tape_addr[3]" "weight_ii[8]" "n6811_2")
("n6809_2" 232 "tape_addr[4]" "GND" "n6810_2")
("n6808_2" 232 "tape_addr[5]" "GND" "n6809_2")
("n6807_2" 232 "tape_addr[6]" "GND" "n6808_2")
("n6806_2" 232 "ell[0]" "GND" "n6807_2")
("n6805_2" 232 "ell[1]" "GND" "n6806_2")
("n6804_1" 150 "ell[2]" "GND" "n6805_2")
("age_6_9" 16384 "fault" "busy_Z" "service_rst_n" "n216_7")
("n14067_8" 32768 "age[0]" "age[1]" "age[2]" "age[3]")
("n14068_10" 32768 "age[4]" "age[5]" "age[6]" "n14067_8")
("n12571_5" 1 "age[3]" "age[4]" "age[5]" "age[6]")
("n14068_11" 32768 "age[0]" "age[1]" "age[2]" "n12571_5")
("rotary_sine_4" 256 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("n15740_6" 1 "pc[4]" "pc[5]" "pc[6]" "pc[7]")
("n15740_7" 1 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("sum_wa_0_8" 256 "pc[4]" "pc[6]" "pc[7]" "pc[5]")
("rotary_sine_8" 16384 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("rotary_sine_7" 256 "pc[5]" "pc[6]" "pc[7]" "pc[4]")
("rotary_sine_6" 1911 "n15740_7" "sum_wa_0_8" "rotary_sine_8" "rotary_sine_7")
("n16325_4" 256 "pc[4]" "pc[5]" "pc[7]" "pc[6]")
("q_wa_0_13" 16384 "pc[1]" "pc[0]" "pc[2]" "pc[3]")
("ss_q_47_15" 4096 "pc[5]" "pc[7]" "pc[6]" "pc[4]")
("a_q_63_8" 1911 "n16325_4" "q_wa_0_13" "ss_q_47_15" "n15740_7")
("n12054_51" 28672 "rotary_sine_4" "n15740_6" "rotary_sine_6" "a_q_63_8")
("ss_q_47_14" 4096 "pc[6]" "pc[7]" "pc[4]" "pc[5]")
("den_q_47_12" 1911 "ss_q_47_14" "rotary_sine_8" "ss_q_47_15" "q_wa_0_13")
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
("v_mem_10" 4096 "pc[1]" "pc[3]" "pc[2]" "pc[0]")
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
("n12091_54" 8 "weight_row_15_14" "n16325_4")
("c_q_63_7" 53 "sum_wa_0_8" "rotary_sine_7" "pc[3]")
("b_q_63_13" 4 "pc[2]" "pc[1]" "c_q_63_7")
("a_fetch_18" 512 "ss_q_47_14" "pc[0]" "pc[2]" "pc[3]")
("n12091_66" 224 "v_mem_10" "ss_q_47_10" "n16325_4")
("n12091_55" 61627 "n12091_66" "a_q_63_8" "\\kc_mem_bank[0].write_enable_5" "ss_q_47_15")
("n12091_44" 1 "n12091_54" "b_q_63_13" "a_fetch_18" "n12091_55")
("n12054_40" 8 "rotary_sine_4" "n15740_6")
("q_wa_5_17" 2048 "pc[3]" "rotary_sine_7" "pc[1]" "pc[2]")
("gate_mem_12" 512 "ss_q_47_15" "pc[2]" "pc[3]" "pc[1]")
("n12091_56" 7 "sum_wa_0_8" "q_wa_0_13" "q_wa_5_17" "gate_mem_12")
("arg0_6_48" 64 "q_ra_5_14" "ss_q_47_15" "pc[0]")
("n12091_57" 7 "sum_wa_0_9" "n15740_6" "arg0_6_48")
("logit_re_17" 1911 "winner_q_9_7" "\\kc_mem_bank[0].write_enable_5" "winner_q_9_7" "\\vc_mem_bank[0].write_enable_5")
("n12091_45" 16384 "n12054_40" "n12091_56" "n12091_57" "logit_re_17")
("max_re_15" 32768 "pc[1]" "pc[2]" "pc[3]" "sum_wa_0_8")
("att_ra_5_12" 8 "ss_q_47_14" "a_q_63_10")
("n12091_73" 2048 "pc[3]" "n15740_6" "pc[1]" "pc[2]")
("n12091_58" 239 "pc[3]" "pc[1]" "rotary_sine_7" "n12091_73")
("n12091_46" 3328 "max_re_15" "pc[0]" "att_ra_5_12" "n12091_58")
("den_fetch_8" 8 "n15740_7" "winner_q_9_7")
("k_wa_4_17" 1024 "pc[3]" "sum_wa_0_8" "pc[1]" "pc[2]")
("out_mem_11" 4 "pc[0]" "pc[1]")
("arg0_6_46" 24576 "pc[2]" "pc[3]" "out_mem_11" "n16325_4")
("n12091_59" 7 "\\vc_mem_bank[0].write_enable_5" "ss_q_47_14" "k_wa_4_17" "arg0_6_46")
("den_q_47_16" 112 "n15740_6" "v_mem_10" "den_q_47_12")
("n12090_49" 8 "pc[3]" "n16325_4")
("a_fetch_12" 8 "weight_row_15_14" "winner_q_9_7")
("n14123_12" 191 "pc[2]" "n12090_49" "pc[0]" "a_fetch_12")
("n12091_47" 16384 "den_fetch_8" "n12091_59" "den_q_47_16" "n14123_12")
("n12091_38" 32768 "n12091_44" "n12091_45" "n12091_46" "n12091_47")
("att_ra_3_14" 4096 "pc[2]" "pc[3]" "pc[0]" "pc[1]")
("den_q_47_9" 8 "n15740_6" "a_q_63_10")
("n12091_71" 5461 "n16325_5" "pc[0]" "pc[1]" "pc[3]")
("k_re_16" 1911 "b_q_63_10" "rotary_sine_7" "weight_row_15_14" "sum_wa_0_8")
("k_ra_4_13" 8 "rotary_sine_6" "k_re_16")
("n12091_60" 50432 "den_q_47_9" "n12091_71" "ss_q_47_15" "k_ra_4_13")
("n12091_48" 7936 "\\kc_mem_bank[0].write_enable_5" "att_ra_3_14" "n15740_6" "n12091_60")
("weight_base_17_14" 4 "pc[1]" "pc[2]")
("weight_base_15_19" 128 "pc[0]" "pc[1]" "pc[3]")
("n16671_6" 1911 "rotary_sine_7" "att_ra_3_14" "n15740_6" "weight_base_15_19")
("n12090_42" 32930 "pc[3]" "ss_q_47_14" "weight_base_17_14" "n16671_6")
("a_fetch_7" 8 "ss_q_47_15" "weight_row_15_14")
("weight_base_17_12" 16384 "pc[3]" "pc[0]" "ss_q_47_15" "weight_base_17_14")
("n12091_61" 7 "\\vc_mem_bank[0].write_enable_5" "n15740_6" "weight_base_9_13" "weight_base_17_12")
("att_ra_3_13" 8 "ss_q_47_14" "att_ra_3_14")
("arg2_15_16" 8 "ss_q_47_14" "\\kc_mem_bank[0].write_enable_5")
("b_q_63_7" 8 "rotary_sine_8" "n16325_4")
("weight_base_8_17" 1 "pc[0]" "pc[1]")
("weight_base_8_15" 24576 "pc[2]" "pc[3]" "weight_base_8_17" "n16325_4")
("n12091_62" 1 "att_ra_3_13" "arg2_15_16" "b_q_63_7" "weight_base_8_15")
("n12091_49" 4096 "weight_base_17_11" "a_fetch_7" "n12091_61" "n12091_62")
("arg0_39_37" 6144 "pc[0]" "pc[1]" "pc[2]" "pc[3]")
("arg0_32_32" 8 "sum_wa_0_8" "arg0_39_37")
("a_fetch_16" 1 "rotary_sine_4" "sum_wa_0_9" "\\vc_mem_bank[0].write_enable_5")
("n12091_69" 16 "\\kc_mem_bank[0].write_enable_5" "att_ra_3_14" "a_fetch_16")
("n12091_63" 28791 "b_q_63_10" "n16325_4" "n12091_69" "rotary_sine_7")
("logit_ra_0_10" 112 "att_ra_3_14" "winner_q_9_7" "logit_re_17")
("n12091_64" 31 "q_wa_0_13" "n15740_7" "n16325_4" "max_re_15")
("n12091_50" 16384 "arg0_32_32" "n12091_63" "logit_ra_0_10" "n12091_64")
("n12091_39" 8192 "n12091_48" "n12090_42" "n12091_49" "n12091_50")
("response_valid_o_8" 4 "n12091_38" "n12091_39")
("n14068_8" 13619 "n14068_10" "n14068_11" "n12054_34" "response_valid_o_8")
("n15740_4" 2 "age_6_9" "n14068_8")
("\\kc_mem_bank[0].write_enable" 16384 "n6804_1" "n15740_4" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6756_4" 32640 "ell[1]" "ell[0]" "weight_jj[7]" "ell[2]")
("n6757_4" 120 "ell[0]" "weight_jj[7]" "ell[1]")
("n6758_4" 6 "ell[0]" "weight_jj[7]")
("n6780_3" 232 "weight_jj[0]" "weight_ii[3]" "GND")
("n6779_3" 232 "weight_jj[1]" "weight_ii[4]" "n6780_3")
("n6778_3" 232 "weight_jj[2]" "weight_ii[5]" "n6779_3")
("n6777_3" 232 "weight_jj[3]" "weight_ii[6]" "n6778_3")
("n6776_3" 232 "weight_jj[4]" "weight_ii[7]" "n6777_3")
("n6775_3" 232 "weight_jj[5]" "weight_ii[8]" "n6776_3")
("n6774_3" 232 "weight_jj[6]" "GND" "n6775_3")
("n6773_3" 232 "n6758_4" "GND" "n6774_3")
("n6772_3" 232 "n6757_4" "GND" "n6773_3")
("n6771_2" 150 "n6756_4" "GND" "n6772_3")
("ss_q_47_13" 16384 "pc[2]" "pc[1]" "pc[0]" "pc[3]")
("q_ra_4_14" 8 "sum_wa_0_8" "ss_q_47_13")
("n12571_4" 64 "age[2]" "age_6_9" "n12571_5")
("kc_re" 512 "q_ra_4_14" "age[0]" "age[1]" "n12571_4")
("\\kc_mem_bank[0].read_enable" 4 "n6771_2" "kc_re")
("\\kc_mem_bank[1].write_enable" 32768 "n6804_1" "n15740_4" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("\\kc_mem_bank[1].read_enable" 8 "n6771_2" "kc_re")
("kc_wa[0]" 128 "weight_ii[0]" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("kc_wa[1]" 128 "weight_ii[1]" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("kc_wa[2]" 128 "weight_ii[2]" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("kc_wa[3]" 128 "weight_ii[3]" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("kc_wa[4]" 128 "weight_ii[4]" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6813_1" 150 "tape_addr[0]" "weight_ii[5]" "GND")
("kc_wa[5]" 128 "n6813_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6812_1" 150 "tape_addr[1]" "weight_ii[6]" "n6813_2")
("kc_wa[6]" 128 "n6812_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6811_1" 150 "tape_addr[2]" "weight_ii[7]" "n6812_2")
("kc_wa[7]" 128 "n6811_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6810_1" 150 "tape_addr[3]" "weight_ii[8]" "n6811_2")
("kc_wa[8]" 128 "n6810_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6809_1" 150 "tape_addr[4]" "GND" "n6810_2")
("kc_wa[9]" 128 "n6809_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6808_1" 150 "tape_addr[5]" "GND" "n6809_2")
("kc_wa[10]" 128 "n6808_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6807_1" 150 "tape_addr[6]" "GND" "n6808_2")
("kc_wa[11]" 128 "n6807_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6806_1" 150 "ell[0]" "GND" "n6807_2")
("kc_wa[12]" 128 "n6806_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("n6805_1" 150 "ell[1]" "GND" "n6806_2")
("kc_wa[13]" 128 "n6805_1" "\\kc_mem_bank[0].write_enable_5" "sum_wa_0_8")
("q_ra_0_16" 128 "kk[0]" "sum_wa_0_8" "ss_q_47_13")
("q_ra_1_16" 128 "kk[1]" "sum_wa_0_8" "ss_q_47_13")
("q_ra_2_18" 128 "kk[2]" "sum_wa_0_8" "ss_q_47_13")
("kc_ra[3]" 128 "weight_ii[1]" "sum_wa_0_8" "ss_q_47_13")
("kc_ra[4]" 128 "weight_ii[2]" "sum_wa_0_8" "ss_q_47_13")
("n6780_2" 150 "weight_jj[0]" "weight_ii[3]" "GND")
("kc_ra[5]" 128 "n6780_2" "sum_wa_0_8" "ss_q_47_13")
("n6779_2" 150 "weight_jj[1]" "weight_ii[4]" "n6780_3")
("kc_ra[6]" 128 "n6779_2" "sum_wa_0_8" "ss_q_47_13")
("n6778_2" 150 "weight_jj[2]" "weight_ii[5]" "n6779_3")
("kc_ra[7]" 128 "n6778_2" "sum_wa_0_8" "ss_q_47_13")
("n6777_2" 150 "weight_jj[3]" "weight_ii[6]" "n6778_3")
("kc_ra[8]" 128 "n6777_2" "sum_wa_0_8" "ss_q_47_13")
("n6776_2" 150 "weight_jj[4]" "weight_ii[7]" "n6777_3")
("kc_ra[9]" 128 "n6776_2" "sum_wa_0_8" "ss_q_47_13")
("n6775_2" 150 "weight_jj[5]" "weight_ii[8]" "n6776_3")
("kc_ra[10]" 128 "n6775_2" "sum_wa_0_8" "ss_q_47_13")
("n6774_2" 150 "weight_jj[6]" "GND" "n6775_3")
("kc_ra[11]" 128 "n6774_2" "sum_wa_0_8" "ss_q_47_13")
("n6773_2" 150 "n6758_4" "GND" "n6774_3")
("kc_ra[12]" 128 "n6773_2" "sum_wa_0_8" "ss_q_47_13")
("n6772_2" 150 "n6757_4" "GND" "n6773_3")
("kc_ra[13]" 128 "n6772_2" "sum_wa_0_8" "ss_q_47_13")
("\\vc_mem_bank[0].write_enable" 16384 "n6804_1" "n15740_4" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_re" 512 "att_ra_3_13" "age[0]" "age[1]" "n12571_4")
("\\vc_mem_bank[0].read_enable" 4 "n6771_2" "vc_re")
("\\vc_mem_bank[1].write_enable" 32768 "n6804_1" "n15740_4" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("\\vc_mem_bank[1].read_enable" 8 "n6771_2" "vc_re")
("vc_wa[0]" 128 "weight_ii[0]" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[1]" 128 "weight_ii[1]" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[2]" 128 "weight_ii[2]" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[3]" 128 "weight_ii[3]" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[4]" 128 "weight_ii[4]" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[5]" 128 "n6813_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[6]" 128 "n6812_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[7]" 128 "n6811_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[8]" 128 "n6810_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[9]" 128 "n6809_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[10]" 128 "n6808_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[11]" 128 "n6807_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[12]" 128 "n6806_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("vc_wa[13]" 128 "n6805_1" "sum_wa_0_8" "\\vc_mem_bank[0].write_enable_5")
("att_ra_0_16" 128 "kk[0]" "ss_q_47_14" "att_ra_3_14")
("att_ra_1_16" 128 "kk[1]" "ss_q_47_14" "att_ra_3_14")
("att_ra_2_16" 128 "kk[2]" "ss_q_47_14" "att_ra_3_14")
("vc_ra[3]" 128 "weight_ii[1]" "ss_q_47_14" "att_ra_3_14")
("vc_ra[4]" 128 "weight_ii[2]" "ss_q_47_14" "att_ra_3_14")
("vc_ra[5]" 128 "n6780_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[6]" 128 "n6779_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[7]" 128 "n6778_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[8]" 128 "n6777_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[9]" 128 "n6776_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[10]" 128 "n6775_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[11]" 128 "n6774_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[12]" 128 "n6773_2" "ss_q_47_14" "att_ra_3_14")
("vc_ra[13]" 128 "n6772_2" "ss_q_47_14" "att_ra_3_14")
))
(defconst *m5d-kv-outputs* '(
"\\kc_mem_bank[0].write_enable"
"\\kc_mem_bank[0].read_enable"
"\\kc_mem_bank[1].write_enable"
"\\kc_mem_bank[1].read_enable"
"kc_re"
"n6771_2"
"kc_wa[0]"
"kc_wa[1]"
"kc_wa[2]"
"kc_wa[3]"
"kc_wa[4]"
"kc_wa[5]"
"kc_wa[6]"
"kc_wa[7]"
"kc_wa[8]"
"kc_wa[9]"
"kc_wa[10]"
"kc_wa[11]"
"kc_wa[12]"
"kc_wa[13]"
"q_ra_0_16"
"q_ra_1_16"
"q_ra_2_18"
"kc_ra[3]"
"kc_ra[4]"
"kc_ra[5]"
"kc_ra[6]"
"kc_ra[7]"
"kc_ra[8]"
"kc_ra[9]"
"kc_ra[10]"
"kc_ra[11]"
"kc_ra[12]"
"kc_ra[13]"
"\\vc_mem_bank[0].write_enable"
"\\vc_mem_bank[0].read_enable"
"\\vc_mem_bank[1].write_enable"
"\\vc_mem_bank[1].read_enable"
"vc_re"
"n6771_2"
"vc_wa[0]"
"vc_wa[1]"
"vc_wa[2]"
"vc_wa[3]"
"vc_wa[4]"
"vc_wa[5]"
"vc_wa[6]"
"vc_wa[7]"
"vc_wa[8]"
"vc_wa[9]"
"vc_wa[10]"
"vc_wa[11]"
"vc_wa[12]"
"vc_wa[13]"
"att_ra_0_16"
"att_ra_1_16"
"att_ra_2_16"
"vc_ra[3]"
"vc_ra[4]"
"vc_ra[5]"
"vc_ra[6]"
"vc_ra[7]"
"vc_ra[8]"
"vc_ra[9]"
"vc_ra[10]"
"vc_ra[11]"
"vc_ra[12]"
"vc_ra[13]"
))
(defconst *m5d-kv-cuts* '(
("age[0]" "age" 0)
("age[1]" "age" 1)
("age[2]" "age" 2)
("age[3]" "age" 3)
("age[4]" "age" 4)
("age[5]" "age" 5)
("age[6]" "age" 6)
("busy_Z" "busy" 0)
("ell[0]" "ell" 0)
("ell[1]" "ell" 1)
("ell[2]" "ell" 2)
("fault" "fault" 0)
("kk[0]" "kk" 0)
("kk[1]" "kk" 1)
("kk[2]" "kk" 2)
("n216_7" "permit" 0)
("pc[0]" "pc" 0)
("pc[1]" "pc" 1)
("pc[2]" "pc" 2)
("pc[3]" "pc" 3)
("pc[4]" "pc" 4)
("pc[5]" "pc" 5)
("pc[6]" "pc" 6)
("pc[7]" "pc" 7)
("service_rst_n" "rst" 0)
("tape_addr[0]" "pos" 0)
("tape_addr[1]" "pos" 1)
("tape_addr[2]" "pos" 2)
("tape_addr[3]" "pos" 3)
("tape_addr[4]" "pos" 4)
("tape_addr[5]" "pos" 5)
("tape_addr[6]" "pos" 6)
("weight_ii[0]" "ii" 0)
("weight_ii[1]" "ii" 1)
("weight_ii[2]" "ii" 2)
("weight_ii[3]" "ii" 3)
("weight_ii[4]" "ii" 4)
("weight_ii[5]" "ii" 5)
("weight_ii[6]" "ii" 6)
("weight_ii[7]" "ii" 7)
("weight_ii[8]" "ii" 8)
("weight_jj[0]" "jj" 0)
("weight_jj[1]" "jj" 1)
("weight_jj[2]" "jj" 2)
("weight_jj[3]" "jj" 3)
("weight_jj[4]" "jj" 4)
("weight_jj[5]" "jj" 5)
("weight_jj[6]" "jj" 6)
("weight_jj[7]" "jj" 7)
))
