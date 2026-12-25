// ergo_mlkem_ntt: project code, no outside source.
// FIPS 203 Modulo-3329 Polynomial NTT / InvNTT / BaseCaseMultiply Engine.
// Implements exact FIPS 203 Algorithms 9 (NTT), 10 (NTT^-1), 11/12 (MultiplyNTTs / BaseCaseMultiply),
// plus Section 7.2 Encapsulation-Key Modulus Check (every 12-bit coeff < 3329) and synchronous wipe.
module ergo_mlkem_ntt (
    input  logic        clk,
    input  logic        rst_n,
    input  logic        clear,
    output logic        wiped,
    input  logic        wr_en,
    input  logic [1:0]  wr_bank,
    input  logic [7:0]  wr_addr,
    input  logic [11:0] wr_data,
    output logic        ek_mod_fault,
    input  logic [1:0]  rd_bank,
    input  logic [7:0]  rd_addr,
    output logic [11:0] rd_data,
    input  logic        start,
    input  logic [1:0]  op,
    input  logic        acc_en,
    output logic        busy,
    output logic        done
);
    localparam logic [11:0] Q = 12'd3329;
    localparam logic [11:0] INV128 = 12'd3303;

    function automatic logic [11:0] zeta_rom(input logic [6:0] idx);
        case (idx)
            7'd0: zeta_rom = 12'd1;
`ifdef ERGO_CAST_FAULT_NTT
            7'd1: zeta_rom = 12'd1728;   // SIMULATION ONLY fault injection (one wrong NTT constant) for the CAST negative control
`else
            7'd1: zeta_rom = 12'd1729;
`endif
            7'd2: zeta_rom = 12'd2580;
            7'd3: zeta_rom = 12'd3289;
            7'd4: zeta_rom = 12'd2642;
            7'd5: zeta_rom = 12'd630;
            7'd6: zeta_rom = 12'd1897;
            7'd7: zeta_rom = 12'd848;
            7'd8: zeta_rom = 12'd1062;
            7'd9: zeta_rom = 12'd1919;
            7'd10: zeta_rom = 12'd193;
            7'd11: zeta_rom = 12'd797;
            7'd12: zeta_rom = 12'd2786;
            7'd13: zeta_rom = 12'd3260;
            7'd14: zeta_rom = 12'd569;
            7'd15: zeta_rom = 12'd1746;
            7'd16: zeta_rom = 12'd296;
            7'd17: zeta_rom = 12'd2447;
            7'd18: zeta_rom = 12'd1339;
            7'd19: zeta_rom = 12'd1476;
            7'd20: zeta_rom = 12'd3046;
            7'd21: zeta_rom = 12'd56;
            7'd22: zeta_rom = 12'd2240;
            7'd23: zeta_rom = 12'd1333;
            7'd24: zeta_rom = 12'd1426;
            7'd25: zeta_rom = 12'd2094;
            7'd26: zeta_rom = 12'd535;
            7'd27: zeta_rom = 12'd2882;
            7'd28: zeta_rom = 12'd2393;
            7'd29: zeta_rom = 12'd2879;
            7'd30: zeta_rom = 12'd1974;
            7'd31: zeta_rom = 12'd821;
            7'd32: zeta_rom = 12'd289;
            7'd33: zeta_rom = 12'd331;
            7'd34: zeta_rom = 12'd3253;
            7'd35: zeta_rom = 12'd1756;
            7'd36: zeta_rom = 12'd1197;
            7'd37: zeta_rom = 12'd2304;
            7'd38: zeta_rom = 12'd2277;
            7'd39: zeta_rom = 12'd2055;
            7'd40: zeta_rom = 12'd650;
            7'd41: zeta_rom = 12'd1977;
            7'd42: zeta_rom = 12'd2513;
            7'd43: zeta_rom = 12'd632;
            7'd44: zeta_rom = 12'd2865;
            7'd45: zeta_rom = 12'd33;
            7'd46: zeta_rom = 12'd1320;
            7'd47: zeta_rom = 12'd1915;
            7'd48: zeta_rom = 12'd2319;
            7'd49: zeta_rom = 12'd1435;
            7'd50: zeta_rom = 12'd807;
            7'd51: zeta_rom = 12'd452;
            7'd52: zeta_rom = 12'd1438;
            7'd53: zeta_rom = 12'd2868;
            7'd54: zeta_rom = 12'd1534;
            7'd55: zeta_rom = 12'd2402;
            7'd56: zeta_rom = 12'd2647;
            7'd57: zeta_rom = 12'd2617;
            7'd58: zeta_rom = 12'd1481;
            7'd59: zeta_rom = 12'd648;
            7'd60: zeta_rom = 12'd2474;
            7'd61: zeta_rom = 12'd3110;
            7'd62: zeta_rom = 12'd1227;
            7'd63: zeta_rom = 12'd910;
            7'd64: zeta_rom = 12'd17;
            7'd65: zeta_rom = 12'd2761;
            7'd66: zeta_rom = 12'd583;
            7'd67: zeta_rom = 12'd2649;
            7'd68: zeta_rom = 12'd1637;
            7'd69: zeta_rom = 12'd723;
            7'd70: zeta_rom = 12'd2288;
            7'd71: zeta_rom = 12'd1100;
            7'd72: zeta_rom = 12'd1409;
            7'd73: zeta_rom = 12'd2662;
            7'd74: zeta_rom = 12'd3281;
            7'd75: zeta_rom = 12'd233;
            7'd76: zeta_rom = 12'd756;
            7'd77: zeta_rom = 12'd2156;
            7'd78: zeta_rom = 12'd3015;
            7'd79: zeta_rom = 12'd3050;
            7'd80: zeta_rom = 12'd1703;
            7'd81: zeta_rom = 12'd1651;
            7'd82: zeta_rom = 12'd2789;
            7'd83: zeta_rom = 12'd1789;
            7'd84: zeta_rom = 12'd1847;
            7'd85: zeta_rom = 12'd952;
            7'd86: zeta_rom = 12'd1461;
            7'd87: zeta_rom = 12'd2687;
            7'd88: zeta_rom = 12'd939;
            7'd89: zeta_rom = 12'd2308;
            7'd90: zeta_rom = 12'd2437;
            7'd91: zeta_rom = 12'd2388;
            7'd92: zeta_rom = 12'd733;
            7'd93: zeta_rom = 12'd2337;
            7'd94: zeta_rom = 12'd268;
            7'd95: zeta_rom = 12'd641;
            7'd96: zeta_rom = 12'd1584;
            7'd97: zeta_rom = 12'd2298;
            7'd98: zeta_rom = 12'd2037;
            7'd99: zeta_rom = 12'd3220;
            7'd100: zeta_rom = 12'd375;
            7'd101: zeta_rom = 12'd2549;
            7'd102: zeta_rom = 12'd2090;
            7'd103: zeta_rom = 12'd1645;
            7'd104: zeta_rom = 12'd1063;
            7'd105: zeta_rom = 12'd319;
            7'd106: zeta_rom = 12'd2773;
            7'd107: zeta_rom = 12'd757;
            7'd108: zeta_rom = 12'd2099;
            7'd109: zeta_rom = 12'd561;
            7'd110: zeta_rom = 12'd2466;
            7'd111: zeta_rom = 12'd2594;
            7'd112: zeta_rom = 12'd2804;
            7'd113: zeta_rom = 12'd1092;
            7'd114: zeta_rom = 12'd403;
            7'd115: zeta_rom = 12'd1026;
            7'd116: zeta_rom = 12'd1143;
            7'd117: zeta_rom = 12'd2150;
            7'd118: zeta_rom = 12'd2775;
            7'd119: zeta_rom = 12'd886;
            7'd120: zeta_rom = 12'd1722;
            7'd121: zeta_rom = 12'd1212;
            7'd122: zeta_rom = 12'd1874;
            7'd123: zeta_rom = 12'd1029;
            7'd124: zeta_rom = 12'd2110;
            7'd125: zeta_rom = 12'd2935;
            7'd126: zeta_rom = 12'd885;
            7'd127: zeta_rom = 12'd2154;
            default: zeta_rom = 12'd0;
        endcase
    endfunction

    function automatic logic [11:0] gamma_rom(input logic [6:0] idx);
        case (idx)
            7'd0: gamma_rom = 12'd17;
            7'd1: gamma_rom = 12'd3312;
            7'd2: gamma_rom = 12'd2761;
            7'd3: gamma_rom = 12'd568;
            7'd4: gamma_rom = 12'd583;
            7'd5: gamma_rom = 12'd2746;
            7'd6: gamma_rom = 12'd2649;
            7'd7: gamma_rom = 12'd680;
            7'd8: gamma_rom = 12'd1637;
            7'd9: gamma_rom = 12'd1692;
            7'd10: gamma_rom = 12'd723;
            7'd11: gamma_rom = 12'd2606;
            7'd12: gamma_rom = 12'd2288;
            7'd13: gamma_rom = 12'd1041;
            7'd14: gamma_rom = 12'd1100;
            7'd15: gamma_rom = 12'd2229;
            7'd16: gamma_rom = 12'd1409;
            7'd17: gamma_rom = 12'd1920;
            7'd18: gamma_rom = 12'd2662;
            7'd19: gamma_rom = 12'd667;
            7'd20: gamma_rom = 12'd3281;
            7'd21: gamma_rom = 12'd48;
            7'd22: gamma_rom = 12'd233;
            7'd23: gamma_rom = 12'd3096;
            7'd24: gamma_rom = 12'd756;
            7'd25: gamma_rom = 12'd2573;
            7'd26: gamma_rom = 12'd2156;
            7'd27: gamma_rom = 12'd1173;
            7'd28: gamma_rom = 12'd3015;
            7'd29: gamma_rom = 12'd314;
            7'd30: gamma_rom = 12'd3050;
            7'd31: gamma_rom = 12'd279;
            7'd32: gamma_rom = 12'd1703;
            7'd33: gamma_rom = 12'd1626;
            7'd34: gamma_rom = 12'd1651;
            7'd35: gamma_rom = 12'd1678;
            7'd36: gamma_rom = 12'd2789;
            7'd37: gamma_rom = 12'd540;
            7'd38: gamma_rom = 12'd1789;
            7'd39: gamma_rom = 12'd1540;
            7'd40: gamma_rom = 12'd1847;
            7'd41: gamma_rom = 12'd1482;
            7'd42: gamma_rom = 12'd952;
            7'd43: gamma_rom = 12'd2377;
            7'd44: gamma_rom = 12'd1461;
            7'd45: gamma_rom = 12'd1868;
            7'd46: gamma_rom = 12'd2687;
            7'd47: gamma_rom = 12'd642;
            7'd48: gamma_rom = 12'd939;
            7'd49: gamma_rom = 12'd2390;
            7'd50: gamma_rom = 12'd2308;
            7'd51: gamma_rom = 12'd1021;
            7'd52: gamma_rom = 12'd2437;
            7'd53: gamma_rom = 12'd892;
            7'd54: gamma_rom = 12'd2388;
            7'd55: gamma_rom = 12'd941;
            7'd56: gamma_rom = 12'd733;
            7'd57: gamma_rom = 12'd2596;
            7'd58: gamma_rom = 12'd2337;
            7'd59: gamma_rom = 12'd992;
            7'd60: gamma_rom = 12'd268;
            7'd61: gamma_rom = 12'd3061;
            7'd62: gamma_rom = 12'd641;
            7'd63: gamma_rom = 12'd2688;
            7'd64: gamma_rom = 12'd1584;
            7'd65: gamma_rom = 12'd1745;
            7'd66: gamma_rom = 12'd2298;
            7'd67: gamma_rom = 12'd1031;
            7'd68: gamma_rom = 12'd2037;
            7'd69: gamma_rom = 12'd1292;
            7'd70: gamma_rom = 12'd3220;
            7'd71: gamma_rom = 12'd109;
            7'd72: gamma_rom = 12'd375;
            7'd73: gamma_rom = 12'd2954;
            7'd74: gamma_rom = 12'd2549;
            7'd75: gamma_rom = 12'd780;
            7'd76: gamma_rom = 12'd2090;
            7'd77: gamma_rom = 12'd1239;
            7'd78: gamma_rom = 12'd1645;
            7'd79: gamma_rom = 12'd1684;
            7'd80: gamma_rom = 12'd1063;
            7'd81: gamma_rom = 12'd2266;
            7'd82: gamma_rom = 12'd319;
            7'd83: gamma_rom = 12'd3010;
            7'd84: gamma_rom = 12'd2773;
            7'd85: gamma_rom = 12'd556;
            7'd86: gamma_rom = 12'd757;
            7'd87: gamma_rom = 12'd2572;
            7'd88: gamma_rom = 12'd2099;
            7'd89: gamma_rom = 12'd1230;
            7'd90: gamma_rom = 12'd561;
            7'd91: gamma_rom = 12'd2768;
            7'd92: gamma_rom = 12'd2466;
            7'd93: gamma_rom = 12'd863;
            7'd94: gamma_rom = 12'd2594;
            7'd95: gamma_rom = 12'd735;
            7'd96: gamma_rom = 12'd2804;
            7'd97: gamma_rom = 12'd525;
            7'd98: gamma_rom = 12'd1092;
            7'd99: gamma_rom = 12'd2237;
            7'd100: gamma_rom = 12'd403;
            7'd101: gamma_rom = 12'd2926;
            7'd102: gamma_rom = 12'd1026;
            7'd103: gamma_rom = 12'd2303;
            7'd104: gamma_rom = 12'd1143;
            7'd105: gamma_rom = 12'd2186;
            7'd106: gamma_rom = 12'd2150;
            7'd107: gamma_rom = 12'd1179;
            7'd108: gamma_rom = 12'd2775;
            7'd109: gamma_rom = 12'd554;
            7'd110: gamma_rom = 12'd886;
            7'd111: gamma_rom = 12'd2443;
            7'd112: gamma_rom = 12'd1722;
            7'd113: gamma_rom = 12'd1607;
            7'd114: gamma_rom = 12'd1212;
            7'd115: gamma_rom = 12'd2117;
            7'd116: gamma_rom = 12'd1874;
            7'd117: gamma_rom = 12'd1455;
            7'd118: gamma_rom = 12'd1029;
            7'd119: gamma_rom = 12'd2300;
            7'd120: gamma_rom = 12'd2110;
            7'd121: gamma_rom = 12'd1219;
            7'd122: gamma_rom = 12'd2935;
            7'd123: gamma_rom = 12'd394;
            7'd124: gamma_rom = 12'd885;
            7'd125: gamma_rom = 12'd2444;
            7'd126: gamma_rom = 12'd2154;
            7'd127: gamma_rom = 12'd1175;
            default: gamma_rom = 12'd0;
        endcase
    endfunction

    function automatic logic [11:0] modq_mul(input logic [11:0] a, input logic [11:0] b);
        logic [23:0] prod;
        logic [39:0] qmul;
        logic [13:0] qest;
        logic [23:0] rem;
        prod = 24'(a) * 24'(b);
        qmul = 40'(prod) * 40'd20158;
        qest = 14'(qmul >> 26);
        rem  = prod - 24'(qest) * 24'd3329;
        if (rem >= 24'd6658) rem = rem - 24'd6658;
        else if (rem >= 24'd3329) rem = rem - 24'd3329;
        return 12'(rem);
    endfunction

    function automatic logic [11:0] modq_add(input logic [11:0] a, input logic [11:0] b);
        logic [12:0] s;
        s = 13'(a) + 13'(b);
        return s >= 13'(Q) ? 12'(s - 13'(Q)) : 12'(s);
    endfunction

    function automatic logic [11:0] modq_sub(input logic [11:0] a, input logic [11:0] b);
        return a >= b ? (a - b) : 12'(13'(a) + 13'(Q) - 13'(b));
    endfunction

    logic [11:0] poly0 [0:255];
    logic [11:0] poly1 [0:255];
    logic [11:0] poly2 [0:255];

    typedef enum logic [2:0] {S_WIPE, S_IDLE, S_NTT_RD, S_NTT_WR, S_SCALE_RD, S_SCALE_WR, S_BMUL} state_t;
    state_t state;
    logic [1:0]  op_q;
    logic        acc_q, wiped_q, clear_seen_q;
    logic [7:0]  sweep_idx;
    logic [2:0]  stage;
    logic [6:0]  bfly;
    logic [1:0]  bstep;
    logic [11:0] reg_u, reg_v, reg_a0, reg_a1, reg_b0, reg_b1, reg_c0, reg_c1, reg_t0;

    logic [7:0] len_cur, idx_lo, idx_hi;
    logic [6:0] z_idx;
    always_comb begin
        logic [2:0] sh;
        logic [7:0] low_mask, blk_base, off;
        sh = (op_q == 2'd0) ? (3'd7 - stage) : (stage + 3'd1);
        len_cur  = 8'd1 << sh;
        low_mask = len_cur - 8'd1;
        off      = 8'(bfly) & low_mask;
        blk_base = (8'(bfly) & ~low_mask) << 1;
        idx_lo   = blk_base | off;
        idx_hi   = idx_lo + len_cur;
        if (op_q == 2'd0)
            z_idx = 7'(8'd1 << stage) + 7'(8'(bfly) >> sh);
        else
            z_idx = 7'((8'd1 << (3'd7 - stage)) - 8'd1) - 7'(8'(bfly) >> sh);
    end

`ifdef LKA_TEST
    wire dp_residue = |{reg_u, reg_v, reg_a0, reg_a1, reg_b0, reg_b1, reg_c0, reg_c1, reg_t0};   // SIMULATION ONLY
`endif
    assign busy  = (state != S_IDLE);
    assign wiped = wiped_q && (state == S_IDLE);

    always_comb begin
        case (rd_bank)
            2'd0: rd_data = poly0[rd_addr];
            2'd1: rd_data = poly1[rd_addr];
            2'd2: rd_data = poly2[rd_addr];
            default: rd_data = 12'd0;
        endcase
    end

    always_ff @(posedge clk) begin
        done <= 1'b0;
        if (!rst_n) begin
            state <= S_WIPE;
            sweep_idx <= 8'd0;
            wiped_q <= 1'b0;
            clear_seen_q <= 1'b0;
            ek_mod_fault <= 1'b0;
            op_q <= 2'd0; acc_q <= 1'b0; stage <= 3'd0; bfly <= 7'd0; bstep <= 2'd0;
            reg_u <= '0; reg_v <= '0; reg_a0 <= '0; reg_a1 <= '0;
            reg_b0 <= '0; reg_b1 <= '0; reg_c0 <= '0; reg_c1 <= '0; reg_t0 <= '0;
        end else if (clear) begin
            // Execute 256-entry RAM zeroization sweep WHILE clear is held high!
            ek_mod_fault <= 1'b0;
            reg_u <= '0; reg_v <= '0; reg_a0 <= '0; reg_a1 <= '0;
            reg_b0 <= '0; reg_b1 <= '0; reg_c0 <= '0; reg_c1 <= '0; reg_t0 <= '0;
            if (!clear_seen_q && !wiped_q) begin
                clear_seen_q <= 1'b1;
                state <= S_WIPE;
                sweep_idx <= 8'd0;
            end else if (state == S_WIPE) begin
                poly0[sweep_idx] <= 12'd0;
                poly1[sweep_idx] <= 12'd0;
                poly2[sweep_idx] <= 12'd0;
                if (sweep_idx == 8'd255) begin
                    sweep_idx <= 8'd0;
                    wiped_q <= 1'b1;
                    state <= S_IDLE;
                end else begin
                    sweep_idx <= sweep_idx + 8'd1;
                end
            end else if (!wiped_q) begin
                state <= S_WIPE;
                sweep_idx <= 8'd0;
            end
        end else begin
            clear_seen_q <= 1'b0;
            case (state)
                S_WIPE: begin
                    poly0[sweep_idx] <= 12'd0;
                    poly1[sweep_idx] <= 12'd0;
                    poly2[sweep_idx] <= 12'd0;
                    if (sweep_idx == 8'd255) begin
                        sweep_idx <= 8'd0;
                        wiped_q <= 1'b1;
                        state <= S_IDLE;
                    end else begin
                        sweep_idx <= sweep_idx + 8'd1;
                    end
                end
                S_IDLE: begin
                    if (wr_en) begin
                        if (wr_data >= Q) ek_mod_fault <= 1'b1;
                        else begin
                            wiped_q <= 1'b0;
                            if (wr_bank == 2'd0) poly0[wr_addr] <= wr_data;
                            if (wr_bank == 2'd1) poly1[wr_addr] <= wr_data;
                            if (wr_bank == 2'd2) poly2[wr_addr] <= wr_data;
                        end
                    end else if (start) begin
                        wiped_q <= 1'b0;
                        op_q <= op;
                        acc_q <= acc_en;
                        stage <= 3'd0;
                        bfly <= 7'd0;
                        bstep <= 2'd0;
                        sweep_idx <= 8'd0;
                        if (op == 2'd0 || op == 2'd1) state <= S_NTT_RD;
                        else state <= S_BMUL;
                    end
                end
                S_NTT_RD: begin
                    reg_u <= poly0[idx_lo];
                    reg_v <= poly0[idx_hi];
                    state <= S_NTT_WR;
                end
                S_NTT_WR: begin
                    if (op_q == 2'd0) begin
                        logic [11:0] t;
                        t = modq_mul(zeta_rom(z_idx), reg_v);
                        poly0[idx_lo] <= modq_add(reg_u, t);
                        poly0[idx_hi] <= modq_sub(reg_u, t);
                    end else begin
                        poly0[idx_lo] <= modq_add(reg_u, reg_v);
                        poly0[idx_hi] <= modq_mul(zeta_rom(z_idx), modq_sub(reg_v, reg_u));
                    end
                    if (bfly == 7'd127) begin
                        bfly <= 7'd0;
                        if (stage == 3'd6) begin
                            if (op_q == 2'd1) begin sweep_idx <= 8'd0; state <= S_SCALE_RD; end
                            else begin done <= 1'b1; state <= S_IDLE; end
                        end else begin
                            stage <= stage + 3'd1;
                            state <= S_NTT_RD;
                        end
                    end else begin
                        bfly <= bfly + 7'd1;
                        state <= S_NTT_RD;
                    end
                end
                S_SCALE_RD: begin
                    reg_u <= poly0[sweep_idx];
                    state <= S_SCALE_WR;
                end
                S_SCALE_WR: begin
                    poly0[sweep_idx] <= modq_mul(reg_u, INV128);
                    if (sweep_idx == 8'd255) begin done <= 1'b1; state <= S_IDLE; end
                    else begin sweep_idx <= sweep_idx + 8'd1; state <= S_SCALE_RD; end
                end
                S_BMUL: begin
                    if (op_q == 2'd3) begin
                        poly2[sweep_idx] <= 12'd0;
                        if (sweep_idx == 8'd255) begin done <= 1'b1; state <= S_IDLE; end
                        else sweep_idx <= sweep_idx + 8'd1;
                    end else begin
                        case (bstep)
                            2'd0: begin
                                reg_a0 <= poly0[{bfly, 1'b0}]; reg_a1 <= poly0[{bfly, 1'b1}];
                                reg_b0 <= poly1[{bfly, 1'b0}]; reg_b1 <= poly1[{bfly, 1'b1}];
                                reg_c0 <= acc_q ? poly2[{bfly, 1'b0}] : 12'd0;
                                reg_c1 <= acc_q ? poly2[{bfly, 1'b1}] : 12'd0;
                                bstep <= 2'd1;
                            end
                            2'd1: begin
                                reg_t0 <= modq_mul(reg_a1, reg_b1);
                                reg_c0 <= modq_add(reg_c0, modq_mul(reg_a0, reg_b0));
                                bstep <= 2'd2;
                            end
                            2'd2: begin
                                reg_c0 <= modq_add(reg_c0, modq_mul(reg_t0, gamma_rom(bfly)));
                                reg_c1 <= modq_add(reg_c1, modq_mul(reg_a0, reg_b1));
                                bstep <= 2'd3;
                            end
                            2'd3: begin
                                poly2[{bfly, 1'b0}] <= reg_c0;
                                poly2[{bfly, 1'b1}] <= modq_add(reg_c1, modq_mul(reg_a1, reg_b0));
                                bstep <= 2'd0;
                                if (bfly == 7'd127) begin done <= 1'b1; state <= S_IDLE; end
                                else bfly <= bfly + 7'd1;
                            end
                        endcase
                    end
                end
                default: begin state <= S_WIPE; sweep_idx <= 8'd0; wiped_q <= 1'b0; end
            endcase
        end
    end
endmodule
