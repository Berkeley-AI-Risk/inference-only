// ergo_mlkem_keccak1600: project code, no outside source.
// FIPS 202 Keccak-f[1600] & Sponge Engine for ML-KEM (FIPS 203) & LKA2.
// 1 round per clock (24 clocks per permutation); synchronous 1-clock zeroization on clear or init.
module ergo_mlkem_keccak1600 (
    input  logic          clk,
    input  logic          rst_n,
    input  logic          clear,
    input  logic          init,
    input  logic          absorb_valid,
    input  logic [4:0]    absorb_idx,
    input  logic [63:0]   absorb_lane,
    input  logic          permute_start,
    output logic          busy,
    output logic          done,
    input  logic [4:0]    squeeze_idx,
    output logic [63:0]   squeeze_lane,
    output logic          residue
);
    logic [63:0] st [0:24];
    logic [4:0]  rnd;
    logic        running;

    function automatic logic [63:0] rc_of(input logic [4:0] r);
        case (r)
            5'd0: rc_of = 64'h0000000000000001;
            5'd1: rc_of = 64'h0000000000008082;
            5'd2: rc_of = 64'h800000000000808a;
            5'd3: rc_of = 64'h8000000080008000;
            5'd4: rc_of = 64'h000000000000808b;
            5'd5: rc_of = 64'h0000000080000001;
            5'd6: rc_of = 64'h8000000080008081;
            5'd7: rc_of = 64'h8000000000008009;
            5'd8: rc_of = 64'h000000000000008a;
            5'd9: rc_of = 64'h0000000000000088;
            5'd10: rc_of = 64'h0000000080008009;
            5'd11: rc_of = 64'h000000008000000a;
            5'd12: rc_of = 64'h000000008000808b;
            5'd13: rc_of = 64'h800000000000008b;
            5'd14: rc_of = 64'h8000000000008089;
            5'd15: rc_of = 64'h8000000000008003;
            5'd16: rc_of = 64'h8000000000008002;
            5'd17: rc_of = 64'h8000000000000080;
            5'd18: rc_of = 64'h000000000000800a;
            5'd19: rc_of = 64'h800000008000000a;
            5'd20: rc_of = 64'h8000000080008081;
            5'd21: rc_of = 64'h8000000000008080;
            5'd22: rc_of = 64'h0000000080000001;
            5'd23: rc_of = 64'h8000000080008008;
            default: rc_of = 64'd0;
        endcase
    endfunction

    logic [63:0] c_col [0:4], d_col [0:4], t_lane [0:24], b_lane [0:24], nxt [0:24];
    always_comb begin
        for (int x = 0; x < 5; x++)
            c_col[x] = st[x] ^ st[x+5] ^ st[x+10] ^ st[x+15] ^ st[x+20];
        for (int x = 0; x < 5; x++)
            d_col[x] = c_col[(x+4)%5] ^ {c_col[(x+1)%5][62:0], c_col[(x+1)%5][63]};
        for (int y = 0; y < 5; y++)
            for (int x = 0; x < 5; x++)
                t_lane[x + 5*y] = st[x + 5*y] ^ d_col[x];
        b_lane[0] = t_lane[0];
        b_lane[10] = {t_lane[1][62:0], t_lane[1][63:63]};
        b_lane[20] = {t_lane[2][1:0], t_lane[2][63:2]};
        b_lane[5] = {t_lane[3][35:0], t_lane[3][63:36]};
        b_lane[15] = {t_lane[4][36:0], t_lane[4][63:37]};
        b_lane[16] = {t_lane[5][27:0], t_lane[5][63:28]};
        b_lane[1] = {t_lane[6][19:0], t_lane[6][63:20]};
        b_lane[11] = {t_lane[7][57:0], t_lane[7][63:58]};
        b_lane[21] = {t_lane[8][8:0], t_lane[8][63:9]};
        b_lane[6] = {t_lane[9][43:0], t_lane[9][63:44]};
        b_lane[7] = {t_lane[10][60:0], t_lane[10][63:61]};
        b_lane[17] = {t_lane[11][53:0], t_lane[11][63:54]};
        b_lane[2] = {t_lane[12][20:0], t_lane[12][63:21]};
        b_lane[12] = {t_lane[13][38:0], t_lane[13][63:39]};
        b_lane[22] = {t_lane[14][24:0], t_lane[14][63:25]};
        b_lane[23] = {t_lane[15][22:0], t_lane[15][63:23]};
        b_lane[8] = {t_lane[16][18:0], t_lane[16][63:19]};
        b_lane[18] = {t_lane[17][48:0], t_lane[17][63:49]};
        b_lane[3] = {t_lane[18][42:0], t_lane[18][63:43]};
        b_lane[13] = {t_lane[19][55:0], t_lane[19][63:56]};
        b_lane[14] = {t_lane[20][45:0], t_lane[20][63:46]};
        b_lane[24] = {t_lane[21][61:0], t_lane[21][63:62]};
        b_lane[9] = {t_lane[22][2:0], t_lane[22][63:3]};
        b_lane[19] = {t_lane[23][7:0], t_lane[23][63:8]};
        b_lane[4] = {t_lane[24][49:0], t_lane[24][63:50]};
        for (int y = 0; y < 5; y++)
            for (int x = 0; x < 5; x++)
                nxt[x + 5*y] = b_lane[x + 5*y] ^ ((~b_lane[((x+1)%5) + 5*y]) & b_lane[((x+2)%5) + 5*y]);
        nxt[0] = nxt[0] ^ rc_of(rnd);
    end

    assign busy = running;
    assign squeeze_lane = (squeeze_idx < 5'd25 && !running) ? st[squeeze_idx] : 64'd0;

    always_comb begin
        residue = running | (|rnd);
        for (int i = 0; i < 25; i++) residue |= |st[i];
    end

    always_ff @(posedge clk) begin
        done <= 1'b0;
        if (!rst_n || clear || init) begin
            running <= 1'b0;
            rnd <= 5'd0;
            for (int i = 0; i < 25; i++) st[i] <= 64'd0;
        end else if (running) begin
            for (int i = 0; i < 25; i++) st[i] <= nxt[i];
            if (rnd == 5'd23) begin
                running <= 1'b0;
                rnd <= 5'd0;
                done <= 1'b1;
            end else begin
                rnd <= rnd + 5'd1;
            end
        end else begin
            if (absorb_valid && absorb_idx < 5'd25)
                st[absorb_idx] <= st[absorb_idx] ^ absorb_lane;
            if (permute_start) begin
                running <= 1'b1;
                rnd <= 5'd0;
            end
        end
    end
endmodule
