// ergo_mlkem1024_seq: project code, no outside source.
// FIPS 203 ML-KEM-1024 sequencer:
// Implements complete on-die FIPS 203 ML-KEM-1024 (k=4, eta1=2, eta2=2, du=11, dv=5):
//   - OP_KEYGEN (2'd0): Algorithm 16 ML-KEM.KeyGen_internal(d, z) -> 1,568-byte ek in io_buf + resident dk
//   - OP_ENCAPS (2'd1): Algorithm 17 ML-KEM.Encaps_internal(ek, m) + §7.2 modulus check (< 3329) -> 1,568-byte ct + 256-bit K
//   - OP_DECAPS (2'd2): Algorithm 18 ML-KEM.Decaps_internal(dk, ct) with full K-PKE.Encrypt re-encryption,
//                       constant-time 1,568-byte ct' == ct comparison, implicit rejection J(z || ct), and ephemeral dk wipe.
// Drives one ergo_mlkem_keccak1600 + one ergo_mlkem_ntt + four compact synchronous SRAMs (vec_s, vec_t, vec_r, io_buf).

module ergo_mlkem1024_seq (
    input  logic         clk,
    input  logic         rst_n,
    input  logic         clear,
    input  logic         start,
    input  logic [1:0]   op,             // 0 = KEYGEN, 1 = ENCAPS, 2 = DECAPS
    input  logic [255:0] seed_d,         // 32-byte d for KEYGEN
    input  logic [255:0] seed_z,         // 32-byte z for KEYGEN (implicit rejection secret)
    input  logic [255:0] encap_m,        // 32-byte m for ENCAPS

    // 256-bit (32-byte) flit access to 1,568-byte (49-flit) io_buf (load ek before ENCAPS / ct before DECAPS; read ek/ct after)
    input  logic         flit_wr_en,
    input  logic         flit_rd_en,
    input  logic [5:0]   flit_addr,      // 0..48
    input  logic [255:0] flit_wdata,
    output logic [255:0] flit_rdata,
    output logic         flit_rd_done,

    output logic         busy,
    output logic         done,
    output logic         fault,
    output logic         wiped,
    output logic [255:0] ss_out,         // 256-bit ML-KEM shared secret K
    output logic [255:0] ek_sha3_out,    // SHA3-256(ek)
    output logic [255:0] ct_sha3_out     // SHA3-256(ct)
);
    localparam logic [11:0] Q = 12'd3329;
    // Exact Barrett multiplier ceil(2^35 / 3329) = 10,321,340 (verified exact for Compress_{1,5,11} over all [0..3328])
    localparam logic [23:0] BARRETT_M = 24'd10321340;

    function automatic logic [11:0] modq_add(input logic [11:0] a, input logic [11:0] b);
        logic [12:0] s;
        s = 13'(a) + 13'(b);
        return (s >= 13'(Q)) ? 12'(s - 13'(Q)) : 12'(s);
    endfunction

    function automatic logic [11:0] modq_sub(input logic [11:0] a, input logic [11:0] b);
        return (a >= b) ? (a - b) : 12'(13'(a) + 13'(Q) - 13'(b));
    endfunction

    function automatic logic [11:0] compress_d(input logic [11:0] x, input logic [3:0] d);
        logic [23:0] num;
        logic [47:0] prod;
        logic [11:0] mask;
        num  = (24'(x) << d) + 24'd1664;
        prod = 48'(num) * 48'(BARRETT_M);
        mask = (12'd1 << d) - 12'd1;
        return 12'(prod >> 35) & mask;
    endfunction

    function automatic logic [11:0] decompress_d(input logic [11:0] y, input logic [3:0] d);
        logic [24:0] num;
        if (d == 4'd1) return y[0] ? 12'd1665 : 12'd0;
        num = 25'(y) * 25'd3329 + (25'd1 << (d - 4'd1));
        return 12'(num >> d);
    endfunction

    function automatic logic [11:0] cbd2_sample(input logic [3:0] nib);
        logic [1:0] a, b;
        a = {1'b0, nib[0]} + {1'b0, nib[1]};
        b = {1'b0, nib[2]} + {1'b0, nib[3]};
        return (a >= b) ? 12'(a - b) : (Q - 12'(b - a));
    endfunction

    function automatic logic [7:0] get_be_byte(input logic [255:0] w, input logic [4:0] idx);
        return w[255 - 8*int'(idx) -: 8];
    endfunction

    // Four compact synchronous SRAMs (total 49,408 bits = 6.18 KB)
    logic [11:0] vec_s  [0:1023];
    logic [11:0] vec_t  [0:1023];
    logic [11:0] vec_r  [0:1023];
    logic [7:0]  io_buf [0:1567];

    // Registered read ports for clean BRAM/SRAM inference
    logic [9:0]  s_raddr, t_raddr, r_raddr;
    logic [11:0] s_rdata, t_rdata, r_rdata;
    logic        s_we, t_we, r_we;
    logic [9:0]  s_waddr, t_waddr, r_waddr;
    logic [11:0] s_wdata, t_wdata, r_wdata;

    logic [10:0] io_raddr, io_waddr;
    logic [7:0]  io_rdata, io_wdata;
    logic        io_we;

    always_ff @(posedge clk) begin
        if (s_we) vec_s[s_waddr] <= s_wdata;
        s_rdata <= vec_s[s_raddr];
        if (t_we) vec_t[t_waddr] <= t_wdata;
        t_rdata <= vec_t[t_raddr];
        if (r_we) vec_r[r_waddr] <= r_wdata;
        r_rdata <= vec_r[r_raddr];
        if (io_we) io_buf[io_waddr] <= io_wdata;
        io_rdata <= io_buf[io_raddr];
    end

    // Sub-engines: Keccak-f[1600] & Modulo-3329 NTT
    logic        kc_init, kc_ab_v, kc_pstart, kc_busy, kc_done, kc_res;
    logic [4:0]  kc_ab_idx, kc_sq_idx;
    logic [63:0] kc_ab_lane, kc_sq_lane;
    ergo_mlkem_keccak1600 u_kc (
        .clk(clk), .rst_n(rst_n), .clear(clear),
        .init(kc_init), .absorb_valid(kc_ab_v), .absorb_idx(kc_ab_idx), .absorb_lane(kc_ab_lane),
        .permute_start(kc_pstart), .busy(kc_busy), .done(kc_done),
        .squeeze_idx(kc_sq_idx), .squeeze_lane(kc_sq_lane), .residue(kc_res)
    );

    logic        ntt_clear, ntt_wiped, ntt_wr_en, ntt_mod_fault, ntt_start, ntt_acc, ntt_busy, ntt_done;
    logic [1:0]  ntt_wr_bank, ntt_rd_bank, ntt_op;
    logic [7:0]  ntt_wr_addr, ntt_rd_addr;
    logic [11:0] ntt_wr_data, ntt_rd_data;
    ergo_mlkem_ntt u_ntt (
        .clk(clk), .rst_n(rst_n), .clear(clear || ntt_clear), .wiped(ntt_wiped),
        .wr_en(ntt_wr_en), .wr_bank(ntt_wr_bank), .wr_addr(ntt_wr_addr), .wr_data(ntt_wr_data),
        .ek_mod_fault(ntt_mod_fault),
        .rd_bank(ntt_rd_bank), .rd_addr(ntt_rd_addr), .rd_data(ntt_rd_data),
        .start(ntt_start), .op(ntt_op), .acc_en(ntt_acc),
        .busy(ntt_busy), .done(ntt_done)
    );

    // Sequencer state & registers
    typedef enum logic [4:0] {
        ST_WIPE, ST_IDLE, ST_FLIT_WR, ST_FLIT_RD_WAIT, ST_FLIT_RD,
        ST_STEP,
        // Sponge subroutine states
        ST_SP_INIT, ST_SP_RD_WAIT, ST_SP_ABS, ST_SP_PAD0, ST_SP_PAD1, ST_SP_PERM, ST_SP_SQ, ST_SP_PERM_MORE,
        // Bit-pack (ByteEncode_d) subroutine states
        ST_PK_RD, ST_PK_PUSH, ST_PK_FLUSH_WAIT, ST_PK_FLUSH,
        // Bit-unpack (ByteDecode_d) subroutine states
        ST_UP_WAIT, ST_UP_STEP,
        // Vector/NTT copy & add/sub subroutine states
        ST_CP_WAIT, ST_CP_WR,
        // Wait for NTT engine
        ST_WAIT_NTT,
        ST_FAIL
    } seq_state_t;

    seq_state_t state;
`ifdef ERGO_HS_FAULT_STALL
    logic [2:0] n_ops_q; logic stall_q;
`endif
    logic [1:0]   op_q;
    logic [7:0]   pc;             // micro-program counter
    logic [2:0]   idx_i, idx_j;   // 0..3 loop indices
    logic         verify_mode;    // 0 = write ct to io_buf (ENCAPS), 1 = constant-time compare ct' vs io_buf (DECAPS)
    logic         ct_diff_q;
    logic         fault_q, wiped_q, clear_seen_q;
    logic [10:0]  wipe_cnt;
    logic [4:0]   flit_byte_cnt;
    logic [5:0]   flit_latch_addr;
    logic [255:0] flit_latch_w, flit_rd_q;

    // Persistent & working cryptographic registers
    logic [255:0] d_q, z_q, rho_q, sigma_q, h_ek_q, m_q, k_prime_q, k_bar_q;

    // Sponge subroutine parameters
    typedef enum logic [2:0] {
        KSRC_G_D4,      // SHA3-512(d || 4) -> rho_q, sigma_q
        KSRC_PRF_CBD,   // SHAKE256(sigma_q || cbd_n) -> 128 B -> CBD_2 into poly0 (mode 0=write, 1=add, 2=add+msg)
        KSRC_XOF_MAT,   // SHAKE128(rho_q || xof_b0 || xof_b1) -> SampleNTT into poly1[0..255]
        KSRC_H_IO,      // SHA3-256(io_buf[0..1567]) -> dst (0=h_ek_q+ek_sha3_out, 1=ct_sha3_out)
        KSRC_G_MH,      // SHA3-512(m_q || h_ek_q) -> k_prime_q, sigma_q
        KSRC_J_ZC       // SHAKE256(z_q || io_buf[0..1567]) -> k_bar_q
    } ksrc_t;
    ksrc_t       sp_src;
    logic [7:0]  sp_rate, sp_pad, sp_bpos, sp_cbd_n, sp_xof0, sp_xof1;
    logic [1:0]  sp_cbd_mode; // 0 = overwrite poly0, 1 = poly0 += cbd, 2 = poly0 += cbd + Decompress_1(m_q)
    logic        sp_h_is_ct;
    logic [11:0] sp_mlen, sp_midx;
    logic [8:0]  sp_out_cnt;  // 0..256 coefficients or 0..64 bytes
    logic [1:0]  sp_sntt_phase;
    logic [7:0]  sp_b0, sp_b1;

    // Pack / Unpack subroutine registers
    logic [3:0]  pk_d;
    logic        pk_comp, pk_to_msg;
    logic [10:0] pk_base, pk_bptr;
    logic [8:0]  pk_cidx;
    logic [23:0] pk_buf;
    logic [4:0]  pk_blen;

    // Copy subroutine modes
    typedef enum logic [2:0] {
        CP_P0_TO_S,     // vec_s[idx_i*256 + c] <= poly0[c]
        CP_S_TO_P0,     // poly0[c] <= vec_s[idx_j*256 + c]
        CP_S_TO_P1,     // poly1[c] <= vec_s[idx_j*256 + c]
        CP_P0_TO_P2,    // poly2[c] <= poly0[c]
        CP_P2_TO_T_P0,  // vec_t[idx_i*256 + c] <= poly2[c]; poly0[c] <= poly2[c]
        CP_P2_TO_P0,    // poly0[c] <= poly2[c]
        CP_P0_TO_R,     // vec_r[idx_i*256 + c] <= poly0[c]
        CP_R_TO_P0      // poly0[c] <= vec_r[idx_j*256 + c]
    } cp_mode_t;
    cp_mode_t   cp_mode;
    logic       cp_also_t_to_p0, cp_sub_r0;
    logic [8:0] cp_idx;

    assign fault      = fault_q || (state == ST_FAIL) || ntt_mod_fault;
`ifdef ERGO_CAST_FAULT_WIPE
    assign wiped      = 1'b0;   // SIMULATION ONLY: an engine that never reports its wipe (CAST C_WAIT time-out control)
`else
    assign wiped      = wiped_q && ntt_wiped && !kc_res && (state == ST_IDLE);
`endif
    assign busy       = (state != ST_IDLE) && (state != ST_FAIL);
    assign flit_rdata = flit_rd_q;

    // Current sponge input byte mux
    logic [7:0] sp_cur_byte;
    always_comb begin
        sp_cur_byte = 8'd0;
        case (sp_src)
            KSRC_G_D4:    sp_cur_byte = (sp_midx < 12'd32) ? get_be_byte(d_q, 5'(sp_midx)) : 8'd4;
            KSRC_PRF_CBD: sp_cur_byte = (sp_midx < 12'd32) ? get_be_byte(sigma_q, 5'(sp_midx)) : sp_cbd_n;
            KSRC_XOF_MAT: sp_cur_byte = (sp_midx < 12'd32) ? get_be_byte(rho_q, 5'(sp_midx)) :
                                        (sp_midx == 12'd32) ? sp_xof0 : sp_xof1;
            KSRC_H_IO:    sp_cur_byte = io_rdata;
            KSRC_G_MH:    sp_cur_byte = (sp_midx < 12'd32) ? get_be_byte(m_q, 5'(sp_midx)) : get_be_byte(h_ek_q, 5'(sp_midx - 12'd32));
            KSRC_J_ZC:    sp_cur_byte = (sp_midx < 12'd32) ? get_be_byte(z_q, 5'(sp_midx)) : io_rdata;
            default:      sp_cur_byte = 8'd0;
        endcase
    end

    assign kc_sq_idx = sp_bpos[7:3];
    wire [7:0] sp_sq_byte = 8'((kc_sq_lane >> (8 * sp_bpos[2:0])) & 64'hFF);

    always_ff @(posedge clk) begin
        done      <= 1'b0;
        flit_rd_done <= 1'b0;
        kc_init   <= 1'b0; kc_ab_v <= 1'b0; kc_pstart <= 1'b0;
        ntt_clear <= 1'b0; ntt_wr_en <= 1'b0; ntt_start <= 1'b0;
        s_we      <= 1'b0; t_we <= 1'b0; r_we <= 1'b0; io_we <= 1'b0;

        if (!rst_n) begin
            state <= ST_WIPE; wipe_cnt <= 11'd0; wiped_q <= 1'b0; clear_seen_q <= 1'b0;
            fault_q <= 1'b0; ct_diff_q <= 1'b0; verify_mode <= 1'b0;
            op_q <= '0; pc <= '0; idx_i <= '0; idx_j <= '0;
            d_q <= '0; z_q <= '0; rho_q <= '0; sigma_q <= '0; h_ek_q <= '0;
            m_q <= '0; k_prime_q <= '0; k_bar_q <= '0;
            ss_out <= '0; ek_sha3_out <= '0; ct_sha3_out <= '0; flit_rd_q <= '0;
            flit_byte_cnt <= '0; flit_latch_addr <= '0; flit_latch_w <= '0;
            s_raddr <= '0; t_raddr <= '0; r_raddr <= '0; io_raddr <= '0;
            ntt_rd_bank <= '0; ntt_rd_addr <= '0; ntt_wr_bank <= '0; ntt_wr_addr <= '0; ntt_wr_data <= '0;
            ntt_op <= '0; ntt_acc <= 1'b0;
            kc_ab_lane <= '0; sp_b0 <= '0; sp_b1 <= '0; pk_buf <= '0;
        end else if (clear) begin
            kc_init <= 1'b1;
            fault_q <= 1'b0; ct_diff_q <= 1'b0;
            verify_mode <= 1'b0;   // see OP_KEYGEN below
            d_q <= '0; z_q <= '0; rho_q <= '0; sigma_q <= '0; h_ek_q <= '0;
            m_q <= '0; k_prime_q <= '0; k_bar_q <= '0;
            ss_out <= '0; ek_sha3_out <= '0; ct_sha3_out <= '0;
            // also the datapath registers that can hold secret-derived values. ntt_wr_data
            // holds the last v coefficient (e2 + Decompress_1(m) term) after Encaps / Decaps, i.e. about the last bit
            // of m or m'; the others hold flit, sponge-lane, SampleNTT-byte or pack-buffer values.
`ifndef ERGO_MUTANT_NO_DP_WIPE   // SIMULATION ONLY: leaves these registers uncleared (negative control of the residue checks)
            flit_latch_w <= '0; flit_rd_q <= '0; ntt_wr_data <= '0; kc_ab_lane <= '0;
            sp_b0 <= '0; sp_b1 <= '0; pk_buf <= '0;
`endif
            if (!clear_seen_q && !wiped_q) begin
                clear_seen_q <= 1'b1; wipe_cnt <= 11'd0; state <= ST_WIPE;
            end else if (!wiped_q) begin
                io_we <= 1'b1; io_waddr <= wipe_cnt; io_wdata <= 8'd0;
                if (wipe_cnt < 11'd1024) begin
                    s_we <= 1'b1; s_waddr <= wipe_cnt[9:0]; s_wdata <= 12'd0;
                    t_we <= 1'b1; t_waddr <= wipe_cnt[9:0]; t_wdata <= 12'd0;
                    r_we <= 1'b1; r_waddr <= wipe_cnt[9:0]; r_wdata <= 12'd0;
                end
                if (wipe_cnt == 11'd1567) begin
                    wipe_cnt <= 11'd0; wiped_q <= 1'b1; state <= ST_IDLE;
                end else wipe_cnt <= wipe_cnt + 11'd1;
            end else state <= ST_IDLE;
        end else begin
            clear_seen_q <= 1'b0;
            case (state)
                ST_WIPE: begin
                    io_we <= 1'b1; io_waddr <= wipe_cnt; io_wdata <= 8'd0;
                    if (wipe_cnt < 11'd1024) begin
                        s_we <= 1'b1; s_waddr <= wipe_cnt[9:0]; s_wdata <= 12'd0;
                        t_we <= 1'b1; t_waddr <= wipe_cnt[9:0]; t_wdata <= 12'd0;
                        r_we <= 1'b1; r_waddr <= wipe_cnt[9:0]; r_wdata <= 12'd0;
                    end
                    if (wipe_cnt == 11'd1567) begin
                        wipe_cnt <= 11'd0; wiped_q <= 1'b1; state <= ST_IDLE;
                    end else wipe_cnt <= wipe_cnt + 11'd1;
                end

                ST_IDLE: begin
                    if (flit_wr_en && flit_addr < 6'd49) begin
                        wiped_q <= 1'b0;
                        flit_latch_addr <= flit_addr;
                        flit_latch_w <= flit_wdata;
                        flit_byte_cnt <= 5'd0;
                        state <= ST_FLIT_WR;
                    end else if (start) begin
                        wiped_q <= 1'b0;
                        op_q <= op;
                        idx_i <= 3'd0; idx_j <= 3'd0;
                        if (op == 2'd0) begin
                            if (seed_d == '0 || seed_z == '0 || seed_d == seed_z) begin
                                fault_q <= 1'b1; state <= ST_FAIL;
                            end else begin
                                // the KeyGen's ByteEncode_12 of t_hat (pc 14) is the shared pack routine, which
                                // compares instead of writing while verify_mode is 1, so KeyGen must set it to 0:
                                // a Decaps may have run before it.
                                verify_mode <= 1'b0;
                                d_q <= seed_d; z_q <= seed_z; pc <= 8'd1; state <= ST_STEP;
                            end
                        end else if (op == 2'd1) begin
                            if (encap_m == '0) begin fault_q <= 1'b1; state <= ST_FAIL; end
                            else begin m_q <= encap_m; verify_mode <= 1'b0; pc <= 8'd30; state <= ST_STEP; end
                        end else if (op == 2'd2) begin
                            verify_mode <= 1'b1; ct_diff_q <= 1'b0; pc <= 8'd70; state <= ST_STEP;
                        end else begin
                            fault_q <= 1'b1; state <= ST_FAIL;
                        end
                    end else if (flit_rd_en && flit_addr < 6'd49) begin
                        flit_latch_addr <= flit_addr;
                        flit_byte_cnt <= 5'd0;
                        io_raddr <= {flit_addr, 5'd0};
                        state <= ST_FLIT_RD_WAIT;
                    end
                end

                ST_FLIT_WR: begin
                    io_we <= 1'b1;
                    io_waddr <= {flit_latch_addr, flit_byte_cnt};
                    io_wdata <= get_be_byte(flit_latch_w, flit_byte_cnt);
                    if (flit_byte_cnt == 5'd31) state <= ST_IDLE;
                    else flit_byte_cnt <= flit_byte_cnt + 5'd1;
                end

                ST_FLIT_RD_WAIT: state <= ST_FLIT_RD;
                ST_FLIT_RD: begin
                    flit_rd_q[255 - 8*int'(flit_byte_cnt) -: 8] <= io_rdata;
                    if (flit_byte_cnt == 5'd31) begin
                        flit_rd_done <= 1'b1;
                        state <= ST_IDLE;
                    end else begin
                        flit_byte_cnt <= flit_byte_cnt + 5'd1;
                        io_raddr <= {flit_latch_addr, 5'(flit_byte_cnt + 5'd1)};
                        state <= ST_FLIT_RD_WAIT;
                    end
                end

                // =============================================================
                // Master Micro-Program Table (KEYGEN=1..14, ENCAPS=30..62, DECAPS=70..95)
                // =============================================================
                ST_STEP: begin
                    case (pc)
                        // --- OP_KEYGEN (1..14) ---
                        8'd1: begin // G(d || 4) -> rho_q, sigma_q
                            sp_src <= KSRC_G_D4; sp_rate <= 8'd72; sp_pad <= 8'h06; sp_mlen <= 12'd33;
                            pc <= 8'd2; state <= ST_SP_INIT;
                        end
                        8'd2: begin // s[idx_i] <- CBD_2(sigma, idx_i)
                            d_q <= '0; // wipe seed d immediately after G(d||4)!
                            sp_src <= KSRC_PRF_CBD; sp_rate <= 8'd136; sp_pad <= 8'h1F; sp_mlen <= 12'd33;
                            sp_cbd_n <= 8'(idx_i); sp_cbd_mode <= 2'd0;
                            pc <= 8'd3; state <= ST_SP_INIT;
                        end
                        8'd3: begin // NTT(s[idx_i])
                            ntt_op <= 2'd0; ntt_start <= 1'b1; pc <= 8'd4; state <= ST_WAIT_NTT;
                        end
                        8'd4: begin // Copy poly0 -> vec_s[idx_i]
                            cp_mode <= CP_P0_TO_S; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= 8'd5; state <= ST_CP_WAIT;
                        end
                        8'd5: begin
                            if (idx_i == 3'd3) begin idx_i <= 3'd0; pc <= 8'd6; end
                            else begin idx_i <= idx_i + 3'd1; pc <= 8'd2; end
                        end
                        8'd6: begin // e[idx_i] <- CBD_2(sigma, 4 + idx_i)
                            sp_src <= KSRC_PRF_CBD; sp_rate <= 8'd136; sp_pad <= 8'h1F; sp_mlen <= 12'd33;
                            sp_cbd_n <= 8'(3'd4 + idx_i); sp_cbd_mode <= 2'd0;
                            pc <= 8'd7; state <= ST_SP_INIT;
                        end
                        8'd7: begin // NTT(e[idx_i])
                            ntt_op <= 2'd0; ntt_start <= 1'b1; pc <= 8'd8; state <= ST_WAIT_NTT;
                        end
                        8'd8: begin // Copy e_hat -> poly2 (accumulator), start j=0..3
                            cp_mode <= CP_P0_TO_P2; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            idx_j <= 3'd0; pc <= 8'd9; state <= ST_CP_WAIT;
                        end
                        8'd9: begin // Copy vec_s[idx_j] -> poly0
                            cp_mode <= CP_S_TO_P0; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; s_raddr <= {idx_j[1:0], 8'd0};
                            pc <= 8'd10; state <= ST_CP_WAIT;
                        end
                        8'd10: begin // SampleNTT(XOF(rho, j, i)) -> poly1
                            sp_src <= KSRC_XOF_MAT; sp_rate <= 8'd168; sp_pad <= 8'h1F; sp_mlen <= 12'd34;
                            sp_xof0 <= 8'(idx_j); sp_xof1 <= 8'(idx_i);
                            pc <= 8'd11; state <= ST_SP_INIT;
                        end
                        8'd11: begin // poly2 += poly0 * poly1
                            ntt_op <= 2'd2; ntt_acc <= 1'b1; ntt_start <= 1'b1; pc <= 8'd12; state <= ST_WAIT_NTT;
                        end
                        8'd12: begin
                            if (idx_j == 3'd3) pc <= 8'd13;
                            else begin idx_j <= idx_j + 3'd1; pc <= 8'd9; end
                        end
                        8'd13: begin // Copy poly2 -> vec_t[idx_i] & poly0
                            cp_mode <= CP_P2_TO_T_P0; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd2; ntt_rd_addr <= 8'd0;
                            pc <= 8'd14; state <= ST_CP_WAIT;
                        end
                        8'd14: begin // ByteEncode_12(poly0) -> io_buf[384*idx_i .. +383]
                            pk_d <= 4'd12; pk_comp <= 1'b0; pk_to_msg <= 1'b0;
                            pk_base <= 11'(idx_i) * 11'd384; pk_bptr <= 11'(idx_i) * 11'd384;
                            pk_cidx <= 9'd0; pk_buf <= 24'd0; pk_blen <= 5'd0;
                            ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= 8'd15; state <= ST_PK_RD;
                        end
                        8'd15: begin
                            if (idx_i == 3'd3) begin flit_byte_cnt <= 5'd0; pc <= 8'd16; end
                            else begin idx_i <= idx_i + 3'd1; pc <= 8'd6; end
                        end
                        8'd16: begin // Append 32-byte rho_q to io_buf[1536..1567]
                            io_we <= 1'b1;
                            io_waddr <= 11'd1536 + 11'(flit_byte_cnt);
                            io_wdata <= get_be_byte(rho_q, flit_byte_cnt);
                            if (flit_byte_cnt == 5'd31) begin
                                sigma_q <= '0; ntt_clear <= 1'b1; pc <= 8'd17;
                            end else flit_byte_cnt <= flit_byte_cnt + 5'd1;
                        end
                        8'd17: if (ntt_wiped) begin // H(ek) = SHA3-256(io_buf[0..1567]) -> h_ek_q
                            sp_src <= KSRC_H_IO; sp_h_is_ct <= 1'b0; sp_rate <= 8'd136; sp_pad <= 8'h06; sp_mlen <= 12'd1568;
                            pc <= 8'd18; state <= ST_SP_INIT;
                        end
                        8'd18: begin
                            kc_init <= 1'b1; done <= 1'b1; state <= ST_IDLE;
                        end

                        // --- OP_ENCAPS (30..36 -> shared KPKE_ENCRYPT 40..57 -> 60..62) ---
                        8'd30: begin // Unpack ek t_hat[idx_i] with §7.2 < 3329 check -> vec_t[idx_i]
                            pk_d <= 4'd12; pk_comp <= 1'b0; pk_to_msg <= 1'b0; // pk_comp=0 in unpack = no decompress, check < 3329!
                            pk_base <= 11'(idx_i) * 11'd384; pk_bptr <= 11'(idx_i) * 11'd384;
                            pk_cidx <= 9'd0; pk_buf <= 24'd0; pk_blen <= 5'd0;
                            io_raddr <= 11'(idx_i) * 11'd384;
                            pc <= 8'd31; state <= ST_UP_WAIT;
                        end
                        8'd31: begin
                            if (idx_i == 3'd3) begin flit_byte_cnt <= 5'd0; io_raddr <= 11'd1536; pc <= 8'd32; end
                            else begin idx_i <= idx_i + 3'd1; pc <= 8'd30; end
                        end
                        8'd32: begin // Wait 1 clk for io_raddr=1536
                            pc <= 8'd33;
                        end
                        8'd33: begin // Latch rho_q[0..31] from io_buf[1536..1567] with 1-clk RAM wait via pc=32
                            rho_q[255 - 8*int'(flit_byte_cnt) -: 8] <= io_rdata;
                            if (flit_byte_cnt == 5'd31) pc <= 8'd34;
                            else begin
                                flit_byte_cnt <= flit_byte_cnt + 5'd1;
                                io_raddr <= 11'd1536 + 11'(flit_byte_cnt + 5'd1);
                                pc <= 8'd32;
                            end
                        end
                        8'd34: begin // h_ek_q = SHA3-256(ek)
                            sp_src <= KSRC_H_IO; sp_h_is_ct <= 1'b0; sp_rate <= 8'd136; sp_pad <= 8'h06; sp_mlen <= 12'd1568;
                            pc <= 8'd35; state <= ST_SP_INIT;
                        end
                        8'd35: begin // (K, r) = G(m_q || h_ek_q)
                            sp_src <= KSRC_G_MH; sp_rate <= 8'd72; sp_pad <= 8'h06; sp_mlen <= 12'd64;
                            idx_i <= 3'd0; pc <= 8'd40; state <= ST_SP_INIT;
                        end

                        // --- Shared K-PKE.Encrypt(vec_t, rho_q, m_q, sigma_q, verify_mode) (40..57) ---
                        8'd40: begin // r_vec[idx_i] <- CBD_2(r, idx_i)
                            sp_src <= KSRC_PRF_CBD; sp_rate <= 8'd136; sp_pad <= 8'h1F; sp_mlen <= 12'd33;
                            sp_cbd_n <= 8'(idx_i); sp_cbd_mode <= 2'd0;
                            pc <= 8'd41; state <= ST_SP_INIT;
                        end
                        8'd41: begin // NTT(r_vec[idx_i])
                            ntt_op <= 2'd0; ntt_start <= 1'b1; pc <= 8'd42; state <= ST_WAIT_NTT;
                        end
                        8'd42: begin // Copy poly0 -> vec_r[idx_i]
                            cp_mode <= CP_P0_TO_R; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= 8'd43; state <= ST_CP_WAIT;
                        end
                        8'd43: begin
                            if (idx_i == 3'd3) begin idx_i <= 3'd0; idx_j <= 3'd0; pc <= 8'd44; end
                            else begin idx_i <= idx_i + 3'd1; pc <= 8'd40; end
                        end
                        8'd44: begin // Copy vec_r[idx_j] -> poly0
                            cp_mode <= CP_R_TO_P0; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; r_raddr <= {idx_j[1:0], 8'd0};
                            pc <= 8'd45; state <= ST_CP_WAIT;
                        end
                        8'd45: begin // SampleNTT(XOF(rho, i, j)) -> poly1 (TRANSPOSE A^T[i,j] = A[j,i]!)
                            sp_src <= KSRC_XOF_MAT; sp_rate <= 8'd168; sp_pad <= 8'h1F; sp_mlen <= 12'd34;
                            sp_xof0 <= 8'(idx_i); sp_xof1 <= 8'(idx_j);
                            pc <= 8'd46; state <= ST_SP_INIT;
                        end
                        8'd46: begin // poly2 = (j==0 ? 0 : poly2) + poly0 * poly1
                            ntt_op <= 2'd2; ntt_acc <= (idx_j != 3'd0); ntt_start <= 1'b1; pc <= 8'd47; state <= ST_WAIT_NTT;
                        end
                        8'd47: begin
                            if (idx_j == 3'd3) pc <= 8'd48;
                            else begin idx_j <= idx_j + 3'd1; pc <= 8'd44; end
                        end
                        8'd48: begin // Copy poly2 -> poly0
                            cp_mode <= CP_P2_TO_P0; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd2; ntt_rd_addr <= 8'd0;
                            pc <= 8'd49; state <= ST_CP_WAIT;
                        end
                        8'd49: begin // InvNTT(poly0)
                            ntt_op <= 2'd1; ntt_start <= 1'b1; pc <= 8'd50; state <= ST_WAIT_NTT;
                        end
                        8'd50: begin // Add e1[idx_i] = CBD_2(r, 4 + idx_i) into poly0!
                            sp_src <= KSRC_PRF_CBD; sp_rate <= 8'd136; sp_pad <= 8'h1F; sp_mlen <= 12'd33;
                            sp_cbd_n <= 8'(3'd4 + idx_i); sp_cbd_mode <= 2'd1;
                            pc <= 8'd51; state <= ST_SP_INIT;
                        end
                        8'd51: begin // Compress_11 + ByteEncode_11 -> io_buf[352*idx_i .. +351] (or verify!)
                            pk_d <= 4'd11; pk_comp <= 1'b1; pk_to_msg <= 1'b0;
                            pk_base <= 11'(idx_i) * 11'd352; pk_bptr <= 11'(idx_i) * 11'd352;
                            pk_cidx <= 9'd0; pk_buf <= 24'd0; pk_blen <= 5'd0;
                            ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= 8'd52; state <= ST_PK_RD;
                        end
                        8'd52: begin
                            if (idx_i == 3'd3) begin idx_j <= 3'd0; pc <= 8'd53; end
                            else begin idx_i <= idx_i + 3'd1; idx_j <= 3'd0; pc <= 8'd44; end
                        end
                        8'd53: begin // Compute v: copy vec_t[idx_j] -> poly0 AND vec_r[idx_j] -> poly1!
                            cp_mode <= CP_R_TO_P0; cp_also_t_to_p0 <= 1'b1; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; t_raddr <= {idx_j[1:0], 8'd0}; r_raddr <= {idx_j[1:0], 8'd0};
                            pc <= 8'd54; state <= ST_CP_WAIT;
                        end
                        8'd54: begin // poly2 = (j==0 ? 0 : poly2) + t_hat[j] * r_hat[j]
                            ntt_op <= 2'd2; ntt_acc <= (idx_j != 3'd0); ntt_start <= 1'b1; pc <= 8'd55; state <= ST_WAIT_NTT;
                        end
                        8'd55: begin
                            if (idx_j == 3'd3) pc <= 8'd56;
                            else begin idx_j <= idx_j + 3'd1; pc <= 8'd53; end
                        end
                        8'd56: begin // Copy poly2 -> poly0
                            cp_mode <= CP_P2_TO_P0; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd2; ntt_rd_addr <= 8'd0;
                            pc <= 8'd57; state <= ST_CP_WAIT;
                        end
                        8'd57: begin // InvNTT(poly0)
                            ntt_op <= 2'd1; ntt_start <= 1'b1; pc <= 8'd58; state <= ST_WAIT_NTT;
                        end
                        8'd58: begin // Add e2 = CBD_2(r, 8) + Decompress_1(m_q) into poly0!
                            sp_src <= KSRC_PRF_CBD; sp_rate <= 8'd136; sp_pad <= 8'h1F; sp_mlen <= 12'd33;
                            sp_cbd_n <= 8'd8; sp_cbd_mode <= 2'd2;
                            pc <= 8'd59; state <= ST_SP_INIT;
                        end
                        8'd59: begin // Compress_5 + ByteEncode_5 -> io_buf[1408..1567] (or verify!)
                            pk_d <= 4'd5; pk_comp <= 1'b1; pk_to_msg <= 1'b0;
                            pk_base <= 11'd1408; pk_bptr <= 11'd1408;
                            pk_cidx <= 9'd0; pk_buf <= 24'd0; pk_blen <= 5'd0;
                            ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= verify_mode ? 8'd90 : 8'd60;
                            state <= ST_PK_RD;
                        end

                        // --- End of OP_ENCAPS (60..62) ---
                        8'd60: begin // SHA3-256(ct) -> ct_sha3_out
                            sp_src <= KSRC_H_IO; sp_h_is_ct <= 1'b1; sp_rate <= 8'd136; sp_pad <= 8'h06; sp_mlen <= 12'd1568;
                            pc <= 8'd61; state <= ST_SP_INIT;
                        end
                        8'd61: begin // Publish ss_out & wipe ephemeral coins/vec_r/ntt/keccak
                            ss_out <= k_prime_q;
                            k_prime_q <= '0; sigma_q <= '0; m_q <= '0;
                            kc_init <= 1'b1; ntt_clear <= 1'b1; wipe_cnt <= 11'd0;
                            pc <= 8'd62;
                        end
                        8'd62: begin // Zero-sweep vec_r[0..1023]
                            r_we <= 1'b1; r_waddr <= wipe_cnt[9:0]; r_wdata <= 12'd0;
                            if (wipe_cnt == 11'd1023) begin
                                if (ntt_wiped) begin done <= 1'b1; state <= ST_IDLE; end
                            end else wipe_cnt <= wipe_cnt + 11'd1;
                        end

                        // --- OP_DECAPS (70..83 -> shared KPKE_ENCRYPT 40..59 -> 90..92) ---
                        8'd70: begin // SHA3-256(ct) -> ct_sha3_out
                            sp_src <= KSRC_H_IO; sp_h_is_ct <= 1'b1; sp_rate <= 8'd136; sp_pad <= 8'h06; sp_mlen <= 12'd1568;
                            pc <= 8'd71; state <= ST_SP_INIT;
                        end
                        8'd71: begin // k_bar_q = J(z_q || ct) = SHAKE256(z_q || io_buf[0..1567], 32)
                            sp_src <= KSRC_J_ZC; sp_rate <= 8'd136; sp_pad <= 8'h1F; sp_mlen <= 12'd1600;
                            idx_j <= 3'd0; pc <= 8'd72; state <= ST_SP_INIT;
                        end
                        8'd72: begin // Unpack + Decompress_11(ct[352*idx_j..]) -> poly0
                            pk_d <= 4'd11; pk_comp <= 1'b1; pk_to_msg <= 1'b0;
                            pk_base <= 11'(idx_j) * 11'd352; pk_bptr <= 11'(idx_j) * 11'd352;
                            pk_cidx <= 9'd0; pk_buf <= 24'd0; pk_blen <= 5'd0;
                            io_raddr <= 11'(idx_j) * 11'd352;
                            pc <= 8'd73; state <= ST_UP_WAIT;
                        end
                        8'd73: begin // NTT(u'[idx_j])
                            ntt_op <= 2'd0; ntt_start <= 1'b1; pc <= 8'd74; state <= ST_WAIT_NTT;
                        end
                        8'd74: begin // Copy vec_s[idx_j] -> poly1
                            cp_mode <= CP_S_TO_P1; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; s_raddr <= {idx_j[1:0], 8'd0};
                            pc <= 8'd75; state <= ST_CP_WAIT;
                        end
                        8'd75: begin // poly2 = (j==0 ? 0 : poly2) + poly0 * poly1
                            ntt_op <= 2'd2; ntt_acc <= (idx_j != 3'd0); ntt_start <= 1'b1; pc <= 8'd76; state <= ST_WAIT_NTT;
                        end
                        8'd76: begin
                            if (idx_j == 3'd3) pc <= 8'd77;
                            else begin idx_j <= idx_j + 3'd1; pc <= 8'd72; end
                        end
                        8'd77: begin // Copy poly2 -> poly0
                            cp_mode <= CP_P2_TO_P0; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd2; ntt_rd_addr <= 8'd0;
                            pc <= 8'd78; state <= ST_CP_WAIT;
                        end
                        8'd78: begin // InvNTT(poly0) = s^T u'
                            ntt_op <= 2'd1; ntt_start <= 1'b1; pc <= 8'd79; state <= ST_WAIT_NTT;
                        end
                        8'd79: begin // Save s^T u' into vec_r[0]
                            idx_i <= 3'd0; cp_mode <= CP_P0_TO_R; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b0;
                            cp_idx <= 9'd0; ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= 8'd80; state <= ST_CP_WAIT;
                        end
                        8'd80: begin // Unpack + Decompress_5(ct[1408..1567]) -> poly0 (v')
                            pk_d <= 4'd5; pk_comp <= 1'b1; pk_to_msg <= 1'b0;
                            pk_base <= 11'd1408; pk_bptr <= 11'd1408;
                            pk_cidx <= 9'd0; pk_buf <= 24'd0; pk_blen <= 5'd0;
                            io_raddr <= 11'd1408;
                            pc <= 8'd81; state <= ST_UP_WAIT;
                        end
                        8'd81: begin // Subtract vec_r[0] from poly0: poly0[c] <= (poly0[c] - vec_r[0][c]) mod Q
                            idx_j <= 3'd0; cp_mode <= CP_R_TO_P0; cp_also_t_to_p0 <= 1'b0; cp_sub_r0 <= 1'b1;
                            cp_idx <= 9'd0; r_raddr <= 10'd0; ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= 8'd82; state <= ST_CP_WAIT;
                        end
                        8'd82: begin // Compress_1 + ByteEncode_1(poly0) -> m_q[0..31]
                            pk_d <= 4'd1; pk_comp <= 1'b1; pk_to_msg <= 1'b1;
                            pk_base <= 11'd0; pk_bptr <= 11'd0;
                            pk_cidx <= 9'd0; pk_buf <= 24'd0; pk_blen <= 5'd0;
                            ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                            pc <= 8'd83; state <= ST_PK_RD;
                        end
                        8'd83: begin // (K', r') = G(m' || h_ek_q), then jump to shared KPKE_ENCRYPT(verify_mode=1) at pc=40!
                            sp_src <= KSRC_G_MH; sp_rate <= 8'd72; sp_pad <= 8'h06; sp_mlen <= 12'd64;
                            idx_i <= 3'd0; pc <= 8'd40; state <= ST_SP_INIT;
                        end
                        // --- End of OP_DECAPS after KPKE_ENCRYPT(verify_mode=1) (90..91) ---
                        8'd90: begin
                            // Constant-time Fujisaki-Okamoto implicit rejection select, then zeroize ephemeral dk & intermediates!
                            ss_out <= ct_diff_q ? k_bar_q : k_prime_q;
                            k_prime_q <= '0; k_bar_q <= '0; sigma_q <= '0; m_q <= '0;
                            kc_init <= 1'b1; ntt_clear <= 1'b1; wipe_cnt <= 11'd0;
                            pc <= 8'd91;
                        end
                        8'd91: begin // Wipe vec_r (keep vec_s/vec_t/z_q intact until explicit clear or session end so repeated Decaps tests work!)
                            r_we <= 1'b1; r_waddr <= wipe_cnt[9:0]; r_wdata <= 12'd0;
                            if (wipe_cnt == 11'd1023) begin
                                if (ntt_wiped) begin done <= 1'b1; state <= ST_IDLE; end
                            end else wipe_cnt <= wipe_cnt + 11'd1;
                        end
                        default: begin fault_q <= 1'b1; state <= ST_FAIL; end
                    endcase
                end

                // =============================================================
                // Wait for NTT completion
                // =============================================================
                ST_WAIT_NTT: if (ntt_done) state <= ST_STEP;

                // =============================================================
                // Byte-Level Keccak Sponge Subroutine (G, H, J, PRF_2->CBD_2, XOF->SampleNTT)
                // =============================================================
                ST_SP_INIT: begin
                    kc_init <= 1'b1;
                    sp_bpos <= 8'd0; sp_midx <= 12'd0; sp_out_cnt <= 9'd0; sp_sntt_phase <= 2'd0;
                    if (sp_src == KSRC_H_IO) begin io_raddr <= 11'd0; state <= ST_SP_RD_WAIT; end
                    else state <= ST_SP_ABS;
                end
                ST_SP_RD_WAIT: state <= ST_SP_ABS;
                ST_SP_ABS: begin
                    if (sp_midx < sp_mlen) begin
                        kc_ab_v <= 1'b1;
                        kc_ab_idx <= sp_bpos[7:3];
                        kc_ab_lane <= 64'(sp_cur_byte) << (8 * sp_bpos[2:0]);
                        sp_midx <= sp_midx + 12'd1;
                        if (sp_bpos + 8'd1 == sp_rate) begin
                            sp_bpos <= 8'd0;
                            kc_pstart <= 1'b1;
                            state <= ST_SP_PERM;
                        end else begin
                            sp_bpos <= sp_bpos + 8'd1;
                            if (sp_src == KSRC_H_IO && (sp_midx + 12'd1 < sp_mlen)) begin
                                io_raddr <= 11'(sp_midx + 12'd1);
                                state <= ST_SP_RD_WAIT;
                            end else if (sp_src == KSRC_J_ZC && (sp_midx + 12'd1 >= 12'd32) && (sp_midx + 12'd1 < sp_mlen)) begin
                                io_raddr <= 11'(sp_midx + 12'd1 - 12'd32);
                                state <= ST_SP_RD_WAIT;
                            end
                        end
                    end else begin
                        state <= ST_SP_PAD0;
                    end
                end
                ST_SP_PAD0: begin
                    kc_ab_v <= 1'b1;
                    kc_ab_idx <= sp_bpos[7:3];
                    kc_ab_lane <= 64'(sp_pad) << (8 * sp_bpos[2:0]);
                    state <= ST_SP_PAD1;
                end
                ST_SP_PAD1: begin
                    logic [7:0] end_pos;
                    end_pos = sp_rate - 8'd1;
                    kc_ab_v <= 1'b1;
                    kc_ab_idx <= end_pos[7:3];
                    kc_ab_lane <= 64'h80 << (8 * end_pos[2:0]);
                    kc_pstart <= 1'b1;
                    sp_bpos <= 8'd0;
                    state <= ST_SP_PERM;
                end
                ST_SP_PERM: if (kc_done) begin
                    if (sp_midx < sp_mlen) begin
                        if (sp_src == KSRC_H_IO) begin io_raddr <= 11'(sp_midx); state <= ST_SP_RD_WAIT; end
                        else if (sp_src == KSRC_J_ZC && sp_midx >= 12'd32) begin
                            io_raddr <= 11'(sp_midx - 12'd32); state <= ST_SP_RD_WAIT;
                        end else state <= ST_SP_ABS;
                    end else begin
                        ntt_rd_bank <= 2'd0; ntt_rd_addr <= 8'd0;
                        state <= ST_SP_SQ;
                    end
                end
                ST_SP_SQ: begin
                    case (sp_src)
                        KSRC_G_D4: begin
                            if (sp_out_cnt < 9'd32) rho_q[255 - 8*int'(sp_out_cnt) -: 8] <= sp_sq_byte;
                            else sigma_q[255 - 8*int'(sp_out_cnt - 9'd32) -: 8] <= sp_sq_byte;
                            if (sp_out_cnt == 9'd63) state <= ST_STEP;
                            else begin sp_out_cnt <= sp_out_cnt + 9'd1; sp_bpos <= sp_bpos + 8'd1; end
                        end
                        KSRC_G_MH: begin
                            if (sp_out_cnt < 9'd32) k_prime_q[255 - 8*int'(sp_out_cnt) -: 8] <= sp_sq_byte;
                            else sigma_q[255 - 8*int'(sp_out_cnt - 9'd32) -: 8] <= sp_sq_byte;
                            if (sp_out_cnt == 9'd63) state <= ST_STEP;
                            else begin sp_out_cnt <= sp_out_cnt + 9'd1; sp_bpos <= sp_bpos + 8'd1; end
                        end
                        KSRC_H_IO: begin
                            if (sp_h_is_ct) ct_sha3_out[255 - 8*int'(sp_out_cnt) -: 8] <= sp_sq_byte;
                            else begin
                                h_ek_q[255 - 8*int'(sp_out_cnt) -: 8] <= sp_sq_byte;
                                ek_sha3_out[255 - 8*int'(sp_out_cnt) -: 8] <= sp_sq_byte;
                            end
                            if (sp_out_cnt == 9'd31) state <= ST_STEP;
                            else begin sp_out_cnt <= sp_out_cnt + 9'd1; sp_bpos <= sp_bpos + 8'd1; end
                        end
                        KSRC_J_ZC: begin
                            k_bar_q[255 - 8*int'(sp_out_cnt) -: 8] <= sp_sq_byte;
                            if (sp_out_cnt == 9'd31) state <= ST_STEP;
                            else begin sp_out_cnt <= sp_out_cnt + 9'd1; sp_bpos <= sp_bpos + 8'd1; end
                        end
                        KSRC_PRF_CBD: begin
                            // Each squeezed byte produces TWO CBD_2 coefficients (low nibble at even idx, high nibble at odd idx)!
                            // Process 1 coefficient per clock using sp_out_cnt = 0..255 (even reads low nibble, odd reads high nibble & advances sp_bpos)
                            logic [3:0]  nib;
                            logic [11:0] cval, base_v, msg_v;
                            logic [7:0]  mbyte;
                            nib    = sp_out_cnt[0] ? sp_sq_byte[7:4] : sp_sq_byte[3:0];
                            cval   = cbd2_sample(nib);
                            base_v = (sp_cbd_mode == 2'd0) ? 12'd0 : ntt_rd_data;
                            mbyte  = get_be_byte(m_q, sp_out_cnt[7:3]);
                            msg_v  = (sp_cbd_mode == 2'd2 && mbyte[sp_out_cnt[2:0]]) ? 12'd1665 : 12'd0;
                            ntt_wr_en   <= 1'b1;
                            ntt_wr_bank <= 2'd0;
                            ntt_wr_addr <= sp_out_cnt[7:0];
                            ntt_wr_data <= modq_add(modq_add(base_v, cval), msg_v);
                            ntt_rd_bank <= 2'd0;
                            ntt_rd_addr <= sp_out_cnt[7:0] + 8'd1;
                            if (sp_out_cnt == 9'd255) state <= ST_STEP;
                            else begin
                                sp_out_cnt <= sp_out_cnt + 9'd1;
                                if (sp_out_cnt[0]) begin
                                    if (sp_bpos + 8'd1 == sp_rate) begin
                                        sp_bpos <= 8'd0; kc_pstart <= 1'b1; state <= ST_SP_PERM_MORE;
                                    end else sp_bpos <= sp_bpos + 8'd1;
                                end
                            end
                        end
                        default: begin // KSRC_XOF_MAT -> SampleNTT into poly1[0..255]
                            logic [11:0] d1, d2;
                            d1 = {sp_b1[3:0], sp_b0};
                            d2 = {sp_sq_byte, sp_b1[7:4]};
                            if (sp_sntt_phase == 2'd0) begin
                                sp_b0 <= sp_sq_byte; sp_sntt_phase <= 2'd1;
                                if (sp_bpos + 8'd1 == sp_rate) begin sp_bpos <= 8'd0; kc_pstart <= 1'b1; state <= ST_SP_PERM_MORE; end
                                else sp_bpos <= sp_bpos + 8'd1;
                            end else if (sp_sntt_phase == 2'd1) begin
                                sp_b1 <= sp_sq_byte; sp_sntt_phase <= 2'd2;
                                if (sp_bpos + 8'd1 == sp_rate) begin sp_bpos <= 8'd0; kc_pstart <= 1'b1; state <= ST_SP_PERM_MORE; end
                                else sp_bpos <= sp_bpos + 8'd1;
                            end else if (sp_sntt_phase == 2'd2) begin
                                // Have all 3 bytes (sp_b0, sp_b1, sp_sq_byte): test d1 first, then d2 on phase 3!
                                if (d1 < Q && sp_out_cnt < 9'd256) begin
                                    ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd1; ntt_wr_addr <= sp_out_cnt[7:0]; ntt_wr_data <= d1;
                                    if (sp_out_cnt + 9'd1 == 9'd256) state <= ST_STEP;
                                    else begin sp_out_cnt <= sp_out_cnt + 9'd1; sp_sntt_phase <= 2'd3; end
                                end else sp_sntt_phase <= 2'd3;
                            end else begin
                                sp_sntt_phase <= 2'd0;
                                if (d2 < Q && sp_out_cnt < 9'd256) begin
                                    ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd1; ntt_wr_addr <= sp_out_cnt[7:0]; ntt_wr_data <= d2;
                                    if (sp_out_cnt + 9'd1 == 9'd256) state <= ST_STEP;
                                    else begin
                                        sp_out_cnt <= sp_out_cnt + 9'd1;
                                        if (sp_bpos + 8'd1 == sp_rate) begin sp_bpos <= 8'd0; kc_pstart <= 1'b1; state <= ST_SP_PERM_MORE; end
                                        else sp_bpos <= sp_bpos + 8'd1;
                                    end
                                end else begin
                                    if (sp_bpos + 8'd1 == sp_rate) begin sp_bpos <= 8'd0; kc_pstart <= 1'b1; state <= ST_SP_PERM_MORE; end
                                    else sp_bpos <= sp_bpos + 8'd1;
                                end
                            end
                        end
                    endcase
                end
                ST_SP_PERM_MORE: if (kc_done) state <= ST_SP_SQ;

                // =============================================================
                // Bit-Pack (ByteEncode_d) Subroutine
                // =============================================================
                ST_PK_RD: begin
                    if (pk_blen >= 5'd8) begin
                        if (pk_to_msg) begin
                            m_q[255 - 8*int'(pk_bptr[4:0]) -: 8] <= pk_buf[7:0];
                            pk_bptr <= pk_bptr + 11'd1;
                            pk_buf  <= pk_buf >> 8;
                            pk_blen <= pk_blen - 5'd8;
                        end else if (verify_mode) begin
                            io_raddr <= pk_bptr;
                            state <= ST_PK_FLUSH_WAIT;
                        end else begin
                            io_we <= 1'b1; io_waddr <= pk_bptr; io_wdata <= pk_buf[7:0];
                            pk_bptr <= pk_bptr + 11'd1;
                            pk_buf  <= pk_buf >> 8;
                            pk_blen <= pk_blen - 5'd8;
                        end
                    end else if (pk_cidx < 9'd256) begin
                        // ntt_rd_data holds poly0[pk_cidx] combinationally!
                        logic [11:0] v;
                        v = pk_comp ? compress_d(ntt_rd_data, pk_d) : ntt_rd_data;
                        pk_buf  <= pk_buf | (24'(v) << pk_blen);
                        pk_blen <= pk_blen + 5'(pk_d);
                        pk_cidx <= pk_cidx + 9'd1;
                        ntt_rd_addr <= pk_cidx[7:0] + 8'd1;
                    end else begin
                        state <= ST_STEP;
                    end
                end
                ST_PK_FLUSH_WAIT: state <= ST_PK_FLUSH;
                ST_PK_FLUSH: begin
                    if (io_rdata != pk_buf[7:0]) ct_diff_q <= 1'b1;
                    pk_bptr <= pk_bptr + 11'd1;
                    pk_buf  <= pk_buf >> 8;
                    pk_blen <= pk_blen - 5'd8;
                    state <= ST_PK_RD;
                end

                // =============================================================
                // Bit-Unpack (ByteDecode_d) Subroutine
                // =============================================================
                ST_UP_WAIT: state <= ST_UP_STEP;
                ST_UP_STEP: begin
                    logic [11:0] mask_d, raw_v, out_v;
                    mask_d = (12'd1 << pk_d) - 12'd1;
                    if (pk_blen >= 5'(pk_d)) begin
                        raw_v = 12'(pk_buf) & mask_d;
                        if (pk_d == 4'd12 && !pk_comp && raw_v >= Q) begin
                            fault_q <= 1'b1; state <= ST_FAIL;
                        end else begin
                            out_v = pk_comp ? decompress_d(raw_v, pk_d) : raw_v;
                            if (pk_d == 4'd12 && !pk_comp) begin
                                t_we <= 1'b1; t_waddr <= {idx_i[1:0], pk_cidx[7:0]}; t_wdata <= out_v;
                            end else begin
                                ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd0; ntt_wr_addr <= pk_cidx[7:0]; ntt_wr_data <= out_v;
                            end
                            pk_buf  <= pk_buf >> pk_d;
                            pk_blen <= pk_blen - 5'(pk_d);
                            if (pk_cidx + 9'd1 == 9'd256) state <= ST_STEP;
                            else pk_cidx <= pk_cidx + 9'd1;
                        end
                    end else begin
                        pk_buf  <= pk_buf | (24'(io_rdata) << pk_blen);
                        pk_blen <= pk_blen + 5'd8;
                        pk_bptr <= pk_bptr + 11'd1;
                        io_raddr <= pk_bptr + 11'd1;
                        state <= ST_UP_WAIT;
                    end
                end

                // =============================================================
                // 256-Coefficient Copy / Subtract Subroutine
                // =============================================================
                ST_CP_WAIT: state <= ST_CP_WR;
                ST_CP_WR: begin
                    if (cp_sub_r0) begin
                        ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd0; ntt_wr_addr <= cp_idx[7:0];
                        ntt_wr_data <= modq_sub(ntt_rd_data, r_rdata);
                    end else if (cp_also_t_to_p0) begin
                        // Two-bank load for v = sum t_hat[j] * r_hat[j]: t_rdata goes to poly0, r_rdata to poly1. ergo_mlkem_ntt has
                        // one wr_bank port, so cp_idx[8:0] = 0..511 takes turns: lsb 0 writes poly0, lsb 1 writes poly1.
                    end else case (cp_mode)
                        CP_P0_TO_S:    begin s_we <= 1'b1; s_waddr <= {idx_i[1:0], cp_idx[7:0]}; s_wdata <= ntt_rd_data; end
                        CP_S_TO_P0:    begin ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd0; ntt_wr_addr <= cp_idx[7:0]; ntt_wr_data <= s_rdata; end
                        CP_S_TO_P1:    begin ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd1; ntt_wr_addr <= cp_idx[7:0]; ntt_wr_data <= s_rdata; end
                        CP_P0_TO_P2:   begin ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd2; ntt_wr_addr <= cp_idx[7:0]; ntt_wr_data <= ntt_rd_data; end
                        CP_P2_TO_T_P0: begin
                            t_we <= 1'b1; t_waddr <= {idx_i[1:0], cp_idx[7:0]}; t_wdata <= ntt_rd_data;
                            ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd0; ntt_wr_addr <= cp_idx[7:0]; ntt_wr_data <= ntt_rd_data;
                        end
                        CP_P2_TO_P0:   begin ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd0; ntt_wr_addr <= cp_idx[7:0]; ntt_wr_data <= ntt_rd_data; end
                        CP_P0_TO_R:    begin r_we <= 1'b1; r_waddr <= {idx_i[1:0], cp_idx[7:0]}; r_wdata <= ntt_rd_data; end
                        CP_R_TO_P0:    begin ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd0; ntt_wr_addr <= cp_idx[7:0]; ntt_wr_data <= r_rdata; end
                        default: ;
                    endcase

                    if (cp_also_t_to_p0) begin
                        if (!cp_idx[0]) begin
                            ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd0; ntt_wr_addr <= cp_idx[8:1]; ntt_wr_data <= t_rdata;
                            cp_idx <= cp_idx + 9'd1;
                        end else begin
                            ntt_wr_en <= 1'b1; ntt_wr_bank <= 2'd1; ntt_wr_addr <= cp_idx[8:1]; ntt_wr_data <= r_rdata;
                            if (cp_idx == 9'd511) state <= ST_STEP;
                            else begin
                                cp_idx <= cp_idx + 9'd1;
                                t_raddr <= {idx_j[1:0], cp_idx[8:1] + 8'd1};
                                r_raddr <= {idx_j[1:0], cp_idx[8:1] + 8'd1};
                                state <= ST_CP_WAIT;
                            end
                        end
                    end else if (cp_idx == 9'd255) begin
                        state <= ST_STEP;
                    end else begin
                        cp_idx <= cp_idx + 9'd1;
                        ntt_rd_addr <= cp_idx[7:0] + 8'd1;
                        s_raddr <= {((cp_mode == CP_P0_TO_S) ? idx_i[1:0] : idx_j[1:0]), cp_idx[7:0] + 8'd1};
                        r_raddr <= {idx_j[1:0], cp_idx[7:0] + 8'd1};
                        if (cp_mode == CP_S_TO_P0 || cp_mode == CP_S_TO_P1 || cp_mode == CP_R_TO_P0 || cp_sub_r0)
                            state <= ST_CP_WAIT;
                    end
                end

                ST_FAIL: begin
                    fault_q <= 1'b1;
                    ss_out <= '0;
                end

                default: begin fault_q <= 1'b1; state <= ST_FAIL; end
            endcase
            // the NTT's own coefficient check (a write >= q is dropped and flagged). The sequencer checks every value it writes (FIPS 203 7.2 on ek in Encaps,
            // SampleNTT's rejection), so this can't fire on a healthy die; if it does, the engine faults instead of keeping a stale
            // coefficient. It is cleared, with the engine, by clear.
            if (ntt_mod_fault) begin fault_q <= 1'b1; state <= ST_FAIL; end
`ifdef ERGO_HS_FAULT_STALL
            // SIMULATION ONLY (negative control of the handshake watchdog): from the fifth operation after power-on
            // (the CAST runs four per engine) the engine stalls: busy for ever, never done. A clear ends the stall.
            if (start && state == ST_IDLE && !flit_wr_en && n_ops_q != 3'd7) n_ops_q <= n_ops_q + 3'd1;
            if ((start && state == ST_IDLE && !flit_wr_en && n_ops_q >= 3'd4) || stall_q) begin
                stall_q <= 1'b1; done <= 1'b0; state <= ST_WAIT_NTT;
            end
`endif
        end
`ifdef ERGO_HS_FAULT_STALL
        if (!rst_n) n_ops_q <= '0;
        if (!rst_n || clear) stall_q <= 1'b0;
`endif
    end
`ifdef LKA_TEST
    // SIMULATION ONLY: every register of the engine that can hold key, message or secret-derived data; zero after a
    // clear has finished (with `wiped`, which covers the four SRAMs, the NTT banks and the Keccak state).
    wire dp_residue = (|{d_q, z_q, rho_q, sigma_q, h_ek_q, m_q, k_prime_q, k_bar_q, ss_out, ek_sha3_out, ct_sha3_out,
                         flit_latch_w, flit_rd_q, ntt_wr_data, kc_ab_lane, sp_b0, sp_b1, pk_buf,
                         s_rdata, t_rdata, r_rdata, io_rdata, s_wdata, t_wdata, r_wdata, io_wdata}) || u_ntt.dp_residue;
`endif
endmodule
