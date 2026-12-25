// Simulation only. This private key is public. Never use it in a chip or an FPGA image.
// ergo_live_authority_sim: LABELLED EMULATION of the lease authority of protocol ERGO-LIVE-v1 (rtl/ergo_controls.sv, module ergo_live_permit).
// It holds the private half of the test authority key that simulation builds of the die trust. The key is
// SHA-256("ERGO-LIVE emulation authority key").
//
// A bench or a ring wrapper puts one next to each ergo_controls (or ergo_die_top) and wires the six lease ports.
// It grants every lease the die asks for, so a die with it runs whenever its live pin is high.
// It computes admit_digest itself from the digest file (as the image owner would, off line), not from the die.
//   chal_valid, chal, lease_no, ready   from the die (lp_chal_valid, lp_chal, lp_lease_no, lp_ready)
//   valid, tag                          to the die (lp_valid, lp_tag)
//   GRANT = 0: never answers (a die without a lease). hold: 1 = do not answer now (bench control).
module ergo_live_authority_sim #(
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    parameter logic [255:0] MODEL_TAG = 256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f,
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter     DIGEST_FILE      = "root-block-digests.hex",
    parameter bit GRANT            = 1
)(
    input  logic clk, rst_n,
    input  logic hold,
    input  logic chal_valid, input logic [255:0] chal, input logic [31:0] lease_no, input logic ready,
    output logic valid, output logic [255:0] tag
);
    localparam logic [255:0] AUTH_SK = 256'hcd3510a54ce5c9a65db81a0e05718db05e16ff68859aa850247ce29796171ec9;
    localparam logic [255:0] AUTH_PK = 256'h6bc32f6c1f0de00c1b5a268eca082e9e58f42f28ca8cd5ec865e5e965b3af3b9;
    localparam int ROOT_BLOCKS = (ROOT_PAGES + ROOTS_PER_BLOCK - 1) / ROOTS_PER_BLOCK;
    // admit_digest from the digest file
    logic ad_active, ad_req_valid, ad_valid, ad_fault, sha_req_ready, sha_rsp_valid;
    logic [31:0] ad_rom_index;
    logic [255:0] rom_digest, ad_init, admit_digest, sha_digest;
    logic [511:0] ad_block;
    logic [15:0] sha_rsp_tag;
    logic started;
    awic_root_digest_rom #(.ENTRIES(ROOT_BLOCKS), .FILE(DIGEST_FILE)) digests(.clk, .index(ad_rom_index), .digest(rom_digest));
    ergo_admit_digest #(.ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .ROOT_BLOCKS(ROOT_BLOCKS),
        .MODEL_TAG(MODEL_TAG), .TAG(16'hFFFF)) fold(.clk, .rst_n, .clear(1'b0), .start(started),
        .active(ad_active), .rom_index(ad_rom_index), .rom_digest, .req_valid(ad_req_valid), .req_ready(sha_req_ready),
        .req_block(ad_block), .req_init(ad_init), .rsp_valid(sha_rsp_valid), .rsp_digest(sha_digest), .rsp_tag(sha_rsp_tag),
        .digest_valid(ad_valid), .digest(admit_digest), .fault(ad_fault));
    qwen_sha256_pipeline sha(.clk, .rst_n, .clear(1'b0), .in_valid(ad_req_valid), .in_ready(sha_req_ready),
        .block_data(ad_block), .initial_state(ad_init), .in_tag(16'hFFFF), .out_valid(sha_rsp_valid),
        .out_ready(1'b1), .final_state(sha_digest), .out_tag(sha_rsp_tag),
        /* verilator lint_off PINCONNECTEMPTY */ .busy() /* verilator lint_on PINCONNECTEMPTY */);
    always_ff @(posedge clk) started <= rst_n;

    typedef enum logic [2:0] {W_IDLE, W_DH, W_KDF, W_MAC, W_HAVE} st_t;
    st_t st;
    logic [255:0] chal_q, s_q, kp_q, tag_q;
    logic [31:0] n_q;
    logic x_start, x_done, hm_start, hm_sel, hm_done;
    logic [255:0] x_res, hm_mac, hm_word;
    logic [3:0] hm_idx;
    /* verilator lint_off UNUSEDSIGNAL */
    logic x_busy, hm_busy;
    wire unused = ad_active ^ ad_fault;
    /* verilator lint_on UNUSEDSIGNAL */
    wire restart = !chal_valid || (st != W_IDLE && chal != chal_q);
    lka_x25519 dh(.clk, .rst_n, .clear(restart), .start(x_start), .scalar(AUTH_SK), .u(chal_q), .busy(x_busy), .done(x_done),
        .result(x_res));
    lka_hmac hmac_u(.clk, .rst_n, .clear(restart), .start(hm_start), .key(hm_sel ? kp_q : s_q), .nwords(hm_sel ? 4'd2 : 4'd7),
        .word_index(hm_idx), .word(hm_word), .busy(hm_busy), .done(hm_done), .mac(hm_mac));
    always_comb
        if (!hm_sel) case (hm_idx)
            4'd0: hm_word = {96'h4552474f2d4c4956452d7631, 160'd0};
            4'd1: hm_word = chal_q;
            4'd2: hm_word = AUTH_PK;
            4'd3: hm_word = MODEL;
            4'd4: hm_word = LAYOUT;
            4'd5: hm_word = MODEL_TAG;
            default: hm_word = admit_digest;
        endcase else case (hm_idx)
            4'd0: hm_word = {104'h4552474f2d4c454153452d7631, 120'd0, n_q};
            default: hm_word = chal_q;
        endcase
    assign valid = GRANT && !hold && st == W_HAVE && chal_valid && chal == chal_q && lease_no == n_q && ready;
    assign tag = valid ? tag_q : '0;
    always_ff @(posedge clk) begin
        x_start <= 1'b0; hm_start <= 1'b0;
        if (!rst_n || restart) begin
            st <= W_IDLE; chal_q <= '0; s_q <= '0; kp_q <= '0; tag_q <= '0; n_q <= '0; hm_sel <= 1'b0;
        end else case (st)
            W_IDLE: if (GRANT && ad_valid) begin chal_q <= chal; x_start <= 1'b1; st <= W_DH; end
            W_DH: if (x_done) begin s_q <= x_res; hm_sel <= 1'b0; hm_start <= 1'b1; st <= W_KDF; end
            W_KDF: if (hm_done) begin kp_q <= hm_mac; s_q <= '0; n_q <= lease_no; hm_sel <= 1'b1; hm_start <= 1'b1; st <= W_MAC; end
            W_MAC: if (hm_done) begin tag_q <= hm_mac; st <= W_HAVE; end
            W_HAVE: if (lease_no != n_q) begin n_q <= lease_no; hm_sel <= 1'b1; hm_start <= 1'b1; st <= W_MAC; end
            default: st <= W_IDLE;
        endcase
    end
endmodule
