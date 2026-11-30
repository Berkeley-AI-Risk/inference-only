// internal review. HMAC-SHA256 with a 256-bit key over a message of nwords 256-bit words (1..15).
// Each word enters SHA-256 as 32 big-endian bytes. The message is read through word_index/word,
// a combinational read port owned by the parent, two words per SHA block.
// done pulses for one clock with mac valid. The key copy, chaining value, inner digest, fetched
// words and the SHA core's state are zeroed in that clock, and on clear or reset.
module lka_hmac (
    input  logic clk, rst_n, clear,
    input  logic start,
    input  logic [255:0] key,
    input  logic [3:0] nwords,
    output logic [3:0] word_index,
    input  logic [255:0] word,
    output logic busy, done,
    output logic [255:0] mac
);
    localparam logic [255:0] IV = 256'h6a09e667_bb67ae85_3c6ef372_a54ff53a_510e527f_9b05688c_1f83d9ab_5be0cd19;
    localparam logic [255:0] IPAD = {32{8'h36}}, OPAD = {32{8'h5c}};
    typedef enum logic [2:0] {IDLE, K_IN, FETCH_LO, FETCH_HI, DATA, K_OUT, FINAL} state_t;
    state_t state;
    logic [255:0] key_q, h_q, inner, lo;
    logic [3:0] nw, blk;
    logic sha_start;
    logic [255:0] sha_h;
    logic [511:0] sha_block;
    logic sha_busy, sha_done;
    logic [255:0] sha_out;
    wire live = rst_n && !clear;
    lka_sha256 sha(.clk, .rst_n, .clear, .start(sha_start), .h_in(sha_h), .block(sha_block),
                   .busy(sha_busy), .done(sha_done), .h_out(sha_out));

    wire [4:0] two_b = {blk, 1'b0};
    wire [4:0] nblocks = nw[0] ? (5'(nw) + 5'd1) >> 1 : (5'(nw) >> 1) + 5'd1;
    wire [63:0] inner_bits = 64'd512 + 64'(nw) * 64'd256;
    assign word_index = state == FETCH_HI ? 4'(two_b + 5'd1) : 4'(two_b);
    assign busy = state != IDLE;

    always_ff @(posedge clk) begin
        sha_start <= 0;
        if (!live || done) begin
            state <= IDLE; done <= 0; mac <= '0; key_q <= '0; h_q <= '0; inner <= '0; lo <= '0;
            nw <= 0; blk <= 0; sha_h <= '0; sha_block <= '0;
        end else case (state)
            IDLE: if (start) begin
                key_q <= key; nw <= nwords; blk <= 0;
                sha_h <= IV; sha_block <= {key ^ IPAD, IPAD}; sha_start <= 1;
                state <= K_IN;
            end
            K_IN: if (sha_done) begin h_q <= sha_out; state <= FETCH_LO; end
            FETCH_LO: begin lo <= two_b < 5'(nw) ? word : '0; state <= FETCH_HI; end
            FETCH_HI: begin
                sha_h <= h_q;
                if (two_b + 5'd1 < 5'(nw)) sha_block <= {lo, word};
                else if (two_b + 5'd1 == 5'(nw)) sha_block <= {lo, 8'h80, 184'd0, inner_bits};
                else sha_block <= {8'h80, 440'd0, inner_bits};
                sha_start <= 1; state <= DATA;
            end
            DATA: if (sha_done) begin
                if (5'(blk) + 5'd1 == nblocks) begin
                    inner <= sha_out; h_q <= '0; lo <= '0;
                    sha_h <= IV; sha_block <= {key_q ^ OPAD, OPAD}; sha_start <= 1;
                    state <= K_OUT;
                end else begin
                    h_q <= sha_out; blk <= blk + 1'b1; state <= FETCH_LO;
                end
            end
            K_OUT: if (sha_done) begin
                sha_h <= sha_out; sha_block <= {inner, 8'h80, 184'd0, 64'd768}; sha_start <= 1;
                state <= FINAL;
            end
            FINAL: if (sha_done) begin mac <= sha_out; done <= 1; end
            default: state <= IDLE;
        endcase
    end
    // mac is valid in the done clock and zero otherwise.
`ifdef LKA_TEST
    wire residue = |{key_q, h_q, inner, lo, sha_h, sha_block} || sha.residue;
`endif
endmodule
