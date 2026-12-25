// link_bind_hash: the hash of the die-link share binding.
//
// A sponge over Keccak-p[1600, 12 rounds] (the permutation of TurboSHAKE, RFC 9861: rounds 12..23 of
// Keccak-f[1600]), rate 1,088 bits (17 lanes), capacity 512 bits, as TurboSHAKE256. The block format is this
// module's own (NOT byte-compatible with TurboSHAKE256), chosen so that a 256-bit link word is four lanes:
//   a message is a kind (8 bits) and a whole number of blocks of FOUR 256-bit words;
//   block lanes 0..15 = the four words, word k in lanes 4k..4k+3, lane 4k+j = bits 64j+63..64j of word k;
//   lane 16 (control) = (kind << 8) | (last << 3) | 4, last = 1 on the final block;
//   absorb = XOR into the state (zero at the start of a message), then the 12 rounds;
//   digest = lanes 0..3 after the final block.
// The caller fills a message with zero words to a multiple of four; every message of the binding starts with a
// header word that fixes its length (or has a fixed length), so the fill is unambiguous. The kind separates the
// binding's four uses. Reference model: sim/link_bind_model.py (checked there against hashlib's SHA-3 at 24 rounds
// and the TurboSHAKE128 test vector at 12).
//
// No key: the binding needs second-preimage resistance against a party that knows everything a die knows.
//
// link_bind_sponge   one sponge. A block is taken when blk_valid && blk_ready and costs 12 / RPC clocks (RPC rounds
//                    per clock, default 3: four clocks, so four words per four clocks). `done` is high for the one
//                    clock in which `digest` holds a finished message's digest; a block taken in or after that
//                    clock starts a new message from the zero state. `clear` drops everything.
// link_bind_pack     packs a stream of words (at most one per clock) into blocks for one sponge. w_last marks the
//                    last word of a message; it must be the fourth word of a block (the caller fills). w_kind is
//                    the message's kind, given with every word. The finished block, its last flag and its kind are
//                    REGISTERED and offered to the sponge in the clock after the fourth word (the sponge's three rounds then start from flops; before, the fourth
//                    word and the logic that made w_valid and w_last ran into the rounds in one clock). ovf: a block was complete while the block
//                    before it had not been taken (the caller broke the one-word-per-clock rule, or the sponge is
//                    slower than four clocks per block) or w_last came on another word; it is sticky until clear
//                    and must fault the user.
/* verilator lint_off DECLFILENAME */
package link_bind_pkg;
/* verilator lint_on DECLFILENAME */
    typedef logic [24:0][63:0] kstate_t;
    function automatic logic [63:0] rc(input int r);
        case (r)
            12: rc = 64'h000000008000808B; 13: rc = 64'h800000000000008B; 14: rc = 64'h8000000000008089;
            15: rc = 64'h8000000000008003; 16: rc = 64'h8000000000008002; 17: rc = 64'h8000000000000080;
            18: rc = 64'h000000000000800A; 19: rc = 64'h800000008000000A; 20: rc = 64'h8000000080008081;
            21: rc = 64'h8000000000008080; 22: rc = 64'h0000000080000001; 23: rc = 64'h8000000080008008;
            default: rc = '0;
        endcase
    endfunction
    function automatic int rot(input int i);       // rho offsets, index x + 5y
        case (i)
            0: rot = 0;   1: rot = 1;   2: rot = 62;  3: rot = 28;  4: rot = 27;
            5: rot = 36;  6: rot = 44;  7: rot = 6;   8: rot = 55;  9: rot = 20;
            10: rot = 3;  11: rot = 10; 12: rot = 43; 13: rot = 25; 14: rot = 39;
            15: rot = 41; 16: rot = 45; 17: rot = 15; 18: rot = 21; 19: rot = 8;
            20: rot = 18; 21: rot = 2;  22: rot = 61; 23: rot = 56; default: rot = 14;
        endcase
    endfunction
    function automatic logic [63:0] rol(input logic [63:0] v, input int n);
        rol = n == 0 ? v : (v << n) | (v >> (64 - n));
    endfunction
    function automatic kstate_t round(input kstate_t a, input logic [63:0] c);
        logic [4:0][63:0] p, d;
        kstate_t t, b, o;
        for (int x = 0; x < 5; x++) p[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        for (int x = 0; x < 5; x++) d[x] = p[(x + 4) % 5] ^ rol(p[(x + 1) % 5], 1);
        for (int i = 0; i < 25; i++) t[i] = a[i] ^ d[i % 5];
        for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(t[x + 5 * y], rot(x + 5 * y));
        for (int i = 0; i < 25; i++) o[i] = b[i] ^ (~b[(i % 5 + 1) % 5 + 5 * (i / 5)] & b[(i % 5 + 2) % 5 + 5 * (i / 5)]);
        o[0] = o[0] ^ c;
        return o;
    endfunction
endpackage

module link_bind_sponge import link_bind_pkg::*; #(
    parameter int RPC = 3                          // rounds per clock: 1, 2, 3, 4, 6 or 12
)(
    input  logic clk, rst_n, clear,
    input  logic blk_valid, output logic blk_ready,
    input  logic [3:0][255:0] blk_data,
    input  logic blk_last,
    input  logic [7:0] blk_kind,
    output logic busy, done,
    output logic [255:0] digest
);
    if (RPC < 1 || RPC > 12 || 12 % RPC != 0) begin: bad_rpc $fatal(1, "link_bind_sponge: RPC must divide 12"); end
    localparam int STEPS = 12 / RPC;
    kstate_t st;
    logic [3:0] step;                              // 0: idle; 1 .. STEPS-1: steps still to run
    logic [4:0] rnd;                               // the next round's number, 12 .. 23
    logic last_q, fin;                             // fin: st holds a finished message's digest (cleared by a new block)
    logic done_q;
    assign blk_ready = rst_n && !clear && step == 4'd0;
    assign busy = step != 4'd0;
    assign done = done_q;
    assign digest = done_q ? {st[3], st[2], st[1], st[0]} : '0;
    wire take = blk_valid && blk_ready;
    kstate_t absorbed, stepped;
    always_comb begin
        absorbed = fin ? '0 : st;
        for (int k = 0; k < 4; k++) for (int j = 0; j < 4; j++) absorbed[4 * k + j] = absorbed[4 * k + j] ^ blk_data[k][64 * j +: 64];
        absorbed[16] = absorbed[16] ^ {48'd0, blk_kind, 4'd0, blk_last, 3'd4};
    end
    always_comb begin
        stepped = take ? absorbed : st;
        for (int r = 0; r < RPC; r++) stepped = round(stepped, rc((take ? 12 : int'(rnd)) + r));
    end
    always_ff @(posedge clk) begin
        done_q <= 1'b0;
        if (!rst_n || clear) begin st <= '0; step <= '0; rnd <= 5'd12; last_q <= 1'b0; fin <= 1'b0; end
        else if (take) begin
            st <= stepped; fin <= 1'b0; last_q <= blk_last;
            if (STEPS == 1) begin step <= '0; fin <= blk_last; done_q <= blk_last; end
            else begin step <= 4'(STEPS - 1); rnd <= 5'(12 + RPC); end
        end else if (step != 4'd0) begin
            st <= stepped; rnd <= rnd + 5'(RPC); step <= step - 4'd1;
            if (step == 4'd1) begin fin <= last_q; done_q <= last_q; end
        end
    end
endmodule

module link_bind_pack #(
    // PAD = 1: w_last may come at any word; the block is then finished with zero words (the same block as feeding the
    // zero fill one word a clock, without those clocks). A finished block waits in a second slot while the sponge is
    // busy, and w_ready falls when both slots are full (a padded block can come sooner than the sponge takes one).
    // PAD = 0: w_last must be the fourth word of a block, one slot, w_ready always high.
    parameter bit PAD = 1'b0
)(
    input  logic clk, rst_n, clear,
    input  logic w_valid, w_last,
    input  logic [255:0] w_data,
    input  logic [7:0] w_kind,
    output logic w_ready,
    output logic blk_valid, input logic blk_ready,
    output logic [3:0][255:0] blk_data,
    output logic blk_last,
    output logic [7:0] blk_kind,
    output logic ovf
);
    logic [2:0][255:0] buf_q;
    logic [1:0] n_q;
    logic ovf_q;
    logic out_v, out_last;                         // the finished block, offered until the sponge takes it
    logic [3:0][255:0] out_q;
    logic [7:0] out_kind;
    assign blk_valid = out_v;
    assign blk_data = out_q;
    assign blk_last = out_last;
    assign blk_kind = out_kind;
    assign ovf = ovf_q;
    if (!PAD) begin: one_slot
        assign w_ready = 1'b1;
        always_ff @(posedge clk) begin
            if (!rst_n || clear) begin
                buf_q <= '0; n_q <= '0; ovf_q <= 1'b0; out_v <= 1'b0; out_last <= 1'b0; out_q <= '0; out_kind <= '0;
            end else begin
                if (out_v && blk_ready) begin out_v <= 1'b0; out_q <= '0; end     // taken (a new block below wins)
                if (w_valid) begin
                    if (n_q == 2'd3) begin
                        n_q <= '0; buf_q <= '0;
                        out_q <= {w_data, buf_q[2], buf_q[1], buf_q[0]}; out_last <= w_last; out_kind <= w_kind; out_v <= 1'b1;
                        if (out_v && !blk_ready) ovf_q <= 1'b1;                  // the block before was not taken: it is lost
                    end else begin
                        buf_q[n_q] <= w_data; n_q <= n_q + 2'd1;
                        if (w_last) ovf_q <= 1'b1;
                    end
                end
            end
        end
    end else begin: two_slots
        logic pend_v, pend_last;
        logic [3:0][255:0] pend_q;
        logic [7:0] pend_kind;
        assign w_ready = !(out_v && pend_v);
        always_ff @(posedge clk) begin
            if (!rst_n || clear) begin
                buf_q <= '0; n_q <= '0; ovf_q <= 1'b0; out_v <= 1'b0; out_last <= 1'b0; out_q <= '0; out_kind <= '0;
                pend_v <= 1'b0; pend_last <= 1'b0; pend_q <= '0; pend_kind <= '0;
            end else begin
                logic ov, pv, nv, nl;
                logic [3:0][255:0] nb;
                ov = out_v; pv = pend_v;
                if (out_v && blk_ready) begin                                    // taken: the waiting block moves up
                    ov = pend_v; out_q <= pend_q; out_last <= pend_last; out_kind <= pend_kind; pv = 1'b0;
                    if (!pend_v) out_q <= '0;
                end
                nv = 1'b0; nl = 1'b0; nb = '0;
                if (w_valid) begin
                    if (!w_ready) ovf_q <= 1'b1;                                 // a word offered while full: lost
                    else if (n_q == 2'd3 || w_last) begin
                        for (int i = 0; i < 3; i++) if (2'(i) < n_q) nb[i] = buf_q[i];
                        nb[n_q] = w_data; nv = 1'b1; nl = w_last;
                        n_q <= '0; buf_q <= '0;
                    end else begin
                        buf_q[n_q] <= w_data; n_q <= n_q + 2'd1;
                    end
                end
                if (nv) begin
                    if (!ov) begin ov = 1'b1; out_q <= nb; out_last <= nl; out_kind <= w_kind; end
                    else begin pv = 1'b1; pend_q <= nb; pend_last <= nl; pend_kind <= w_kind; end
                end
                out_v <= ov; pend_v <= pv;
            end
        end
    end
endmodule
