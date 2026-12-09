// One directed link endpoint. Byte zero is the most significant byte of every
// port. The session controller supplies a dedicated traffic key and a fresh
// 96-bit nonce for each frame. The nonce and descriptor are captured on start.
// A word is externally readable only while an accepted result is being held.
//
// Issue 344 (fault hardening, the design review): two independent tag decisions in different clocks. The first
// (FINISH) is latched in `good` as before. The second is made on the registered operands tag_q and
// wanted_tag, complemented, on every REPORT clock, and `accepted` (hence every result word) needs
// both. A glitch on the FINISH compare, or an SEU on `good` while the result is held, no longer
// accepts a tampered frame. From the start of a frame until FINISH, tag_q holds ~wanted_tag, so the
// second decision cannot agree on any path that reaches REPORT without a finished tag (a refused
// descriptor, a bad last flag, or a state fault). No clock is added; fault-free outputs are
// cycle-identical.
module qwen_peer_gcm_frame #(parameter bit OPEN = 0)(
    input logic clk, rst_n, clear,
    input logic start_valid, output logic start_ready,
    input logic [255:0] traffic_key,
    input logic [95:0] nonce,
    input logic [127:0] descriptor, expected_descriptor, expected_tag,
    input logic [5:0] word_count,
    input logic data_valid, output logic data_ready,
    input logic [255:0] data_word, input logic data_last,
    output logic result_valid, input logic result_ready, output logic accepted,
    output logic [127:0] frame_tag,
    input logic [4:0] read_index, output logic [255:0] result_word
);
    import qwen_aes256_math::*;
    import qwen_gcm_math::mul;

    typedef enum logic [3:0] {
        IDLE, SETUP, AAD, WORD_IN, COUNTERS, HASH_HIGH, HASH_LOW, FINISH, REPORT
    } state_t;
    state_t state;
    logic [127:0] keys[0:14], older_key, current_key;
    logic [7:0] rcon;
    logic [3:0] round_number;
    logic [127:0] aes0, aes1, hash_key, tag_mask, digest, aad_q;
    (* keep = "true", dont_touch = "true" *) logic [127:0] wanted_tag, tag_q;   // H-F1 operands of the second decision
    logic [95:0] nonce_q;
    logic [5:0] count_q;
    logic [4:0] word_index;
    logic [255:0] input_q, ciphertext_q, buffered[0:31];
    (* keep = "true", dont_touch = "true" *) logic good;   // H-F1 first decision
    // H-F1: second decision (complemented operands, registered, REPORT clocks); the sealer has none.
    (* keep = "true", dont_touch = "true" *) wire tag_agree = !OPEN || (&(tag_q ^ ~wanted_tag));
    wire live = rst_n && !clear;
    // Zeroize (analysis/zeroize/DESIGN.md, Z1): the payload buffer holds the opened plaintext of the
    // last accepted, rejected or interrupted frame (OPEN), or the ciphertext and, after a lane KDF,
    // the derived link key (seal). Every buffer word, round key, H, E(J0), AES lane and data
    // register is zeroed in one clock on CLEAR or reset, and again when the result is released, so
    // no frame state outlives its frame. A start re-derives all of it, so release costs no clock.
    wire release_frame = live && state == REPORT && result_ready;

    // AES-256 generates four expanded-key words at a time. SETUP generates
    // the round keys while encrypting zero and J0 in the two iterative lanes.
    function automatic logic [127:0] next_key(
        input logic [127:0] older, recent, input logic odd, input logic [7:0] rc
    );
        logic [31:0] t, a, b, c;
        t = odd ? subword({recent[23:0], recent[31:24]}) ^ {rc,24'd0}
                : subword(recent[31:0]);
        a = older[127:96] ^ t;
        b = older[95:64] ^ a;
        c = older[63:32] ^ b;
        return {a,b,c,older[31:0] ^ c};
    endfunction

    wire [127:0] round_key = state == SETUP ? current_key : keys[round_number];
    wire [127:0] shifted0 = substitute_shift(aes0);
    wire [127:0] shifted1 = substitute_shift(aes1);
    wire [127:0] next0 = (round_number == 14 ? shifted0 : mix(shifted0)) ^ round_key;
    wire [127:0] next1 = (round_number == 14 ? shifted1 : mix(shifted1)) ^ round_key;
    wire [255:0] transformed = input_q ^ {next0,next1};
    wire [31:0] counter0 = 32'd2 + {26'd0,word_index,1'b0};
    logic [127:0] block_to_hash;
    always_comb begin
        case (state)
            AAD:       block_to_hash = aad_q;
            HASH_HIGH: block_to_hash = ciphertext_q[255:128];
            HASH_LOW:  block_to_hash = ciphertext_q[127:0];
            // One 128-bit associated-data block and 256 bits per payload word.
            default:   block_to_hash = {64'd128,50'd0,count_q,8'd0};
        endcase
    end
    wire [127:0] next_digest = mul(digest ^ block_to_hash, hash_key);
    wire [127:0] final_tag = next_digest ^ tag_mask;

    assign start_ready = live && state == IDLE;
    assign data_ready = live && state == WORD_IN;
    assign result_valid = live && state == REPORT;
    assign accepted = result_valid && good && tag_agree;
    assign result_word = accepted && {1'b0,read_index} < count_q ? buffered[read_index] : '0;
    assign frame_tag = accepted && !OPEN ? tag_q : '0;

    always_ff @(posedge clk) begin
        if (!live || release_frame) begin
            state <= IDLE;
            good <= 0;
            round_number <= 0;
            digest <= '0;
            tag_q <= '0;
            hash_key <= '0;
            tag_mask <= '0;
            older_key <= '0;
            current_key <= '0;
            aes0 <= '0;
            aes1 <= '0;
            input_q <= '0;
            ciphertext_q <= '0;
            for (int i=0;i<15;i++) keys[i] <= '0;
            for (int i=0;i<32;i++) buffered[i] <= '0;
        end else case (state)
            IDLE: if (start_valid) begin
                good <= 0;
                // H-F1: until FINISH, tag_q is the complement of wanted_tag in every bit, so the second
                // decision disagrees on any path that reaches REPORT without a finished tag.
                wanted_tag <= expected_tag;
                tag_q <= ~expected_tag;
                word_index <= 0;
                count_q <= word_count;
                if (word_count == 0 || word_count > 32 ||
                    (OPEN && descriptor != expected_descriptor)) begin
                    state <= REPORT;
                end else begin
                    nonce_q <= nonce;
                    aad_q <= descriptor;
                    keys[0] <= traffic_key[255:128];
                    older_key <= traffic_key[255:128];
                    current_key <= traffic_key[127:0];
                    aes0 <= traffic_key[255:128];
                    aes1 <= {nonce,32'd1} ^ traffic_key[255:128];
                    digest <= '0;
                    round_number <= 1;
                    rcon <= 1;
                    state <= SETUP;
                end
            end
            SETUP: begin
                keys[round_number] <= current_key;
                aes0 <= next0;
                aes1 <= next1;
                if (round_number == 14) begin
                    hash_key <= next0;
                    tag_mask <= next1;
                    state <= AAD;
                end else begin
                    current_key <= next_key(older_key,current_key,round_number[0],rcon);
                    older_key <= current_key;
                    if (round_number[0]) rcon <= xt(rcon);
                    round_number <= round_number+1'b1;
                end
            end
            AAD: begin digest <= next_digest; state <= WORD_IN; end
            WORD_IN: if (data_valid) begin
                if (data_last != ({1'b0,word_index} + 6'd1 == count_q)) begin
                    state <= REPORT;
                end else begin
                    input_q <= data_word;
                    aes0 <= {nonce_q,counter0} ^ keys[0];
                    aes1 <= {nonce_q,(counter0+32'd1)} ^ keys[0];
                    round_number <= 1;
                    state <= COUNTERS;
                end
            end
            COUNTERS: begin
                aes0 <= next0;
                aes1 <= next1;
                if (round_number == 14) begin
                    buffered[word_index] <= transformed;
                    ciphertext_q <= OPEN ? input_q : transformed;
                    state <= HASH_HIGH;
                end else round_number <= round_number + 1'b1;
            end
            HASH_HIGH: begin digest <= next_digest; state <= HASH_LOW; end
            HASH_LOW: begin
                digest <= next_digest;
                if ({1'b0,word_index} + 6'd1 == count_q) state <= FINISH;
                else begin word_index <= word_index+1'b1; state <= WORD_IN; end
            end
            FINISH: begin
                good <= !OPEN || final_tag == wanted_tag;
                tag_q <= final_tag;
                state <= REPORT;
            end
            REPORT: ; // release is the zeroizing branch above
            default: begin good <= 0; state <= IDLE; end
        endcase
    end
endmodule
