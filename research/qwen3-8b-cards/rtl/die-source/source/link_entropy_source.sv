// internal review. The die's entropy boundary for link-key agreement.
//
//   EMULATION = 0 (ASIC): SEED conditions 16 raw 32-bit samples from the on-die TRNG macro
//     (trng_* port) into the generator. A repetition test faults on two equal consecutive samples;
//     it stands in for the SP 800-90B health tests of the TRNG macro, which belong to that macro.
//   EMULATION = 1 (FPGA): SEED mixes one 256-bit host-supplied word (emu_material) and the die's
//     emulation seed label (emu_label, SHA-256 of "LKA1 emulation entropy seed <p>/<N>" for physical
//     position p of an N-die card, from link_emulation_identity.svh) instead. The label keeps the dies'
//     generators distinct when a card hands every die the same host word.
//     LABELLED EMULATION: after a reset the host can repeat the same material, and the die then
//     repeats its nonces and ephemerals. This mode does NOT meet the cross-boot freshness
//     requirement; it exists so that FPGA reference traces are deterministic. Within one reset
//     epoch it does not repeat: the generator key survives CLEAR and ratchets on every output.
//
// Generator (both modes), HMAC-SHA256 throughout, words as in lka_hmac:
//   SEED: K <- HMAC(K, "LKA1 seed" || material)            (K = 0 after reset; material is
//         raw[511:256] || raw[255:0] in the ASIC, emu_material || emu_label in emulation)
//   GEN:  out <- HMAC(K, "LKA1 out" || ctr); K <- HMAC(K, "LKA1 ratchet" || ctr); ctr++
// The ratchet makes earlier outputs unrecoverable from a later K. Only rst_n clears K and ctr:
// CLEAR and revocation do not, so a post-CLEAR handshake always draws new values.
// done pulses for one clock after each command; out_word is valid in that clock after GEN.
//
// Abort (DESIGN.md Z43; k3-lka1-z2, internal review independent reviewer P2): `clear` is the die's flush (CLEAR, permit loss,
// fault and the 4,096-clock erase hold). While it is high the command in progress (SEED, GEN or COLLECT) is
// abandoned in the clock it is seen: the state returns to IDLE, the HMAC engine is cleared, the raw samples,
// the last sample and the pending output are zeroed, and done stays low, so no output is published after the
// withdrawal. K, ctr, seeded and fault are kept. They are DRBG state, not session data: they hold no user,
// link or record value, K is replaced by the ratchet after every output, so no output already published can be
// recovered from it, and keeping them is what stops a post-CLEAR handshake from repeating the values drawn before
// it. An aborted SEED leaves K as it was (the next handshake seeds again); an aborted GEN publishes nothing and
// ratchets nothing, and the output it had computed is erased, so reusing its counter value repeats no published
// value. cmd_ready is low while clear is high.
// COLLECT bound (ASIC, Z43): a TRNG that delivers no sample for COLLECT_LIMIT clocks in a row while the source
// is collecting is a health failure: the partial samples are zeroed and the source faults (sticky until reset,
// as a failed SP 800-90B health test). The link key agreement then fails the handshake (busy && ent_fault).
module link_entropy_source #(parameter bit EMULATION = 1, parameter int COLLECT_LIMIT = 65536) (
    input  logic clk, rst_n, clear,
    input  logic cmd_valid, cmd_gen,       // cmd_gen: 0 = SEED, 1 = GEN
    output logic cmd_ready,
    input  logic [255:0] emu_material, emu_label,
    input  logic trng_valid, input logic [31:0] trng_sample, output logic trng_ready,
    output logic done,
    output logic [255:0] out_word,
    output logic seeded, fault
);
    localparam logic [255:0] L_SEED = {"LKA1 seed", 184'd0};
    localparam logic [255:0] L_OUT = {"LKA1 out", 192'd0};
    localparam logic [255:0] L_RATCHET = {"LKA1 ratchet", 160'd0};
    typedef enum logic [2:0] {IDLE, COLLECT, SEEDING, GEN_OUT, GEN_RATCHET, REPORT} state_t;
    state_t state;
    logic [255:0] k, out_q;
    logic [63:0] ctr;
    logic [511:0] raw;
    logic [4:0] samples;
    logic [31:0] last_sample;
    logic have_last;
    logic [$clog2(COLLECT_LIMIT+1)-1:0] stall;
    logic h_start, h_busy, h_done;
    logic [3:0] h_n, h_index;
    logic [255:0] h_word, h_mac;
    lka_hmac hm(.clk,.rst_n,.clear(clear),.start(h_start),.key(k),.nwords(h_n),.word_index(h_index),
                .word(h_word),.busy(h_busy),.done(h_done),.mac(h_mac));
    always_comb begin
        h_word = '0;
        case (state)
            SEEDING: h_word = h_index == 0 ? L_SEED : EMULATION ? (h_index == 1 ? emu_material : emu_label) :
                              h_index == 1 ? raw[511:256] : raw[255:0];
            GEN_OUT: h_word = h_index == 0 ? L_OUT : 256'(ctr);
            GEN_RATCHET: h_word = h_index == 0 ? L_RATCHET : 256'(ctr);
            default: ;
        endcase
    end
    assign cmd_ready = state == IDLE && !fault && !clear;
    assign trng_ready = !EMULATION && state == COLLECT;
    assign out_word = done && !clear ? out_q : '0;   // Z43: nothing is published while the flush is high

    always_ff @(posedge clk) begin
        h_start <= 0;
        done <= 0;
        if (!rst_n) begin
            state <= IDLE; k <= '0; out_q <= '0; ctr <= 0; raw <= '0; samples <= 0;
            last_sample <= 0; have_last <= 0; seeded <= 0; fault <= 0; h_n <= 0; stall <= 0;
        end else if (clear) begin
            // Z43 abort: K, ctr, seeded and fault are kept (DRBG state; see above)
            state <= IDLE; out_q <= '0; raw <= '0; samples <= 0; last_sample <= 0; have_last <= 0; h_n <= 0; stall <= 0;
        end else case (state)
            IDLE: if (cmd_valid && !fault) begin
                if (cmd_gen && !seeded) fault <= 1;
                else if (cmd_gen) begin h_n <= 4'd2; h_start <= 1; state <= GEN_OUT; end
                else if (EMULATION) begin h_n <= 4'd3; h_start <= 1; state <= SEEDING; end
                else begin samples <= 0; have_last <= 0; stall <= 0; state <= COLLECT; end
            end
            COLLECT: if (!trng_valid) begin
                if (32'(stall) + 1 >= COLLECT_LIMIT) begin
                    fault <= 1; raw <= '0; last_sample <= 0; have_last <= 0; samples <= 0; stall <= 0; state <= IDLE;
                end else stall <= stall + 1'b1;
            end else begin
                stall <= 0;
                if (have_last && trng_sample == last_sample) begin fault <= 1; raw <= '0; last_sample <= 0; have_last <= 0; samples <= 0; state <= IDLE; end
                else begin
                    raw <= {raw[479:0], trng_sample}; last_sample <= trng_sample; have_last <= 1;
                    samples <= samples + 1'b1;
                    if (samples == 5'd15) begin h_n <= 4'd3; h_start <= 1; state <= SEEDING; end
                end
            end
            SEEDING: if (h_done) begin k <= h_mac; raw <= '0; last_sample <= 0; have_last <= 0; seeded <= 1; state <= REPORT; end
            GEN_OUT: if (h_done) begin out_q <= h_mac; h_n <= 4'd2; h_start <= 1; state <= GEN_RATCHET; end
            GEN_RATCHET: if (h_done) begin k <= h_mac; ctr <= ctr + 1'b1; state <= REPORT; end
            REPORT: begin done <= 1; state <= IDLE; end
            default: state <= IDLE;
        endcase
        if (state == IDLE && done) out_q <= '0;   // the output word is held for its done clock only
    end
`ifdef LKA_TEST
    wire residue = |raw || (|last_sample) || hm.residue || (|out_q && !done);
`endif
endmodule
