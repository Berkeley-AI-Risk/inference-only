// Issue 278. The die's entropy boundary for link-key agreement.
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
// Abort (DESIGN.md Z43; k3-lka1-z2, the design review codex-studio-review P2): `clear` is the die's flush (CLEAR, permit loss,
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
//
// ---- FAULT HARDENING (the design review, 2026-12-02; the design review follow-up, review of the design review/the design review).
// Base: the frozen k3-lka1-z2s link_entropy_source.sv (sha256 2f621f8e...), which the design review did not change. The
// generator, the abort and the COLLECT rules above are unchanged. Changes, each closing a single-fault path to a
// skipped, repeated, zero, known or early draw (DECISION-MAP.md):
//   E1 Lockstep lanes (duplicated ratchet with compare). The frozen controller is now `les_lane`, instantiated
//      twice (lane a, lane b), each with its own HMAC-SHA256 engine, word multiplexer, K, ctr, output register,
//      sample registers and counters. Both lanes run every SEED, GEN and COLLECT in the same clocks. Every lane
//      register is compared with its twin on every clock (lanes_differ). One fault in one lane (an upset, a
//      wrong next state, a glitch in its engine or word multiplexer) therefore shows as a difference no later than
//      the clock its effect reaches a lane register, and before that effect can reach the output: a published
//      word must be the same in both lanes. (Frozen: GEN_RATCHET=4 -> REPORT=5 was one bit and skipped the
//      ratchet, so the next GEN repeated the word; a glitch on the HMAC done in SEEDING or GEN_RATCHET loaded
//      K <- 0, the engine's idle output, and every later word was computable from public data.)
//   E2 State codes: each lane's state is an 8-bit codeword of the extended Hamming (8,4,4) code (as the design review F1),
//      so any two states are 4 bits apart; any other value is an alarm.
//   E3 Continuous output test (in the style of NIST SP 800-90B 4.4, applied to the generator output): a GEN word
//      is published only if it is non-zero and its 64-bit fold differs from the fold of the previous published
//      word; otherwise it is an alarm and nothing is published. The fold (fp) is kept from one published word to
//      the next and is zeroed by CLEAR and reset, like the other transient state (Z43). (64 bits of the last word
//      are therefore held until the next draw or CLEAR; the K register, held across CLEAR, is the larger secret.)
//   E4 Publication gates and token: done and out_word are gated by two separately built decisions (pub_ok_1,
//      pub_ok_2), and new outputs done_token / done_token_n are 8'h3C / 8'hC3 in a publishing clock and
//      8'h00 / 8'hFF otherwise, one from each decision, and each also requires a non-zero out_word for a GEN
//      (checked on the gated output). A consumer that requires the pair rejects a glitch on either gate, on the
//      output gate or on done; the frozen consumer (the design review LKA, which reads only done) sees a zero word on such a
//      glitch, which its H-L5 zero check refuses.
//   E5 Alarm: lanes_differ, an illegal state code in either lane, or E3 raises `fault` in that clock and latches
//      fq (8 bits, FQ_OK while healthy: any other value is a fault) until reset. While fq is not FQ_OK the
//      lanes are held killed: IDLE, fault set, K, ctr, the output, the samples and the engines zeroed; cmd_ready
//      stays low and nothing is published.
// Fault-free behaviour: cmd_ready, trng_ready, done, out_word, seeded and fault are cycle-identical to the frozen
// module except in a clock where E3 sees a zero GEN word or a repeated 64-bit fold (probabilities 2^-256 and about
// 2^-64 per draw for HMAC-SHA256 outputs; ../equiv/). Synthesis must keep the two lanes, their engines and
// multiplexers, and the two publication gates apart (SYNTHESIS-CONSTRAINTS.md).
module link_entropy_source #(parameter bit EMULATION = 1, parameter int COLLECT_LIMIT = 65536) (
    input  logic clk, rst_n, clear,
    input  logic cmd_valid, cmd_gen,       // cmd_gen: 0 = SEED, 1 = GEN
    output logic cmd_ready,
    input  logic [255:0] emu_material, emu_label,
    input  logic trng_valid, input logic [31:0] trng_sample, output logic trng_ready,
    output logic done,
    output logic [255:0] out_word,
    output logic seeded, fault,
    output logic [7:0] done_token, done_token_n   // E4 (new; optional for the consumer)
);
    localparam logic [7:0] FQ_OK = 8'hA5, TOK = 8'h3C;
    localparam int SW = $clog2(COLLECT_LIMIT+1);
    localparam int CW = 8 + 256 + 256 + 64 + 512 + 5 + 32 + 1 + SW + 1 + 1 + 4 + 1 + 1 + 1;
    function automatic logic [63:0] fold64(input logic [255:0] x);
        return x[63:0] ^ x[127:64] ^ x[191:128] ^ x[255:192];
    endfunction

    (* keep = "true", dont_touch = "true" *) logic [7:0] fq;   // E5 alarm latch
    logic [63:0] fp;                                            // E3 fold of the last published word
    logic fp_v;
    (* keep = "true", dont_touch = "true" *) wire kill;
    logic rdy_a, rdy_b, trdy_a, trdy_b, done_a, done_b, gen_a, gen_b, seeded_a, seeded_b, fault_a, fault_b, ill_a, ill_b;
    logic [255:0] out_a, out_b;
    logic [CW-1:0] cmp_a, cmp_b;
    (* keep_hierarchy, dont_touch = "true" *)
    les_lane #(.EMULATION(EMULATION), .COLLECT_LIMIT(COLLECT_LIMIT), .CW(CW)) a(.clk, .rst_n, .clear, .kill, .cmd_valid, .cmd_gen,
        .emu_material, .emu_label, .trng_valid, .trng_sample, .ready(rdy_a), .trng_rdy(trdy_a), .done_q(done_a), .gen_q(gen_a),
        .seeded_q(seeded_a), .fault_q(fault_a), .illegal(ill_a), .out_q(out_a), .cmp(cmp_a));
    (* keep_hierarchy, dont_touch = "true" *)
    les_lane #(.EMULATION(EMULATION), .COLLECT_LIMIT(COLLECT_LIMIT), .CW(CW)) b(.clk, .rst_n, .clear, .kill, .cmd_valid, .cmd_gen,
        .emu_material, .emu_label, .trng_valid, .trng_sample, .ready(rdy_b), .trng_rdy(trdy_b), .done_q(done_b), .gen_q(gen_b),
        .seeded_q(seeded_b), .fault_q(fault_b), .illegal(ill_b), .out_q(out_b), .cmp(cmp_b));

    // E1 / E2 / E3
    (* keep = "true", dont_touch = "true" *) wire lanes_differ = cmp_a != cmp_b;
    wire gen_pub = done_a && gen_a;                 // a GEN word is due in this clock
    (* keep = "true", dont_touch = "true" *) wire zero_hit = gen_pub && out_a == '0;
    (* keep = "true", dont_touch = "true" *) wire rep_hit = gen_pub && fp_v && fold64(out_a) == fp;
    (* keep = "true", dont_touch = "true" *) wire alarm_now = lanes_differ || ill_a || ill_b || zero_hit || rep_hit;
    wire fq_ok = fq == FQ_OK;
    assign kill = alarm_now || !fq_ok;
    // E4: two separately built publication decisions.
    (* keep = "true", dont_touch = "true" *) wire pub_ok_1 = done_a && done_b && !alarm_now && fq_ok;
    (* keep = "true", dont_touch = "true" *) wire pub_ok_2 = done_b && done_a && (out_b == out_a) && !(lanes_differ || ill_b || ill_a) &&
        !(gen_pub && (out_b == '0 || (fp_v && fold64(out_b) == fp))) && fq == FQ_OK;
    assign done = pub_ok_1;
    assign out_word = pub_ok_2 && !clear ? out_a : '0;   // Z43: nothing is published while the flush is high
    // The token pair also checks the gated output itself: a GEN publication with an all-zero out_word (a glitch on
    // the output gate in the publication clock) gives an invalid pair.
    (* keep = "true", dont_touch = "true" *) wire word_nz = |out_word;
    assign done_token = pub_ok_2 && (!gen_a || word_nz) ? TOK : 8'h00;
    assign done_token_n = pub_ok_1 && (!gen_b || word_nz) ? ~TOK : 8'hFF;
    assign cmd_ready = rdy_a && rdy_b && !kill;
    assign trng_ready = trdy_a && trdy_b && !kill;
    assign seeded = seeded_a && seeded_b;
    assign fault = fault_a || fault_b || alarm_now || !fq_ok;

    always_ff @(posedge clk) begin
        if (!rst_n) begin fq <= FQ_OK; fp <= '0; fp_v <= 1'b0; end
        else begin
            if (alarm_now) fq <= 8'h00;
            if (clear || kill) begin fp <= '0; fp_v <= 1'b0; end
            else if (pub_ok_1 && pub_ok_2 && gen_a) begin fp <= fold64(out_a); fp_v <= 1'b1; end
        end
    end
`ifdef LKA_TEST
    wire residue = a.residue || b.residue;
`endif
endmodule

// One lane: the frozen controller with E2 state codes, a GEN flag (for E3) and the kill input (E5). With kill low
// its registers follow the frozen module's exactly (the frozen 3-bit state s is the code below).
module les_lane #(parameter bit EMULATION = 1, parameter int COLLECT_LIMIT = 65536, parameter int CW = 1) (
    input  logic clk, rst_n, clear, kill,
    input  logic cmd_valid, cmd_gen,
    input  logic [255:0] emu_material, emu_label,
    input  logic trng_valid, input logic [31:0] trng_sample,
    output logic ready, trng_rdy, done_q, gen_q, seeded_q, fault_q, illegal,
    output logic [255:0] out_q,
    output logic [CW-1:0] cmp
);
    localparam logic [255:0] L_SEED = {"LKA1 seed", 184'd0};
    localparam logic [255:0] L_OUT = {"LKA1 out", 192'd0};
    localparam logic [255:0] L_RATCHET = {"LKA1 ratchet", 160'd0};
    localparam logic [7:0] IDLE = 8'h1E, COLLECT = 8'h2D, SEEDING = 8'h33, GEN_OUT = 8'h4B, GEN_RATCHET = 8'h55, REPORT = 8'h66;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state;
    logic [255:0] k;
    logic [63:0] ctr;
    logic [511:0] raw;
    logic [4:0] samples;
    logic [31:0] last_sample;
    logic have_last;
    logic [$clog2(COLLECT_LIMIT+1)-1:0] stall;
    logic h_start, h_busy, h_done;
    logic [3:0] h_n, h_index;
    logic [255:0] h_word, h_mac;
    lka_hmac hm(.clk,.rst_n,.clear(clear || kill),.start(h_start),.key(k),.nwords(h_n),.word_index(h_index),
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
    assign illegal = !(state == IDLE || state == COLLECT || state == SEEDING || state == GEN_OUT || state == GEN_RATCHET || state == REPORT);
    assign ready = state == IDLE && !fault_q && !clear;
    assign trng_rdy = !EMULATION && state == COLLECT;
    assign cmp = {state, k, out_q, ctr, raw, samples, last_sample, have_last, stall, seeded_q, fault_q, h_n, h_start, done_q, gen_q};

    always_ff @(posedge clk) begin
        h_start <= 0;
        done_q <= 0;
        if (!rst_n) begin
            state <= IDLE; k <= '0; out_q <= '0; ctr <= 0; raw <= '0; samples <= 0; gen_q <= 0;
            last_sample <= 0; have_last <= 0; seeded_q <= 0; fault_q <= 0; h_n <= 0; stall <= 0;
        end else if (kill) begin
            // E5: the source is dead until reset; nothing that could seed or predict a draw is kept.
            state <= IDLE; k <= '0; out_q <= '0; ctr <= 0; raw <= '0; samples <= 0; gen_q <= 0;
            last_sample <= 0; have_last <= 0; fault_q <= 1; h_n <= 0; stall <= 0;
        end else if (clear) begin
            // Z43 abort: K, ctr, seeded and fault are kept (DRBG state; see above)
            state <= IDLE; out_q <= '0; raw <= '0; samples <= 0; last_sample <= 0; have_last <= 0; h_n <= 0; stall <= 0; gen_q <= 0;
        end else case (state)
            IDLE: if (cmd_valid && !fault_q) begin
                if (cmd_gen && !seeded_q) fault_q <= 1;
                else if (cmd_gen) begin h_n <= 4'd2; h_start <= 1; state <= GEN_OUT; gen_q <= 1; end
                else if (EMULATION) begin h_n <= 4'd3; h_start <= 1; state <= SEEDING; gen_q <= 0; end
                else begin samples <= 0; have_last <= 0; stall <= 0; state <= COLLECT; gen_q <= 0; end
            end
            COLLECT: if (!trng_valid) begin
                if (32'(stall) + 1 >= COLLECT_LIMIT) begin
                    fault_q <= 1; raw <= '0; last_sample <= 0; have_last <= 0; samples <= 0; stall <= 0; state <= IDLE;
                end else stall <= stall + 1'b1;
            end else begin
                stall <= 0;
                if (have_last && trng_sample == last_sample) begin fault_q <= 1; raw <= '0; last_sample <= 0; have_last <= 0; samples <= 0; state <= IDLE; end
                else begin
                    raw <= {raw[479:0], trng_sample}; last_sample <= trng_sample; have_last <= 1;
                    samples <= samples + 1'b1;
                    if (samples == 5'd15) begin h_n <= 4'd3; h_start <= 1; state <= SEEDING; end
                end
            end
            SEEDING: if (h_done) begin k <= h_mac; raw <= '0; last_sample <= 0; have_last <= 0; seeded_q <= 1; state <= REPORT; end
            GEN_OUT: if (h_done) begin out_q <= h_mac; h_n <= 4'd2; h_start <= 1; state <= GEN_RATCHET; end
            GEN_RATCHET: if (h_done) begin k <= h_mac; ctr <= ctr + 1'b1; state <= REPORT; end
            REPORT: begin done_q <= 1; state <= IDLE; end
            default: state <= IDLE;
        endcase
        if (state == IDLE && done_q) out_q <= '0;   // the output word is held for its done clock only
    end
`ifdef LKA_TEST
    wire residue = |raw || (|last_sample) || hm.residue || (|out_q && !done_q);
`endif
endmodule
