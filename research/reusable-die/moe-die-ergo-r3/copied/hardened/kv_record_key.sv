// On-die K/V record key (fpga153-onecfg gcmkv2, the design review; Wes 2026-11-30: "let's do the best design from an
// inference-only security standpoint"). The record key is no longer accepted from outside the die.
//
//   record key = KDF(entropy), made at every reset and at the entry of every revocation cause (CLEAR, permit
//   loss, fault). ON AN ASIC ONLY, with the TRNG and a backtracking-resistant DRBG, replacing the key on
//   revocation cryptographically erases every K/V record already off the die, so no external record key,
//   external generation or cross-boot generation floor is involved.
//   THE FPGA IMAGE (the emulation below) GIVES NO K/V SECRECY OR FRESHNESS AGAINST THE HOST: whoever writes the
//   emulation seed knows every record key, and after a host-driven reset the same key and generations recur
//   (the design team, the design review: boot 2 accepts boot 1's records). The bind
//   generation of rank_kv_history is an internal counter (nonce uniqueness within one key).
//
// kv_entropy_source is the single boundary for the entropy.
//   * Abort (DESIGN.md Z43; k3-lka1-z2, the design review): `abort` is the KDF's revocation entry. A request in progress at the
//     entry belongs to the episode being revoked; its pending output is dropped in that clock (valid and the word
//     go to zero) and is never consumed. The KDF then draws again for the new key: in this source the revocation
//     is the reason to draw, so the rest of the episode is not an abort. The request counter (DRBG state, not
//     session data) is kept and still advances, so no word is ever returned twice within one reset epoch. The ASIC
//     TRNG/DRBG that replaces the emulation must honour abort in the same way and bound its own collection.
//   * ASIC intent (`QWEN_KV_TRNG`): a TRNG with health tests feeding an AES-CTR DRBG that reuses the die's AES.
//     It is NOT in this tree; defining QWEN_KV_TRNG stops elaboration.
//   * FPGA / simulation build (default): a DETERMINISTIC EMULATION, NOT ENTROPY. It returns
//     emulation_seed XOR {request count}, where emulation_seed is a host register (card_rank pin
//     kv_entropy_seed_emulation). Whoever writes that register knows every record key. It exists so that the
//     split-FPGA images and their references stay deterministic; AWS F2 images may not allow ring oscillators.
//
// kv_record_kdf: KDF(E) = AES-256_E(B0) || AES-256_E(B1), Bi = {"KVRK", 8'h01, 8'(rank), 8'(i), 72'd0}: an iterative
// AES-256 (one round per clock, 2 x 14 rounds). The entropy word and the AES state are cleared when the key is
// published and held at zero until the next derivation (Z42), the key itself on the next revocation cause.
// A revocation episode is a run of clocks with `rotate` high; causes with no live clock between them are one
// episode (k3-lka1-z triage, the design review), and its key, derived after the episode's entry, has not been valid on any
// clock, so no record can have been sealed under it. `key_valid` is low from the cause until the new key
// is ready (about 32 clocks after the entry, or after reset release); the die's erase hold (4,097 clocks) is
// longer, so the bind offer never waits on it.
// (the design review: module kv_entropy_source removed here; it is in kv_entropy_source.sv)

// ---- FAULT HARDENING (the design review, 2026-12-01; findings of the design review). Changes from the frozen
// k3-lka1-z2s kv_record_kdf (sha256 9e53f2f6...), each closing a single-fault path to a known or stale key:
//   F1 State codes: 8-bit codewords of the extended Hamming (8,4,4) code, so every pair of states, and READY from
//      every other state, is at Hamming distance 4. Any other value is illegal: alarm (below) and FAILED.
//      (Frozen: START=0, REQUEST=1, WAIT=2 were each one bit from READY=4: one SEU published a zero key or KDF(0).)
//   F2 Derivation tokens (after the design team's H3, the design review): e_ok is written only where fresh entropy is
//      loaded, hi_ok only by the final round of block 0 when e_ok holds, key_ok only by the final round of block 1
//      when both hold. Each token is a weight-4 byte, distance >= 4 from 0 and from each other. The token vector
//      expected in each state is checked every clock; any other vector is an alarm.
//   F3 Key outputs: key_valid needs state READY, key_ok, no alarm and no rotate; record_key is zero unless the
//      state is READY with key_ok and no alarm. (Frozen: record_key also showed the upper half during block 1;
//      nothing consumed it there, because the only consumer samples the key on a bind, which needs key_valid.)
//   F4 Rotation entry, dual rail: armed and armed_n are separate flops; entry is decoded from each, and a
//      disagreement is an alarm. One SEU or one glitch can no longer skip the entry and keep the old key.
//   F5 Round counting, two ways: round counts up and round_dn counts down, with round+round_dn==14 checked every
//      clock, and the two branch decisions of a derivation are each made twice from different registers: the final
//      round (round==14 and round_dn==0) and the half being written (!block and hi_ok==0). Any disagreement is an
//      alarm in that clock, so a glitch or an SEU cannot cut a half short or write the same half twice.
//   F7 (after the double-fault proof) A second copy of every alarm check, built separately, is registered
//      (alarm_echo) and ORed into the alarm in the next clock: hiding an inconsistency now needs one glitch in each
//      of two clocks, or two nets. Fault-free it is always 0.
//   F8 (after the double-fault proof) Entropy freshness token: the source registers a weight-4 byte with every word
//      it loads (from the same request that loads the word) and the KDF copies that byte into e_ok, instead of
//      writing the constant E_OK. A forced e_valid then accepts a word the source did not load (zero) with e_ok=0,
//      which is an alarm in the next clock (F2). It closes the double fault "request glitch, then e_valid glitch"
//      (KDF of a zero word), and the single e_valid glitch while a slower TRNG has no word ready. Fault-free e_ok
//      gets the same value as before.
//   F6 Alarm: any illegal state code, token vector, rail pair or parity raises entropy_fault in that clock, sends
//      the state to FAILED and zeroes the working registers and the key; `alarm` latches it until reset (rst_n),
//      so the die's K/V path stays faulted (rank_authenticated_attention ORs entropy_fault into its fault).
// Fault-free behaviour (F1-F8): key_valid, entropy_fault and the key while key_valid are cycle-identical to the frozen
// module (formal equivalence: ../equiv/). Synthesis must keep armed/armed_n and the two entry decodes apart
// (dont_touch in an ASIC flow; (* keep *) here), and likewise the flops of valid_token (F8), which a
// synthesis tool would otherwise merge with `valid`.
module kv_record_kdf import qwen_aes256_math::*; #(parameter int RANK_BITS=3)(
    input  logic clk, rst_n,
    input  logic rotate,                 // level: a revocation cause (CLEAR, permit loss, fault) is present
    input  logic [RANK_BITS-1:0] rank,
    input  logic [255:0] emulation_seed,
    output logic key_valid,
    output logic [255:0] record_key,
    output logic entropy_fault
);
    localparam logic [7:0] START=8'h1e, REQUEST=8'h2d, WAIT=8'h33, ROUND=8'h4b, READY=8'h55, FAILED=8'h66;
    localparam logic [7:0] E_OK=8'hA5, HI_OK=8'h3C, KEY_OK=8'h5A;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state;   // distance-4 codes: no FSM re-encoding
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic armed;              // rotate was high on the last clock (so this is not an entry)
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic armed_n;            // complement rail of armed
    logic request, e_valid, health_fail; logic [7:0] e_token;
    logic [255:0] e_word, aes_key, key_q;
    logic [127:0] state_q;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [3:0] round;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [3:0] round_dn;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic block;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] e_ok, hi_ok, key_ok;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic alarm;
    (* keep *) wire entry=rotate && !armed;
    (* keep *) wire entry_b=rotate && armed_n;
    kv_entropy_source source(.clk,.rst_n,.emulation_seed,.request,.abort(entry),.valid(e_valid),.valid_token(e_token),.entropy(e_word),.health_fail);
    wire [1919:0] rk=expand(aes_key);
    wire [127:0] round_key=rk[1919-128*round -: 128];
    wire [127:0] plain={32'h4b56524b,8'h01,8'(rank),7'd0,block,72'd0};
    wire [127:0] next=round==4'd14 ? substitute_shift(state_q)^round_key : mix(substitute_shift(state_q))^round_key;
    wire state_legal=state==START || state==REQUEST || state==WAIT || state==ROUND || state==READY || state==FAILED;
    // The token vector each state allows (F2).
    wire tokens_legal=(
        (state==ROUND) ? (e_ok==E_OK && key_ok==8'h00 && hi_ok==(block ? HI_OK : 8'h00)) :
        (state==READY) ? (e_ok==8'h00 && hi_ok==8'h00 && key_ok==KEY_OK) :
                         (e_ok==8'h00 && hi_ok==8'h00 && key_ok==8'h00));
    (* keep *) wire tokens_legal_b=(                                        // F7: second copy
        (state==READY) ? (key_ok==KEY_OK && e_ok==8'h00 && hi_ok==8'h00) :
        (state==ROUND) ? (key_ok==8'h00 && e_ok==E_OK && hi_ok==(block ? HI_OK : 8'h00)) :
                         (key_ok==8'h00 && e_ok==8'h00 && hi_ok==8'h00));
    (* keep *) wire final_a=round==4'd14;
    (* keep *) wire final_b=round_dn==4'd0;
    (* keep *) wire sel_hi=!block;
    (* keep *) wire sel_hi_b=hi_ok==8'h00;
    (* keep *) wire alarm_terms=!state_legal || !tokens_legal || (armed==armed_n) || (entry!=entry_b) || (round+round_dn!=4'd14) ||
                   (final_a!=final_b) || (state==ROUND && sel_hi!=sel_hi_b);
    // F7: a second, separately built copy of the same checks, registered: whatever it saw in one clock is an alarm in
    // the next, so one glitch that hides the alarm in the clock of an inconsistency no longer lets the inconsistent
    // result through (the double-fault counterexample of ../formal/: round-counter SEU + alarm glitch).
    (* keep *) wire alarm_terms_b=!(state==START || state==REQUEST || state==WAIT || state==ROUND || state==READY || state==FAILED) ||
                   !tokens_legal_b || (armed==armed_n) || (entry!=entry_b) || (4'(round+round_dn)!=4'd14) ||
                   ((round==4'd14)!=(round_dn==4'd0)) || (state==ROUND && (!block)!=(hi_ok==8'h00));
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic alarm_echo;
    wire alarm_now=alarm_terms || alarm_echo;
    wire keyed=state==READY && key_ok==KEY_OK && !alarm && !alarm_now;
    always_ff @(posedge clk) alarm_echo<=rst_n && alarm_terms_b;           // F7
    assign request=state==REQUEST;
    assign key_valid=keyed && !rotate;
    assign record_key=keyed ? key_q : '0;
    assign entropy_fault=state==FAILED || alarm || alarm_now;
    always_ff @(posedge clk) begin
        if(!rst_n) begin
            state<=START; armed<=1'b1; armed_n<=1'b0; aes_key<='0; state_q<='0; round<='0; round_dn<=4'd14; block<=1'b0;
            key_q<='0; e_ok<='0; hi_ok<='0; key_ok<='0; alarm<=1'b0;
        end else begin
            armed<=rotate; armed_n<=!rotate;
            if(alarm_now || alarm) begin
                // F6: latched until reset. Nothing that holds key material survives.
                alarm<=1'b1; state<=FAILED; key_q<='0; aes_key<='0; state_q<='0; round<='0; round_dn<=4'd14; block<=1'b0;
                e_ok<='0; hi_ok<='0; key_ok<='0;
            end else if(entry) begin
                // Revocation: the old key is overwritten now and a new one is derived from fresh entropy.
                state<=REQUEST; key_q<='0; aes_key<='0; state_q<='0; round<='0; round_dn<=4'd14; block<=1'b0;
                e_ok<='0; hi_ok<='0; key_ok<='0;
            end else case(state)
                START: state<=REQUEST;
                REQUEST: state<=WAIT;
                WAIT: if(e_valid) begin
                    if(health_fail) state<=FAILED;
                    else begin aes_key<=e_word; round<=4'd0; round_dn<=4'd14; block<=1'b0; state<=ROUND; e_ok<=e_token; end   // F8: E_OK only from the source
                end
                ROUND: begin
                    if(round==4'd0) begin state_q<=plain^round_key; round<=4'd1; round_dn<=4'd13; end
                    else if(!final_a) begin state_q<=next; round<=round+1'b1; round_dn<=round_dn-1'b1; end
                    else begin
                        if(sel_hi) begin
                            key_q[255:128]<=next; block<=1'b1; round<=4'd0; round_dn<=4'd14; state_q<='0;
                            hi_ok<=e_ok==E_OK ? HI_OK : 8'h00;
                        end else begin
                            key_q[127:0]<=next; state_q<='0; aes_key<='0; round<='0; round_dn<=4'd14; block<=1'b0;
                            key_ok<=(e_ok==E_OK && hi_ok==HI_OK) ? KEY_OK : 8'h00; e_ok<='0; hi_ok<='0;
                            state<=READY;
                        end
                    end
                end
                // Zeroize (DESIGN.md Z42; k3-lka1-z, the design review): outside a derivation (READY, FAILED) the working registers are
                // held at zero on every clock, so they are zero whether or not an entry is seen (two causes with no
                // live edge between them are one revocation episode and keep the never-valid key).
                default: begin aes_key<='0; state_q<='0; round<='0; round_dn<=4'd14; block<=1'b0; end
            endcase
        end
    end
endmodule
