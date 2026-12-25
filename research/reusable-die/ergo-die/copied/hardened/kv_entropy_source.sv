// kv_entropy_source: the single entropy boundary of the on-die K/V record key (kv_record_kdf in kv_record_key.sv).
//
// Behaviour:
//   * Abort: `abort` is the KDF's revocation entry. A request in progress at the
//     entry belongs to the episode being revoked; its pending output is dropped in that clock (valid and the word
//     go to zero) and is never consumed. The KDF then draws again for the new key: in this source the revocation
//     is the reason to draw, so the rest of the episode is not an abort. The request counter (DRBG state, not
//     session data) is kept and still advances, so no word is ever returned twice within one reset epoch. The ASIC
//     TRNG/DRBG that replaces the emulation must honour abort in the same way and bound its own collection.
//   * ASIC intent (`QWEN_KV_TRNG`): a TRNG with health tests feeding an AES-CTR DRBG that reuses the die's AES.
//     It is NOT in this tree; defining QWEN_KV_TRNG stops elaboration.
//   * simulation build (default): a DETERMINISTIC EMULATION, NOT ENTROPY. It returns
//     emulation_seed XOR {request count}, where emulation_seed is a host register. Whoever writes that register knows every record key. It exists so that test runs
//     stay deterministic.
//   * F8: valid_token is 8'hA5 with each fresh word and 0 otherwise, from its own flops; the KDF copies it
//     into e_ok and alarms on any other value.
//
// ---- FAULT HARDENING. Each rule closes a single-fault path
// to a repeated, zero, stale or early word accepted by the KDF:
//   V1 Two counters: count counts requests up and count_n holds its complement and counts down, each with its own
//      enable decode; count == ~count_n is checked on every clock. (Without it: one SEU on any count bit, or one glitch
//      on its enable, would make a later request return a word already returned: the same record key after a revocation.)
//   V2 Second copy of the word: chk is the expected word, computed from emulation_seed and count_n with its own
//      load decode, and compared in full with the delivered word. (Without it: the word register's load decode is the
//      only thing between `valid` and a zero word, i.e. KDF(0), a known key. A 64-bit fold
//      wouldn't be enough, because a wrong value with the same fold exists.)
//   V3 Token pair: valid_token_n is 8'h5A with a word and 8'hFF otherwise, from flops of its own and the
//      second decode; valid_token, valid_token_n and valid must agree on every clock.
//   V4 Continuous output test (in the style of NIST SP 800-90B 4.4): a delivered word that is zero, or whose
//      64-bit fold equals that of the previous delivered word, is an alarm.
//   V5 Alarm: any of V1-V4 raises health_fail in that clock and latches hf (8 bits; HF_OK while healthy, any
//      other value is a failure) until reset, so health_fail stays high from then on. The KDF refuses a word
//      delivered with health_fail (WAIT -> FAILED, entropy_fault), and every later request is answered with
//      health_fail, so the K/V path cannot be re-keyed until reset. From the edge after the alarm clock on, the
//      source delivers no word value or token: the word and chk are zeroed and the token pair is 00/FF. (The tokens
//      are computed with alarm_now as well as the latch, so a glitch on health_fail one clock after an alarm cannot
//      pass the zeroed word with a token.) The counters keep counting, so even a
//      spurious failure for one clock cannot rewind them. A request still answers valid, so the KDF sees the
//      failure instead of waiting, and a KDF that missed health_fail would load e_ok = 0, an F2 alarm.
// Fault-free behaviour: valid, valid_token and entropy do not depend on these checks; health_fail is 0
// except where V4 sees a zero word or a repeated fold, which in emulation needs emulation_seed[255:64] == 0 or a
// host change of emulation_seed between draws.
module kv_entropy_source (
    input  logic clk, rst_n,
    input  logic [255:0] emulation_seed,
    input  logic request, abort,
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) output logic valid,
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) output logic [7:0] valid_token,   // F8: 8'hA5 with each fresh word, else 0
    output logic [255:0] entropy,
    output logic health_fail,
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) output logic [7:0] valid_token_n  // V3: 8'h5A with each fresh word, else 8'hFF
);
`ifdef QWEN_KV_TRNG
    // fail at elaboration in every tool, not only in simulation. The undefined
    // module stops Verilator, sv2v/Yosys and Vivado alike; $error stops tools that evaluate elaboration tasks.
    if(1) begin: asic_trng_missing
        $error("kv_entropy_source: the ASIC TRNG with health tests and AES-CTR DRBG is not in this tree");
        qwen_kv_trng_with_health_tests_and_drbg_is_not_in_this_tree trng_missing();
    end
    assign valid=1'b0; assign valid_token='0; assign valid_token_n='1; assign entropy='0; assign health_fail=1'b1;
`else
    // FPGA/SIMULATION EMULATION ONLY. NOT A SOURCE OF ENTROPY.
    localparam logic [7:0] TOK=8'hA5, HF_OK=8'h96;
    function automatic logic [63:0] fold64(input logic [255:0] x);
        return x[63:0] ^ x[127:64] ^ x[191:128] ^ x[255:192];
    endfunction
    (* keep = "true", dont_touch = "true" *) logic [63:0] count;     // V1
    (* keep = "true", dont_touch = "true" *) logic [63:0] count_n;   // V1: ~count
    (* keep = "true", dont_touch = "true" *) logic [255:0] chk;      // V2: second copy of the word
    (* keep = "true", dont_touch = "true" *) logic [7:0] hf;         // V5
    logic [63:0] fp;                                                  // V4: fold of the last delivered word
    logic fp_v;
    (* keep = "true", dont_touch = "true" *) wire take_a=request && !abort;   // valid, valid_token, entropy
    (* keep = "true", dont_touch = "true" *) wire take_b=!abort && request;   // valid_token_n, chk
    (* keep = "true", dont_touch = "true" *) wire inc_a=request;
    (* keep = "true", dont_touch = "true" *) wire inc_b=request;
    (* keep = "true", dont_touch = "true" *) wire cnt_bad=count != ~count_n;
    (* keep = "true", dont_touch = "true" *) wire tok_bad=valid_token != (valid ? TOK : 8'h00) || valid_token_n != ~valid_token;
    (* keep = "true", dont_touch = "true" *) wire word_bad=valid && entropy != chk;
    (* keep = "true", dont_touch = "true" *) wire zero_hit=valid && entropy == '0;
    (* keep = "true", dont_touch = "true" *) wire rep_hit=valid && fp_v && fold64(entropy) == fp;
    (* keep = "true", dont_touch = "true" *) wire alarm_now=cnt_bad || tok_bad || word_bad || zero_hit || rep_hit;
    wire dead=hf != HF_OK;
    assign health_fail=alarm_now || dead;
    always_ff @(posedge clk) begin
        if(!rst_n) begin
            count<='0; count_n<='1; valid<=1'b0; valid_token<='0; valid_token_n<='1; entropy<='0; chk<='0;
            hf<=HF_OK; fp<='0; fp_v<=1'b0;
        end else begin
            valid<=take_a;
            valid_token<=take_a && !dead && !alarm_now ? TOK : 8'h00;   // F8 (V5: no token from the alarm clock on)
            valid_token_n<=take_b && !(dead || alarm_now) ? ~TOK : 8'hFF;
            if(alarm_now) hf<=8'h00;
            // The counters always advance on a request, also after a failure: a spurious `dead` (one glitch) must
            // not rewind them, or the next word would repeat an earlier one.
            if(inc_a) count<=count+1'b1;
            if(inc_b) count_n<=count_n-1'b1;
            if(alarm_now || dead) begin
                // V5: no word value after a failure.
                entropy<='0; chk<='0;
            end else begin
                entropy<=take_a ? emulation_seed ^ {192'd0,count} : '0;
                chk<=take_b ? emulation_seed ^ {192'd0,~count_n} : '0;
                if(valid) begin fp<=fold64(entropy); fp_v<=1'b1; end
            end
        end
    end
`endif
endmodule
