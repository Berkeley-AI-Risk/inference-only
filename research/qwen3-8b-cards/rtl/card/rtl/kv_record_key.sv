// On-die K/V record key (fpga153-onecfg gcmkv2, internal review; Wes 2026-11-30: "let's do the best design from an
// inference-only security standpoint"). The record key is no longer accepted from outside the die.
//
//   record key = KDF(entropy), made at every reset and at the entry of every revocation cause (CLEAR, permit
//   loss, fault). ON AN ASIC ONLY, with the TRNG and a backtracking-resistant DRBG, replacing the key on
//   revocation cryptographically erases every K/V record already off the die, so no external record key,
//   external generation or cross-boot generation floor is involved.
//   THE FPGA IMAGE (the emulation below) GIVES NO K/V SECRECY OR FRESHNESS AGAINST THE HOST: whoever writes the
//   emulation seed knows every record key, and after a host-driven reset the same key and generations recur
//   (release reviewer, internal review: boot 2 accepts boot 1's records). The bind
//   generation of rank_kv_history is an internal counter (nonce uniqueness within one key).
//
// kv_entropy_source is the single boundary for the entropy.
//   * Abort (DESIGN.md Z43; k3-lka1-z2, internal review): `abort` is the KDF's revocation entry. A request in progress at the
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
// episode (k3-lka1-z triage, internal review), and its key, derived after the episode's entry, has not been valid on any
// clock, so no record can have been sealed under it. `key_valid` is low from the cause until the new key
// is ready (about 32 clocks after the entry, or after reset release); the die's erase hold (4,097 clocks) is
// longer, so the bind offer never waits on it.
module kv_entropy_source (
    input  logic clk, rst_n,
    input  logic [255:0] emulation_seed,
    input  logic request, abort,
    output logic valid,
    output logic [255:0] entropy,
    output logic health_fail
);
`ifdef QWEN_KV_TRNG
    // k3 (release reviewer P3, internal review): fail at elaboration in every tool, not only in simulation. The undefined
    // module stops Verilator, sv2v/Yosys and Vivado alike; $error stops tools that evaluate elaboration tasks.
    if(1) begin: asic_trng_missing
        $error("kv_entropy_source: the ASIC TRNG with health tests and AES-CTR DRBG is not in this tree");
        qwen_kv_trng_with_health_tests_and_drbg_is_not_in_this_tree trng_missing();
    end
    assign valid=1'b0; assign entropy='0; assign health_fail=1'b1;
`else
    // FPGA/SIMULATION EMULATION ONLY. NOT A SOURCE OF ENTROPY.
    logic [63:0] count;
    always_ff @(posedge clk) begin
        if(!rst_n) begin count<='0; valid<=1'b0; entropy<='0; end
        else begin
            valid<=request && !abort;
            entropy<=request && !abort ? emulation_seed ^ {192'd0,count} : '0;
            if(request) count<=count+1'b1;
        end
    end
    assign health_fail=1'b0;
`endif
endmodule

module kv_record_kdf import qwen_aes256_math::*; #(parameter int RANK_BITS=3)(
    input  logic clk, rst_n,
    input  logic rotate,                 // level: a revocation cause (CLEAR, permit loss, fault) is present
    input  logic [RANK_BITS-1:0] rank,
    input  logic [255:0] emulation_seed,
    output logic key_valid,
    output logic [255:0] record_key,
    output logic entropy_fault
);
    typedef enum logic [2:0] {START,REQUEST,WAIT,ROUND,READY,FAILED} state_t;
    state_t state;
    logic armed;                         // rotate was high on the last clock (so this is not an entry)
    logic request, e_valid, health_fail;
    logic [255:0] e_word, aes_key;
    logic [127:0] state_q;
    logic [3:0] round;
    logic block;
    wire entry=rotate && !armed;
    kv_entropy_source source(.clk,.rst_n,.emulation_seed,.request,.abort(entry),.valid(e_valid),.entropy(e_word),.health_fail);
    wire [1919:0] rk=expand(aes_key);
    wire [127:0] round_key=rk[1919-128*round -: 128];
    wire [127:0] plain={32'h4b56524b,8'h01,8'(rank),7'd0,block,72'd0};
    wire [127:0] next=round==4'd14 ? substitute_shift(state_q)^round_key : mix(substitute_shift(state_q))^round_key;
    assign request=state==REQUEST;
    assign key_valid=state==READY && !rotate;
    assign entropy_fault=state==FAILED;
    always_ff @(posedge clk) begin
        if(!rst_n) begin
            state<=START; armed<=1'b1; aes_key<='0; state_q<='0; round<='0; block<=1'b0; record_key<='0;
        end else begin
            armed<=rotate;
            if(entry) begin
                // Revocation: the old key is overwritten now and a new one is derived from fresh entropy.
                state<=REQUEST; record_key<='0; aes_key<='0; state_q<='0; round<='0; block<=1'b0;
            end else case(state)
                START: state<=REQUEST;
                REQUEST: state<=WAIT;
                WAIT: if(e_valid) begin
                    if(health_fail) state<=FAILED;
                    else begin aes_key<=e_word; round<=4'd0; block<=1'b0; state<=ROUND; end
                end
                ROUND: begin
                    if(round==4'd0) begin state_q<=plain^round_key; round<=4'd1; end
                    else if(round!=4'd14) begin state_q<=next; round<=round+1'b1; end
                    else begin
                        if(!block) begin record_key[255:128]<=next; block<=1'b1; round<=4'd0; state_q<='0; end
                        else begin
                            record_key[127:0]<=next; state_q<='0; aes_key<='0; round<='0; block<=1'b0;
                            state<=READY;
                        end
                    end
                end
                // Zeroize (DESIGN.md Z42; k3-lka1-z, internal review): outside a derivation (READY, FAILED) the working registers are
                // held at zero on every clock, so they are zero whether or not an entry is seen (two causes with no
                // live edge between them are one revocation episode and keep the never-valid key).
                default: begin aes_key<='0; state_q<='0; round<='0; block<=1'b0; end
            endcase
        end
    end
endmodule
