// ergo_wkey_kdf.sv: the per-image weight-key derivation of the Ergo die.
//
// Two modules, instantiated by ergo_controls :
//
//   ergo_admit_digest   admit_digest = SHA-256 over this die's admitted root-digest table (below), computed on the
//                       die after admission through the admission's own SHA-256 pipeline (qwen_sha256_pipeline,
//                       shared by tag; only public data enters it).
//   ergo_wkey_kdf_gate  the weight-key gate (list of its rules below):
//                       lane_key = KDF(wkey_master; MODEL, LAYOUT, admit_digest, wkey_salt), NIST SP 800-108r1 counter mode,
//                       PRF HMAC-SHA256 (lka_hmac, the hardened module, own iterative SHA core), one 256-bit block.
//
// KDF input (one PRF call, i = 1, L = 256), 192 bytes (six 256-bit HMAC words) in the order HMAC reads them:
//   [i]_4 = 00000001 || Label = "ERGO-WKEY-v2" (12 B) || 0x00 ||
//   Context = 0^15 || MODEL (32 B) || LAYOUT (32 B) || admit_digest (32 B) || wkey_salt (32 B) || BUILD (4 B) || 0^24 ||
//   [L]_4 = 00000100
// BUILD: the die build's weakening word, a constant of the build
// (ergo_die_top: bit 0 = ROOT_CHECK off, bit 1 = LAYOUT_BIND off). It is 0 on the protective build. A die built with a check off derives another key whatever LAYOUT it
// is given, and fails every tag of an image sealed for the protective build. (LAYOUT itself names the switches only
// while LAYOUT_BIND = 1: ergo_layout_bind.sv.)
// WHAT SEPARATES KEYS: MODEL, LAYOUT and admit_digest are fixed when the die is built, so they
// separate die builds only. The per-IMAGE term is wkey_salt: a 256-bit value the host offers with the master key
// (same handshake), drawn fresh at random by the sealer for every sealing and recorded with the sealed image
// (sim/seal_image.py keeps a ledger and refuses to reuse a salt under the same master for another image). It needs no
// authentication: a wrong salt gives another key, every page fails its GCM tag and the die faults (fail closed). A
// zero salt is refused like a zero master key. The die can't tell whether the sealer reused a salt.
// This is SP 800-108r1 section 4.1 with r = 32 and a 32-bit [L]; OpenSSL 3's KBKDF (mac HMAC, digest SHA256,
// salt = Label, info = Context, defaults use-l = use-separator = 1) gives the same bytes (sim/wkey_kdf.py kat).
//
// admit_digest message (SHA-256, standard padding), B = ROOT_BLOCKS:
//   "ERGO-ADMIT-v1" || 0^3 (16 B) || MODEL_TAG (32 B) || [ROOT_PAGES]_4 || [ROOTS_PER_BLOCK]_4 || [B]_4 || 0^4
//   || D_0 || D_1 || ... || D_{B-1}          (D_k = the 256-bit digest-ROM entry k that block k was verified against)
//
// Rules of the gate (each keeps or strengthens a property of qwen_rank_weight_key_gate,
// the gate of the project's smaller chips, not in this release):
//   G1 Gate state is cleared asynchronously by session_n, as in qwen_rank_weight_key_gate (session_n is
//      rst_n && !port_session_end in ergo_controls); the HMAC is cleared synchronously by !session_n or S_FAIL.
//   G2 provision_ready also needs all_banks_ready, as the hardened gate's: the master key is taken only when every
//      opener can take the derived key.
//   G3 wkey_master is copied for one clock only: lka_hmac copies it on start (its key_q, zeroed at done) and the
//      gate's copy is zeroed in the next clock.
//   G4 lane_key is the derived key only in the clock of lane_key_valid (zero otherwise), as the hardened gate's
//      `lane_key = lane_key_valid ? wkey : 0`; the derived copy is zeroed in that clock.
//   G5 `keyed` (to run_enable and the board) is high only once the derived key has been delivered (state S_DONE
//      with the derivation token), not from the take of the master key; the take itself (keyed_q, four flops,
//      K1) closes the gate for the rest of the session.
//   G6 lane_key_valid needs the erase lines and admission in that clock (er_ok).
//   G7 an erase line or admission falling after the take and before delivery (a flush) aborts: master,
//      salt and derived copies are zeroed, the HMAC is cleared, nothing is delivered (state S_ABORT, not a fault;
//      the gate stays closed until the session ends, as after a take).
//   G8 the per-image salt wkey_salt is taken with the master key and is the HMAC's fifth word.
// Also: Hamming-coded states, derivation token, saw_idle (2 flops, fresh-valid rule),
// keyed_q (4 flops), erased_q / erased_b_q (K3, K4), zero master key and zero MAC refused (S_FAIL), fault output.
module ergo_admit_digest #(
    parameter int ROOT_PAGES      = 134705,
    parameter int ROOTS_PER_BLOCK = 1024,
    parameter int ROOT_BLOCKS     = 132,
    parameter logic [255:0] MODEL_TAG = '0,
    parameter logic [15:0] TAG    = 16'hFFFF        // the pipeline tag of this module's requests (verifier: 0..PAIRS+1)
)(
    input  logic clk, rst_n, clear,                 // clear: ergo_controls' flush (as the admission's)
    input  logic start,                             // admission done (every block verified)
    output logic active,                            // owns the ROM index and the pipeline's request port
    output logic [31:0] rom_index,
    input  logic [255:0] rom_digest,                // awic_root_digest_rom: the entry at last clock's rom_index
    output logic req_valid, input logic req_ready,
    output logic [511:0] req_block, output logic [255:0] req_init,
    input  logic rsp_valid, input logic [255:0] rsp_digest, input logic [15:0] rsp_tag,
    output logic digest_valid, output logic [255:0] digest,
    output logic fault
);
    localparam logic [255:0] IV = 256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
    localparam logic [63:0] BITS = 64'd512 + 64'(ROOT_BLOCKS) * 64'd256;
    localparam logic [511:0] HDR = {128'h4552474f2d41444d49542d7631000000, MODEL_TAG, 32'(ROOT_PAGES),
                                    32'(ROOTS_PER_BLOCK), 32'(ROOT_BLOCKS), 32'd0};
    typedef enum logic [3:0] {F_IDLE, F_HDR, F_WAIT, F_LO, F_HI, F_REQ, F_PAD, F_DONE, F_FAIL} fs_t;
    fs_t st;
    logic [31:0] idx;                    // next digest-table entry to read (2k)
    logic [255:0] chain, lo;
    logic last_sent;                     // the request in flight carries the padding (or the odd last entry with it)
    wire mine = rsp_valid && rsp_tag == TAG;
    assign active = st != F_IDLE && st != F_DONE && st != F_FAIL;
    // in F_REQ the ROM keeps showing entry 2k+1 (= idx - 1) while the request waits for req_ready
    assign rom_index = st == F_REQ ? idx - 32'd1 : idx;
    assign req_valid = st == F_HDR || st == F_REQ || st == F_PAD;
    assign req_init = st == F_HDR ? IV : chain;
    always_comb begin
        if (st == F_HDR) req_block = HDR;
        else if (st == F_PAD) req_block = {8'h80, 440'd0, BITS};
        else if (idx == 32'(ROOT_BLOCKS) + 32'd1) req_block = {lo, 8'h80, 184'd0, BITS};   // B odd: D_{B-1} || padding
        else req_block = {lo, rom_digest};
    end
    assign digest_valid = st == F_DONE;
    assign digest = st == F_DONE ? chain : '0;
    assign fault = st == F_FAIL;
    always_ff @(posedge clk) begin
        if (!rst_n || clear) begin st <= F_IDLE; idx <= 0; chain <= '0; lo <= '0; last_sent <= 0; end
        else begin
            if (mine && st != F_WAIT) st <= F_FAIL;                 // a response this module did not ask for
            else case (st)
                F_IDLE: if (start) begin idx <= 0; last_sent <= 0; st <= F_HDR; end
                F_HDR:  if (req_ready) st <= F_WAIT;
                F_WAIT: if (mine) begin
                    chain <= rsp_digest;
                    if (last_sent) st <= F_DONE;
                    else if (idx < 32'(ROOT_BLOCKS)) st <= F_LO;    // one or two entries left
                    else st <= F_PAD;
                end
                F_LO:   begin idx <= idx + 32'd1; st <= F_HI; end   // the ROM shows entry idx in F_HI
                F_HI:   begin lo <= rom_digest; idx <= idx + 32'd1; st <= F_REQ; end
                F_REQ:  if (req_ready) begin
                    if (idx > 32'(ROOT_BLOCKS) + 32'd1) st <= F_FAIL;   // cannot happen: idx = 2k + 2 <= B + 1
                    else begin
                        if (idx == 32'(ROOT_BLOCKS) + 32'd1) last_sent <= 1;
                        st <= F_WAIT;
                    end
                end
                F_PAD:  if (req_ready) begin last_sent <= 1; st <= F_WAIT; end
                F_DONE: ;
                default: st <= F_FAIL;
            endcase
        end
    end
    // F_LO / F_HI read entries 2k and 2k + 1 (idx advanced twice); in F_REQ idx = 2k + 2. If B is odd, the last
    // request has idx = B + 1: its block is D_{B-1} with the padding, so last_sent is set.
endmodule

module ergo_wkey_kdf_gate (
    input  logic         clk,
    input  logic         rst_n,
    input  logic         session_n,
    input  logic         erased,
    input  logic         erased_b,
    input  logic         admitted,          // admission done and admit_digest valid
    input  logic [255:0] model_id,
    input  logic [255:0] layout_id,
    input  logic [255:0] admit_digest,
    input  logic [31:0]  build_word,        // the build's weakening word (0 = the protective build)
    input  logic         all_banks_ready,
    input  logic         provision_valid,
    output logic         provision_ready,
    input  logic [255:0] wkey_master,
    input  logic [255:0] wkey_salt,         // per-image salt, offered with wkey_master (G8)
    output logic         lane_key_valid,
    output logic [255:0] lane_key,
    output logic         keyed,
    output logic         fault
);
    // Extended Hamming [8,4,4] states
    localparam logic [7:0] S_WAIT = 8'h00, S_KDF = 8'h1E, S_SEND = 8'h2D, S_DONE = 8'h33, S_FAIL = 8'h4B, S_ABORT = 8'h55;
    localparam logic [7:0] TOK_DERIVED = 8'hA5;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state;
    (* keep = "true", dont_touch = "true" *) logic [1:0] saw_idle;
    (* keep = "true", dont_touch = "true" *) logic [3:0] keyed_q;
    (* keep = "true", dont_touch = "true" *) logic [7:0] dtok;
    (* keep = "true", dont_touch = "true" *) logic erased_q, erased_b_q;
    logic [255:0] master_q, salt_q, derived_q;
    logic hm_start, hm_busy, hm_done;
    logic [3:0] hm_idx;
    logic [255:0] hm_word, hm_mac;

    always_comb
        case (hm_idx)
            4'd0: hm_word = {32'd1, 96'h4552474f2d574b45592d7632, 8'h00, 120'd0};   // [1]_4 || "ERGO-WKEY-v2" || 00 || 0^15
            4'd1: hm_word = model_id;
            4'd2: hm_word = layout_id;
            4'd3: hm_word = admit_digest;
            4'd4: hm_word = salt_q;
            default: hm_word = {build_word, 192'd0, 32'd256};                     // BUILD_4 || 0^24 || [L]_4
        endcase

    lka_hmac kdf_hmac(.clk, .rst_n, .clear(!session_n || state == S_FAIL || state == S_ABORT),
        .start(hm_start), .key(master_q), .nwords(4'd6), .word_index(hm_idx), .word(hm_word),
        .busy(hm_busy), .done(hm_done), .mac(hm_mac));

    wire er_ok = erased && erased_q && erased_b && erased_b_q && admitted;
    wire state_ok = state == S_WAIT || state == S_KDF || state == S_SEND || state == S_DONE || state == S_FAIL || state == S_ABORT;
    wire tok_bad = ((state == S_SEND || state == S_DONE) != (dtok == TOK_DERIVED)) || (dtok != 8'h00 && dtok != TOK_DERIVED);
    assign fault = session_n && (!state_ok || state == S_FAIL || tok_bad);
    assign keyed = (|keyed_q) && state == S_DONE && dtok == TOK_DERIVED;                       // G5
    assign provision_ready = session_n && !fault && state == S_WAIT && er_ok && (&saw_idle) && !(|keyed_q) && all_banks_ready;  // G2
    assign lane_key_valid = session_n && !fault && er_ok && state == S_SEND && dtok == TOK_DERIVED && all_banks_ready;
    assign lane_key = lane_key_valid ? derived_q : '0;                                          // G4

    always_ff @(posedge clk or negedge session_n) begin                                         // G1
        if (!session_n) begin
            state <= S_WAIT; saw_idle <= 2'b00; keyed_q <= 4'h0; dtok <= 8'h00; erased_q <= 1'b0; erased_b_q <= 1'b0;
            master_q <= '0; salt_q <= '0; derived_q <= '0; hm_start <= 1'b0;
        end else begin
            hm_start <= 1'b0;
            if (fault) begin
                state <= S_FAIL; dtok <= 8'h00; master_q <= '0; salt_q <= '0; derived_q <= '0;
            end else begin
                erased_q <= erased && admitted;
                erased_b_q <= erased_b && admitted;
                if (!erased || !erased_b || !admitted) saw_idle <= 2'b00;
                else if (!provision_valid) saw_idle <= 2'b11;
                case (state)
                    S_WAIT: if (provision_valid && provision_ready) begin
                        keyed_q <= 4'hf;                       // K1: the take closes the gate for the session
                        if (wkey_master == '0 || wkey_salt == '0) state <= S_FAIL;
                        else begin master_q <= wkey_master; salt_q <= wkey_salt; hm_start <= 1'b1; state <= S_KDF; end
                    end
                    S_KDF: begin
                        master_q <= '0;                        // G3: lka_hmac took its copy on start (this clock)
                        if (!er_ok) begin                      // G7: flush before delivery
                            salt_q <= '0; state <= S_ABORT;
                        end else if (hm_done) begin
                            salt_q <= '0;
                            if (hm_mac == '0) state <= S_FAIL;
                            else begin derived_q <= hm_mac; dtok <= TOK_DERIVED; state <= S_SEND; end
                        end
                    end
                    S_SEND: if (!er_ok) begin                  // G7: flush before delivery
                        derived_q <= '0; dtok <= 8'h00; state <= S_ABORT;
                    end else if (lane_key_valid) begin         // every opener takes lane_key in this clock
                        derived_q <= '0;
                        state <= S_DONE;
                    end
                    S_ABORT: ;
                    S_DONE: ;
                    default: state <= S_FAIL;
                endcase
            end
        end
    end
    /* verilator lint_off UNUSEDSIGNAL */
    wire unused = hm_busy ^ rst_n;
    /* verilator lint_on UNUSEDSIGNAL */
endmodule
