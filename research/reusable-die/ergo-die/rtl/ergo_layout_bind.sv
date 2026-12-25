// The schedule registers, the K/V window, the context limit and the protective build switches, bound to LAYOUT
// (layout version 3).
//
// LAYOUT is in the AAD of every weight page (ergo_page_open) and in the weight-key derivation (ergo_wkey_kdf).
// By itself it is a free constant: nothing would tie the die's schedule (which regions are read, in which order, with
// which pos0, users, token and context fields), its K/V write window [KV_LO, KV_HI), its context limit or its
// protective switches to it. Here LAYOUT must equal
//     chain(H, W_0, W_1, ..)        (f = SHA-256 compression from the standard IV, no padding: fixed shape)
//     H   = "ERGO-LAYOUT-v3\0" (15 B) || VERIFY_BUFFER (8 bits) || KV_LO || KV_HI || CTX_MAX || PAGE_BEATS || N_LANES || SCHED_WORDS
//           || {ROOT_CHECK, LAYOUT_BIND, EXPERT_HIDE, HASH_SHARE} (8 bits each) || ROOT_PAGES || ROOT_SPLIT (resolved:
//           ROOT_PAGES when -1) || ROOT_HI_BASE || HIDE_GAP || ROOTS_PER_BLOCK          (32 bits each, 64 B in all)
//     W_b = schedule words 8b .. 8b + 7, each as 64 bits {20'd0, 2'd0, field[4:0], role[4:0], data[31:0]}, the first
//           in bits [511:448]; words past the end are zero
// (sim/layout_id.py computes it). The switches are in H so that a die built with a check off, or with another
// table map, hash share or fetch pattern, or with the openers' quarantine arm (VERIFY_BUFFER = 0, which drops the
// G2 and G4 single-fault hardenings), needs another LAYOUT, so it derives another lane key and fails every
// tag (unless the image is resealed for it). LAYOUT_BIND is always 1 here (this module exists only then); a die
// built with LAYOUT_BIND = 0 is separated by the key derivation's build word instead (ergo_die_top, ergo_wkey_kdf).
//
// What is hashed is what the die LOADED: for word i the module reads field and role from the
// ROM (rom_word) and the data from the register that word loaded, through ergo_token_seq's read-back port (rb_*),
// so a fault or an edit on the load path or in the registers changes the hash. Two more bits of the hashed word,
// 0 in every honest word (sim/layout_id.py refuses a schedule whose data a register cannot hold): bit 43 is set
// when the ROM word's data (or its bits 43:42) differ from what its register holds, so a ROM bit that no register
// keeps is still caught; bit 42 when ergo_vec's copy of field 12, 20 or 22
// differs from the sequencer's, so a split load cannot pass either. The first pass starts when the
// schedule is loaded (`loaded`); ergo_die_dp holds `go` until it has passed. Then the module repeats the pass for
// as long as the die runs (about 1,726 clocks each at SCHED_WORDS = 159): a later mismatch makes `bad` (sticky until reset or zeroize,
// part of dp_fault) and drops `ok`. Not covered: a register that changes and changes back between two reads of it.
`default_nettype none
module ergo_layout_bind #(
    parameter int SCHED_WORDS = 159,
    parameter logic [31:0] KV_LO = 32'h1000_0000,
    parameter logic [31:0] KV_HI = 32'h1000_0000,
    parameter int CTX_MAX    = 131072,
    parameter int PAGE_BEATS = 68,
    parameter int N_LANES    = 128,
    parameter bit ROOT_CHECK      = 1,
    parameter int EXPERT_HIDE     = 0,
    parameter int HASH_SHARE      = 1,
    parameter int ROOT_PAGES      = 134705,
    parameter int ROOT_SPLIT      = -1,
    parameter int ROOT_HI_BASE    = 0,
    parameter int HIDE_GAP        = 12288,
    parameter int ROOTS_PER_BLOCK = 1024,
    parameter bit VERIFY_BUFFER   = 1,
    parameter logic [255:0] LAYOUT = '0
)(
    input  wire  clk, rst_n,
    input  wire  loaded,             // the schedule registers are loaded (ergo_die_dp's sched_done)
    output logic [$clog2(SCHED_WORDS)-1:0] rd_idx,
    input  wire  [43:0] rom_word,    // the ROM's word rd_idx (its field and role address the read-back)
    output logic [4:0]  rb_field, rb_role,
    input  wire  [31:0] rb_data,     // the sequencer's register {rb_field, rb_role}, zero-extended
    input  wire  [7:0]  vec_n_layers, vec_dense_layers,
    input  wire         vec_glob_all,    // ergo_vec's copies of fields 12, 20, 22
    output logic ok,                 // every pass so far: the loaded registers, the window, the limit and the switches hash to LAYOUT
    output logic bad                 // sticky until reset: a pass did not
);
    localparam int NB = (SCHED_WORDS + 7) / 8;
    localparam int IW = $clog2(8 * NB + 1);
    localparam int RSPLIT = ROOT_SPLIT < 0 ? ROOT_PAGES : ROOT_SPLIT;
    localparam logic [255:0] IV = 256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
    localparam logic [511:0] HDR = {120'h4552474f2d4c41594f55542d763300, 8'(VERIFY_BUFFER), KV_LO, KV_HI, 32'(CTX_MAX), 32'(PAGE_BEATS),
                                    32'(N_LANES), 32'(SCHED_WORDS), 8'(ROOT_CHECK), 8'd1, 8'(EXPERT_HIDE), 8'(HASH_SHARE),
                                    32'(ROOT_PAGES), 32'(RSPLIT), 32'(ROOT_HI_BASE), 32'(HIDE_GAP), 32'(ROOTS_PER_BLOCK)};
    typedef enum logic [2:0] {L_HDR, L_WAIT, L_FILL, L_START, L_END} st_t;
    st_t st;
    logic [IW-1:0] wi;               // schedule words taken (words past the end are zero)
    logic [511:0]  blk;
    logic [255:0]  h;
    logic          start, s_busy, s_done, hdr_done;
    logic [255:0]  s_out;
    assign rd_idx = $clog2(SCHED_WORDS)'(wi);
    assign rb_field = rom_word[41:37];
    assign rb_role  = rom_word[36:32];
    wire vec_split = (rb_field == 5'd12 && rb_data != 32'(vec_n_layers)) ||
                     (rb_field == 5'd20 && rb_data != 32'(vec_dense_layers)) ||
                     (rb_field == 5'd22 && rb_data != 32'(vec_glob_all));
    wire rom_split = rom_word[31:0] != rb_data || rom_word[43:42] != 2'd0;
    wire [43:0] rd_word = {rom_split, vec_split, rb_field, rb_role, rb_data};
    wire [63:0] word = int'(wi) < SCHED_WORDS ? {20'd0, rd_word} : 64'd0;
    lka_sha256 sha (.clk, .rst_n, .clear(1'b0), .start, .h_in(hdr_done ? h : IV), .block(hdr_done ? blk : HDR),
                    .busy(s_busy), .done(s_done), .h_out(s_out));
    assign start = ((st == L_HDR && loaded) || st == L_START) && !s_busy;
    always_ff @(posedge clk)
        if (!rst_n) begin st <= L_HDR; wi <= '0; blk <= '0; h <= '0; ok <= 1'b0; bad <= 1'b0; hdr_done <= 1'b0; end
        else case (st)
            L_HDR:   if (loaded && !s_busy) st <= L_WAIT;
            L_WAIT:  if (s_done) begin
                         h <= s_out; hdr_done <= 1'b1;
                         if (hdr_done && int'(wi) == 8 * NB) begin
                             st <= L_END;
                             if (s_out == LAYOUT && !bad) ok <= 1'b1; else begin ok <= 1'b0; bad <= 1'b1; end
                         end else st <= L_FILL;
                     end
            L_FILL:  begin
                         blk <= {blk[447:0], word}; wi <= wi + 1'b1;
                         if (wi[2:0] == 3'd7) st <= L_START;
                     end
            L_START: if (!s_busy) st <= L_WAIT;
            default: begin st <= L_HDR; wi <= '0; hdr_done <= 1'b0; end     // L_END: the next pass
        endcase
endmodule
`default_nettype wire
