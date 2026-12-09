// Revision-2 Ergo MoE die top with its inference-only controls (revision 2).
//
//   ergo_controls    the hardened controls, unchanged modules of k3-lka1-z2s-fh (CONTROLS.md): operating
//                    permission and revocation, zeroize, AWIC root admission, weight-key gate, K/V record key,
//                    LKA1 and the die-link frames, token egress gate.
//   ergo_die         the streaming core with OPENER = 1: every lane opens its pages with the hardened
//                    AES-256-GCM opener under build-time MODEL and LAYOUT; token sequencer, consumer, lane MACs,
//                    K/V staging and the attention unit.
//   ergo_head_argmax this die's candidate for the token: the largest of its HEAD_ROWS head row sums (its eighth of
//                    the vocabulary, rows rank x HEAD_ROWS ...), lowest index on ties. The board's token is the
//                    largest of the eight dies' candidates: that reduction over the die link is NOT built (the
//                    all-gather sequencer is not in this revision; gx_* are ports). Until it is, the egress
//                    gate releases this die's candidate, with its sum on cand_sum for the reduction.
//
// Wiring, as CONTROLS.md section 5 says:
//   go            = board go && run_enable (live, no fault, no flush, admitted, keyed, linked)
//   wipe          = zeroize: lanes sweep their rings; sequencer, consumer, staging and attention are held in reset
//   lane keys     = lane_session_n, lane_key_valid, lane_key from the weight-key gate; key_ready of every lane back
//   page_base     = {link_rank, lane} << 22: the rank bound at LKA1, never a separate strap (C3, C14)
//   lane_fault    = each lane's fault -> revocation port_error; die_fault = attention out_error
//   erase_done_in = the AND of every lane's ring sweep, two lines
//   tok_in        = the head argmax; token_valid / token_out leave only through ergo_controls' gate
//   schedule      = the region table and layout constants come from a ROM (SCHED_FILE, a mask ROM in the ASIC),
//                   replayed into the sequencer's registers after reset and after every zeroize. No pin reaches
//                   cfg_we: the layout is build-time (revision 2 comment of 2026-12-05 16:41Z). sim/sched_rom.py makes
//                   the file from a token_shapes.py configuration.
//   tok_id        = the next step's token ids from the board; an id at or above VOCAB is not taken and faults
//                   the die (an embedding lookup may read only embedding rows)
//
// There is no write port to the weight regions: the only signals from this module to the memory are the lanes'
// read requests (req_valid, req_tag, req_addr). K/V records are written by the K/V record unit through its own
// port to the K/V region (ergo_kv_record.sv), not through a lane.
//
// NOT IN THIS MODULE (stated plainly; DESIGN.md has the list): the vector path between the lanes' row sums and
// the next region's activations (combine, norms, gates, router, Q/K preparation, quantiser: revision-1 units and
// ergo_qk_head, each tested on its own and in the function chain) is driven through the ports `act`, `attn_q`,
// `route_*` and `row_*`; the K/V record writer; the attention unit's SRAM sweep at zeroize (CONTROLS.md C9).
module ergo_head_argmax #(
    parameter int N_LANES  = 128,
    parameter int ACC_BITS = 40,
    parameter int ROWS     = 32768           // head rows on this die
)(
    input  logic clk, rst_n,
    input  logic row_valid, row_head, row_last,
    input  logic [15:0] row_index,
    input  logic [N_LANES*ACC_BITS-1:0] row_sums,
    output logic tok_valid,
    input  logic tok_ready,
    output logic [14:0] tok,
    output logic signed [ACC_BITS-1:0] tok_sum
);
    // The row sums of one region share their scale when the head is stored as native BF16 weights against one
    // activation scale (the 16-bit default), so the largest signed sum is the largest logit. A head stored as
    // int8 rows needs each sum multiplied by its row scale first (revision 1's combine unit); not built here.
    localparam int LV = $clog2(N_LANES);
    typedef struct packed { logic signed [ACC_BITS-1:0] v; logic [14:0] i; logic ok; } ent_t;
    ent_t t [0:LV][0:N_LANES-1];
    logic [LV:0] pv, pl;
    function automatic ent_t pick(input ent_t a, input ent_t b);
        if (!b.ok) return a;
        if (!a.ok) return b;
        return (b.v > a.v) ? b : a;                       // ties keep the lower index (a)
    endfunction
    always_comb for (int l = 0; l < N_LANES; l++) begin
        t[0][l].v = row_sums[ACC_BITS*l +: ACC_BITS];
        t[0][l].i = 15'(32'(row_index) * N_LANES + l);
        t[0][l].ok = (32'(row_index) * N_LANES + l) < ROWS;
    end
    for (genvar k = 1; k <= LV; k++) begin : lv
        for (genvar l = 0; l < (N_LANES >> k); l++) begin : n
            always_ff @(posedge clk) t[k][l] <= pick(t[k-1][2*l], t[k-1][2*l+1]);
        end
    end
    ent_t best;
    always_ff @(posedge clk) begin
        if (!rst_n) begin pv <= '0; pl <= '0; best <= '0; tok_valid <= 0; tok <= '0; tok_sum <= '0; end
        else begin
            pv <= {pv[LV-1:0], row_valid && row_head};
            pl <= {pl[LV-1:0], row_valid && row_head && row_last};
            if (pv[LV]) begin
                automatic ent_t nb = pick(best, t[LV][0]);
                if (pl[LV]) begin tok <= nb.i; tok_sum <= nb.v; tok_valid <= 1; best <= '0; end
                else best <= nb;
            end
            if (tok_valid && tok_ready) tok_valid <= 0;
        end
    end
endmodule

module ergo_die_top import qwen_card_shape::*; #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 34,
    parameter int VERIFY_LAT = 40,
    parameter int ACC_BITS   = 40,
    parameter int DW         = 13,
    parameter int AP         = 16,
    parameter int ACH        = 8,
    parameter int MAXCTX     = 32768,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    parameter bit VERIFY_BUFFER = 1,
    parameter int RXQ        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter int VOCAB      = 262144,          // Ergo's vocabulary; this die holds VOCAB / 8 head rows
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    parameter int LINK_EMULATION = -1,
    parameter int LINK_POSITION  = -1,
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter     DIGEST_FILE      = "root-block-digests.hex",
    parameter logic [255:0] MODEL_TAG = 256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f,
    parameter int LINK_MAX_WORDS   = 64,
    parameter     SCHED_FILE       = "sched.hex",   // {3'b0, field[4:0], role[3:0], data[31:0]} per line
    parameter int SCHED_WORDS      = 162
)(
    input  logic clk, rst_n,
    // board: permission, bring-up, token
    input  logic live, go,
    output logic run_enable, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    input  logic adm_data_valid, output logic adm_data_ready,
    input  logic [511:0] adm_data, input logic adm_data_last,
    output logic admitted, adm_busy, adm_error,
    input  logic adm_read_valid, output logic adm_read_ready, input logic [31:0] adm_read_index,
    output logic adm_root_valid, output logic [255:0] adm_root_data, output logic [31:0] adm_root_block,
    input  logic wkey_valid, output logic wkey_ready, input logic [255:0] wkey,
    output logic keyed,
    output logic token_valid, input logic token_ready, output logic [17:0] token_out,
    output logic signed [ACC_BITS-1:0] cand_sum,        // this die's candidate sum, for the board-level reduction (not built)
    input  logic [255:0] kv_emulation_seed,
    output logic kv_key_valid, output logic [255:0] kv_record_key,      // to the K/V record unit
    // die link
    input  logic link_bind_valid, output logic link_bind_ready, input logic [RANK_BITS-1:0] link_bind_rank,
    input  logic [255:0] link_emu_material,
    output logic linked, link_busy,
    output logic [RANK_BITS-1:0] link_rank,
    output logic [1:0] link_tx_valid, input logic [1:0] link_tx_ready, output logic [1:0][255:0] link_tx_data,
    input  logic [1:0] link_rx_valid, output logic [1:0] link_rx_ready, input logic [1:0][255:0] link_rx_data,
    input  logic gx_clear, gx_phase_start, gx_loading, gx_output_enable,
    input  logic [RANK_BITS-1:0] gx_phase,
    input  logic [15:0] gx_generation, gx_generation_high, gx_position,
    input  logic [31:0] gx_link_sequence,
    input  logic [7:0] gx_layer_id, gx_stage_id,
    input  logic [6:0] gx_half_words,
    input  logic [1:0] gx_local_valid, output logic [1:0] gx_local_ready, gx_filled,
    input  logic [1:0][255:0] gx_local_data,
    output logic [1:0] gx_phase_done, gx_fault,
    input  logic [RANK_BITS-1:0] gx_read_origin, input logic [5:0] gx_read_index,
    output logic [1:0][255:0] gx_result_data,
    output logic        sched_done,                 // the build-time schedule is loaded
    // the next step's token ids (prompt or the released token), one per user
    input  logic        tok_we,
    input  logic [31:0] tok_id,
    // HBM read ports: requests out, sealed beats in. No write port.
    output logic [N_LANES-1:0]        req_valid,
    output logic [N_LANES-1:0]        req_tag,
    output logic [N_LANES*32-1:0]     req_addr,
    input  logic [N_LANES-1:0]        rsp_valid,
    input  logic [N_LANES-1:0]        rsp_tag,
    input  logic [N_LANES*512-1:0]    rsp_data,
    // vector path seam (see the header): activations in, row sums out, routes and queries in
    output logic [31:0] act_desc,
    output logic [15:0] act_beat,
    input  logic [2047:0] act,
    input  logic [8*2048-1:0] attn_q,
    input  logic        route_we,
    input  logic [7:0]  route_expert, route_tok,
    input  logic        route_last,
    output logic        row_valid,
    output logic [N_LANES*ACC_BITS-1:0] row_sums,
    output logic [N_LANES*10-1:0] row_lsb8s,
    output logic [31:0] row_desc,
    output logic [15:0] row_index,
    output logic [3:0]  row_role,
    output logic        attn_done,
    output logic [8*2048-1:0] attn_out,
    // observation
    output logic        desc_done, run_done, starved,
    output logic [31:0] done_idx,
    output logic [N_LANES-1:0] lane_faults, open_faults, lane_fault_rx
);
    logic lane_session_n, lane_key_valid;
    logic [255:0] lane_key;
    logic [N_LANES-1:0] lane_key_ready;
    logic [1:0] erase_done;
    logic attn_err, row_last, tok_in_valid, tok_in_ready;
    logic [17:0] tok_in;
    logic [14:0] tok_local;
    assign tok_in = 18'(32'(link_rank) * (VOCAB / 8) + 32'(tok_local));

    // build-time schedule
    logic [43:0] sched [0:SCHED_WORDS-1];
    initial $readmemh(SCHED_FILE, sched);
    logic [$clog2(SCHED_WORDS+1)-1:0] sp;
    wire srst_n = rst_n && !zeroize;
    wire [43:0] sw = sched[sp[$clog2(SCHED_WORDS)-1:0]];
    wire cfg_we = srst_n && !sched_done;
    always_ff @(posedge clk) begin
        if (!srst_n) begin sp <= '0; sched_done <= 0; end
        else if (!sched_done) begin
            sp <= sp + 1'b1;
            if (32'(sp) == SCHED_WORDS - 1) sched_done <= 1;
        end
    end
    // token ids outside the vocabulary never reach the sequencer
    logic tok_bad;
    wire tok_ok = tok_id < 32'(VOCAB);
    always_ff @(posedge clk) begin
        if (!srst_n) tok_bad <= 0;                                 // cleared by zeroize: the revocation it caused stays latched in ergo_controls
        else if (tok_we && !tok_ok) tok_bad <= 1;
    end
    wire unused_sw = ^sw[43:41];

    ergo_controls #(.N_LANES(N_LANES), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS), .LINK_EMULATION(LINK_EMULATION),
                    .LINK_POSITION(LINK_POSITION), .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK),
                    .DIGEST_FILE(DIGEST_FILE), .MODEL_TAG(MODEL_TAG), .LINK_MAX_WORDS(LINK_MAX_WORDS)) ctl (
        .clk, .rst_n, .live, .die_fault(attn_err || tok_bad), .lane_fault(lane_faults), .erase_done_in(erase_done),
        .run_enable, .zeroize, .erased, .erased_b, .permit, .revoked, .die_error, .fault,
        .adm_data_valid, .adm_data_ready, .adm_data, .adm_data_last, .admitted, .adm_busy, .adm_error,
        .adm_read_valid, .adm_read_ready, .adm_read_index, .adm_root_valid, .adm_root_data, .adm_root_block,
        .wkey_valid, .wkey_ready, .wkey, .keyed, .lane_session_n, .lane_key_valid, .lane_key, .lane_key_ready,
        .tok_in_valid, .tok_in, .tok_in_ready, .token_valid, .token_ready, .token_out,
        .kv_emulation_seed, .kv_key_valid, .kv_record_key,
        .link_bind_valid, .link_bind_ready, .link_bind_rank, .link_emu_material, .linked, .link_busy, .link_rank,
        .link_tx_valid, .link_tx_ready, .link_tx_data, .link_rx_valid, .link_rx_ready, .link_rx_data,
        .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
        .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid, .gx_local_ready,
        .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index, .gx_result_data);

    /* verilator lint_off PINCONNECTEMPTY */
    ergo_die #(.N_LANES(N_LANES), .BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT),
               .ACC_BITS(ACC_BITS), .DW(DW), .AP(AP), .ACH(ACH), .MAXCTX(MAXCTX), .EXP_ROM_FILE(EXP_ROM_FILE),
               .OPENER(1'b1), .VERIFY_BUFFER(VERIFY_BUFFER), .RXQ(RXQ), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS),
               .MODEL(MODEL), .LAYOUT(LAYOUT)) die (
        .clk, .rst_n, .go(go && run_enable && sched_done),
        .lane_session_n, .lane_key_valid, .lane_key, .lane_key_ready,
        .link_rank(3'(link_rank)), .wipe(zeroize), .erase_done, .lane_faults, .open_faults,
        .cfg_we, .cfg_field(sw[40:36]), .cfg_role(sw[35:32]), .cfg_data(sw[31:0]),
        .route_we, .route_expert, .route_tok, .route_last, .tok_we(tok_we && tok_ok), .tok_id,
        .d_we(), .d_idx(), .d_base(), .d_beats(), .d_gap(), .d_dep(), .d_rows(), .d_row_beats(), .d_rep(), .d_layer(),
        .d_expert(), .d_user(), .d_token(), .d_scale_beats(), .d_kind(), .d_role(), .d_cmw(),
        .act_desc, .act_beat, .act, .attn_q, .req_valid, .req_tag, .req_addr, .rsp_valid, .rsp_tag, .rsp_data,
        .row_valid, .row_sums, .row_lsb8s, .row_desc, .row_index, .row_role, .row_last,
        .desc_done, .done_idx, .run_done, .phase(), .consuming(), .starved, .occupancy(), .fault(), .lane_fault_rx,
        .attn_phase(), .attn_done, .attn_out, .attn_err, .kv_wait());
    /* verilator lint_on PINCONNECTEMPTY */

    ergo_head_argmax #(.N_LANES(N_LANES), .ACC_BITS(ACC_BITS), .ROWS(VOCAB / 8)) head (
        .clk, .rst_n(rst_n && !zeroize), .row_valid, .row_head(row_role == 4'd13), .row_last, .row_index, .row_sums,
        .tok_valid(tok_in_valid), .tok_ready(tok_in_ready), .tok(tok_local), .tok_sum(cand_sum));
endmodule
