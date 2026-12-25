// The gated lane (a patched copy of copied/hardened/gather_lane.sv, made by sim/patch_gather_lane.py; do not edit)
`define ERGO_GATED_LANE 1
// One direction of one rank's two-way authenticated and encrypted all-gather.
// Private scratch stores one half-shard from each origin in global rank order.
// All data beats are complete 32-byte words.
// Each frame is AES-256-GCM sealed by qwen_peer_gcm_frame: the header flit carries the 128-bit
// descriptor (associated data) and the 128-bit GCM tag; the body flits carry ciphertext only, read
// from the seal's buffer. The receiver releases a word into scratch only after the tag verifies.
// Keys: one traffic key per directed link and session, derived on enable from that direction's
// link master by a one-word seal under a KDF nonce (sender, receiver, tape, 32-bit generation).
// The masters come from the die's ergo_link_pqc (fresh at every handshake); tx_master
// is K(this die -> dest), rx_master is K(prev -> this die). A master never seals traffic.
// Both derived keys are zeroized with the lane (CLEAR, reset, fault, end of exchange). Frame nonce (implicit, never on the wire):
//   {job sequence[31:0], tape+position[15:0], layer, stage, phase, origin, byte offset[15:0]}.
// The receiver builds the nonce and the expected descriptor from its own schedule, so a replayed,
// reordered or stale frame fails before any payload word is released.
//
// Fault hardening:
//   H-G1 the tx, rx and key-derivation FSMs use extended Hamming [8,4,4] codewords (pairwise
//        distance >= 4); any other code is a fault. R_HEADER -> R_DONE (zero words) and
//        K_TX_WAIT -> K_READY (zero traffic keys) are more than one flip away.
//   H-G2 a received word is copied only in R_COPY, only while a separately latched copy token
//        (written in R_WAIT when the opener accepted) is held, and only while the opener still
//        accepts. R_COPY without both is a fault and writes nothing, so no zero word is written.
//   H-G3 the receive half completes only if the number of words copied in this phase equals
//        half_words: R_DONE with any other count is a fault, and phase_done needs the count.
//        output_enable before the phase is complete is a fault (result_data is then zero and the
//        die's exchange, which samples `fault` in the same clock, delivers nothing).
//   H-G4 `keyed` needs K_READY, a key token (one nibble per derived key, written in the clock the
//        key is captured: tx nibble = ~rx nibble, rx nibble = tx nibble, so F/F in a fault-free run) and both traffic keys non-zero; a session-key derivation from a zero
//        master is a fault. K_READY without all of these is a fault.
//   The combinational part of `fault` (hard) is a function of registers and the masters only.
module gather_lane import qwen_card_shape::*; #(
    parameter int RANK = 0,
    parameter int REVERSE = 0,
    parameter int MAX_WORDS = 48,
    parameter bit SESSION_KEYS=0, BOUND_RANK=0,
    parameter logic [255:0] KEY = 256'd0
) (
    input logic [RANK_BITS-1:0] bound_rank,
    input logic [255:0] tx_master,rx_master,input logic [15:0] generation_high,
    input logic clk, rst_n, clear, phase_start, loading, output_enable,
    input logic [RANK_BITS-1:0] phase,
    input logic [15:0] generation, position,
    input logic [31:0] link_sequence,
    input logic [7:0] layer_id, stage_id,
    input logic [6:0] half_words,
    input logic local_valid,
    output logic local_ready,
    input logic [255:0] local_data,
    output logic [6:0] loaded,
    output logic tx_valid,
    input logic tx_ready,
    output logic [255:0] tx_data,
    input logic rx_valid,
    output logic rx_ready,
    input logic [255:0] rx_data,
    output logic phase_done, fault,
    input logic [RANK_BITS-1:0] read_origin,
    input logic [5:0] read_index,
    output logic [255:0] result_data
);
    // Neighbor and origin arithmetic wraps at the ring size: RANK_BITS-wide and CARD_RANKS a power of two.
    wire [RANK_BITS-1:0] my_rank = BOUND_RANK ? bound_rank : RANK_BITS'(RANK);
    wire [RANK_BITS-1:0] dest = REVERSE != 0 ? my_rank-RANK_BITS'(1) : my_rank+RANK_BITS'(1);
    wire [RANK_BITS-1:0] prev = REVERSE != 0 ? my_rank+RANK_BITS'(1) : my_rank-RANK_BITS'(1);
    if (MAX_WORDS < 1 || MAX_WORDS > 64 || RANK < 0 || RANK > CARD_RANKS-1 || REVERSE < 0 || REVERSE > 1)
        initial $fatal(1, "invalid ring lane parameters");

    // H-G1: extended Hamming [8,4,4] codewords.
    typedef enum logic [7:0] {T_IDLE=8'h00,T_START=8'h1E,T_FILL=8'h2D,T_WAIT=8'h33,T_HEADER=8'h4B,T_BODY=8'h55,T_DONE=8'h66} tx_state_t;
    typedef enum logic [7:0] {R_IDLE=8'h00,R_HEADER=8'h1E,R_BODY=8'h2D,R_WAIT=8'h33,R_COPY=8'h4B,R_DONE=8'h55} rx_state_t;
    localparam logic [7:0] COPY_TOKEN=8'hA5, KEY_TOKEN=8'hFF;
    (* keep = "true", dont_touch = "true" *) logic [7:0] copy_tok;   // H-G2
    (* keep = "true", dont_touch = "true" *) logic [6:0] copied;     // H-G3: words copied into scratch in this phase
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) tx_state_t tx;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) rx_state_t rx;
    logic [255:0] scratch [0:CARD_RANKS*MAX_WORDS-1];
    logic tx_failed, rx_failed;
    logic [6:0] tx_base, rx_base, tx_word, rx_word;
    logic [RANK_BITS-1:0] send_origin, receive_origin;
    logic [6:0] tx_count, rx_count;
    wire enabled = rst_n && !clear;
    // Zeroize: scratch holds every origin's plaintext activations.
    // One zero-write pass through the scratch write port while the lane is cleared. Functional
    // writes need the lane live, so the two never coincide. The lane is cleared after every
    // exchange, so the sweep also removes each exchange's activations once it is retired.
    // The sweep also runs while the lane is
    // faulted (live is low), so a sticky lane fault erases scratch without waiting for the CLEAR.
    // The reopen needs no tracker here: the die holds its flush (and so this lane's clear) for
    // ZEROIZE_CLOCKS (4096) clocks, more than the 384-word sweep, and result_data, local loading
    // and the key-derivation start all need live.
    logic sweep_write;
    logic [$clog2(CARD_RANKS*MAX_WORDS)-1:0] sweep_address;
    qwen_zeroize_sweep #(.DEPTH(CARD_RANKS*MAX_WORDS)) scratch_sweep(.clk,.wipe(!enabled || fault),.sweep_write,.sweep_address);
    always_comb begin
        send_origin = (REVERSE != 0) ? my_rank+phase : my_rank-phase;
        receive_origin = (REVERSE != 0) ? prev+phase : prev-phase;
        tx_count = half_words-tx_base > 32 ? 7'd32 : half_words-tx_base;
        rx_count = half_words-rx_base > 32 ? 7'd32 : half_words-rx_base;
    end

    function automatic [127:0] descriptor(input logic [RANK_BITS-1:0] sender, receiver, origin,
                                          input logic [6:0] base, count);
        logic [15:0] byte_offset;
        logic [31:0] size;
        byte_offset = 16'(base)*16'd32;
        size = 32'(count)*32'd32;
        descriptor={generation[7:0],generation[15:8],position[7:0],position[15:8],
                layer_id,stage_id,8'(phase),8'(sender),8'(receiver),8'(origin),
                byte_offset[7:0],byte_offset[15:8],size[7:0],size[15:8],(SESSION_KEYS ? generation_high[7:0] : 8'd0),(SESSION_KEYS ? generation_high[15:8] : 8'd0)};
    endfunction

    wire [127:0] outgoing = descriptor(my_rank,dest,send_origin,tx_base,tx_count);
    wire [127:0] expected = descriptor(prev,my_rank,receive_origin,rx_base,rx_count);
    wire [255:0] send_word = scratch[int'(send_origin)*MAX_WORDS+int'(tx_base)+int'(tx_word)];
    logic hard;   // H-G1..H-G4, defined below the key derivation
    assign fault = tx_failed || rx_failed || hard;
    wire live = enabled && !fault;

    // Session key derivation: two one-word seals, at enable, before traffic.
    // Key(s->d) = AES-256-GCM ciphertext of one zero word under M(s->d) and kdf_nonce(s,d),
    // that is E_M(N||2) || E_M(N||3). The KDF tag is discarded. M(s->d) is tx_master for the
    // sending half and rx_master for the receiving half (one master per direction).
    wire [31:0] generation_full = {(SESSION_KEYS ? generation_high : 16'd0), generation};
    typedef enum logic [7:0] {K_TX=8'h00,K_TX_DATA=8'h1E,K_TX_WAIT=8'h2D,K_RX=8'h33,K_RX_DATA=8'h4B,K_RX_WAIT=8'h55,K_READY=8'hFF} kdf_state_t;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) kdf_state_t kdf;
    logic [255:0] tx_key, rx_key;
    (* keep = "true", dont_touch = "true" *) logic [7:0] key_tok;   // H-G4: [3:0] tx_key captured, [7:4] rx_key captured
    wire keys_nz = (|tx_key) && (|rx_key);
    (* keep = "true", dont_touch = "true" *) wire keyed = kdf == K_READY && key_tok == KEY_TOKEN && keys_nz;
    wire kdf_tx_half = kdf == K_TX || kdf == K_TX_DATA || kdf == K_TX_WAIT;
    wire [RANK_BITS-1:0] kdf_sender = kdf_tx_half ? my_rank : prev;
    wire [RANK_BITS-1:0] kdf_receiver = kdf_tx_half ? dest : my_rank;
    wire [255:0] master_key = !SESSION_KEYS ? KEY : kdf_tx_half ? tx_master : rx_master;
    wire [95:0] kdf_nonce = {8'h50,8'h4b,8'(kdf_sender),8'(kdf_receiver),7'd0,position[15],generation_full,24'd0};
    wire [15:0] tx_offset = 16'(tx_base)*16'd32;
    wire [15:0] rx_offset = 16'(rx_base)*16'd32;
    wire [95:0] tx_nonce = {link_sequence,position,layer_id,stage_id,8'(phase),8'(send_origin),tx_offset};
    wire [95:0] rx_nonce = {link_sequence,position,layer_id,stage_id,8'(phase),8'(receive_origin),rx_offset};

    logic seal_sr, seal_dr, seal_rv, seal_acc, open_sr, open_dr, open_rv, open_acc;
    logic [127:0] seal_tag;
    logic [255:0] seal_word, verified_data;
    wire kdf_start = kdf == K_TX || kdf == K_RX;
    wire kdf_data = kdf == K_TX_DATA || kdf == K_RX_DATA;
    wire kdf_wait = kdf == K_TX_WAIT || kdf == K_RX_WAIT;
    // H-G1..H-G4: faults from registers (and the masters) only, so `fault` stays free of loops.
    wire tx_legal = tx==T_IDLE || tx==T_START || tx==T_FILL || tx==T_WAIT || tx==T_HEADER || tx==T_BODY || tx==T_DONE;
    wire rx_legal = rx==R_IDLE || rx==R_HEADER || rx==R_BODY || rx==R_WAIT || rx==R_COPY || rx==R_DONE;
    wire kdf_legal = kdf==K_TX || kdf==K_TX_DATA || kdf==K_TX_WAIT || kdf==K_RX || kdf==K_RX_DATA || kdf==K_RX_WAIT || kdf==K_READY;
    wire copy_tok_bad = rx == R_COPY ? copy_tok != COPY_TOKEN : copy_tok != 8'h00;
    wire key_tok_bad = (key_tok[3:0] != 4'h0 && key_tok[3:0] != 4'hF) || (key_tok[7:4] != 4'h0 && key_tok[7:4] != 4'hF) ||
                       (kdf == K_READY && !(key_tok == KEY_TOKEN && keys_nz)) ||
                       (kdf_tx_half && key_tok != 8'h00) || ((kdf == K_RX || kdf == K_RX_DATA || kdf == K_RX_WAIT) && key_tok != 8'h0F);
    wire count_bad = copied > half_words || (rx == R_DONE && copied != half_words);
    wire master_zero = SESSION_KEYS && kdf_start && master_key == '0;
    // H-G3: scratch is read out only after a complete phase (a glitch on phase_done cannot publish it).
    wire read_early = output_enable && !(tx == T_DONE && rx == R_DONE && copied == half_words);
    assign hard = enabled && (!tx_legal || !rx_legal || !kdf_legal || copy_tok_bad || key_tok_bad || count_bad || master_zero || read_early);
    wire tx_last_word = tx_word+1'b1 == tx_count;
    wire rx_last_word = rx_word+1'b1 == rx_count;
    qwen_peer_gcm_frame #(.OPEN(0)) sealer(.clk,.rst_n,.clear(clear || fault),   // frames cleared on a lane fault too
        .start_valid(live && (keyed ? tx == T_START : kdf_start)),.start_ready(seal_sr),
        .traffic_key(keyed ? tx_key : master_key),.nonce(keyed ? tx_nonce : kdf_nonce),
        .descriptor(keyed ? outgoing : 128'd0),.expected_descriptor(128'd0),.expected_tag(128'd0),
        .word_count(keyed ? 6'(tx_count) : 6'd1),
        .data_valid(live && (keyed ? tx == T_FILL : kdf_data)),.data_ready(seal_dr),
        .data_word(keyed ? send_word : 256'd0),.data_last(keyed ? tx_last_word : 1'b1),
        .result_valid(seal_rv),.result_ready(keyed ? live && tx == T_BODY && tx_ready && tx_last_word : kdf_wait),
        .accepted(seal_acc),.frame_tag(seal_tag),.read_index(keyed ? tx_word[4:0] : 5'd0),.result_word(seal_word));
    qwen_peer_gcm_frame #(.OPEN(1)) opener(.clk,.rst_n,.clear(clear || fault),
        .start_valid(live && keyed && rx == R_HEADER && rx_valid),.start_ready(open_sr),
        .traffic_key(rx_key),.nonce(rx_nonce),
        .descriptor(rx_data[255:128]),.expected_descriptor(expected),.expected_tag(rx_data[127:0]),
        .word_count(6'(rx_count)),
        .data_valid(live && rx == R_BODY && rx_valid),.data_ready(open_dr),
        .data_word(rx_data),.data_last(rx_last_word),
        .result_valid(open_rv),.result_ready(live && rx == R_COPY && rx_last_word),
        .accepted(open_acc),.frame_tag(),.read_index(rx_word[4:0]),.result_word(verified_data));

    assign local_ready = live && loading && loaded < half_words;
    assign tx_valid = live && (tx == T_HEADER || tx == T_BODY);
    // gated output (applied to a copy by sim/patch_gather_lane.py, copied/hardened/gather_lane.sv is unchanged):
    // the sealer also derives the session keys, so seal_word holds key material while kdf != K_READY. tx_data is zero
    // unless a flit is offered and the key schedule is ready.
    wire tx_keys_ready = kdf == K_READY;
    assign tx_data = !(tx_valid && tx_keys_ready) ? '0 : tx == T_HEADER ? {outgoing,seal_tag} : seal_word;
    assign rx_ready = live && keyed && ((rx == R_HEADER && open_sr) || (rx == R_BODY && open_dr));
    assign phase_done = live && tx == T_DONE && rx == R_DONE && copied == half_words;   // H-G3
    assign result_data = live && output_enable && {1'b0,read_index} < half_words ?
                         scratch[int'(read_origin)*MAX_WORDS+int'(read_index)] : '0;

    always_ff @(posedge clk) begin
        if (!enabled || fault) begin kdf <= K_TX; tx_key <= '0; rx_key <= '0; key_tok <= '0; end   // keys zeroed on a fault too
        else case (kdf)
            K_TX: if (seal_sr) kdf <= K_TX_DATA;
            K_RX: if (seal_sr) kdf <= K_RX_DATA;
            K_TX_DATA: if (seal_dr) kdf <= K_TX_WAIT;
            K_RX_DATA: if (seal_dr) kdf <= K_RX_WAIT;
            // H-G4: each token bit gets its own D (the tx nibble is the complement of the rx nibble, 0 here,
            // and the rx nibble copies the tx nibble, F here), so no synthesis tool can merge the four bits
            // of a nibble into one flop (a constant 4'hF would let it).
            K_TX_WAIT: if (seal_rv) begin tx_key <= seal_word; key_tok[3:0] <= ~key_tok[7:4]; kdf <= K_RX; end
            K_RX_WAIT: if (seal_rv) begin rx_key <= seal_word; key_tok[7:4] <= key_tok[3:0]; kdf <= K_READY; end
            default: ;
        endcase
    end

    // H-G2/H-G3: the one receive-path scratch write enable. `copied` counts this net itself, so any
    // extra write (a glitch on the enable outside R_COPY) breaks the count and faults the phase.
    (* keep = "true", dont_touch = "true" *) wire rx_write = live && rx == R_COPY && copy_tok == COPY_TOKEN && open_acc && !(local_valid && local_ready);
    always_ff @(posedge clk) begin
        if (local_valid && local_ready)
            scratch[int'(my_rank)*MAX_WORDS+int'(loaded)] <= local_data;
        else if (rx_write)
            scratch[int'(receive_origin)*MAX_WORDS+int'(rx_base)+int'(rx_word)] <= verified_data;
        else if (sweep_write)
            scratch[sweep_address] <= '0;
        if (!enabled) begin
            tx <= T_IDLE; rx <= R_IDLE; loaded <= 0; tx_failed <= 0; rx_failed <= 0; copy_tok <= '0; copied <= 0;
            tx_base <= 0; rx_base <= 0; tx_word <= 0; rx_word <= 0;
        end else begin
          if (hard) rx_failed <= 1;   // H-G1..H-G4: latched
          if (rx_write) copied <= copied+1'b1;
          if (live) begin
            if (local_valid && local_ready) loaded <= loaded+1'b1;
            if (phase_start) begin
                if (half_words==0 || int'(half_words)>MAX_WORDS || loaded!=half_words || int'(phase)>CARD_RANKS-2 ||
                    !((tx==T_IDLE && rx==R_IDLE) || (tx==T_DONE && rx==R_DONE))) tx_failed<=1;
                else begin
                    tx<=T_START; rx<=R_HEADER;
                    tx_base<=0; rx_base<=0; tx_word<=0; rx_word<=0; copied<=0;
                end
            end else begin
                case (tx)
                    T_START: if (keyed && seal_sr) tx<=T_FILL;
                    T_FILL: if (seal_rv && !seal_acc) tx_failed<=1;
                    else if (seal_dr) begin
                        if (tx_last_word) begin tx_word<=0; tx<=T_WAIT; end
                        else tx_word<=tx_word+1'b1;
                    end
                    T_WAIT: if (seal_rv) begin
                        if (seal_acc) tx<=T_HEADER; else tx_failed<=1;
                    end
                    T_HEADER: if (tx_ready) tx<=T_BODY;
                    T_BODY: if (tx_ready) begin
                        if (tx_last_word) begin
                            tx_word<=0;
                            if (tx_base+tx_count==half_words) tx<=T_DONE;
                            else begin tx_base<=tx_base+tx_count; tx<=T_START; end
                        end else tx_word<=tx_word+1'b1;
                    end
                    default: ;
                endcase
                case (rx)
                    R_HEADER: if (rx_valid && rx_ready) begin
                        if (rx_data[255:128]!=expected) rx_failed<=1;
                        else begin rx_word<=0; rx<=R_BODY; end
                    end
                    R_BODY: if (open_rv && !open_acc) rx_failed<=1;
                    else if (rx_valid && rx_ready) begin
                        if (rx_last_word) begin rx_word<=0; rx<=R_WAIT; end
                        else rx_word<=rx_word+1'b1;
                    end
                    R_WAIT: if (open_rv) begin
                        if (open_acc) begin rx<=R_COPY; copy_tok<=COPY_TOKEN; end else rx_failed<=1;
                    end
                    R_COPY: if (!(copy_tok == COPY_TOKEN && open_acc)) rx_failed<=1;   // H-G2: nothing written
                    else begin
                        if (rx_last_word) begin
                            rx_word<=0; copy_tok<='0;
                            if (rx_base+rx_count==half_words) rx<=R_DONE;
                            else begin rx_base<=rx_base+rx_count; rx<=R_HEADER; end
                        end else rx_word<=rx_word+1'b1;
                    end
                    default: ;
                endcase
            end
          end
        end
    end
`ifndef SYNTHESIS
    // Simulation only: checked every clock, in reset, fault and clear too
    always @(posedge clk) begin
        if (tx_valid && kdf != K_READY)
            $fatal(1, "gather_lane: tx_valid while the key schedule is not ready (kdf %h)", kdf);
        if (tx_data != '0 && !(tx_valid && kdf == K_READY))
            $fatal(1, "gather_lane: tx_data not zero while no keyed flit is offered (kdf %h, tx %h)", kdf, tx);
    end
`endif
endmodule
