// The numerical decoder owns append_* and consumes previously authenticated
// rows. The platform owns bind_* and permit. The record memory is untrusted.
//
// Line-rate GCM arm (analysis/long-context-gcm/DESIGN.md). A drop-in replacement for the GCM arm's
// rank_kv_history (../peer-gcm/src-gcm/rtl/rank_kv_history.sv, sha256 33d7949d...) with the same
// ports, the same record key, record nonce, header (AAD), 576-byte record and freshness rules. What
// changes is the schedule:
//   - The record key is expanded once per job (14 clocks); H = E(0) and H^2 are computed once per job.
//   - Keystream is computed ahead: every record the job will read is known at append time
//     (positions 0..p, then BUFFERED_ROWS..p for the value pass), so a pipelined AES-256 (FOLD clocks
//     per pair of counter blocks) fills a keystream FIFO with E(J0) and 16 x 256 keystream bits per
//     record before its ciphertext arrives.
//   - GHASH is aggregated two blocks per clock: X <- (X ^ C_hi).H^2 ^ C_lo.H, so one 256-bit beat per
//     clock is absorbed with one multiply on the feedback path.
//   - Up to OUTSTANDING read commands are in flight on the record bus; returns are in order.
//   - Decrypted words are written into one of RECORD_BUFFERS provisional buffers. A buffer becomes
//     visible as a row only after its tag has been compared (one clock after the tag beat). A header
//     that is not the expected one, a bad framing beat or a bad tag faults before any word of that
//     record (or any later record) is released.
//   - Zeroization: every record buffer, keystream FIFO entry, round key, H, H^2, digest, tag mask and
//     AES stage is zeroed in one clock on CLEAR, reset, permit withdrawal, cancel and fault, and when
//     the job completes. A released buffer is zeroed when its row is taken; a keystream entry is
//     zeroed when it is used. The seal path encrypts the appended row from buffer 0 and zeroes it
//     once the ciphertext has been written.
// One record per (slot generation, layer, position) is sealed: next_position admits each position
// once per bind, any cancelled write unbinds the slot, and a rebind needs a larger generation
// (bad_bind). After reset the platform must supply a fresh record key.
// ---- FAULT HARDENING (the design review, 2026-12-01; findings of the design review). Changes from the frozen
// k3-lka1-z2s rank_kv_history (sha256 e0954e57...). Same ports, same records, same schedule: with no fault every
// output is cycle-identical to the frozen module (../equiv/, ../README.md). Tag verdict (K1-K6):
//   K1 Two decisions in two clocks on two operand copies. Stage 1, at the tag beat itself: the unregistered
//      final_tag is compared with the unregistered bus tag, and the result is written into the record buffer's
//      token btok[b] (TOK_OK, a weight-4 byte, or 0). Stage 2, the next clock: the registered operands are
//      compared complemented ((~check_calc)==(~check_recv)), and only if that holds AND btok[check_buf]==TOK_OK
//      is the buffer marked VERIFIED. The frozen compare (bad_tag -> fault) is kept as it was.
//   K2 A pending check that does not pass stays pending (check_pending is held while the operands differ), so
//      bad_tag faults again on every later clock: a glitch that masks `bad_tag` or `fault` for one clock no
//      longer lets the record through (the design review: bad_tag / fault glitch at the tag-check clock).
//   K3 The operand clear no longer races the operand load: the check block runs before the beat block, so a
//      load wins over a clear on the same edge (the frozen order let a `check_pending` glitch at the tag beat
//      zero both operands and then pass 0==0).
//   K4 Buffer state codes: FREE=8'h00, FILLING=8'h0F, VERIFIED=8'hF0 (distance >= 4); any other code faults.
//      Consistency, every clock, from registers only: VERIFIED needs TOK_OK; FREE needs btok 0; TOK_OK on a
//      FILLING buffer is legal only in the clock between the two stages; btok is 0 or TOK_OK.
//   K5 Release: row_valid needs VERIFIED and TOK_OK. The row data (key, value) are gated by a separate decode of
//      the same two registers (row_open), not by row_valid, so a glitch on row_valid releases zeros. A take of a
//      row that was not open is recorded (bad_release_q) and faults on the next clock.
//   K6 Controller state codes: 8-bit codewords at pairwise distance 4; any other code faults.
// Plaintext integrity under a valid tag (CTR datapath, the design review: 12,302 wrong-plaintext releases), K7-K11:
//   K7 Round keys rk[0..14] carry 4 parity bits each, written with the key and checked every clock.
//   K8 kv_aes256_pipe checks the parity of every AES stage register and its phase rail (parity_error).
//   K9 Every keystream FIFO entry carries an ID {written, seal, slot, pass, pos[2:0], ^pos[14:3]} that travels
//      with its block through the AES pipe (as its tag) and is compared with the expected (record, beat) when
//      the entry is used. A slip of any generator counter, FIFO pointer, FIFO count or pipe valid bit faults.
//   K10 Every keystream entry carries 8 parity bits (one per 32-bit word). Each decrypted word is stored with
//      the parity predicted from the bus word and the stored keystream parity (not from the XOR output), and the
//      parity of the whole buffer (and of bpos/bpass) is checked when it is released. The seal path checks the
//      encrypted word against the stored parities of plaintext and keystream before it leaves.
//   K11 A record beat may only be written into a FILLING buffer (a fill_ptr slip faults instead of overwriting a
//      verified buffer).
//   K12 Descriptor parity: the job descriptor {owner, layer_q, position_q} and each slot's {rank, generation} carry a
//      parity bit written with them and checked while they are in use. (An SEU on position_q between the append
//      and the seal sealed the new row as another position, overwriting that record with a valid tag.)
//   K13 A bind with a key whose upper or lower 128-bit half is zero is a bad bind (fault). The on-die KDF gates its
//      key output to zero unless the key was derived on the legal path (kv_record_key.sv F3), so a glitch on the
//      KDF's key_valid net offers a zero key, which this check refuses. A derived key has a zero half with
//      probability 2^-127.
// End-to-end plaintext check (K14, coordinator's requests on the design review after the the design review report: 20,949 of 215,642 honest SEU
// trials released a wrong row with no fault in the frozen design; and: the check must be keyed, so that CTR
// malleability does not let an attacker who defeats the tag also fix up the check):
//   K14 Every record carries a 128-bit check {mac, frow} of its plaintext row, sealed inside the record as a 33rd GCM
//      ciphertext block in the 16 bytes of the tag beat that were zero (record size unchanged, 576 bytes; no extra
//      beat; record bytes 560..575). Its keystream is counter 34 (E(nonce||34)), from the J0 slot's second lane,
//      which encrypted a zero block that was dropped (no extra AES work). GHASH covers it: the final step is
//      X = (digest ^ C33).H^2 ^ LENGTHS.H on the two GHASH multipliers, LENGTHS = {128, 4224} bits. So a record is
//      standard AES-256-GCM of 528 plaintext bytes (row || check) with the frozen nonce, counters and header (AAD).
//      mac (64 bits, keyed): a polynomial MAC under a secret point M = E_K(0^127 || 1) (the H slot's second lane, which
//         also encrypted a zero block; no extra AES work), on two new multipliers, two 128-bit blocks per beat as
//         GHASH does: Y0 = position, Y <- (Y ^ P_hi).M^2 ^ P_lo.M over the 16 plaintext words, mac = Y[127:64].
//         M^2 is computed in the clock that computes H^2. A plaintext change d gives a mac change that is a non-zero
//         polynomial in the secret M (degree <= 33), so a forger who does not know M matches it with probability
//         <= 33/2^64, even after defeating the GCM tag; the mac is also encrypted.
//      frow (64 bits, public): fold64(key, position) ^ swap(fold64(value, 0)), fold64 XORing the 32 64-bit chunks of
//         a 2048-bit word with chunk j rotated left by j: every error inside one 64-bit chunk of the row changes it.
//      Seal: frow from the trusted append input (append_key/append_value) at append; mac over the plaintext words as
//         they are encrypted (rbuf[0]), so a corruption of rbuf[0] between append and seal makes them disagree.
//      Read: mac over the decrypted words as they arrive (its own XOR, not the rbuf write), latched into bmac[b] at the
//         tag beat, and the received check decrypted into bchk[b]. Release, in its own clock (never the tag-beat or
//         stage-2 clock): the row is released only if bmac == bchk.mac (the keyed decision, made from registers)
//         AND frow recomputed from the row as the release mux presents it == bchk.frow; otherwise it is withheld and
//         the history faults. So chosen K/V needs the tag defeated (two decisions, K1) AND the keyed compare
//         defeated in a later clock; and every random fault from the append input to the row output (AES round
//         logic, keystream FIFO, generator and pointers, decrypt, record buffers after the tag check, the seal
//         path) is caught. rank_authenticated_attention (A4) re-checks the V rows it keeps in its RAM.
//      Fault-free cost: no clocks; two 128x128 GF(2^128) multipliers; the record bytes 560..575 and the tag change
//      (a record format change for any software that seals or opens records: ../README.md, RECORD-FORMAT.md).
// Wipe (unchanged rule): every new register that holds a token, ID or parity is zeroed with the data it covers.
module rank_kv_history import qwen_card_shape::*; #(parameter bit RESCAN_VALUES=0, parameter int unsigned BUFFERED_ROWS=0,
                         parameter bit TWO_TAPES=0,
                         parameter int FOLD=1,            // clocks per AES block pair: 1, 2, 7 or 14
                         parameter int OUTSTANDING=4,     // read commands in flight (in-order returns)
                         parameter int RECORD_BUFFERS=2,  // provisional/verified record buffers (>= 2)
                         parameter int KS_DEPTH=34)(      // keystream FIFO entries (17 per record)
    input logic clk,rst_n,clear,permit,memory_idle,
    input logic bind_tape,append_tape,drain_context,input logic [1:0] clear_tapes,
    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,
    input logic [31:0] bind_generation,input logic [255:0] bind_key,
    input logic append_valid,output logic append_ready,input logic [5:0] append_layer,
    input logic [14:0] append_position,input logic [2047:0] append_key,append_value,
    output logic cmd_valid,input logic cmd_ready,output logic cmd_write,output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,
    output logic write_valid,input logic write_ready,output logic [255:0] write_data,output logic write_last,
    input logic ack_valid,ack_error,output logic ack_ready,
    input logic read_valid,read_last,read_error,input logic [255:0] read_data,output logic read_ready,
    output logic abort_memory,
    output logic row_valid,input logic row_ready,output logic [14:0] row_position,
    output logic [2047:0] row_key,row_value,output logic row_value_pass,done,fault
);
    import qwen_aes256_math::*;
    import qwen_gcm_math::mul;
`ifndef SYNTHESIS
    initial if (RECORD_BUFFERS < 2 || OUTSTANDING < 1 || KS_DEPTH < 2) $fatal(1, "rank_kv_history: bad parameters");
`endif
    // K6: extended Hamming (8,4,4) codewords, pairwise distance 4.
    localparam logic [7:0] UNBOUND=8'h1e, IDLE=8'h2d, SETUP=8'h33, WRITE_CMD=8'h4b, WRITE_BODY=8'h55, WRITE_TAG=8'h66,
                           WRITE_LAST=8'h78, WRITE_ACK=8'h87, SCAN=8'h99, FAILED=8'haa;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state;   // distance-4 codes: no FSM re-encoding
    localparam integer SLOTS=TWO_TAPES ? 2 : 1;
    localparam int RB=RECORD_BUFFERS;
    localparam int RBW=RB>1 ? $clog2(RB) : 1;
    localparam int KW=$clog2(KS_DEPTH+1);
    localparam int KAW=KS_DEPTH>1 ? $clog2(KS_DEPTH) : 1;
    localparam int OW=$clog2(OUTSTANDING+1);
    localparam logic [1:0] KIND_H=2'd0, KIND_MASK=2'd1, KIND_STREAM=2'd2;
    localparam logic [7:0] FREE=8'h00, FILLING=8'h0F, VERIFIED=8'hF0;    // K4
    localparam logic [7:0] TOK_OK=8'hA5;                                  // K1
    localparam int IDW=12;                                                // K9
    function automatic logic [7:0] par8(input logic [255:0] x);
        for (int i = 0; i < 8; i++) par8[i] = ^x[32*i +: 32];
    endfunction
    function automatic logic [3:0] par4(input logic [127:0] x);
        for (int i = 0; i < 4; i++) par4[i] = ^x[32*i +: 32];
    endfunction
    function automatic logic [IDW-1:0] ks_id_of(input logic seal, input logic [4:0] slot, input logic pass, input logic [14:0] pos);
        return {1'b1, seal, slot, pass, pos[2:0], ^pos[14:3]};
    endfunction
    localparam logic [127:0] LENGTHS={64'd128,64'd4224};                  // K14: 4096 + 128 ciphertext bits
    function automatic logic [63:0] frow64(input logic [2047:0] k, input logic [2047:0] v, input logic [14:0] pos);  // K14
        logic [63:0] fv;
        fv = fold64(v, 15'd0);
        return fold64(k, pos) ^ {fv[31:0], fv[63:32]};
    endfunction
    function automatic logic [63:0] fold64(input logic [2047:0] x, input logic [14:0] pos);         // K14
        logic [63:0] a, c;
        a = {49'd0, pos};
        for (int j = 0; j < 32; j++) begin
            c = x[64*j +: 64];
            a ^= j == 0 ? c : ((c << j) | (c >> (64 - j)));
        end
        return a;
    endfunction
    wire bind_slot=TWO_TAPES && bind_tape;
    wire append_slot=TWO_TAPES && append_tape;
    wire [1:0] drop=TWO_TAPES ? clear_tapes : 2'b0;
    logic owner;
    logic [SLOTS-1:0] bound;
    logic [RANK_BITS-1:0] ranks[SLOTS];
    // Survives CLEAR and permit withdrawal. Reset requires a fresh private
    // boot key from the platform, even if the session generation is reused.
    logic [31:0] generations[SLOTS];
    logic [255:0] keys[SLOTS];
    logic [5:0] layer_q;
    logic [14:0] position_q;
    logic [15:0] next_position[SLOTS][36];
    logic completed;
    localparam logic [15:0] FIRST_UNBUFFERED=16'(BUFFERED_ROWS);
    wire live=rst_n && !clear && permit;
    wire idle=state==UNBOUND || state==IDLE;
    wire cancel_work=(TWO_TAPES && drain_context) || (!idle && drop[owner]);
    wire binding=bind_valid && bind_ready;
    wire bad_bind=binding && (bind_generation<=generations[bind_slot] || read_valid || ack_valid ||
                              bind_key[255:128]=='0 || bind_key[127:0]=='0);                      // K13
    wire append_offer=idle && bound[append_slot] && !drop[append_slot] && !binding;
    wire bad_append=append_offer && append_valid && (append_layer>=36 ||
                     next_position[append_slot][append_layer]!= {1'b0,append_position});
    wire rescan=RESCAN_VALUES && {1'b0,position_q}>=FIRST_UNBUFFERED;

    // ---- Schedule cursors. Every record of a job is known at append time: the Key pass reads
    // positions 0..p, then (rescan) the Value pass reads FIRST_UNBUFFERED..p.
    function automatic logic [16:0] advance(input logic [14:0] pos, input logic pass);
        // returns {end, pass', pos'}
        if (pos == position_q) begin
            if (!pass && rescan) return {1'b0, 1'b1, FIRST_UNBUFFERED[14:0]};
            return {1'b1, pass, pos};
        end
        return {1'b0, pass, pos + 1'b1};
    endfunction
    function automatic logic [31:0] little32(input logic [31:0] n);
        little32={n[7:0],n[15:8],n[23:16],n[31:24]};
    endfunction
    function automatic logic [127:0] header_of(input logic [14:0] p);
        return {little32(generations[owner]),little32({26'b0,layer_q}),
                little32(32'({owner,ranks[owner]})),little32({17'b0,p})};
    endfunction
    function automatic logic [95:0] nonce_of(input logic [14:0] p);
        return {16'h4b56,generations[owner],8'({owner,ranks[owner]}),8'(layer_q),{1'b0,p},16'h0};
    endfunction

    // ---- Round keys (once per job), H and H^2.
    logic [127:0] rk[0:14], older_key, current_key;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [3:0] rk_par[0:14];                                             // K7
    logic [7:0] rcon;
    logic [3:0] round_number;
    logic keys_ready, h_seen, h_ready;
    logic [127:0] hash_key, hash_key2;
    logic [127:0] mac_key, mac_key2, mac_acc;                             // K14: M, M^2, running MAC
    logic [1919:0] round_keys;
    for (genvar i=0;i<15;i++) assign round_keys[1919-128*i -: 128]=rk[i];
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

    // ---- Keystream generator: H first, then per record {E(J0)} and 16 pairs of counter blocks.
    logic [1:0] gen_phase;        // 0: H, 1: seal record, 2: scan records, 3: done
    logic [14:0] gen_pos;
    logic gen_pass;
    logic [4:0] gen_slot;         // 0: J0, 1..16: counters 2k and 2k+1
    logic [KW-1:0] in_flight, ks_count;
    logic [KAW-1:0] ks_write, ks_read;
    logic [255:0] ks_mem[KS_DEPTH];
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] ks_par[KS_DEPTH];                                         // K10
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [IDW-1:0] ks_id[KS_DEPTH];                                      // K9
    wire [14:0] gen_position=gen_phase==2'd1 ? position_q : gen_pos;
    wire [95:0] gen_nonce=nonce_of(gen_position);
    wire [31:0] gen_counter={26'd0,gen_slot,1'b0};
    wire [255:0] gen_block=gen_phase==2'd0 ? {128'd0,128'd1} :             // K14: H = E(0), M = E(1)
                           gen_slot==0 ? {gen_nonce,32'd1,gen_nonce,32'd34} :      // K14: E(J0), E(nonce||34)
                           {gen_nonce,gen_counter,gen_nonce,gen_counter+32'd1};
    wire [1:0] gen_kind=gen_phase==2'd0 ? KIND_H : gen_slot==0 ? KIND_MASK : KIND_STREAM;
    wire gen_room=({1'b0,in_flight}+{1'b0,ks_count}) < (KW+1)'(KS_DEPTH);
    logic pipe_ready,pipe_out_valid;
    logic [255:0] pipe_out;
    logic [1:0] pipe_out_kind;
    logic [IDW-1:0] pipe_out_id;
    logic pipe_parity_error;
    wire pipe_clear;
    wire [IDW-1:0] gen_id=ks_id_of(gen_phase==2'd1, gen_slot, gen_pass, gen_position);
    wire gen_issue=keys_ready && gen_phase!=2'd3 && gen_room && pipe_ready;
    kv_aes256_pipe #(.FOLD(FOLD),.TAGW(2+IDW)) aes(.clk,.clear(pipe_clear),.round_keys,
        .in_valid(gen_issue),.in_ready(pipe_ready),.in_block(gen_block),.in_tag({gen_kind,gen_id}),
        .out_valid(pipe_out_valid),.out_block(pipe_out),.out_tag({pipe_out_kind,pipe_out_id}),
        .parity_error(pipe_parity_error));
    wire ks_push=pipe_out_valid && pipe_out_kind!=KIND_H;
    // A J0 slot's second lane encrypts a zero block (that is H); it is dropped, never stored.
    wire [255:0] ks_entry=pipe_out;                                       // K14: the J0 entry keeps both lanes
    wire [16:0] gen_next=advance(gen_pos,gen_pass);
    wire [16:0] cmd_next=advance(cmd_pos,cmd_pass);
    wire [16:0] rx_next=advance(rx_pos,rx_pass);
    wire [255:0] ks_head=ks_mem[ks_read];
    wire [7:0] ks_head_par=ks_par[ks_read];
    wire [IDW-1:0] ks_head_id=ks_id[ks_read];
    wire ks_any=ks_count!=0;

    // ---- Record buffers: buffer 0 holds the appended row until it is sealed; afterwards the buffers
    // are a ring of provisional (FILLING) and tag-checked (VERIFIED) records.
    logic [255:0] rbuf[RB][16];
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] bstate[RB];   // distance-4 codes: no FSM re-encoding
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] btok[RB];                                                 // K1
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] rbuf_par[RB][16];                                         // K10
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [RB-1:0] bmeta_par;                                             // K10: ^{bpos,bpass}
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic bad_release_q;                                                  // K5
    logic [63:0] chk_q;                                                   // K14: frow of the appended row
    logic [127:0] pad_q, cchk_q;                                          // K14: check pad, sealed check
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [127:0] bchk[RB];                                               // K14: decrypted check per buffer
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [63:0] bmac[RB];                                                // K14: MAC computed on read, per buffer
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic job_par;                                                        // K12
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [SLOTS-1:0] ctx_par;                                            // K12
    logic [14:0] bpos[RB];
    logic [RB-1:0] bpass;
    logic [RBW-1:0] fill_ptr, rel_ptr;

    // ---- GHASH (two multipliers) and tag registers.
    logic [127:0] digest, mask_q, tag_q;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [127:0] check_calc, check_recv;   // K1 operand copies
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic check_pending;
    logic [RBW-1:0] check_buf;

    // ---- Write (seal) side.
    logic [4:0] wbeat;
    // ---- Read side.
    logic [14:0] cmd_pos, rx_pos;
    logic cmd_pass, rx_pass, cmd_end;
    logic [OW-1:0] outstanding;
    logic [4:0] rx_beat;
    wire [127:0] rx_header=header_of(rx_pos);
    wire [127:0] write_header=header_of(position_q);

    wire scanning=state==SCAN;
    wire wrong_bus=state!=UNBOUND && state!=FAILED &&
                   ((ack_valid && state!=WRITE_ACK) || (read_valid && (!scanning || outstanding==0)));
    // Internal readiness, independent of the fault gate (no combinational loop through read_ready).
    wire rx_can=scanning && outstanding!=0 && h_ready &&
                (rx_beat==0 ? (ks_any && bstate[fill_ptr]==FREE) : rx_beat<=16 ? ks_any : 1'b1);
    wire rx_offer=read_valid && rx_can;
    wire bad_beat=rx_offer && (read_error || read_last!=(rx_beat==17) ||
                               (rx_beat==0 && read_data[127:0]!='0));            // K14: beat 17 carries C33
    wire bad_header=rx_offer && rx_beat==0 && read_data[255:128]!=rx_header;
    wire bad_tag=check_pending && check_calc!=check_recv;
    (* keep *) wire tag_stage2=(~check_calc)==(~check_recv);           // K1 stage 2
    logic integrity_bad;                                                  // K4-K11, below
    assign fault=live && !cancel_work && (state==FAILED || bad_bind || bad_append || wrong_bus || bad_beat ||
        bad_header || bad_tag || (state==WRITE_ACK && ack_valid && ack_error) || integrity_bad);
    wire allowed=live && !cancel_work && !fault;
    assign bind_ready=live && idle && !bound[bind_slot] && !drop[bind_slot] && memory_idle;
    assign append_ready=allowed && append_offer && memory_idle && !read_valid && !ack_valid;
    assign abort_memory=!live || cancel_work || state==UNBOUND || state==FAILED || fault;
    assign pipe_clear=!live || cancel_work || fault || idle || state==FAILED;

    // ---- Bus.
    wire cmd_read=scanning && !cmd_end && outstanding<OW'(OUTSTANDING);
    assign cmd_valid=allowed && (state==WRITE_CMD || cmd_read);
    assign cmd_write=cmd_valid && state==WRITE_CMD;
    wire [14:0] cmd_position=state==WRITE_CMD ? position_q : cmd_pos;
    if(TWO_TAPES) assign cmd_address=cmd_valid ? {owner,ranks[owner],layer_q,cmd_position,10'b0} : '0;
    else assign cmd_address=cmd_valid ? {ranks[0],layer_q,cmd_position,10'b0} : '0;
    wire write_body_valid=state==WRITE_BODY && ks_any && h_ready;
    assign write_valid=allowed && (write_body_valid || state==WRITE_LAST);
    assign write_last=write_valid && state==WRITE_LAST;
    assign write_data=!write_valid ? '0 : state==WRITE_LAST ? {tag_q,cchk_q} :
                      wbeat==0 ? {write_header,128'b0} : rbuf[0][4'(wbeat-1'b1)] ^ ks_head;
    wire write_take=write_valid && write_ready;
    assign ack_ready=allowed && state==WRITE_ACK;
    assign read_ready=allowed && rx_can;
    wire rx_take=read_valid && read_ready;

    // ---- Rows.
    // K5: two decodes of the same registers; the data follow row_open, not row_valid.
    (* keep *) wire row_open=bstate[rel_ptr]==VERIFIED && btok[rel_ptr]==TOK_OK;
    // K14: the check is recomputed from the row as the release mux presents it (gated by row_open only, so no loop
    // through row_valid) and compared with the check sealed in the record.
    wire [2047:0] open_key, open_value;
    for (genvar w=0;w<8;w++) begin
        assign open_key[2047-256*w-:256]=row_open ? rbuf[rel_ptr][w] : '0;
        assign open_value[2047-256*w-:256]=row_open ? rbuf[rel_ptr][w+8] : '0;
    end
    (* keep *) wire row_mac_ok=bmac[rel_ptr]==bchk[rel_ptr][127:64];     // keyed, from registers
    (* keep *) wire row_fold_ok=frow64(open_key,open_value,bpos[rel_ptr])==bchk[rel_ptr][63:0];
    (* keep *) wire row_check_ok=row_mac_ok && row_fold_ok;
    assign row_valid=allowed && scanning && bstate[rel_ptr]==VERIFIED && btok[rel_ptr]==TOK_OK && row_check_ok;
    assign row_value_pass=row_valid && bpass[rel_ptr];
    assign row_position=row_valid ? bpos[rel_ptr] : '0;
    for (genvar w=0;w<8;w++) begin
        assign row_key[2047-256*w-:256]=row_valid ? open_key[2047-256*w-:256] : '0;
        assign row_value[2047-256*w-:256]=row_valid ? open_value[2047-256*w-:256] : '0;
    end
    wire row_take=row_valid && row_ready;
    wire last_row=bpos[rel_ptr]==position_q && (bpass[rel_ptr] || !rescan);
    wire finish=row_take && last_row;
    assign done=allowed && completed && !drop[owner];

    // ---- GHASH datapath. Operands are muxed by phase; only one record is hashed at a time.
    wire writing_word=write_take && state==WRITE_BODY;
    wire rx_word=rx_take && rx_beat>=1 && rx_beat<=16;
    wire [255:0] cipher=writing_word ? (rbuf[0][4'(wbeat-1'b1)] ^ ks_head) : read_data;
    wire hash_aad=(writing_word && wbeat==0) || (rx_take && rx_beat==0);
    wire hash_final=state==WRITE_TAG || (rx_take && rx_beat==17);
    wire [127:0] final_block=state==WRITE_TAG ? ({mac_acc[127:64],chk_q} ^ pad_q) : read_data[127:0];   // K14: C33
    // H^2 is computed once per job on the same multiplier, before any record is hashed.
    wire squaring=h_seen && !h_ready;
    wire [127:0] mul_a_x=squaring ? hash_key : hash_aad ? (writing_word ? write_header : rx_header) :
                         hash_final ? (digest ^ final_block) : (digest ^ cipher[255:128]);
    wire [127:0] mul_a_y=(squaring || hash_aad) ? hash_key : hash_key2;
    wire [127:0] product_a=mul(mul_a_x,mul_a_y);
    wire [127:0] product_b=mul(hash_final ? LENGTHS : cipher[127:0],hash_key);
    wire [127:0] body_digest=product_a ^ product_b;
    wire [127:0] final_tag=body_digest ^ mask_q;                          // K14: (digest ^ C33).H^2 ^ LENGTHS.H
    // K14 MAC datapath (two more multipliers). The plaintext word: on seal the word being encrypted, on read the
    // decrypted bus word (its own XOR).
    wire [255:0] mac_word=writing_word ? rbuf[0][4'(wbeat-1'b1)] : (read_data ^ ks_head);
    wire mac_step=(writing_word && wbeat!=0) || rx_word;
    wire [127:0] mac_x=squaring ? mac_key : (mac_acc ^ mac_word[255:128]);
    wire [127:0] mac_prod_a=mul(mac_x,squaring ? mac_key : mac_key2);
    wire [127:0] mac_prod_b=mul(mac_word[127:0],mac_key);
    wire [127:0] mac_next=mac_prod_a ^ mac_prod_b;

    // K1 stage 1 (tag beat, unregistered operands) and stage 2 (next clock, registered operands, complemented).
    (* keep *) wire tag_stage1=final_tag==read_data[255:128];
    // K4/K6/K11 and K7-K10: every term below is decoded from registers (or from the bus offer, as bad_beat is), never
    // from a ready or take, so there is no combinational path from `fault` back into it.
    always_comb begin
        integrity_bad=1'b0;
        for(int b=0;b<RB;b++) begin
            integrity_bad|=!(bstate[b]==FREE || bstate[b]==FILLING || bstate[b]==VERIFIED);
            integrity_bad|=!(btok[b]==8'h00 || btok[b]==TOK_OK);
            integrity_bad|=bstate[b]==VERIFIED && btok[b]!=TOK_OK;
            integrity_bad|=bstate[b]==FREE && btok[b]!=8'h00;
            integrity_bad|=bstate[b]==FILLING && btok[b]==TOK_OK && !(check_pending && check_buf==RBW'(b));
        end
        integrity_bad|=!(state==UNBOUND || state==IDLE || state==SETUP || state==WRITE_CMD || state==WRITE_BODY ||
                         state==WRITE_TAG || state==WRITE_LAST || state==WRITE_ACK || state==SCAN || state==FAILED);
        for(int i=0;i<15;i++) integrity_bad|=par4(rk[i])!=rk_par[i];
        integrity_bad|=pipe_parity_error;
        integrity_bad|=bad_release_q;
        // K14: a verified buffer at the release pointer whose row does not match its sealed check.
        integrity_bad|=scanning && row_open && !row_check_ok;
        // K2/K1: stage 2 passes but stage 1 did not write the token.
        integrity_bad|=check_pending && tag_stage2 && btok[check_buf]!=TOK_OK;
        // K9: the keystream entry about to be used belongs to this (record, beat).
        integrity_bad|=write_body_valid && ks_head_id!=ks_id_of(1'b1,wbeat,1'b0,position_q);
        integrity_bad|=rx_offer && rx_beat<=16 && ks_head_id!=ks_id_of(1'b0,rx_beat,rx_pass,rx_pos);
        // K11
        integrity_bad|=rx_offer && rx_beat!=0 && bstate[fill_ptr]!=FILLING;
        // K12
        integrity_bad|=!idle && state!=FAILED && (^{owner,layer_q,position_q})!=job_par;
        for(int c=0;c<SLOTS;c++) integrity_bad|=bound[c] && (^{ranks[c],generations[c]})!=ctx_par[c];
        // K10: seal path, the encrypted word against the stored parities of plaintext and keystream.
        integrity_bad|=write_body_valid && wbeat!=0 && par8(rbuf[0][4'(wbeat-1'b1)] ^ ks_head)!=(rbuf_par[0][4'(wbeat-1'b1)] ^ ks_head_par);
        // K10: the buffer being released.
        if(scanning && bstate[rel_ptr]==VERIFIED) begin
            for(int w=0;w<16;w++) integrity_bad|=par8(rbuf[rel_ptr][w])!=rbuf_par[rel_ptr][w];
            integrity_bad|=(^{bpos[rel_ptr],bpass[rel_ptr]})!=bmeta_par[rel_ptr];
        end
    end

    wire fault_owner=bad_bind ? bind_slot : (bad_append ? append_slot : owner);
    for(genvar s=0;s<SLOTS;s++) begin: contexts
        always_ff @(posedge clk) begin
            if(!rst_n) generations[s]<=0;
            if(!live || drop[s] || (fault && fault_owner==1'(s))) begin
                bound[s]<=0;keys[s]<=0;
            end else if(binding && bind_slot==1'(s) && !fault) begin
                bound[s]<=1;keys[s]<=bind_key;ranks[s]<=bind_rank;generations[s]<=bind_generation;
                ctx_par[s]<=^{bind_rank,bind_generation};                         // K12
                for(int i=0;i<36;i++) next_position[s][i]<=0;
            end else if(state==WRITE_ACK && allowed && ack_valid && owner==1'(s)) begin
                next_position[s][layer_q]<={1'b0,position_q}+16'd1;
            end
        end
    end

`ifndef SYNTHESIS
    // Test-only observation (tests/tb_kv.cpp): non-zero while any record buffer, keystream entry,
    // round key, hash key, digest, mask, tag register or AES stage is non-zero.
    logic residue_probe /*verilator public_flat_rd*/;
    always_comb begin
        residue_probe = aes.residue_probe || |older_key || |current_key || |hash_key || |hash_key2 ||
                        |digest || |mask_q || |tag_q || |check_calc || |check_recv;
        for (int b=0;b<RB;b++) for (int w=0;w<16;w++) residue_probe |= |rbuf[b][w];
        for (int i=0;i<KS_DEPTH;i++) residue_probe |= |ks_mem[i];
        for (int i=0;i<15;i++) residue_probe |= |rk[i];
        // Hardening (the design review): the parities are derived from key and plaintext material and are zeroed with it.
        for (int b=0;b<RB;b++) for (int w=0;w<16;w++) residue_probe |= |rbuf_par[b][w];
        for (int i=0;i<KS_DEPTH;i++) residue_probe |= |ks_par[i];
        for (int i=0;i<15;i++) residue_probe |= |rk_par[i];
        residue_probe |= |chk_q || |pad_q || |cchk_q || |mac_key || |mac_key2 || |mac_acc;
        for (int b=0;b<RB;b++) residue_probe |= |bchk[b] || |bmac[b];
    end
`endif
    // K5: a take of a row that was not open (a glitch on row_valid) faults on the next clock.
    always_ff @(posedge clk) bad_release_q<=row_valid && row_ready && !row_open;
    // Everything that can hold key, keystream, hash-key or plaintext material.
    wire wipe=!live || cancel_work || fault || finish;
    always_ff @(posedge clk) begin
        completed<=0;
        check_pending<=0;
        if(!live || cancel_work) begin state<=UNBOUND;owner<=0;end
        else if(fault) begin
            state<=FAILED;
            if(bad_bind) owner<=bind_slot;
            else if(bad_append) owner<=append_slot;
        end
        else begin
            // Keystream FIFO and generator.
            if(gen_issue) begin
                if(gen_phase==2'd0) gen_phase<=2'd1;
                else if(gen_slot==5'd16) begin
                    gen_slot<=0;
                    if(gen_phase==2'd1) begin gen_phase<=2'd2;gen_pos<=0;gen_pass<=0;end
                    else if(gen_next[16]) gen_phase<=2'd3;
                    else begin gen_pass<=gen_next[15];gen_pos<=gen_next[14:0];end
                end else gen_slot<=gen_slot+1'b1;
            end
            if(pipe_out_valid && pipe_out_kind==KIND_H) begin hash_key<=pipe_out[255:128];mac_key<=pipe_out[127:0];h_seen<=1;end
            if(squaring) begin hash_key2<=product_a;mac_key2<=mac_prod_a;h_ready<=1;end
            if(mac_step) mac_acc<=mac_next;                                   // K14
            if(ks_push) begin
                ks_mem[ks_write]<=ks_entry;ks_par[ks_write]<=par8(ks_entry);ks_id[ks_write]<=pipe_out_id;   // K9, K10
                ks_write<=ks_write==KAW'(KS_DEPTH-1) ? '0 : ks_write+1'b1;
            end
            begin : fifo_accounting
                logic pop;
                pop=(write_take && state==WRITE_BODY) || (rx_take && rx_beat<=16);
                if(pop) begin ks_mem[ks_read]<='0;ks_par[ks_read]<='0;ks_id[ks_read]<='0;ks_read<=ks_read==KAW'(KS_DEPTH-1) ? '0 : ks_read+1'b1;end
                ks_count<=ks_count+KW'(ks_push)-KW'(pop);
                in_flight<=in_flight+KW'(gen_issue)-KW'(pipe_out_valid);
            end
            case(state)
                UNBOUND, IDLE: if(binding) state<=IDLE;
                else if(append_valid && append_ready) begin
                    owner<=append_slot;
                    layer_q<=append_layer;position_q<=append_position;
                    job_par<=^{append_slot,append_layer,append_position};             // K12
                    chk_q<=frow64(append_key,append_value,append_position);           // K14
                    for(int i=0;i<8;i++) begin
                        rbuf[0][i]<=append_key[2047-256*i-:256];
                        rbuf[0][8+i]<=append_value[2047-256*i-:256];
                        rbuf_par[0][i]<=par8(append_key[2047-256*i-:256]);       // K10
                        rbuf_par[0][8+i]<=par8(append_value[2047-256*i-:256]);
                    end
                    // Expand the slot's record key once for the whole job (as the PR 252 frame does).
                    rk[0]<=keys[append_slot][255:128];
                    rk_par[0]<=par4(keys[append_slot][255:128]);                  // K7
                    older_key<=keys[append_slot][255:128];
                    current_key<=keys[append_slot][127:0];
                    round_number<=1;rcon<=1;keys_ready<=0;
                    gen_phase<=2'd0;gen_slot<=0;gen_pos<=0;gen_pass<=0;
                    cmd_pos<=0;cmd_pass<=0;cmd_end<=0;rx_pos<=0;rx_pass<=0;rx_beat<=0;
                    outstanding<='0;wbeat<=0;fill_ptr<=0;rel_ptr<=0;
                    state<=SETUP;
                end
                SETUP: begin
                    rk[round_number]<=current_key;
                    rk_par[round_number]<=par4(current_key);                      // K7
                    if(round_number==14) begin
                        keys_ready<=1;older_key<='0;current_key<='0;state<=WRITE_CMD;
                    end else begin
                        current_key<=next_key(older_key,current_key,round_number[0],rcon);
                        older_key<=current_key;
                        if(round_number[0]) rcon<=xt(rcon);
                        round_number<=round_number+1'b1;
                    end
                end
                WRITE_CMD: if(cmd_ready) begin wbeat<=0;state<=WRITE_BODY;end
                WRITE_BODY: if(write_take) begin
                    if(wbeat==0) begin mask_q<=ks_head[255:128];pad_q<=ks_head[127:0];digest<=product_a;mac_acc<={113'd0,position_q};end
                    else digest<=body_digest;
                    wbeat<=wbeat+1'b1;
                    if(wbeat==16) state<=WRITE_TAG;
                end
                WRITE_TAG: begin
                    tag_q<=final_tag;mask_q<='0;digest<='0;
                    cchk_q<=final_block;chk_q<='0;pad_q<='0;mac_acc<='0;           // K14
                    for(int w=0;w<16;w++) begin rbuf[0][w]<='0;rbuf_par[0][w]<='0;end  // the appended plaintext is no longer needed
                    state<=WRITE_LAST;
                end
                WRITE_LAST: if(write_take) begin tag_q<='0;cchk_q<='0;state<=WRITE_ACK;end
                WRITE_ACK: if(ack_valid) state<=SCAN;
                SCAN: begin
                    if(cmd_valid && cmd_ready) begin
                        {cmd_end,cmd_pass,cmd_pos}<=cmd_next;
                    end
                    outstanding<=outstanding+OW'(cmd_valid && cmd_ready)-OW'(rx_take && rx_beat==17);
                    // K1 stage 2, K2, K3: before the beat block, so an operand load on this edge wins over the clear.
                    if(check_pending) begin
                        if(tag_stage2 && btok[check_buf]==TOK_OK) begin
                            // The tag passed twice (a failure is a fault and takes the branch above instead).
                            bstate[check_buf]<=VERIFIED;check_calc<='0;check_recv<='0;
                        end else check_pending<=1;   // K2: stays pending, so bad_tag faults again next clock
                    end
                    if(rx_take) begin
                        rx_beat<=rx_beat==17 ? 5'd0 : rx_beat+1'b1;
                        if(rx_beat==0) begin
                            bstate[fill_ptr]<=FILLING;bpos[fill_ptr]<=rx_pos;bpass[fill_ptr]<=rx_pass;
                            bmeta_par[fill_ptr]<=^{rx_pos,rx_pass};                     // K10
                            mask_q<=ks_head[255:128];pad_q<=ks_head[127:0];digest<=product_a;mac_acc<={113'd0,rx_pos};
                        end else if(rx_beat<=16) begin
                            rbuf[fill_ptr][4'(rx_beat-1'b1)]<=read_data ^ ks_head;
                            rbuf_par[fill_ptr][4'(rx_beat-1'b1)]<=par8(read_data) ^ ks_head_par;   // K10: predicted
                            digest<=body_digest;
                        end else begin
                            check_calc<=final_tag;check_recv<=read_data[255:128];
                            check_pending<=1;check_buf<=fill_ptr;
                            btok[fill_ptr]<=tag_stage1 ? TOK_OK : 8'h00;                  // K1 stage 1
                            bchk[fill_ptr]<=read_data[127:0] ^ pad_q;pad_q<='0;              // K14
                            bmac[fill_ptr]<=mac_acc[127:64];mac_acc<='0;
                            mask_q<='0;digest<='0;
                            fill_ptr<=fill_ptr==RBW'(RB-1) ? '0 : fill_ptr+1'b1;
                            {rx_pass,rx_pos}<=rx_next[15:0];
                        end
                    end
                    if(row_take) begin
                        bstate[rel_ptr]<=FREE;btok[rel_ptr]<=8'h00;bchk[rel_ptr]<='0;bmac[rel_ptr]<='0;bpass[rel_ptr]<=0;bpos[rel_ptr]<='0;bmeta_par[rel_ptr]<=0;
                        for(int w=0;w<16;w++) begin rbuf[rel_ptr][w]<='0;rbuf_par[rel_ptr][w]<='0;end
                        rel_ptr<=rel_ptr==RBW'(RB-1) ? '0 : rel_ptr+1'b1;
                        if(finish) begin completed<=1;state<=IDLE;end
                    end
                end
                default: ;
            endcase
        end
        // Last, so that it wins over every other assignment on the same edge.
        if(wipe) begin
            for(int b=0;b<RB;b++) begin
                bstate[b]<=FREE;btok[b]<=8'h00;bpos[b]<='0;bchk[b]<='0;bmac[b]<='0;
                for(int w=0;w<16;w++) begin rbuf[b][w]<='0;rbuf_par[b][w]<='0;end
            end
            bpass<='0;bmeta_par<='0;
            for(int i=0;i<KS_DEPTH;i++) begin ks_mem[i]<='0;ks_par[i]<='0;ks_id[i]<='0;end
            for(int i=0;i<15;i++) begin rk[i]<='0;rk_par[i]<='0;end
            older_key<='0;current_key<='0;hash_key<='0;hash_key2<='0;
            digest<='0;mask_q<='0;tag_q<='0;check_calc<='0;check_recv<='0;
            chk_q<='0;pad_q<='0;cchk_q<='0;mac_key<='0;mac_key2<='0;mac_acc<='0;   // K14
            keys_ready<=0;h_seen<=0;h_ready<=0;in_flight<='0;ks_count<='0;ks_write<='0;ks_read<='0;
            gen_phase<=2'd3;outstanding<='0;cmd_end<=1;
        end
    end
endmodule
