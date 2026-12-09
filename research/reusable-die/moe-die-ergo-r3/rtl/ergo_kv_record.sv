// ergo_kv_record: K/V record protection for the Ergo streaming die (revision 2).
//
// Derived from the hardened tree's rank_kv_history.sv (k3-lka1-z2s-fh r4, byte-identical copy in
// ../copied/hardened/). The record scheme is the hardened one: AES-256-GCM per record under the on-die record
// key (kv_record_kdf, instantiated unchanged), a nonce that is unique per record under one key, the header as
// AAD, the K14 check block inside the record, verify before release, the freshness rules and the zeroization.
// kv_aes256_pipe is instantiated unchanged. NO NEW SECURITY MECHANISM IS ADDED. What the streaming die changes
// (KV-RECORD.md has the delta table with risks and the K1-K14 table):
//   E1 Record = 5 beats of 512 bits (320 B) instead of 18 beats of 256 bits (576 B): 4 beats of row ciphertext
//      and one beat {tag, check block, header, zero}. The header moves from the first beat to the last.
//   E2 K and V are separate records (the memory architecture D9). The kind bit is in the nonce and in the header (AAD).
//   E3 The user slot (the memory architecture D12) is in the nonce and in the header. The tape bit is gone.
//   E4 One opener per HBM lane (ergo_kv_open) and one sealer (ergo_kv_seal), with the key state they share in
//      ergo_kv_ctx: one expanded key, H..H^4, M..M^4 and the slot table {bound, generation} per die.
//   E5 Round keys and hash keys live from the first bind to the last unbind, a clear or a fault, not for one job.
//   E6 Records to read are announced by descriptors (slot, layer, kind, position) from the lane's region walk,
//      ahead of the data, instead of being derived from one append position.
//   E7 Keystream and GHASH run four blocks per clock (two kv_aes256_pipe, four multipliers) for a 512-bit beat.
//   E8 The opener holds the session's keystream read-ahead in a FIFO of whole beats.
//   E9-E13: KV-RECORD.md (no record bus here, next_position per slot and layer, the pipe pair check, a stream that
//      stops, and a released slot's rows in flight, which are zeroed without being shown).
//
// Byte order. A beat carries 64 bytes in memory order, byte k at bits [8k+7:8k] (as ergo_page_open). GCM
// block j of a beat is bytes 16j..16j+15. Inside the modules a GCM block is a 128-bit value with its first
// byte at bits [127:120] (qwen_gcm_math, qwen_aes256_math); bswap128 converts.
//
// Record (320 bytes, 5 beats):
//   bytes   0..255  row ciphertext, 16 blocks, block i under counter i+2        (beats 0-3)
//   bytes 256..271  GCM tag                                                     (beat 4, bytes 0..15)
//   bytes 272..287  check block ciphertext, counter 18 (K14: mac || frow)       (beat 4, bytes 16..31)
//   bytes 288..303  header = AAD: generation, {kind, layer}, {slot, rank}, position, each a little-endian u32
//   bytes 304..319  zero
//   nonce (96 bits) = "KV" || generation[31:0] || {0, position[19:16], rank[2:0]} || layer[7:0] || position[15:0] ||
//                     slot[7:0] || kind[7:0]
//   POSITION IS 20 BITS (revision 3, revision 3; Ergo's limit is 1,048,576 positions). Revision 2 had 15: its
//   nonce byte 6 was {00000, rank} and bytes 8..9 {0, position[14:0]}, so every record of a position below
//   32,768 has the same bytes as before. The fields of the nonce stay disjoint, so it is still one nonce per
//   (key, generation, rank, layer, kind, slot, position). The header's position word (bytes 300..303, little-
//   endian u32) and the check block's Y0 and fold take the 20 bits as a number.
//   GCM: J0 = nonce || 1; AAD 16 bytes; plaintext 272 bytes (row || check); lengths block {128, 2176}.
//   check = mac (8 bytes) || frow (8 bytes). mac = Y[127:64], Y0 = position, Y <- (Y ^ P_i).M over the 16
//   plaintext blocks, M = AES_K(0^127 || 1). frow = fold64(row, position).

package ergo_kv_pkg;
    localparam int POSW=20;                                                 // position field of a record
    localparam logic [7:0] TOK_OK=8'hA5;                                    // K1
    localparam logic [7:0] B_FREE=8'h00, B_FILLING=8'h0F, B_VERIFIED=8'hF0; // K4
    localparam logic [127:0] LENGTHS={64'd128,64'd2176};                    // 128 AAD bits, 2048 + 128 ciphertext bits
    function automatic logic [127:0] bswap128(input logic [127:0] x);
        for (int i = 0; i < 16; i++) bswap128[8*i +: 8] = x[127-8*i -: 8];
    endfunction
    function automatic logic [15:0] par16(input logic [511:0] x);
        for (int i = 0; i < 16; i++) par16[i] = ^x[32*i +: 32];
    endfunction
    function automatic logic [3:0] par4(input logic [127:0] x);
        for (int i = 0; i < 4; i++) par4[i] = ^x[32*i +: 32];
    endfunction
    function automatic logic [31:0] little32(input logic [31:0] n);
        little32={n[7:0],n[15:8],n[23:16],n[31:24]};
    endfunction
    function automatic logic [127:0] header_of(input logic [31:0] generation, input logic [2:0] rank,
            input logic [7:0] slot, input logic [7:0] layer, input logic kind, input logic [POSW-1:0] position);
        return {little32(generation),little32({15'd0,kind,8'd0,layer}),
                little32({16'd0,slot,5'd0,rank}),little32({12'd0,position})};
    endfunction
    function automatic logic [95:0] nonce_of(input logic [31:0] generation, input logic [2:0] rank,
            input logic [7:0] slot, input logic [7:0] layer, input logic kind, input logic [POSW-1:0] position);
        return {16'h4b56,generation,1'b0,position[19:16],rank,layer,position[15:0],slot,7'd0,kind};
    endfunction
    // K14 public fold: the 32 64-bit chunks of the row, chunk j rotated left by j, XORed with the position.
    function automatic logic [63:0] fold64(input logic [2047:0] x, input logic [POSW-1:0] pos);
        logic [63:0] a, c;
        a = {44'd0, pos};
        for (int j = 0; j < 32; j++) begin
            c = x[64*j +: 64];
            a ^= j == 0 ? c : ((c << j) | (c >> (64 - j)));
        end
        return a;
    endfunction
    // K9: the low 8 bits of a keystream entry's ID (the entry adds {written, beat}).
    function automatic logic [7:0] idlow_of(input logic seal, input logic [7:0] slot, input logic [7:0] layer,
            input logic kind, input logic [POSW-1:0] pos);
        return {seal,kind,pos[2:0],^pos[POSW-1:3],^layer,^slot};
    endfunction
    function automatic logic desc_parity(input logic [7:0] slot, input logic [7:0] layer, input logic kind,
            input logic [POSW-1:0] pos);
        return ^{slot,layer,kind,pos};
    endfunction
endpackage

// ---------------------------------------------------------------------------------------------------------
// ergo_kv_ks: keystream for one record at a time, read ahead of its data. Per record: four beats of CTR
// keystream (counters 2..17) and one entry {E(J0), E(nonce || 18)} (tag mask and check pad), through two
// kv_aes256_pipe in lockstep. Entries are stored in beat memory order with an ID (K9) and 16 parity bits (K10).
module ergo_kv_ks import ergo_kv_pkg::*; #(parameter int FOLD=1, parameter int KS_DEPTH=10)(
    input  logic clk, wipe, keys_ready,
    input  logic [1919:0] round_keys,
    input  logic req_valid, output logic req_ready,
    input  logic [95:0] req_nonce, input logic [7:0] req_idlow,
    output logic head_valid, output logic [511:0] head, output logic [15:0] head_par, output logic [11:0] head_id,
    input  logic pop,
    output logic bad
);
    localparam int KW=$clog2(KS_DEPTH+1)+1;
    localparam int KAW=KS_DEPTH>1 ? $clog2(KS_DEPTH) : 1;
`ifndef SYNTHESIS
    initial if (KS_DEPTH < 5) $fatal(1, "ergo_kv_ks: KS_DEPTH must hold one record (5 entries)");
`endif
    logic g_valid;
    logic [2:0] g;                 // 0..3 stream beats, 4 = {E(J0), E(nonce || 18)}
    logic [95:0] nonce_q;
    logic [7:0] idlow_q;
    logic [KW-1:0] in_flight, ks_count;
    logic [KAW-1:0] ks_write, ks_read;
    logic [511:0] ks_mem[KS_DEPTH];
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [15:0] ks_par[KS_DEPTH];   // K10
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [11:0] ks_id[KS_DEPTH];    // K9
    wire stream=g!=3'd4;
    wire [31:0] counter=32'd2+{27'd0,g,2'b00};
    wire [255:0] block_a=stream ? {nonce_q,counter,nonce_q,counter+32'd1} : {nonce_q,32'd1,nonce_q,32'd18};
    wire [255:0] block_b={nonce_q,counter+32'd2,nonce_q,counter+32'd3};
    wire room=(in_flight+ks_count) < KW'(KS_DEPTH);
    logic ready_a, ready_b, valid_a, valid_b, parity_a, parity_b;
    logic [255:0] out_a, out_b;
    logic [12:0] tag_a, tag_b;
    wire issue=keys_ready && g_valid && room && ready_a && ready_b;
    wire [12:0] issue_tag={stream,1'b1,g,idlow_q};
    assign req_ready=keys_ready && !wipe && (!g_valid || (issue && !stream));
    kv_aes256_pipe #(.FOLD(FOLD),.TAGW(13)) aes_a(.clk,.clear(wipe),.round_keys,.in_valid(issue),.in_ready(ready_a),
        .in_block(block_a),.in_tag(issue_tag),.out_valid(valid_a),.out_block(out_a),.out_tag(tag_a),.parity_error(parity_a));
    kv_aes256_pipe #(.FOLD(FOLD),.TAGW(13)) aes_b(.clk,.clear(wipe),.round_keys,.in_valid(issue && stream),.in_ready(ready_b),
        .in_block(block_b),.in_tag(issue_tag),.out_valid(valid_b),.out_block(out_b),.out_tag(tag_b),.parity_error(parity_b));
    // Beat memory order: bytes 0..15 are the block of the lowest counter.
    wire [511:0] entry={bswap128(out_b[127:0]),bswap128(out_b[255:128]),bswap128(out_a[127:0]),bswap128(out_a[255:128])};
    assign head_valid=ks_count!=0;
    assign head=ks_mem[ks_read];
    assign head_par=ks_par[ks_read];
    assign head_id=ks_id[ks_read];
    // K8: stage parity and phase rail of both pipes. K9: the two pipes must deliver the same entry together; a
    // disagreement is registered (the pipes' valids depend on `wipe`), so it faults in the clock in which the
    // entry it wrote could first be used, and the entry is wiped unused.
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic pair_bad_q;
    wire pair_bad=(valid_b && !valid_a) || (valid_a && valid_b!=tag_a[12]) || (valid_a && valid_b && tag_a!=tag_b);
    assign bad=parity_a || parity_b || pair_bad_q;
`ifndef SYNTHESIS
    logic residue_probe /*verilator public_flat_rd*/;
    always_comb begin
        residue_probe = aes_a.residue_probe || aes_b.residue_probe || g_valid || |nonce_q;
        for (int i = 0; i < KS_DEPTH; i++) residue_probe |= |ks_mem[i] || |ks_par[i] || |ks_id[i];
    end
`endif
    always_ff @(posedge clk) begin
        pair_bad_q<=pair_bad;
        if (wipe) begin
            g_valid<=1'b0; g<='0; nonce_q<='0; idlow_q<='0;
            in_flight<='0; ks_count<='0; ks_write<='0; ks_read<='0;
            for (int i = 0; i < KS_DEPTH; i++) begin ks_mem[i]<='0; ks_par[i]<='0; ks_id[i]<='0; end
        end else begin
            if (req_valid && req_ready) begin g_valid<=1'b1; g<='0; nonce_q<=req_nonce; idlow_q<=req_idlow; end
            else if (issue) begin
                if (stream) g<=g+1'b1; else begin g_valid<=1'b0; g<='0; nonce_q<='0; idlow_q<='0; end
            end
            if (valid_a) begin
                ks_mem[ks_write]<=entry; ks_par[ks_write]<=par16(entry); ks_id[ks_write]<=tag_a[11:0];
                ks_write<=ks_write==KAW'(KS_DEPTH-1) ? '0 : ks_write+1'b1;
            end
            if (pop) begin
                // A keystream entry is zeroed when it is used.
                ks_mem[ks_read]<='0; ks_par[ks_read]<='0; ks_id[ks_read]<='0;
                ks_read<=ks_read==KAW'(KS_DEPTH-1) ? '0 : ks_read+1'b1;
            end
            ks_count<=ks_count+KW'(valid_a)-KW'(pop);
            in_flight<=in_flight+KW'(issue)-KW'(valid_a);
        end
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// ergo_kv_ctx: the die's K/V key state. It holds what rank_kv_history held per job and what
// rank_authenticated_attention held around it: the on-die record key source (kv_record_kdf, unchanged), the bind
// generation counter, the slot table, the expanded round keys (K7 parity), H..H^4 and M..M^4, and the latched
// K/V fault. `rotate` of the KDF is !live || FAILED, as in rank_authenticated_attention.
module ergo_kv_ctx import ergo_kv_pkg::*; #(parameter int SLOTS=4)(
    input  logic clk, rst_n, clear, permit,
    input  logic [2:0] rank,
    input  logic [255:0] kv_entropy_seed_emulation,     // FPGA/simulation emulation only (kv_entropy_source)
    input  logic bind_valid, output logic bind_ready, input logic [7:0] bind_slot,
    input  logic [SLOTS-1:0] drop,                      // level: this user's slot is released
    input  logic fault_in,                              // OR of every opener and sealer fault
    output logic live, halt,
    output logic keys_ready, output logic [1919:0] round_keys,
    output logic [127:0] h1, h2, h3, h4, m1, m2, m3, m4,
    output logic [SLOTS-1:0] slot_bound, output logic [SLOTS*32-1:0] slot_generation,
    output logic bind_fire, output logic [7:0] bind_fire_slot,
    output logic key_valid,
    output logic fault
);
    import qwen_aes256_math::*;
    import qwen_gcm_math::mul;
    // K6: extended Hamming (8,4,4) codewords, pairwise distance 4.
    localparam logic [7:0] UNKEYED=8'h1e, EXPAND=8'h2d, HISSUE=8'h33, HWAIT=8'h4b, POWERS=8'h55, READY=8'h66, FAILED=8'haa;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state;
    localparam int SW=SLOTS>1 ? $clog2(SLOTS) : 1;
    assign live=rst_n && !clear && permit;
    assign halt=state==FAILED;
    logic kv_entropy_fault;
    logic [255:0] kv_record_key;
    logic [31:0] kv_generation;
    wire kv_generation_left=kv_generation!=32'hffffffff;
    kv_record_kdf #(.RANK_BITS(3)) record_key_source(.clk,.rst_n,.rotate(!live || state==FAILED),.rank,
        .emulation_seed(kv_entropy_seed_emulation),.key_valid,.record_key(kv_record_key),.entropy_fault(kv_entropy_fault));

    logic [SLOTS-1:0] bound;
    logic [31:0] generations[SLOTS];                      // survive CLEAR and permit loss; reset needs a fresh key
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [SLOTS-1:0] ctx_par;      // K12
    assign slot_bound=bound;
    for (genvar s = 0; s < SLOTS; s++) assign slot_generation[32*s +: 32]=bound[s] ? generations[s] : '0;

    logic [127:0] rk[0:14], older_key, current_key;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [3:0] rk_par[0:14];       // K7
    logic [7:0] rcon;
    logic [3:0] round_number;
    logic [1:0] power_step;
    for (genvar i = 0; i < 15; i++) assign round_keys[1919-128*i -: 128]=rk[i];
    function automatic logic [127:0] next_key(input logic [127:0] older, recent, input logic odd, input logic [7:0] rc);
        logic [31:0] t, a, b, c;
        t = odd ? subword({recent[23:0], recent[31:24]}) ^ {rc,24'd0} : subword(recent[31:0]);
        a = older[127:96] ^ t;
        b = older[95:64] ^ a;
        c = older[63:32] ^ b;
        return {a,b,c,older[31:0] ^ c};
    endfunction

    wire slot_ok=bind_slot<8'(SLOTS);
    wire [SW-1:0] bslot=SW'(bind_slot);
    wire idle=state==UNKEYED || state==READY;
    assign bind_ready=live && idle && key_valid && kv_generation_left && slot_ok && !bound[bslot] && !drop[bslot];
    wire binding=bind_valid && bind_ready;
    wire [31:0] bind_generation=kv_generation+32'd1;
    // K13 (a key with a zero half is refused) and the generation rule of rank_kv_history. While a key is expanded
    // (READY) a later bind must offer that same key: the KDF key changes only through a revocation, which wipes.
    wire bad_bind=binding && (bind_generation<=generations[bslot] || kv_record_key[255:128]=='0 || kv_record_key[127:0]=='0 ||
                              (state==READY && kv_record_key!={rk[0],rk[1]}));
    // H = E(0), M = E(0^127 || 1): one pair through an iterative pipe (FOLD=14), once per key.
    logic h_ready_in, h_valid, h_parity;
    logic [255:0] h_out;
    logic h_tag;
    wire pipe_clear=!live || state==FAILED || state==UNKEYED || fault;
    kv_aes256_pipe #(.FOLD(14),.TAGW(1)) aes_h(.clk,.clear(pipe_clear),.round_keys,.in_valid(state==HISSUE),.in_ready(h_ready_in),
        .in_block({128'd0,128'd1}),.in_tag(1'b1),.out_valid(h_valid),.out_block(h_out),.out_tag(h_tag),.parity_error(h_parity));
    wire [127:0] hx=power_step==2'd0 ? h1 : power_step==2'd1 ? h2 : h3;
    wire [127:0] mx=power_step==2'd0 ? m1 : power_step==2'd1 ? m2 : m3;
    wire [127:0] h_product=mul(hx,h1);
    wire [127:0] m_product=mul(mx,m1);
    assign keys_ready=state==READY && live;

    logic integrity_bad;
    always_comb begin
        integrity_bad=!(state==UNKEYED || state==EXPAND || state==HISSUE || state==HWAIT || state==POWERS ||
                        state==READY || state==FAILED);
        for (int i = 0; i < 15; i++) integrity_bad|=par4(rk[i])!=rk_par[i];                          // K7
        integrity_bad|=h_parity;                                                                      // K8
        for (int s = 0; s < SLOTS; s++) integrity_bad|=bound[s] && (^generations[s])!=ctx_par[s];     // K12
    end
    assign fault=live && (state==FAILED || bad_bind || integrity_bad || kv_entropy_fault || fault_in);
    assign bind_fire=binding && !fault;
    assign bind_fire_slot=bind_fire ? bind_slot : '0;
    wire wipe=!live || fault || (bound=='0 && !bind_fire);   // no key material without a bound slot
`ifndef SYNTHESIS
    logic residue_probe /*verilator public_flat_rd*/;
    always_comb begin
        residue_probe = aes_h.residue_probe || |older_key || |current_key || |h1 || |h2 || |h3 || |h4 || |m1 || |m2 || |m3 || |m4;
        for (int i = 0; i < 15; i++) residue_probe |= |rk[i] || |rk_par[i];
    end
`endif
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            kv_generation<='0;
            for (int s = 0; s < SLOTS; s++) generations[s]<='0;
        end
        if (!live) begin state<=UNKEYED; bound<='0; end
        else if (fault) begin state<=FAILED; bound<='0; end
        else begin
            for (int s = 0; s < SLOTS; s++) if (drop[s]) bound[s]<=1'b0;
            if (bind_fire) begin
                bound[bslot]<=1'b1; generations[bslot]<=bind_generation; ctx_par[bslot]<=^bind_generation;   // K12
                kv_generation<=bind_generation;
            end
            case (state)
                UNKEYED: if (bind_fire) begin
                    // Expand the record key once (rank_kv_history SETUP).
                    rk[0]<=kv_record_key[255:128]; rk_par[0]<=par4(kv_record_key[255:128]);                  // K7
                    older_key<=kv_record_key[255:128]; current_key<=kv_record_key[127:0];
                    round_number<=4'd1; rcon<=8'd1; state<=EXPAND;
                end
                EXPAND: begin
                    rk[round_number]<=current_key; rk_par[round_number]<=par4(current_key);
                    if (round_number==4'd14) begin older_key<='0; current_key<='0; state<=HISSUE; end
                    else begin
                        current_key<=next_key(older_key,current_key,round_number[0],rcon);
                        older_key<=current_key;
                        if (round_number[0]) rcon<=xt(rcon);
                        round_number<=round_number+1'b1;
                    end
                end
                HISSUE: if (h_ready_in) state<=HWAIT;
                HWAIT: if (h_valid) begin h1<=h_out[255:128]; m1<=h_out[127:0]; power_step<=2'd0; state<=POWERS; end
                POWERS: begin
                    case (power_step)
                        2'd0: begin h2<=h_product; m2<=m_product; end
                        2'd1: begin h3<=h_product; m3<=m_product; end
                        default: begin h4<=h_product; m4<=m_product; state<=READY; end
                    endcase
                    power_step<=power_step+1'b1;
                end
                default: ;
            endcase
            if (bound=='0 && !bind_fire && state!=UNKEYED) state<=UNKEYED;
        end
        if (wipe) begin
            for (int i = 0; i < 15; i++) begin rk[i]<='0; rk_par[i]<='0; end
            older_key<='0; current_key<='0; rcon<='0; round_number<='0; power_step<='0;
            h1<='0; h2<='0; h3<='0; h4<='0; m1<='0; m2<='0; m3<='0; m4<='0;
        end
    end
    // Unused in this module: the pipe's tag output.
    wire unused_ok=&{1'b0,h_tag};
endmodule

// ---------------------------------------------------------------------------------------------------------
// ergo_kv_open: one lane's record opener. Descriptors announce the records in stream order; beats follow, one
// per clock at most. A row leaves only after its tag has been compared twice (K1) and its K14 check holds.
// beat_ready is low only while the keystream or the AAD product of the next record is not ready, or both record
// buffers are full; with the descriptor at least 20 clocks ahead of the data it stays high (sim/tb_kv_record.cpp).
module ergo_kv_open import ergo_kv_pkg::*; #(
    parameter int SLOTS=4, parameter int LAYERS=64,
    parameter int FOLD=1,               // clocks per keystream beat: 1 keeps up with one beat per clock
    parameter int KS_DEPTH=20,          // keystream entries, in the pipes or stored (5 per record; >= 16 for one beat per clock)
    parameter int DESC_DEPTH=8,         // records announced and not yet received
    parameter int RECORD_BUFFERS=2      // provisional/verified record buffers (>= 2)
)(
    input  logic clk, live, halt,
    input  logic [2:0] rank,
    input  logic keys_ready, input logic [1919:0] round_keys,
    input  logic [127:0] h1, h2, h3, h4, m1, m2, m3, m4,
    input  logic [SLOTS-1:0] slot_bound, input logic [SLOTS*32-1:0] slot_generation,
    input  logic desc_valid, output logic desc_ready,
    input  logic [7:0] desc_slot, desc_layer, input logic desc_kind, input logic [POSW-1:0] desc_position,
    input  logic desc_par,              // K12: ^{slot, layer, kind, position}, made where the descriptor is made
    input  logic beat_valid, output logic beat_ready, input logic [511:0] beat_data, input logic beat_last, beat_error,
    // Revision 3 (revision 3): beat_ready without this clock's fault term. It depends on registered state only, so a
    // source whose beat_valid itself depends on the ready of all lanes (the die's lockstep consumer) can use it
    // without a combinational loop. A beat offered on beat_can in a clock in which this opener faults is not taken.
    output logic beat_can,
    output logic row_valid, input logic row_ready, output logic [2047:0] row_data,
    output logic [7:0] row_slot, row_layer, output logic row_kind, output logic [POSW-1:0] row_position,
    // Revision 3 (revision 3): the label the consumer expects of this lane's next row, and whether the buffer being released
    // has it, from registers (the labels above are gated by row_valid; see row_label_ok below).
    input  logic [7:0] exp_slot, exp_layer, input logic exp_kind, input logic [POSW-1:0] exp_position,
    output logic row_label_ok,
    output logic fault
);
    import qwen_gcm_math::mul;
`ifndef SYNTHESIS
    initial if (RECORD_BUFFERS < 2 || DESC_DEPTH < 2) $fatal(1, "ergo_kv_open: bad parameters");
`endif
    localparam int RB=RECORD_BUFFERS;
    localparam int RBW=$clog2(RB);
    localparam int D=DESC_DEPTH;
    localparam int DW=$clog2(D);
    localparam int DCW=$clog2(D+1);
    localparam int SW=SLOTS>1 ? $clog2(SLOTS) : 1;
    localparam logic [7:0] O_RUN=8'h2d, O_FAILED=8'haa;                     // K6
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] ostate;

    // ---- Descriptors (E6).
    logic [31:0] d_gen[D];
    logic [7:0] d_slot[D], d_layer[D];
    logic [POSW-1:0] d_pos[D];
    logic [D-1:0] d_kind;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [D-1:0] d_par;                // K12
    logic [DW-1:0] d_wr, d_gp, d_rp;
    logic [DCW-1:0] d_cnt, d_gcnt;      // announced and not yet received; announced and keystream not yet requested
    function automatic logic [DW-1:0] dinc(input logic [DW-1:0] p);
        return p==DW'(D-1) ? '0 : p+1'b1;
    endfunction
    wire desc_can=keys_ready && d_cnt<DCW'(D);
    wire desc_legal=desc_slot<8'(SLOTS) && desc_layer<8'(LAYERS) && slot_bound[SW'(desc_slot)] &&
                    desc_par==desc_parity(desc_slot,desc_layer,desc_kind,desc_position);
    wire bad_desc=desc_valid && desc_can && !desc_legal;

    // ---- Keystream read-ahead (E8).
    logic ks_req_ready, ks_valid, ks_bad;
    logic [511:0] ks_head;
    logic [15:0] ks_head_par;
    logic [11:0] ks_head_id;
    wire ks_req_valid=d_gcnt!=0;
    wire [95:0] gen_nonce=nonce_of(d_gen[d_gp],rank,d_slot[d_gp],d_layer[d_gp],d_kind[d_gp],d_pos[d_gp]);
    wire [7:0] gen_idlow=idlow_of(1'b0,d_slot[d_gp],d_layer[d_gp],d_kind[d_gp],d_pos[d_gp]);
    wire wipe;
    wire rx_take;
    ergo_kv_ks #(.FOLD(FOLD),.KS_DEPTH(KS_DEPTH)) ks(.clk,.wipe,.keys_ready,.round_keys,
        .req_valid(ks_req_valid),.req_ready(ks_req_ready),.req_nonce(gen_nonce),.req_idlow(gen_idlow),
        .head_valid(ks_valid),.head(ks_head),.head_par(ks_head_par),.head_id(ks_head_id),.pop(rx_take),.bad(ks_bad));
    wire req_take=ks_req_valid && ks_req_ready;

    // ---- Record buffers: a ring of provisional (FILLING) and tag-checked (VERIFIED) rows.
    logic [511:0] rbuf[RB][4];
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] bstate[RB];             // K4
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] btok[RB];               // K1
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [15:0] rbuf_par[RB][4];       // K10
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [RB-1:0] bmeta_par;           // K10/K12
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic bad_release_q;                // K5
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [127:0] bchk[RB];             // K14: decrypted check
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [63:0] bmac[RB];              // K14: MAC computed on read
    logic [7:0] bslot[RB], blayer[RB];
    logic [POSW-1:0] bpos[RB];
    logic [31:0] bgen[RB];
    logic [RB-1:0] bkind;
    logic [RBW-1:0] fill_ptr, rel_ptr;
    // Copies of rel_ptr for the reads of the buffer being released (revision 3, timing of the paths between units: rel_ptr
    // alone drove the 2,048-bit read and the check registers, about 2.5 k loads, 351 ps of buffers at 16 lanes). Copies
    // 0 to 7 each select a 256-bit eighth of the row, 8 selects bchk and bmac, 9 the other registers of the buffer.
    // Each copy steps from its own value when rel_ptr steps and is zeroed with it, so all equal rel_ptr in every clock
    // (a self-referencing step, which synthesis does not merge); rel_ptr itself addresses only the release's writes.
    // A copy that differs from rel_ptr is an integrity fault (K10).
    localparam int RPC=10;
    logic [RPC*RBW-1:0] rp_c;
    wire [RBW-1:0] rp_chk=rp_c[RBW*8 +: RBW], rp_meta=rp_c[RBW*9 +: RBW];
    function automatic logic [RBW-1:0] binc(input logic [RBW-1:0] p);
        return p==RBW'(RB-1) ? '0 : p+1'b1;
    endfunction

    // ---- GHASH, MAC and tag registers.
    logic [127:0] digest, mac_acc;
    logic armed;                        // digest holds header.H of the record at d_rp
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [127:0] check_calc, check_recv;   // K1 operand copies
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic check_pending;
    logic [RBW-1:0] check_buf;
    logic [2:0] rx_beat;                // 0..3 row beats, 4 tag beat

    wire rx_have=d_cnt!=0;
    wire is_tag=rx_beat==3'd4;
    wire [127:0] rx_header=header_of(d_gen[d_rp],rank,d_slot[d_rp],d_layer[d_rp],d_kind[d_rp],d_pos[d_rp]);
    // Internal readiness, independent of the fault gate (no combinational loop through beat_ready).
    wire rx_can=keys_ready && armed && rx_have && ks_valid && (rx_beat!=3'd0 || bstate[fill_ptr]==B_FREE);
    wire rx_offer=beat_valid && rx_can;
    wire wrong_bus=beat_valid && !rx_have;                                       // a beat that no descriptor announced
    wire bad_beat=rx_offer && (beat_error || beat_last!=is_tag || (is_tag && beat_data[511:384]!='0));
    wire bad_header=rx_offer && is_tag && bswap128(beat_data[383:256])!=rx_header;
    wire bad_tag=check_pending && check_calc!=check_recv;
    (* keep *) wire tag_stage2=(~check_calc)==(~check_recv);                     // K1 stage 2
    logic integrity_bad;
    assign fault=live && (ostate==O_FAILED || bad_desc || wrong_bus || bad_beat || bad_header || bad_tag || integrity_bad);
    wire allowed=live && !halt && !fault;
    assign wipe=!live || halt || fault;
    assign desc_ready=allowed && desc_can;
    wire desc_take=desc_valid && desc_ready;
    assign beat_ready=allowed && rx_can;
    assign beat_can=live && !halt && ostate==O_RUN && rx_can;
    assign rx_take=beat_valid && beat_ready;
    wire tag_take=rx_take && is_tag;

    // ---- Rows (K5: two decodes of the same registers; the data follow row_open, not row_valid).
    (* keep *) wire row_open=bstate[rp_meta]==B_VERIFIED && btok[rp_meta]==TOK_OK;
    wire [2047:0] head_row, open_row;
    for (genvar w = 0; w < 4; w++) begin : hrow
        for (genvar h = 0; h < 2; h++) begin : half
            assign head_row[512*w+256*h +: 256]=rbuf[rp_c[RBW*(2*w+h) +: RBW]][w][256*h +: 256];
        end
    end
    assign open_row=row_open ? head_row : '0;
    // K14: the keyed decision from registers, and the public fold recomputed from the row as the release mux shows it.
    (* keep *) wire row_mac_ok=bmac[rp_chk]==bchk[rp_chk][127:64];
    (* keep *) wire row_fold_ok=fold64(open_row,bpos[rp_meta])==bchk[rp_chk][63:0];
    (* keep *) wire row_check_ok=row_mac_ok && row_fold_ok;
    // The slot's release cancels its rows (rank_kv_history cancel_work): a verified row whose slot is no longer bound
    // under the generation it was read for is zeroed without being shown. slot_generation is zero while unbound.
    wire row_live=slot_generation[32*SW'(bslot[rp_meta]) +: 32]==bgen[rp_meta];
    assign row_valid=allowed && bstate[rp_meta]==B_VERIFIED && btok[rp_meta]==TOK_OK && row_check_ok && row_live;
    wire row_cancel=allowed && row_open && row_check_ok && !row_live;
    assign row_data=row_valid ? open_row : '0;
    assign row_slot=row_valid ? bslot[rp_meta] : '0;
    assign row_layer=row_valid ? blayer[rp_meta] : '0;
    assign row_kind=row_valid && bkind[rp_meta];
    assign row_position=row_valid ? bpos[rp_meta] : '0;
    // The same compare as the consumer's of the gated labels, made on the buffer's registers. The consumer uses it only
    // where row_valid is 1 (where the gated labels equal these), so it takes the same decisions, and its join no longer
    // waits for row_valid before the compare (revision 3, the row release across lanes). No label leaves the opener here.
    assign row_label_ok=bslot[rp_meta]==exp_slot && blayer[rp_meta]==exp_layer && bkind[rp_meta]==exp_kind &&
                        bpos[rp_meta]==exp_position;
    wire row_take=(row_valid && row_ready) || row_cancel;

    // ---- Datapath (E7): four GCM blocks per beat.
    (* keep *) wire [511:0] plain=beat_data ^ ks_head;                           // the word written into the buffer
    (* keep *) wire [511:0] mac_plain=beat_data ^ ks_head;                       // K14: the MAC's own XOR
    wire [127:0] mask=bswap128(ks_head[127:0]);                                  // E(J0)
    wire [127:0] pad=bswap128(ks_head[255:128]);                                 // E(nonce || 18)
    wire [127:0] recv_tag=bswap128(beat_data[127:0]);
    wire [127:0] recv_check=bswap128(beat_data[255:128]);                        // C17
    wire [127:0] c0=bswap128(beat_data[127:0]), c1=bswap128(beat_data[255:128]),
                 c2=bswap128(beat_data[383:256]), c3=bswap128(beat_data[511:384]);
    wire [127:0] p0=bswap128(mac_plain[127:0]), p1=bswap128(mac_plain[255:128]),
                 p2=bswap128(mac_plain[383:256]), p3=bswap128(mac_plain[511:384]);
    // The AAD product of the next record uses the third multiplier in the tag beat or in an idle clock.
    // Revision 3 (revision 3): the operand select is made from registers only. It was rx_offer && !is_tag, which put the
    // die's beat_valid (the core's step, from kv_ok's compare of rq_layer) in front of the 128-bit multiply: 1,450 ps
    // from the K/V path's rq_layer read register to digest at 16 lanes (results/20261207-r3-paths-between-units/).
    // g2 is used with the body operands only on a body take, which needs rx_can, so armed && !is_tag; it is used
    // with the header operands on a tag take (is_tag) or on arming (!armed). In every other clock digest keeps its
    // value or is wiped, and g2 is not used.
    wire body_beat=armed && !is_tag;
    // The header operand's record and arm_ok, from registers too. Both were (rx_offer && is_tag) ? ..., the same late
    // input, in front of g2 (1,433 ps at 16 lanes with body_beat fixed) and of digest's select. arm_header is used
    // only as g2's operand, and arm_ok only on a tag take and on arming without a take. A tag take needs rx_can, so
    // armed, and is_tag: the old and new selects are both 1. Arming without a take has !armed, which forces rx_offer
    // to 0: both are 0.
    wire [DW-1:0] arm_ptr=(armed && is_tag) ? dinc(d_rp) : d_rp;
    wire arm_ok=keys_ready && ((armed && is_tag) ? d_cnt>=DCW'(2) : d_cnt>=DCW'(1));
    wire [127:0] arm_header=header_of(d_gen[arm_ptr],rank,d_slot[arm_ptr],d_layer[arm_ptr],d_kind[arm_ptr],d_pos[arm_ptr]);
    wire [127:0] g0=mul(digest ^ (is_tag ? recv_check : c0),is_tag ? h2 : h4);
    wire [127:0] g1=mul(is_tag ? LENGTHS : c1,is_tag ? h1 : h3);
    wire [127:0] g2=mul(body_beat ? c2 : arm_header,body_beat ? h2 : h1);
    wire [127:0] g3=mul(c3,h1);
    wire [127:0] body_digest=g0 ^ g1 ^ g2 ^ g3;
    wire [127:0] final_tag=g0 ^ g1 ^ mask;                                       // (digest ^ C17).H^2 ^ LENGTHS.H ^ E(J0)
    wire [127:0] mac_in=rx_beat==3'd0 ? {108'd0,d_pos[d_rp]} : mac_acc;          // K14: Y0 = position
    wire [127:0] mac_next=mul(mac_in ^ p0,m4) ^ mul(p1,m3) ^ mul(p2,m2) ^ mul(p3,m1);
    (* keep *) wire tag_stage1=final_tag==recv_tag;                              // K1 stage 1

    always_comb begin
        integrity_bad=1'b0;
        for (int b = 0; b < RB; b++) begin
            integrity_bad|=!(bstate[b]==B_FREE || bstate[b]==B_FILLING || bstate[b]==B_VERIFIED);          // K4
            integrity_bad|=!(btok[b]==8'h00 || btok[b]==TOK_OK);
            integrity_bad|=bstate[b]==B_VERIFIED && btok[b]!=TOK_OK;
            integrity_bad|=bstate[b]==B_FREE && btok[b]!=8'h00;
            integrity_bad|=bstate[b]==B_FILLING && btok[b]==TOK_OK && !(check_pending && check_buf==RBW'(b));
        end
        integrity_bad|=!(ostate==O_RUN || ostate==O_FAILED);                                                // K6
        integrity_bad|=ks_bad;                                                                              // K8, K9
        integrity_bad|=bad_release_q;                                                                       // K5
        integrity_bad|=row_open && !row_check_ok;                                                           // K14
        integrity_bad|=check_pending && tag_stage2 && btok[check_buf]!=TOK_OK;                              // K1/K2
        // K9: the keystream entry about to be used belongs to this (record, beat).
        integrity_bad|=rx_offer && ks_head_id!={1'b1,rx_beat,idlow_of(1'b0,d_slot[d_rp],d_layer[d_rp],d_kind[d_rp],d_pos[d_rp])};
        integrity_bad|=rx_offer && rx_beat!=3'd0 && bstate[fill_ptr]!=B_FILLING;                            // K11
        integrity_bad|=rx_beat>3'd4;
        // K12: the descriptors in use.
        integrity_bad|=rx_have && desc_parity(d_slot[d_rp],d_layer[d_rp],d_kind[d_rp],d_pos[d_rp])!=d_par[d_rp];
        integrity_bad|=ks_req_valid && desc_parity(d_slot[d_gp],d_layer[d_gp],d_kind[d_gp],d_pos[d_gp])!=d_par[d_gp];
        // K10: the buffer being released.
        if (bstate[rp_meta]==B_VERIFIED) begin
            for (int w = 0; w < 4; w++) integrity_bad|=par16(head_row[512*w +: 512])!=rbuf_par[rp_meta][w];
            integrity_bad|=desc_parity(bslot[rp_meta],blayer[rp_meta],bkind[rp_meta],bpos[rp_meta])!=bmeta_par[rp_meta];
        end
        for (int i = 0; i < RPC; i++) integrity_bad|=rp_c[RBW*i +: RBW]!=rel_ptr;
    end
`ifndef SYNTHESIS
    // Test-only observation: non-zero while any record buffer, digest, MAC or tag register is non-zero.
    logic residue_probe /*verilator public_flat_rd*/;
    always_comb begin
        residue_probe = ks.residue_probe || |digest || |mac_acc || |check_calc || |check_recv;
        for (int b = 0; b < RB; b++) begin
            residue_probe |= |bchk[b] || |bmac[b] || |bstate[b] || |btok[b];
            for (int w = 0; w < 4; w++) residue_probe |= |rbuf[b][w] || |rbuf_par[b][w];
        end
    end
`endif
    // K5: a take of a row that was not open (a glitch on row_valid) faults on the next clock.
    always_ff @(posedge clk) bad_release_q<=row_valid && row_ready && !row_open;
    always_ff @(posedge clk) begin
        check_pending<=1'b0;
        if (!live) ostate<=O_RUN;
        else if (fault) ostate<=O_FAILED;
        else begin
            if (desc_take) begin
                d_gen[d_wr]<=slot_generation[32*SW'(desc_slot) +: 32];
                d_slot[d_wr]<=desc_slot; d_layer[d_wr]<=desc_layer; d_kind[d_wr]<=desc_kind; d_pos[d_wr]<=desc_position;
                d_par[d_wr]<=desc_par;
                d_wr<=dinc(d_wr);
            end
            if (req_take) d_gp<=dinc(d_gp);
            d_cnt<=d_cnt+DCW'(desc_take)-DCW'(tag_take);
            d_gcnt<=d_gcnt+DCW'(desc_take)-DCW'(req_take);
            // K1 stage 2, K2, K3: before the beat block, so an operand load on this edge wins over the clear.
            if (check_pending) begin
                if (tag_stage2 && btok[check_buf]==TOK_OK) begin
                    bstate[check_buf]<=B_VERIFIED; check_calc<='0; check_recv<='0;
                end else check_pending<=1'b1;   // K2: stays pending, so bad_tag faults again next clock
            end
            if (rx_take) begin
                rx_beat<=is_tag ? 3'd0 : rx_beat+1'b1;
                if (rx_beat==3'd0) begin
                    bstate[fill_ptr]<=B_FILLING;
                    bslot[fill_ptr]<=d_slot[d_rp]; blayer[fill_ptr]<=d_layer[d_rp]; bkind[fill_ptr]<=d_kind[d_rp];
                    bpos[fill_ptr]<=d_pos[d_rp]; bmeta_par[fill_ptr]<=d_par[d_rp]; bgen[fill_ptr]<=d_gen[d_rp];
                end
                if (!is_tag) begin
                    rbuf[fill_ptr][rx_beat[1:0]]<=plain;
                    rbuf_par[fill_ptr][rx_beat[1:0]]<=par16(beat_data) ^ ks_head_par;      // K10: predicted
                    digest<=body_digest; mac_acc<=mac_next;
                end else begin
                    check_calc<=final_tag; check_recv<=recv_tag;
                    check_pending<=1'b1; check_buf<=fill_ptr;
                    btok[fill_ptr]<=tag_stage1 ? TOK_OK : 8'h00;                           // K1 stage 1
                    bchk[fill_ptr]<=recv_check ^ pad;                                      // K14
                    bmac[fill_ptr]<=mac_acc[127:64]; mac_acc<='0;
                    fill_ptr<=binc(fill_ptr);
                    d_rp<=dinc(d_rp);
                    armed<=arm_ok; digest<=arm_ok ? g2 : '0;
                end
            end else if (!armed && arm_ok) begin armed<=1'b1; digest<=g2; end
            if (row_take) begin
                // A released buffer is zeroed when its row is taken.
                bstate[rel_ptr]<=B_FREE; btok[rel_ptr]<=8'h00; bchk[rel_ptr]<='0; bmac[rel_ptr]<='0;
                bslot[rel_ptr]<='0; blayer[rel_ptr]<='0; bkind[rel_ptr]<=1'b0; bpos[rel_ptr]<='0; bmeta_par[rel_ptr]<=1'b0;
                bgen[rel_ptr]<='0;
                for (int w = 0; w < 4; w++) begin rbuf[rel_ptr][w]<='0; rbuf_par[rel_ptr][w]<='0; end
                rel_ptr<=binc(rel_ptr);
                for (int i = 0; i < RPC; i++) rp_c[RBW*i +: RBW]<=binc(rp_c[RBW*i +: RBW]);
            end
        end
        // Last, so that it wins over every other assignment on the same edge.
        if (wipe) begin
            for (int b = 0; b < RB; b++) begin
                bstate[b]<=B_FREE; btok[b]<=8'h00; bchk[b]<='0; bmac[b]<='0; bslot[b]<='0; blayer[b]<='0; bpos[b]<='0;
                bgen[b]<='0;
                for (int w = 0; w < 4; w++) begin rbuf[b][w]<='0; rbuf_par[b][w]<='0; end
            end
            bkind<='0; bmeta_par<='0; fill_ptr<='0; rel_ptr<='0; rp_c<='0;
            for (int i = 0; i < D; i++) begin d_gen[i]<='0; d_slot[i]<='0; d_layer[i]<='0; d_pos[i]<='0; end
            d_kind<='0; d_par<='0; d_wr<='0; d_gp<='0; d_rp<='0; d_cnt<='0; d_gcnt<='0;
            digest<='0; mac_acc<='0; armed<=1'b0; check_calc<='0; check_recv<='0; check_buf<='0; rx_beat<='0;
        end
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// ergo_kv_seal: seals one position's K row and V row as two records (K first). next_position admits each
// (slot, layer, position) once per bind, as rank_kv_history does, so no nonce is used twice under one key.
// A write that is cancelled leaves the slot unbound: the only cancels are a clear, permit loss, a fault (all
// slots are unbound by ergo_kv_ctx) and the slot's own release.
module ergo_kv_seal import ergo_kv_pkg::*; #(
    parameter int SLOTS=4, parameter int LAYERS=64,
    parameter int FOLD=2,               // clocks per keystream beat (must divide 14)
    parameter int KS_DEPTH=5
)(
    input  logic clk, live, halt,
    input  logic [2:0] rank,
    input  logic keys_ready, input logic [1919:0] round_keys,
    input  logic [127:0] h1, h2, h3, h4, m1, m2, m3, m4,
    input  logic [SLOTS-1:0] slot_bound, input logic [SLOTS*32-1:0] slot_generation,
    input  logic bind_fire, input logic [7:0] bind_fire_slot,
    input  logic append_valid, output logic append_ready,
    input  logic [7:0] append_slot, append_layer, input logic [POSW-1:0] append_position,
    input  logic [2047:0] append_key, append_value,
    output logic cmd_valid, input logic cmd_ready,
    output logic [7:0] cmd_slot, cmd_layer, output logic cmd_kind, output logic [POSW-1:0] cmd_position,
    output logic write_valid, input logic write_ready, output logic [511:0] write_data, output logic write_last,
    input  logic ack_valid, ack_error, output logic ack_ready,
    output logic done, fault,
    output logic busy                   // revision 3 (revision 3): a job is in the sealer (observation of the state)
);
    import qwen_gcm_math::mul;
    localparam int SW=SLOTS>1 ? $clog2(SLOTS) : 1;
    localparam int LW=$clog2(LAYERS);
    // K6: extended Hamming (8,4,4) codewords, pairwise distance 4.
    localparam logic [7:0] IDLE=8'h2d, KS_REQ=8'h33, WRITE_CMD=8'h4b, WRITE_BODY=8'h55, WRITE_TAG=8'h66,
                           WRITE_LAST=8'h78, WRITE_ACK=8'h87, FAILED=8'haa;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state;
    logic [7:0] slot_q, layer_q;
    logic [POSW-1:0] position_q;
    logic kind_q;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic job_par;                        // K12
    logic [POSW:0] next_position[SLOTS][LAYERS];      // one bit more than a position: the count after the last one matches none
    logic [511:0] rbuf[8];                                                  // 0..3 the K row, 4..7 the V row
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [15:0] rbuf_par[8];              // K10
    logic [63:0] chk_q[2];                                                  // K14: frow of each appended row
    logic [127:0] digest, mac_acc, tag_q, cchk_q;
    logic [1:0] wbeat;
    logic completed;

    wire idle=state==IDLE;
    assign busy=!idle;
    wire slot_ok=append_slot<8'(SLOTS);
    wire [SW-1:0] aslot=SW'(append_slot);
    wire append_offer=idle && keys_ready && slot_ok && slot_bound[aslot];
    wire bad_append=append_offer && append_valid && (append_layer>=8'(LAYERS) ||
                     next_position[aslot][LW'(append_layer)]!={1'b0,append_position});
    wire [SW-1:0] qslot=SW'(slot_q);
    wire cancel_work=!idle && state!=FAILED && !slot_bound[qslot];          // the slot was released under the job
    wire [31:0] generation=slot_generation[32*qslot +: 32];
    wire [127:0] header=header_of(generation,rank,slot_q,layer_q,kind_q,position_q);
    wire [95:0] nonce=nonce_of(generation,rank,slot_q,layer_q,kind_q,position_q);
    wire [7:0] idlow=idlow_of(1'b1,slot_q,layer_q,kind_q,position_q);

    logic ks_req_ready, ks_valid, ks_bad;
    logic [511:0] ks_head;
    logic [15:0] ks_head_par;
    logic [11:0] ks_head_id;
    wire wipe;
    wire ks_pop;
    ergo_kv_ks #(.FOLD(FOLD),.KS_DEPTH(KS_DEPTH)) ks(.clk,.wipe,.keys_ready,.round_keys,
        .req_valid(state==KS_REQ),.req_ready(ks_req_ready),.req_nonce(nonce),.req_idlow(idlow),
        .head_valid(ks_valid),.head(ks_head),.head_par(ks_head_par),.head_id(ks_head_id),.pop(ks_pop),.bad(ks_bad));

    wire [2:0] row_word={kind_q,wbeat};
    wire [511:0] plain=rbuf[row_word];
    wire [511:0] cipher=plain ^ ks_head;
    wire write_body_valid=state==WRITE_BODY && ks_valid;
    logic integrity_bad;
    always_comb begin
        integrity_bad=!(state==IDLE || state==KS_REQ || state==WRITE_CMD || state==WRITE_BODY || state==WRITE_TAG ||
                        state==WRITE_LAST || state==WRITE_ACK || state==FAILED);                           // K6
        integrity_bad|=ks_bad;                                                                             // K8, K9
        integrity_bad|=write_body_valid && ks_head_id!={1'b1,1'b0,wbeat,idlow};                            // K9
        integrity_bad|=state==WRITE_TAG && ks_valid && ks_head_id!={1'b1,3'd4,idlow};
        integrity_bad|=!idle && state!=FAILED && desc_parity(slot_q,layer_q,1'b0,position_q)!=job_par;     // K12
        integrity_bad|=write_body_valid && par16(cipher)!=(rbuf_par[row_word] ^ ks_head_par);              // K10
    end
    assign fault=live && !cancel_work && (state==FAILED || bad_append || integrity_bad ||
                                          (state==WRITE_ACK && ack_valid && ack_error));
    wire allowed=live && !halt && !cancel_work && !fault;
    // The job's last acknowledge: its registers are wiped on that edge (rank_kv_history `finish`).
    wire finish=state==WRITE_ACK && ack_valid && !ack_error && kind_q;
    assign wipe=!live || halt || cancel_work || fault || finish;
    assign append_ready=allowed && append_offer;
    assign cmd_valid=allowed && state==WRITE_CMD;
    assign cmd_slot=cmd_valid ? slot_q : '0;
    assign cmd_layer=cmd_valid ? layer_q : '0;
    assign cmd_kind=cmd_valid && kind_q;
    assign cmd_position=cmd_valid ? position_q : '0;
    assign write_valid=allowed && (write_body_valid || state==WRITE_LAST);
    assign write_last=write_valid && state==WRITE_LAST;
    assign write_data=!write_valid ? '0 : state==WRITE_LAST ? {128'd0,bswap128(header),bswap128(cchk_q),bswap128(tag_q)} : cipher;
    wire write_take=write_valid && write_ready;
    wire tag_step=allowed && state==WRITE_TAG && ks_valid;
    assign ks_pop=(write_take && state==WRITE_BODY) || tag_step;
    assign ack_ready=allowed && state==WRITE_ACK;
    assign done=allowed && completed;

    // GHASH and MAC, four blocks per beat (E7).
    wire [127:0] mask=bswap128(ks_head[127:0]);
    wire [127:0] pad=bswap128(ks_head[255:128]);
    wire [127:0] c0=bswap128(cipher[127:0]), c1=bswap128(cipher[255:128]),
                 c2=bswap128(cipher[383:256]), c3=bswap128(cipher[511:384]);
    wire [127:0] p0=bswap128(plain[127:0]), p1=bswap128(plain[255:128]),
                 p2=bswap128(plain[383:256]), p3=bswap128(plain[511:384]);
    wire is_tag=state==WRITE_TAG;
    wire is_body=state==WRITE_BODY;
    wire [127:0] final_block={mac_acc[127:64],chk_q[kind_q]} ^ pad;         // K14: C17
    wire [127:0] g0=mul(digest ^ (is_tag ? final_block : c0),is_tag ? h2 : h4);
    wire [127:0] g1=mul(is_tag ? LENGTHS : c1,is_tag ? h1 : h3);
    wire [127:0] g2=mul(is_body ? c2 : header,is_body ? h2 : h1);
    wire [127:0] g3=mul(c3,h1);
    wire [127:0] body_digest=g0 ^ g1 ^ g2 ^ g3;
    wire [127:0] final_tag=g0 ^ g1 ^ mask;
    wire [127:0] mac_in=wbeat==2'd0 ? {108'd0,position_q} : mac_acc;        // K14: Y0 = position
    wire [127:0] mac_next=mul(mac_in ^ p0,m4) ^ mul(p1,m3) ^ mul(p2,m2) ^ mul(p3,m1);
`ifndef SYNTHESIS
    logic residue_probe /*verilator public_flat_rd*/;
    always_comb begin
        residue_probe = ks.residue_probe || |digest || |mac_acc || |tag_q || |cchk_q || |chk_q[0] || |chk_q[1];
        for (int w = 0; w < 8; w++) residue_probe |= |rbuf[w] || |rbuf_par[w];
    end
`endif
    always_ff @(posedge clk) begin
        completed<=1'b0;
        if (bind_fire) for (int i = 0; i < LAYERS; i++) next_position[SW'(bind_fire_slot)][i]<='0;
        if (!live || halt || cancel_work) state<=IDLE;
        else if (fault) state<=FAILED;
        else case (state)
            IDLE: if (append_valid && append_ready) begin
                slot_q<=append_slot; layer_q<=append_layer; position_q<=append_position; kind_q<=1'b0;
                job_par<=desc_parity(append_slot,append_layer,1'b0,append_position);          // K12
                chk_q[0]<=fold64(append_key,append_position);                               // K14
                chk_q[1]<=fold64(append_value,append_position);
                for (int w = 0; w < 4; w++) begin
                    rbuf[w]<=append_key[512*w +: 512]; rbuf_par[w]<=par16(append_key[512*w +: 512]);   // K10
                    rbuf[4+w]<=append_value[512*w +: 512]; rbuf_par[4+w]<=par16(append_value[512*w +: 512]);
                end
                state<=KS_REQ;
            end
            KS_REQ: if (ks_req_ready) begin digest<=g2; wbeat<=2'd0; state<=WRITE_CMD; end   // header.H
            WRITE_CMD: if (cmd_ready) state<=WRITE_BODY;
            WRITE_BODY: if (write_take) begin
                digest<=body_digest; mac_acc<=mac_next;
                wbeat<=wbeat+1'b1;
                if (wbeat==2'd3) state<=WRITE_TAG;
            end
            WRITE_TAG: if (ks_valid) begin
                tag_q<=final_tag; cchk_q<=final_block; digest<='0; mac_acc<='0;
                // The appended plaintext of this kind is no longer needed.
                for (int w = 0; w < 4; w++) begin rbuf[{kind_q,2'(w)}]<='0; rbuf_par[{kind_q,2'(w)}]<='0; end
                chk_q[kind_q]<='0;
                state<=WRITE_LAST;
            end
            WRITE_LAST: if (write_take) begin tag_q<='0; cchk_q<='0; state<=WRITE_ACK; end
            WRITE_ACK: if (ack_valid) begin
                if (!kind_q) begin kind_q<=1'b1; state<=KS_REQ; end
                else begin
                    next_position[qslot][LW'(layer_q)]<={1'b0,position_q}+(POSW+1)'(1);
                    completed<=1'b1; state<=IDLE;
                end
            end
            default: ;
        endcase
        if (wipe) begin
            for (int w = 0; w < 8; w++) begin rbuf[w]<='0; rbuf_par[w]<='0; end
            chk_q[0]<='0; chk_q[1]<='0; digest<='0; mac_acc<='0; tag_q<='0; cchk_q<='0; wbeat<='0;
        end
    end
endmodule
