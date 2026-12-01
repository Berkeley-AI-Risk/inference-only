"""Rewrite the packet + shared-full RTL (work/base/rtl) into the shape-generic RTL (work/src/rtl).

Every edit is an exact text replacement with a required occurrence count, so a changed base file
stops the script instead of producing a silently different result.
usage: python3 shape_rtl.py BASE_RTL_DIR OUT_RTL_DIR
"""
import sys
from pathlib import Path

base, out = Path(sys.argv[1]), Path(sys.argv[2])

PACKAGE = r'''// Card shape of the Qwen3-8B inference card: dies on the ring (ranks) and model banks per die.
// One compiled design has one shape. Select it with the two macros below, for example
// -DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4. With neither macro the shape is the original 8 x 8
// and every expression below reduces to the literal the eight-die RTL used.
`ifndef QWEN_CARD_RANKS
`define QWEN_CARD_RANKS 8
`endif
`ifndef QWEN_CARD_BANKS
`define QWEN_CARD_BANKS 8
`endif
package qwen_card_shape;
    localparam int CARD_RANKS=`QWEN_CARD_RANKS;
    localparam int CARD_BANKS=`QWEN_CARD_BANKS;
    localparam int RANK_BITS=$clog2(CARD_RANKS);
    localparam int BANK_BITS=$clog2(CARD_BANKS);
    // Qwen3-8B: 32 query heads and 8 key/value heads of 128 values; hidden 4096; FFN 12288.
    // A rank owns QUERY_HEADS adjacent query heads and the whole key/value head rank>>KV_SHIFT.
    // With 16 ranks the two ranks of a pair each hold their own copy of that key/value head.
    localparam int QUERY_HEADS=32/CARD_RANKS;
    localparam int KV_SHIFT=RANK_BITS-3;
    localparam int Q_ROWS=4096/CARD_RANKS;          // rows of Q, O, Down and attention per rank
    localparam int Q_GROUPS=Q_ROWS/8;               // the same in 128-bit groups of eight values
    localparam int FFN_ROWS=12288/CARD_RANKS;       // rows of Gate, Up and their product per rank
    localparam int FFN_GROUPS=FFN_ROWS/8;
    localparam int QKV_GROUPS=Q_GROUPS+32;          // Q groups, then 16 Key and 16 Value groups
    localparam int PAIR_COUNT=(QUERY_HEADS+2)*64;   // rotary pairs of all query heads, Key and Value
    localparam int KV_ADDRESS_BITS=31+RANK_BITS;    // record address {rank, layer[5:0], position[14:0], 10'b0}
    // Ring frame header stage byte. Eight ranks send the bare stage, exactly as before. Sixteen
    // ranks bind the group width into it with the reference model's code (full-decoder/ring.py).
    localparam logic [7:0] STAGE_WIDTH_CODE=CARD_RANKS==8 ? 8'h00 : 8'h30;

    // Rank r owns tiles [shard_first, shard_end) of a matrix of `tiles` 32-row tiles. Both edges
    // use floor, also for the uneven vocabulary. Key and Value (kv) are cut by key/value head.
    function automatic logic [12:0] shard_first(input logic [RANK_BITS-1:0] rank,input logic [12:0] tiles,input logic kv);
        logic [16:0] slice;
        slice=kv ? 17'(rank>>KV_SHIFT) : 17'(rank);
        return 13'((slice*17'(tiles))>>(kv ? 3 : RANK_BITS));
    endfunction
    function automatic logic [12:0] shard_end(input logic [RANK_BITS-1:0] rank,input logic [12:0] tiles,input logic kv);
        logic [16:0] slice;
        slice=kv ? 17'(rank>>KV_SHIFT) : 17'(rank);
        return 13'(((slice+17'd1)*17'(tiles))>>(kv ? 3 : RANK_BITS));
    endfunction
endpackage
'''

BUS = [  # per-die model bank buses, shared by several module headers
]

EDITS = {}

# Not a shape edit: one synchronous read port for the 512 x 512 root store, so it maps to a block
# RAM or an SRAM macro (coordinator, 2026-11-29; fixed form analysis/root-buffered-bram/, proven
# equal to the two-statement form in lockstep over 5,000,000 random cycles there).
EDITS["awic_root_block_verifier.sv"] = [
    ("        if(hash_read) read_word<=retained[ADDRESS_BITS'(want_index)];\n"
     "        else if(read_take && !bad_read) begin\n"
     "            read_word<=retained[ADDRESS_BITS'(read_index>>1)];\n"
     "            read_half<=read_index[0];\n"
     "        end\n",
     "        if(hash_read || publish_read) read_word<=retained[ram_read_index];\n"
     "        if(!hash_read && publish_read) read_half<=read_index[0];\n", 1),
    ("        !hash_word_valid && !(state==PAYLOAD && request_take) && want_index<fill_index;\n",
     "        !hash_word_valid && !(state==PAYLOAD && request_take) && want_index<fill_index;\n"
     "    // One synchronous read port: the address is selected first and the SRAM is read once.\n"
     "    // (Two read statements with different addresses do not map to a block RAM or to an\n"
     "    // SRAM macro; Vivado built the 512 x 512 store from LUT RAM, 2026-11-29.) Same values\n"
     "    // under the same conditions as the two-statement form.\n"
     "    wire publish_read=read_take && !bad_read;\n"
     "    wire [ADDRESS_BITS-1:0] ram_read_index=hash_read ? ADDRESS_BITS'(want_index) : ADDRESS_BITS'(read_index>>1);\n", 1),
]

EDITS["gather_lane.sv"] = [
    ("module gather_lane #(", "module gather_lane import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] bound_rank,", "    input logic [RANK_BITS-1:0] bound_rank,", 1),
    ("    input logic [2:0] phase,", "    input logic [RANK_BITS-1:0] phase,", 1),
    ("    input logic [2:0] read_origin,", "    input logic [RANK_BITS-1:0] read_origin,", 1),
    ("    wire [2:0] my_rank = BOUND_RANK ? bound_rank : 3'(RANK);\n"
     "    wire [2:0] dest = REVERSE != 0 ? my_rank-3'd1 : my_rank+3'd1;\n"
     "    wire [2:0] prev = REVERSE != 0 ? my_rank+3'd1 : my_rank-3'd1;\n"
     "    if (MAX_WORDS < 1 || MAX_WORDS > 64 || RANK < 0 || RANK > 7 || REVERSE < 0 || REVERSE > 1)",
     "    // Neighbor and origin arithmetic wraps at the ring size: RANK_BITS-wide and CARD_RANKS a power of two.\n"
     "    wire [RANK_BITS-1:0] my_rank = BOUND_RANK ? bound_rank : RANK_BITS'(RANK);\n"
     "    wire [RANK_BITS-1:0] dest = REVERSE != 0 ? my_rank-RANK_BITS'(1) : my_rank+RANK_BITS'(1);\n"
     "    wire [RANK_BITS-1:0] prev = REVERSE != 0 ? my_rank+RANK_BITS'(1) : my_rank-RANK_BITS'(1);\n"
     "    if (MAX_WORDS < 1 || MAX_WORDS > 64 || RANK < 0 || RANK > CARD_RANKS-1 || REVERSE < 0 || REVERSE > 1)", 1),
    ("    logic [255:0] scratch [0:8*MAX_WORDS-1];", "    logic [255:0] scratch [0:CARD_RANKS*MAX_WORDS-1];", 1),
    ("    logic [2:0] send_origin, receive_origin;", "    logic [RANK_BITS-1:0] send_origin, receive_origin;", 1),
    ("    function automatic [127:0] descriptor(input logic [2:0] sender, receiver, origin,",
     "    function automatic [127:0] descriptor(input logic [RANK_BITS-1:0] sender, receiver, origin,", 1),
    ("                layer_id,stage_id,5'd0,phase,8'(sender),8'(receiver),8'(origin),",
     "                layer_id,stage_id,8'(phase),8'(sender),8'(receiver),8'(origin),", 1),
    ("loaded!=half_words || phase>6 ||", "loaded!=half_words || int'(phase)>CARD_RANKS-2 ||", 1),
]

EDITS["gather_rank.sv"] = [
    ("module gather_rank #(", "module gather_rank import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] bound_rank,", "    input logic [RANK_BITS-1:0] bound_rank,", 1),
    ("    input logic [2:0] phase,", "    input logic [RANK_BITS-1:0] phase,", 1),
    ("    input logic [2:0] read_origin,", "    input logic [RANK_BITS-1:0] read_origin,", 1),
]

EDITS["die_exchange.sv"] = [
    ("module die_exchange #(", "module die_exchange import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] rank_id,stage_id, input logic [5:0] layer,",
     "    input logic [RANK_BITS-1:0] rank_id, input logic [2:0] stage_id, input logic [5:0] layer,", 1),
    ("    logic [2:0] owner,phase,origin;", "    logic [RANK_BITS-1:0] owner,phase,origin;", 1),
    ("    wire [6:0] half_words=winners ? 7'd1 : product ? 7'd48 : 7'd16;\n"
     "    wire [7:0] quantity=winners ? 8'd4 : product ? 8'd192 : 8'd64;\n"
     "    wire [17:0] base=winners ? 18'(owner)*18'd32 : product ? 18'(owner)*18'd1536 : 18'(owner)*18'd512;",
     "    wire [6:0] half_words=winners ? 7'd1 : product ? 7'(FFN_GROUPS/4) : 7'(Q_GROUPS/4);\n"
     "    wire [7:0] quantity=winners ? 8'd4 : product ? 8'(FFN_GROUPS) : 8'(Q_GROUPS);\n"
     "    wire [17:0] base=winners ? 18'(owner)*18'd32 : product ? 18'(owner)*18'(FFN_ROWS) : 18'(owner)*18'(Q_ROWS);", 1),
    ("    assign dst_last=dst_valid && origin==7 && direction",
     "    assign dst_last=dst_valid && int'(origin)==CARD_RANKS-1 && direction", 1),
    ("    gather_rank #(.SESSION_KEYS(1),.BOUND_RANK(1)) endpoint(",
     "    gather_rank #(.SESSION_KEYS(1),.BOUND_RANK(1),.MAX_WORDS(FFN_GROUPS/4)) endpoint(", 1),
    (".layer_id({2'b0,tag_q[8:3]}),.stage_id({5'b0,stage_q}),",
     ".layer_id({2'b0,tag_q[8:3]}),.stage_id(STAGE_WIDTH_CODE|8'(stage_q)),", 1),
    ("                if(phase==6) state<=PREPARED;", "                if(int'(phase)==CARD_RANKS-2) state<=PREPARED;", 1),
]

EDITS["winner_collective.sv"] = [
    ("module winner_collective #(", "module winner_collective import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] bound_rank,", "    input logic [RANK_BITS-1:0] bound_rank,", 1),
    ("    function automatic logic owns_row(input logic [2:0] rank,input logic [17:0] row);\n"
     "        // The model divides its 4,748 32-row vocabulary tiles at floor(rank*4748/8).\n"
     "        logic [17:0] lo,hi;\n"
     "        lo=18'(((19'(rank)*19'd4748)>>3)<<5);\n"
     "        hi=18'((((19'(rank)+19'd1)*19'd4748)>>3)<<5);",
     "    function automatic logic owns_row(input logic [RANK_BITS-1:0] rank,input logic [17:0] row);\n"
     "        // The model divides its 4,748 32-row vocabulary tiles at floor(rank*4748/CARD_RANKS).\n"
     "        logic [17:0] lo,hi;\n"
     "        lo=18'(((19'(rank)*19'd4748)>>RANK_BITS)<<5);\n"
     "        hi=18'((((19'(rank)+19'd1)*19'd4748)>>RANK_BITS)<<5);", 1),
    ("        wire [2:0] owner=BOUND_RANK ? bound_rank : 3'(r);",
     "        wire [RANK_BITS-1:0] owner=BOUND_RANK ? bound_rank : RANK_BITS'(r);", 1),
    ("        logic [5:0] received;\n        wire [2:0] origin=received[4:2];",
     "        // Four words from each of the CARD_RANKS origins.\n"
     "        logic [RANK_BITS+2:0] received;\n        wire [RANK_BITS-1:0] origin=received[RANK_BITS+1:2];", 1),
    ("(received>=32 || malformed || dst_last[r]!=(received==31));",
     "(int'(received)>=4*CARD_RANKS || malformed || dst_last[r]!=(int'(received)==4*CARD_RANKS-1));", 1),
    ("        assign dst_ready[r]=live && !fault && received<32;",
     "        assign dst_ready[r]=live && !fault && int'(received)<4*CARD_RANKS;", 1),
    ("                    if (received==31) finished[r]<=1;",
     "                    if (int'(received)==4*CARD_RANKS-1) finished[r]<=1;", 1),
]

EDITS["ffn_sequence.sv"] = [
    ("    logic [7:0] gate_words, up_words;",
     "    // Store addresses narrow with the shard; the counters keep their eight-rank widths.\n"
     "    localparam int GROUP_AW=$clog2(FFN_GROUPS), ROW_AW=$clog2(FFN_ROWS);\n"
     "    logic [7:0] gate_words, up_words;", 1),
    ("        if (gate_fire) gate_mem[gate_words]<=projection_word;\n"
     "        if (gate_read) begin gate_line<=gate_mem[silu_issue[10:3]]; gate_lane<=silu_issue[2:0]; end",
     "        if (gate_fire) gate_mem[GROUP_AW'(gate_words)]<=projection_word;\n"
     "        if (gate_read) begin gate_line<=gate_mem[GROUP_AW'(silu_issue[10:3])]; gate_lane<=silu_issue[2:0]; end", 1),
    ("        if (silu_fire) silu_mem[silu_write]<=observed_silu;", "        if (silu_fire) silu_mem[ROW_AW'(silu_write)]<=observed_silu;", 1),
    ("            silu_operand<=silu_mem[up_issue];", "            silu_operand<=silu_mem[ROW_AW'(up_issue)];", 1),
    ("                mem[product_write[10:3]]<=product;\n"
     "            if (fetch) fetched[16*lane+:16]<=mem[read_idx];",
     "                mem[GROUP_AW'(product_write[10:3])]<=product;\n"
     "            if (fetch) fetched[16*lane+:16]<=mem[GROUP_AW'(read_idx)];", 1),
    ("module ffn_sequence #(", "module ffn_sequence import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] rank, input logic [5:0] layer,", "    input logic [RANK_BITS-1:0] rank, input logic [5:0] layer,", 1),
    ("    output logic [2:0] projection_rank_id, output logic [5:0] projection_layer,",
     "    output logic [RANK_BITS-1:0] projection_rank_id, output logic [5:0] projection_layer,", 1),
    ("    logic [2:0] rank_q;", "    logic [RANK_BITS-1:0] rank_q;", 1),
    ("    wire [17:0] base_row=18'(rank_q)*18'd1536;", "    wire [17:0] base_row=18'(rank_q)*18'(FFN_ROWS);", 1),
    ("    logic [127:0] gate_mem[0:191];\n    logic [15:0] silu_mem[0:1535];",
     "    logic [127:0] gate_mem[0:FFN_GROUPS-1];\n    logic [15:0] silu_mem[0:FFN_ROWS-1];", 1),
    ("    wire gate_read=gate_complete && silu_issue<1536 && live;",
     "    wire gate_read=gate_complete && silu_issue<11'(FFN_ROWS) && live;", 1),
    ("    wire silu_complete=silu_write==1536;", "    wire silu_complete=silu_write==11'(FFN_ROWS);", 1),
    ("(group_index>=192 ||\n        projection_row!=base_row+18'(group_index)*8 || projection_last!=(group_index==191));",
     "(group_index>=8'(FFN_GROUPS) ||\n        projection_row!=base_row+18'(group_index)*8 || projection_last!=(group_index==8'(FFN_GROUPS-1)));", 1),
    ("    wire fetch=live && state==OUTPUT_WORDS && read_idx<192 && (!word_pending || out_ready);",
     "    wire fetch=live && state==OUTPUT_WORDS && read_idx<8'(FFN_GROUPS) && (!word_pending || out_ready);", 1),
    ("        logic [15:0] mem[0:191];", "        logic [15:0] mem[0:FFN_GROUPS-1];", 1),
    ("    assign out_last=out_valid && presented==191;", "    assign out_last=out_valid && presented==8'(FFN_GROUPS-1);", 1),
    ("                        if (gate_words!=192) state<=FAILED;", "                        if (gate_words!=8'(FFN_GROUPS)) state<=FAILED;", 1),
    ("                    if (up_complete && product_write==1536) begin",
     "                    if (up_complete && product_write==11'(FFN_ROWS)) begin", 1),
]

EDITS["die_layer.sv"] = [
    ("module die_layer #(", "module die_layer import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] rank_id,input logic [5:0] layer,", "    input logic [RANK_BITS-1:0] rank_id,input logic [5:0] layer,", 1),
    ("    logic [5:0] head_index;", "    logic [$clog2(Q_GROUPS)-1:0] head_index;", 1),
    (".start_ready(),.bound_rank(rank_id),", ".start_ready(),.bound_rank(3'(rank_id)),", 1),
    ("    wire [17:0] head_row=18'(rank_id)*18'd512 + 18'(head_index)*8;",
     "    wire [17:0] head_row=18'(rank_id)*18'(Q_ROWS) + 18'(head_index)*8;", 1),
    ("    if (SAMPLED_HEAD) begin: sampled",
     "    // The sampled head's slice tables (seeded_rank, seeded_wire_rank) are written for eight ranks.\n"
     "    if (SAMPLED_HEAD && CARD_RANKS!=8) begin: sampled_shape\n"
     "        initial $fatal(1,\"the sampled head supports eight ranks only\");\n"
     "    end\n"
     "    if (SAMPLED_HEAD) begin: sampled", 1),
]

EDITS["rank_quantizer.sv"] = [
    ("module rank_quantizer(", "module rank_quantizer import qwen_card_shape::*; (", 1),
    ("    output logic [7:0] code_valid, input logic [7:0] code_ready,",
     "    output logic [CARD_BANKS-1:0] code_valid, input logic [CARD_BANKS-1:0] code_ready,", 1),
    ("    logic [7:0] accepted;", "    logic [CARD_BANKS-1:0] accepted;", 1),
    ("    assign code_valid=(scale_valid && buffered!=0) ? ~accepted : 8'b0;",
     "    assign code_valid=(scale_valid && buffered!=0) ? ~accepted : '0;", 1),
]

EDITS["projection_bank.sv"] = [
    ("module projection_bank #(", "module projection_bank import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] rank, bank, operation, input logic [5:0] layer,",
     "    input logic [RANK_BITS-1:0] rank, input logic [BANK_BITS-1:0] bank, input logic [2:0] operation, input logic [5:0] layer,", 1),
    ("    logic [2:0] rank_q, bank_q;", "    logic [RANK_BITS-1:0] rank_q;\n    logic [BANK_BITS-1:0] bank_q;", 1),
    ("    wire [12:0] begin_t = 13'((17'(rank)*17'(nt)) >> 3);\n"
     "    wire [12:0] end_t = 13'(((17'(rank)+1'b1)*17'(nt)) >> 3);\n"
     "    wire [12:0] owned_first = begin_t + 13'(3'(bank-begin_t[2:0]));\n"
     "    wire [12:0] last_tile = first_tile + ((end_tile-1'b1-first_tile) & 13'h1ff8);",
     "    // Key and Value are cut by key/value head (qwen_card_shape). Bank b owns tiles t with t mod CARD_BANKS == b.\n"
     "    wire kv_matrix = operation==1 || operation==2;\n"
     "    wire [12:0] begin_t = shard_first(rank,nt,kv_matrix);\n"
     "    wire [12:0] end_t = shard_end(rank,nt,kv_matrix);\n"
     "    wire [12:0] owned_first = begin_t + 13'(BANK_BITS'(bank-begin_t[BANK_BITS-1:0]));\n"
     "    wire [12:0] last_tile = first_tile + ((end_tile-1'b1-first_tile) & ~13'(CARD_BANKS-1));", 1),
    (".row_scale(scales[sum_tile[9:3]][32*emit_row+:32])", ".row_scale(scales[sum_tile[BANK_BITS+:7]][32*emit_row+:32])", 1),
    ("                            scales[scale_tile[9:3]] <=", "                            scales[scale_tile[BANK_BITS+:7]] <=", 1),
    ("                            scale_tile <= scale_tile + 8;", "                            scale_tile <= scale_tile + 13'(CARD_BANKS);", 1),
    ("issue_tile <= issue_tile+8; end", "issue_tile <= issue_tile+13'(CARD_BANKS); end", 1),
    ("                                read_tile <= read_tile + 8;", "                                read_tile <= read_tile + 13'(CARD_BANKS);", 1),
]

EDITS["projection_rank.sv"] = [
    ("module projection_rank #(", "module projection_rank import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] rank, operation, input logic [5:0] layer,",
     "    input logic [RANK_BITS-1:0] rank, input logic [2:0] operation, input logic [5:0] layer,", 1),
    ("    input logic [7:0] memory_idle, payload_slot, raw_valid, raw_last,\n"
     "    output logic [7:0] payload_request, raw_ready, output logic [8*32-1:0] payload_page,\n"
     "    input logic [8*2048-1:0] raw_data,\n"
     "    input logic [7:0] meta_accept, meta_valid, meta_last, meta_idle,\n"
     "    input logic [8*512-1:0] meta_data,\n"
     "    output logic [7:0] meta_req, meta_ready, output logic [8*32-1:0] meta_block,",
     "    input logic [CARD_BANKS-1:0] memory_idle, payload_slot, raw_valid, raw_last,\n"
     "    output logic [CARD_BANKS-1:0] payload_request, raw_ready, output logic [CARD_BANKS*32-1:0] payload_page,\n"
     "    input logic [CARD_BANKS*2048-1:0] raw_data,\n"
     "    input logic [CARD_BANKS-1:0] meta_accept, meta_valid, meta_last, meta_idle,\n"
     "    input logic [CARD_BANKS*512-1:0] meta_data,\n"
     "    output logic [CARD_BANKS-1:0] meta_req, meta_ready, output logic [CARD_BANKS*32-1:0] meta_block,", 1),
    ("    output logic [7:0] verified_beat, mac_group, code_fire, row_fire,",
     "    output logic [CARD_BANKS-1:0] verified_beat, mac_group, code_fire, row_fire,", 1),
    ("awic_root_cache #(.STREAMS(8), .CACHE_BLOCKS(8), .PREFETCH(1)) roots(",
     "awic_root_cache #(.STREAMS(CARD_BANKS), .CACHE_BLOCKS(8), .PREFETCH(1)) roots(", 1),
    ("        assign meta_req={bank_meta_req[7:1],cache_meta_req};\n"
     "        assign meta_ready={bank_meta_ready[7:1],cache_meta_ready};\n"
     "        assign meta_block={bank_meta_block[8*32-1:32],cache_meta_block};",
     "        assign meta_req={bank_meta_req[CARD_BANKS-1:1],cache_meta_req};\n"
     "        assign meta_ready={bank_meta_ready[CARD_BANKS-1:1],cache_meta_ready};\n"
     "        assign meta_block={bank_meta_block[CARD_BANKS*32-1:32],cache_meta_block};", 1),
    ("        assign shared_grant=8'd0;", "        assign shared_grant='0;", 1),
    ("    logic [7:0] root_request, shared_grant, bank_meta_req, bank_meta_ready;\n"
     "    logic [8*18-1:0] root_request_page;\n"
     "    logic [8*32-1:0] bank_meta_block;",
     "    logic [CARD_BANKS-1:0] root_request, shared_grant, bank_meta_req, bank_meta_ready;\n"
     "    logic [CARD_BANKS*18-1:0] root_request_page;\n"
     "    logic [CARD_BANKS*32-1:0] bank_meta_block;", 1),
    ("    logic [2:0] rank_q, op_q;", "    logic [RANK_BITS-1:0] rank_q;\n    logic [2:0] op_q;", 1),
    ("    wire [12:0] lo=13'((17'(rank)*17'(tiles))>>3);\n"
     "    wire [12:0] hi=13'(((17'(rank)+1'b1)*17'(tiles))>>3);\n"
     "    logic [7:0] bank_ready, started, finished, bank_done, bank_fault, bad_row, bad_done;",
     "    wire kv_matrix=operation==1 || operation==2;\n"
     "    wire [12:0] lo=shard_first(rank,tiles,kv_matrix);\n"
     "    wire [12:0] hi=shard_end(rank,tiles,kv_matrix);\n"
     "    logic [CARD_BANKS-1:0] bank_ready, started, finished, bank_done, bank_fault, bad_row, bad_done;", 1),
    ("    logic [7:0] code_valid, code_ready;", "    logic [CARD_BANKS-1:0] code_valid, code_ready;", 1),
    ("    logic [7:0] weight_write,weight_complete;\n"
     "    logic [4:0] weight_line[8];\n"
     "    logic [2047:0] weight_data[8];",
     "    logic [CARD_BANKS-1:0] weight_write,weight_complete;\n"
     "    logic [4:0] weight_line[CARD_BANKS];\n"
     "    logic [2047:0] weight_data[CARD_BANKS];", 1),
    ("    wire [7:0] bank_start={8{live && state==RUN && (scale_valid || (reuse_enabled && reuse_q))}} & ~started;",
     "    wire [CARD_BANKS-1:0] bank_start={CARD_BANKS{live && state==RUN && (scale_valid || (reuse_enabled && reuse_q))}} & ~started;", 1),
    ("    logic [127:0] read_word[8];", "    logic [127:0] read_word[CARD_BANKS];", 1),
    ("    assign out_word=out_valid ? read_word[output_row[7:5]] : '0;",
     "    assign out_word=out_valid ? read_word[output_row[5+:BANK_BITS]] : '0;", 1),
    ("    for (genvar b=0;b<8;b++) begin: banks", "    for (genvar b=0;b<CARD_BANKS;b++) begin: banks", 1),
    ("        wire [12:0] owned_first=lo+13'(3'(3'(b)-lo[2:0]));",
     "        wire [12:0] owned_first=lo+13'(BANK_BITS'(BANK_BITS'(b)-lo[BANK_BITS-1:0]));", 1),
    (".rank(rank_q),.bank(3'(b)),.operation(op_q)", ".rank(rank_q),.bank(BANK_BITS'(b)),.operation(op_q)", 1),
    ("                if (&expected_offset) expected_tile<=expected_tile+8;",
     "                if (&expected_offset) expected_tile<=expected_tile+13'(CARD_BANKS);", 1),
    ("        // Each bank emits one scalar per clock. The downstream tensor port reads\n"
     "        // eight adjacent coordinates together after qualification. No SRAM reset.",
     "        // Each bank emits one scalar per clock. The downstream tensor port reads\n"
     "        // eight adjacent coordinates together after qualification. No SRAM reset.\n"
     "        // A row is {tile[12:0],offset[4:0]}. The bank is tile mod CARD_BANKS, and a bank\n"
     "        // owns at most 128 tiles of any matrix, so tile/CARD_BANKS mod 128 addresses its store.", 1),
    ("                if (row_fire[b] && row[2:0]==3'(i)) mem[{row[14:8],row[4:3]}]<=value;\n"
     "                if (fetch && fetch_row[7:5]==3'(b)) read_word[b][16*i+:16]<=mem[{fetch_row[14:8],fetch_row[4:3]}];",
     "                if (row_fire[b] && row[2:0]==3'(i)) mem[{row[5+BANK_BITS+:7],row[4:3]}]<=value;\n"
     "                if (fetch && fetch_row[5+:BANK_BITS]==BANK_BITS'(b)) read_word[b][16*i+:16]<=mem[{fetch_row[5+BANK_BITS+:7],fetch_row[4:3]}];", 1),
]

DIE_BUS_OLD = ("    input logic [7:0] memory_idle,payload_slot,raw_valid,raw_last,{sp}output logic [7:0] payload_request,raw_ready,\n"
               "    output logic [255:0] payload_page,{sp}input logic [16383:0] raw_data,\n"
               "    input logic [7:0] meta_accept,meta_valid,meta_last,meta_idle,{sp}input logic [4095:0] meta_data,\n"
               "    output logic [7:0] meta_req,meta_ready,{sp}output logic [255:0] meta_block,")
DIE_BUS_NEW = ("    input logic [CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last,{sp}output logic [CARD_BANKS-1:0] payload_request,raw_ready,\n"
               "    output logic [CARD_BANKS*32-1:0] payload_page,{sp}input logic [CARD_BANKS*2048-1:0] raw_data,\n"
               "    input logic [CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle,{sp}input logic [CARD_BANKS*512-1:0] meta_data,\n"
               "    output logic [CARD_BANKS-1:0] meta_req,meta_ready,{sp}output logic [CARD_BANKS*32-1:0] meta_block,")

EDITS["layer_projection_rank.sv"] = [
    ("        if (capture) scratch[written]<=word;\n"
     "        if (fetch) read_data<=scratch[read_index];",
     "        if (capture) scratch[SCRATCH_AW'(written)]<=word;\n"
     "        if (fetch) read_data<=scratch[SCRATCH_AW'(read_index)];", 1),
    ("    logic [6:0] written,read_index,output_index;",
     "    localparam int SCRATCH_AW=$clog2(QKV_GROUPS);\n"
     "    logic [6:0] written,read_index,output_index;", 1),
    ("module layer_projection_rank #(", "module layer_projection_rank import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] command,rank, input logic [5:0] layer,",
     "    input logic [2:0] command, input logic [RANK_BITS-1:0] rank, input logic [5:0] layer,", 1),
    (DIE_BUS_OLD.format(sp=" "), DIE_BUS_NEW.format(sp=" "), 1),
    ("    ,output logic [7:0] code_fire,verified_beat,mac_group,output logic norm_fire,",
     "    ,output logic [CARD_BANKS-1:0] code_fire,verified_beat,mac_group,output logic norm_fire,", 1),
    ("    logic [2:0] owner;\n    logic [2:0] command_q;", "    logic [RANK_BITS-1:0] owner;\n    logic [2:0] command_q;", 1),
    ("    wire [6:0] groups=(phase==0 ? 7'd64 : 7'd16);\n"
     "    wire [11:0] shard_base=phase==0 ? {owner,9'b0} : {2'b0,owner,7'b0};",
     "    // Phase 0 is this rank's Query shard. Phases 1 and 2 are the whole Key and Value head owner>>KV_SHIFT.\n"
     "    wire [6:0] groups=(phase==0 ? 7'(Q_GROUPS) : 7'd16);\n"
     "    wire [11:0] shard_base=phase==0 ? 12'(owner)*12'(Q_ROWS) : 12'(owner>>KV_SHIFT)*12'd128;", 1),
    ("    logic [127:0] scratch[0:95];\n"
     "    wire fetch=live && state==PUBLISH && read_index<96 && (!held || out_ready);",
     "    logic [127:0] scratch[0:QKV_GROUPS-1];\n"
     "    wire fetch=live && state==PUBLISH && read_index<7'(QKV_GROUPS) && (!held || out_ready);", 1),
    ("    assign out_kind=!out_valid ? 0 : direct ? command_q : output_index<64 ? 0 : output_index<80 ? 1 : 2;\n"
     "    assign first_row=!out_valid ? 0 : direct ? row : output_index<64 ?\n"
     "                     {6'b0,owner,output_index[5:0],3'b0} : {8'b0,owner,output_index[3:0],3'b0};",
     "    assign out_kind=!out_valid ? 0 : direct ? command_q : output_index<7'(Q_GROUPS) ? 0 : output_index<7'(Q_GROUPS+16) ? 1 : 2;\n"
     "    assign first_row=!out_valid ? 0 : direct ? row : output_index<7'(Q_GROUPS) ?\n"
     "                     18'(owner)*18'(Q_ROWS)+18'(output_index)*8 : 18'(owner>>KV_SHIFT)*18'd128+18'(output_index[3:0])*8;", 1),
    ("    assign out_last=out_valid && (direct ? rank_last : output_index==95);",
     "    assign out_last=out_valid && (direct ? rank_last : output_index==7'(QKV_GROUPS-1));", 1),
]

EDITS["prepared_qkv_rank.sv"] = [
    ("module prepared_qkv_rank #(", "module prepared_qkv_rank import qwen_card_shape::*; #(", 1),
    ("    input logic [2:0] rank,input logic [5:0] layer,input logic [15:0] position,generation,",
     "    input logic [RANK_BITS-1:0] rank,input logic [5:0] layer,input logic [15:0] position,generation,", 1),
    (DIE_BUS_OLD.format(sp=""), DIE_BUS_NEW.format(sp=""), 1),
    ("    logic [2:0] head_id,owner;", "    logic [2:0] head_id;\n    logic [RANK_BITS-1:0] owner;", 1),
    ("    wire query_group=groups<64;\n"
     "    wire value_group=groups>=80;",
     "    // Groups arrive as QUERY_HEADS query heads of 16, then 16 Key and 16 Value groups.\n"
     "    wire query_group=groups<7'(Q_GROUPS);\n"
     "    wire value_group=groups>=7'(Q_GROUPS+16);", 1),
    ("    wire [17:0] row_base=query_group ? {6'b0,owner,9'b0} : {8'b0,owner,7'b0};",
     "    wire [17:0] row_base=query_group ? 18'(owner)*18'(Q_ROWS) : 18'(owner>>KV_SHIFT)*18'd128;", 1),
    ("(groups>=96 || proj_kind!=kind || proj_row!=expected_row || proj_last!=(groups==95));",
     "(groups>=7'(QKV_GROUPS) || proj_kind!=kind || proj_row!=expected_row || proj_last!=(groups==7'(QKV_GROUPS-1)));", 1),
    ("(proj_done && groups!=96)", "(proj_done && groups!=7'(QKV_GROUPS))", 1),
    ("    logic [7:0] bank_payload,bank_roots;", "    logic [CARD_BANKS-1:0] bank_payload,bank_roots;", 1),
    (".in_head(query_group ? groups[6:4] : 3'd4)", ".in_head(query_group ? groups[6:4] : 3'(QUERY_HEADS))", 1),
    ("    assign out_head=out_valid ? (output_heads ? head_id : 3'd5) : '0;",
     "    assign out_head=out_valid ? (output_heads ? head_id : 3'(QUERY_HEADS+1)) : '0;", 1),
]

EDITS["qk_rank_prepare.sv"] = [
    ("        if (running && pair_valid) result_mem[{head,pair_index}]<={high_word,low_word};\n"
     "        if (state==FETCH && allowed) held_word<=result_mem[output_index];",
     "        if (running && pair_valid) result_mem[RESULT_AW'({head,pair_index})]<={high_word,low_word};\n"
     "        if (state==FETCH && allowed) held_word<=result_mem[RESULT_AW'(output_index)];", 1),
    ("    logic [8:0] output_index;", "    localparam int RESULT_AW=$clog2((QUERY_HEADS+1)*64);\n    logic [8:0] output_index;", 1),
    ("// One private Qwen GQA rank: four Query heads, then one Key head.",
     "// One private Qwen GQA rank: QUERY_HEADS Query heads (four on an eight-rank card), then one Key head.", 1),
    ("module qk_rank_prepare(", "module qk_rank_prepare import qwen_card_shape::*; (", 1),
    ("    logic [31:0] result_mem[0:319],held_word;", "    logic [31:0] result_mem[0:(QUERY_HEADS+1)*64-1],held_word;", 1),
    ("    wire [15:0] norm_weight=head==4 ? key_weights", "    wire [15:0] norm_weight=head==3'(QUERY_HEADS) ? key_weights", 1),
    ("                        else if(head==4) begin output_index<=0;state<=FETCH;end",
     "                        else if(head==3'(QUERY_HEADS)) begin output_index<=0;state<=FETCH;end", 1),
    ("                if(output_index==319) begin state<=IDLE;completed<=1;end",
     "                if(output_index==9'((QUERY_HEADS+1)*64-1)) begin state<=IDLE;completed<=1;end", 1),
]

EDITS["rank_kv_history.sv"] = [
    ("module rank_kv_history #(", "module rank_kv_history import qwen_card_shape::*; #(", 1),
    ("    input logic bind_valid,output logic bind_ready,input logic [2:0] bind_rank,",
     "    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,", 1),
    ("output logic [33+TWO_TAPES:0] cmd_address,", "output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,", 1),
    ("    logic [2:0] ranks[SLOTS];", "    logic [RANK_BITS-1:0] ranks[SLOTS];", 1),
    ("                         little32({28'b0,owner,ranks[owner]}),little32({17'b0,selected})};",
     "                         little32(32'({owner,ranks[owner]})),little32({17'b0,selected})};", 1),
]

EDITS["rank_authenticated_attention.sv"] = [
    ("// Four query heads share one authenticated K/V history and two identical\n"
     "// arithmetic pairs. The only historical input is the external record bus.",
     "// QUERY_HEADS query heads share one authenticated K/V history and QUERY_HEADS/2 identical\n"
     "// arithmetic pairs (four and two on an eight-rank card). The only historical input is the external record bus.", 1),
    ("module rank_authenticated_attention #(", "module rank_authenticated_attention import qwen_card_shape::*; #(", 1),
    ("    input logic bind_valid,output logic bind_ready,input logic [2:0] bind_rank,",
     "    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,", 1),
    ("    input logic [14:0] position,input logic [8191:0] queries,input logic [2047:0] new_key,new_value,",
     "    input logic [14:0] position,input logic [QUERY_HEADS*2048-1:0] queries,input logic [2047:0] new_key,new_value,", 1),
    ("output logic cmd_write,output logic [33+TWO_TAPES:0] cmd_address,",
     "output logic cmd_write,output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,", 1),
    ("output logic result_valid,input logic result_ready,output logic [8191:0] result,",
     "output logic result_valid,input logic result_ready,output logic [QUERY_HEADS*2048-1:0] result,", 1),
    ("    logic [8191:0] queries_q;", "    localparam int PAIRS=QUERY_HEADS/2;\n    logic [QUERY_HEADS*2048-1:0] queries_q;", 1),
    ("    logic [33+TWO_TAPES:0] history_address;", "    logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] history_address;", 1),
    ("    logic [1:0] query_ready,start_ready,key_ready,value_ready,value_group,pair_valid,pair_error,pair_abort;\n"
     "    logic [14:0] key_index[2],value_index[2];\n"
     "    logic [8191:0] pair_results;",
     "    logic [PAIRS-1:0] query_ready,start_ready,key_ready,value_ready,value_group,pair_valid,pair_error,pair_abort;\n"
     "    logic [14:0] key_index[PAIRS],value_index[PAIRS];\n"
     "    logic [QUERY_HEADS*2048-1:0] pair_results;\n"
     "    logic [PAIRS-1:0] key_aligned,value_aligned;", 1),
    ("    wire send_key=running && row_valid && !row_value_pass && (&key_ready) &&\n"
     "                  key_index[0]==row_position && key_index[1]==row_position;",
     "    wire send_key=running && row_valid && !row_value_pass && (&key_ready) && (&key_aligned);", 1),
    ("    wire same_value_index=value_index[0]==value_index[1] && value_group[0]==value_group[1];",
     "    wire same_value_index=&value_aligned;", 1),
    ("    for(genvar pair=0;pair<2;pair++) begin:pairs\n",
     "    for(genvar pair=0;pair<PAIRS;pair++) begin:pairs\n"
     "        assign key_aligned[pair]=key_index[pair]==row_position;\n"
     "        assign value_aligned[pair]=value_index[pair]==value_index[0] && value_group[pair]==value_group[0];\n", 1),
]

EDITS["residual_attention_rank.sv"] = [
    ("module residual_attention_rank #(", "module residual_attention_rank import qwen_card_shape::*; #(", 1),
    ("    input logic bind_valid,output logic bind_ready,input logic [2:0] bind_rank,",
     "    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,", 1),
    (DIE_BUS_OLD.format(sp=""), DIE_BUS_NEW.format(sp=""), 1),
    ("    output logic [33+TWO_TAPES:0] cmd_address,output logic write_valid,",
     "    output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,output logic write_valid,", 1),
    ("output logic result_valid,input logic result_ready,output logic [8191:0] result,",
     "output logic result_valid,input logic result_ready,output logic [QUERY_HEADS*2048-1:0] result,", 1),
    ("    logic [2:0] ranks[SLOTS],head;", "    logic [RANK_BITS-1:0] ranks[SLOTS];\n    logic [2:0] head;", 1),
    ("    wire [2:0] owner=ranks[selected];", "    wire [RANK_BITS-1:0] owner=ranks[selected];", 1),
    ("    logic [8191:0] attention_result;\n"
     "    logic [7:0] fetch,fetch_take,root_fetch,root_take;\n"
     "    logic [255:0] page,root;",
     "    logic [QUERY_HEADS*2048-1:0] attention_result,query_heads;\n"
     "    logic [CARD_BANKS-1:0] fetch,fetch_take,root_fetch,root_take;\n"
     "    logic [CARD_BANKS*32-1:0] page,root;", 1),
    ("    logic [33+TWO_TAPES:0] address;", "    logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] address;", 1),
    ("(pair_valid && (collected>=384 || {head,pair_index}!=collected)) ||\n"
     "                                      (projection_done && collected!=384));",
     "(pair_valid && (collected>=9'(PAIR_COUNT) || {head,pair_index}!=collected)) ||\n"
     "                                      (projection_done && collected!=9'(PAIR_COUNT)));", 1),
    ("    // A job may see these registers only after all 384 ordered pairs and the\n"
     "    // producer's completion. CLEAR drops ownership without resetting data RAM.\n"
     "    logic [2047:0] heads[6];\n"
     "    for(genvar h=0;h<6;h++) begin:head_store",
     "    // A job may see these registers only after all PAIR_COUNT ordered pairs and the\n"
     "    // producer's completion. CLEAR drops ownership without resetting data RAM.\n"
     "    // Heads 0..QUERY_HEADS-1 are the queries, then the new Key and the new Value.\n"
     "    logic [2047:0] heads[QUERY_HEADS+2];\n"
     "    for(genvar h=0;h<QUERY_HEADS;h++) begin:query_bus\n"
     "        assign query_heads[2048*h+:2048]=heads[h];\n"
     "    end\n"
     "    for(genvar h=0;h<QUERY_HEADS+2;h++) begin:head_store", 1),
    ("        .queries({heads[3],heads[2],heads[1],heads[0]}),.new_key(heads[4]),.new_value(heads[5]),",
     "        .queries(query_heads),.new_key(heads[QUERY_HEADS]),.new_value(heads[QUERY_HEADS+1]),", 1),
]

EDITS["qwen_compute_die.sv"] = [
    ("module qwen_compute_die #(", "module qwen_compute_die import qwen_card_shape::*; #(", 1),
    ("    input logic bind_valid,output logic bind_ready,input logic [2:0] bind_rank,",
     "    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,", 1),
    (DIE_BUS_OLD.format(sp=""), DIE_BUS_NEW.format(sp=""), 1),
    ("    output logic [33+TWO_TAPES:0] cmd_address,output logic write_valid,",
     "    output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,output logic write_valid,", 1),
    ("    logic [2:0] owner;", "    logic [RANK_BITS-1:0] owner;", 1),
    ("    logic [8191:0] heads;\n    logic [5:0] head_word_index;",
     "    logic [QUERY_HEADS*2048-1:0] heads;\n    logic [$clog2(Q_GROUPS)-1:0] head_word_index;", 1),
    ("    logic [7:0] fetch,raw_take,root_fetch,root_take;\n"
     "    logic [255:0] page,block,payload;",
     "    logic [CARD_BANKS-1:0] fetch,raw_take,root_fetch,root_take;\n"
     "    logic [CARD_BANKS*32-1:0] page,block;\n"
     "    logic [255:0] payload;", 1),
    ("    logic [33+TWO_TAPES:0] address;", "    logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] address;", 1),
    (".raw_valid(state==DRAIN ? 8'b0 : raw_valid)", ".raw_valid(state==DRAIN ? {CARD_BANKS{1'b0}} : raw_valid)", 1),
    (".meta_valid(state==DRAIN ? 8'b0 : meta_valid)", ".meta_valid(state==DRAIN ? {CARD_BANKS{1'b0}} : meta_valid)", 1),
]

G = "CARD_RANKS*CARD_BANKS"
EDITS["qwen_compute_group.sv"] = [
    ("// Logical eight-die assembly with a single public token port. The model,\n"
     "// K/V and neighbor interfaces are routed to the corresponding die by index.",
     "// Logical assembly of CARD_RANKS dies (eight by default) with a single public token port. The\n"
     "// model, K/V and neighbor interfaces are routed to the corresponding die by index: die r has\n"
     "// model banks [CARD_BANKS*r +: CARD_BANKS], ring lanes [2*r +: 2], record port r and the\n"
     "// record key bind_record_keys[256*r +: 256].", 1),
    ("module qwen_compute_group #(", "module qwen_compute_group import qwen_card_shape::*; #(", 1),
    ("    input logic [2047:0] bind_record_keys,input logic [255:0] bind_peer_key,",
     "    input logic [256*CARD_RANKS-1:0] bind_record_keys,input logic [255:0] bind_peer_key,", 1),
    ("    input logic [63:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [63:0] payload_request,raw_ready,\n"
     "    output logic [2047:0] payload_page,input logic [131071:0] raw_data,\n"
     "    input logic [63:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [32767:0] meta_data,\n"
     "    output logic [63:0] meta_req,meta_ready,output logic [2047:0] meta_block,\n"
     "    input logic [7:0] record_idle,output logic [7:0] cmd_valid,input logic [7:0] cmd_ready,output logic [7:0] cmd_write,\n"
     "    output logic [8*(34+TWO_TAPES)-1:0] cmd_address,output logic [7:0] write_valid,input logic [7:0] write_ready,\n"
     "    output logic [2047:0] write_data,output logic [7:0] write_last,input logic [7:0] ack_valid,ack_error,output logic [7:0] ack_ready,\n"
     "    input logic [7:0] read_valid,read_last,read_error,input logic [2047:0] read_data,output logic [7:0] read_ready,\n"
     "    output logic abort_memory,output logic [15:0] tx_valid,input logic [15:0] tx_ready,output logic [4095:0] tx_data,\n"
     "    input logic [15:0] rx_valid,output logic [15:0] rx_ready,input logic [4095:0] rx_data,",
     f"    input logic [{G}-1:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [{G}-1:0] payload_request,raw_ready,\n"
     f"    output logic [{G}*32-1:0] payload_page,input logic [{G}*2048-1:0] raw_data,\n"
     f"    input logic [{G}-1:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [{G}*512-1:0] meta_data,\n"
     f"    output logic [{G}-1:0] meta_req,meta_ready,output logic [{G}*32-1:0] meta_block,\n"
     "    input logic [CARD_RANKS-1:0] record_idle,output logic [CARD_RANKS-1:0] cmd_valid,input logic [CARD_RANKS-1:0] cmd_ready,output logic [CARD_RANKS-1:0] cmd_write,\n"
     "    output logic [CARD_RANKS*(KV_ADDRESS_BITS+TWO_TAPES)-1:0] cmd_address,output logic [CARD_RANKS-1:0] write_valid,input logic [CARD_RANKS-1:0] write_ready,\n"
     "    output logic [256*CARD_RANKS-1:0] write_data,output logic [CARD_RANKS-1:0] write_last,input logic [CARD_RANKS-1:0] ack_valid,ack_error,output logic [CARD_RANKS-1:0] ack_ready,\n"
     "    input logic [CARD_RANKS-1:0] read_valid,read_last,read_error,input logic [256*CARD_RANKS-1:0] read_data,output logic [CARD_RANKS-1:0] read_ready,\n"
     "    output logic abort_memory,output logic [2*CARD_RANKS-1:0] tx_valid,input logic [2*CARD_RANKS-1:0] tx_ready,output logic [512*CARD_RANKS-1:0] tx_data,\n"
     "    input logic [2*CARD_RANKS-1:0] rx_valid,output logic [2*CARD_RANKS-1:0] rx_ready,input logic [512*CARD_RANKS-1:0] rx_data,", 1),
    ("    ,output logic [7:0] probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [7:0][127:0] probe_operand,\n"
     "    output logic [7:0][5:0] probe_layer,output logic probe_vote_fire,output logic [7:0][17:0] probe_votes",
     "    ,output logic [CARD_RANKS-1:0] probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [CARD_RANKS-1:0][127:0] probe_operand,\n"
     "    output logic [CARD_RANKS-1:0][5:0] probe_layer,output logic probe_vote_fire,output logic [CARD_RANKS-1:0][17:0] probe_votes", 1),
    ("    typedef enum logic [2:0] {UNBOUND,READY,RUN,PUBLISH,FAILED,DRAIN} state_t;",
     "    // Supported shapes. Eight key/value heads need 8 or 16 ranks. The per-bank result and scale\n"
     "    // stores hold 128 tiles, which the 4,748-tile vocabulary fills from 64 banks up.\n"
     "    if (!((CARD_RANKS==8 || CARD_RANKS==16) && (CARD_BANKS==4 || CARD_BANKS==8) && CARD_RANKS*CARD_BANKS>=64)) begin: shape_check\n"
     "        initial $fatal(1,\"unsupported card shape\");\n"
     "    end\n"
     "    typedef enum logic [2:0] {UNBOUND,READY,RUN,PUBLISH,FAILED,DRAIN} state_t;", 1),
    ("    logic [7:0] result_owners;", "    logic [CARD_RANKS-1:0] result_owners;", 1),
    ("    logic [7:0] prefix_present;\n"
     "    logic [7:0] ready_bind,ready_start,embeddings,prepared,bad_tag,errors,token_present,bad_choice,aborts;\n"
     "    logic [7:0][56:0] tags;\n"
     "    logic [7:0][17:0] choices;",
     "    logic [CARD_RANKS-1:0] prefix_present;\n"
     "    logic [CARD_RANKS-1:0] ready_bind,ready_start,embeddings,prepared,bad_tag,errors,token_present,bad_choice,aborts;\n"
     "    logic [CARD_RANKS-1:0][56:0] tags;\n"
     "    logic [CARD_RANKS-1:0][17:0] choices;", 1),
    ("(result_owners ^ {8{selected}}) );", "(result_owners ^ {CARD_RANKS{selected}}) );", 1),
    ("    for(genvar r=0;r<8;r++) begin: dies\n"
     "        logic [1:0] send,take;\n"
     "        logic [1:0][255:0] message;\n"
     "        logic [7:0] fetch,raw_take,root_fetch,root_take;\n"
     "        logic [255:0] page,block,data;\n"
     "        logic command,is_write,offer_data,last,ack,read_take;\n"
     "        logic [33+TWO_TAPES:0] address;",
     "    for(genvar r=0;r<CARD_RANKS;r++) begin: dies\n"
     "        logic [1:0] send,take;\n"
     "        logic [1:0][255:0] message;\n"
     "        logic [CARD_BANKS-1:0] fetch,raw_take,root_fetch,root_take;\n"
     "        logic [CARD_BANKS*32-1:0] page,block;\n"
     "        logic [255:0] data;\n"
     "        logic command,is_write,offer_data,last,ack,read_take;\n"
     "        logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] address;", 1),
    (".bind_rank(3'(r)),", ".bind_rank(RANK_BITS'(r)),", 1),
    (".memory_idle(memory_idle[8*r+:8]),.payload_slot(payload_slot[8*r+:8]),.raw_valid(raw_valid[8*r+:8]),",
     ".memory_idle(memory_idle[CARD_BANKS*r+:CARD_BANKS]),.payload_slot(payload_slot[CARD_BANKS*r+:CARD_BANKS]),.raw_valid(raw_valid[CARD_BANKS*r+:CARD_BANKS]),", 1),
    (".raw_last(raw_last[8*r+:8]),.payload_request(fetch),.raw_ready(raw_take),.payload_page(page),.raw_data(raw_data[16384*r+:16384]),",
     ".raw_last(raw_last[CARD_BANKS*r+:CARD_BANKS]),.payload_request(fetch),.raw_ready(raw_take),.payload_page(page),.raw_data(raw_data[CARD_BANKS*2048*r+:CARD_BANKS*2048]),", 1),
    (".meta_accept(meta_accept[8*r+:8]),.meta_valid(meta_valid[8*r+:8]),.meta_last(meta_last[8*r+:8]),.meta_idle(meta_idle[8*r+:8]),",
     ".meta_accept(meta_accept[CARD_BANKS*r+:CARD_BANKS]),.meta_valid(meta_valid[CARD_BANKS*r+:CARD_BANKS]),.meta_last(meta_last[CARD_BANKS*r+:CARD_BANKS]),.meta_idle(meta_idle[CARD_BANKS*r+:CARD_BANKS]),", 1),
    (".meta_data(meta_data[4096*r+:4096]),", ".meta_data(meta_data[CARD_BANKS*512*r+:CARD_BANKS*512]),", 1),
    ("        assign payload_request[8*r+:8]=allowed ? fetch : '0;\n"
     "        assign payload_page[256*r+:256]=allowed ? page : '0;\n"
     "        assign raw_ready[8*r+:8]=allowed ? raw_take : '0;\n"
     "        assign meta_req[8*r+:8]=allowed ? root_fetch : '0;\n"
     "        assign meta_block[256*r+:256]=allowed ? block : '0;\n"
     "        assign meta_ready[8*r+:8]=allowed ? root_take : '0;",
     "        assign payload_request[CARD_BANKS*r+:CARD_BANKS]=allowed ? fetch : '0;\n"
     "        assign payload_page[CARD_BANKS*32*r+:CARD_BANKS*32]=allowed ? page : '0;\n"
     "        assign raw_ready[CARD_BANKS*r+:CARD_BANKS]=allowed ? raw_take : '0;\n"
     "        assign meta_req[CARD_BANKS*r+:CARD_BANKS]=allowed ? root_fetch : '0;\n"
     "        assign meta_block[CARD_BANKS*32*r+:CARD_BANKS*32]=allowed ? block : '0;\n"
     "        assign meta_ready[CARD_BANKS*r+:CARD_BANKS]=allowed ? root_take : '0;", 1),
    ("        assign cmd_address[(34+TWO_TAPES)*r+:34+TWO_TAPES]=allowed ? address : '0;",
     "        assign cmd_address[(KV_ADDRESS_BITS+TWO_TAPES)*r+:KV_ADDRESS_BITS+TWO_TAPES]=allowed ? address : '0;", 1),
]

for name, edits in EDITS.items():
    text = (base / name).read_text()
    for old, new, count in edits:
        found = text.count(old)
        if found != count:
            raise SystemExit(f"{name}: expected {count} of {old[:70]!r}, found {found}")
        text = text.replace(old, new)
    (out / name).write_text(text)
    print(f"{name}: {len(edits)} edits")
(out / "qwen_card_shape.sv").write_text(PACKAGE)
flist = (base / "sources.f").read_text()
assert flist.startswith("vocabulary_winner.sv\n") and "qwen_card_shape.sv" not in flist
(out / "sources.f").write_text("qwen_card_shape.sv\n" + flist)
print("qwen_card_shape.sv and sources.f written")
