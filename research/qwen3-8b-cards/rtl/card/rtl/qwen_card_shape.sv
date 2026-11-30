// Card shape of the Qwen3-8B inference card: dies on the ring (ranks) and model banks per die.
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
