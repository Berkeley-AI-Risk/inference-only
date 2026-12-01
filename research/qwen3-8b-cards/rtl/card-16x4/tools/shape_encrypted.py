"""Rewrite the clocked (encrypted-capable) serving assembly and its field authority, read at
commit PRIVATE-REVISION (work/base/integrated), into shape-generic form (work/src/integrated).
Exact replacements with required occurrence counts.
usage: python3 shape_encrypted.py BASE_DIR OUT_DIR
"""
import sys
from pathlib import Path

base, out = Path(sys.argv[1]), Path(sys.argv[2])
R = "[CARD_RANKS-1:0]"
G = "CARD_RANKS*CARD_BANKS"
EDITS = {}

EDITS["integrated/die/links/qwen_peer_cdc_ring.sv"] = [
    ("module qwen_peer_cdc_ring #(", "module qwen_peer_cdc_ring import qwen_card_shape::*; #(", 1),
    ("[7:0]", R, 5),
    ("[15:0]", "[2*CARD_RANKS-1:0]", 6),
    ("[4095:0]", "[512*CARD_RANKS-1:0]", 2),
    ("    for(genvar rank=0;rank<8;rank++) begin: ranks", "    for(genvar rank=0;rank<CARD_RANKS;rank++) begin: ranks", 1),
    ("    for(genvar lane=0;lane<16;lane++) begin: links\n"
     "        localparam integer SOURCE=lane/2;\n"
     "        localparam integer RECEIVER=(SOURCE+(lane%2 ? 7 : 1))%8;",
     "    for(genvar lane=0;lane<2*CARD_RANKS;lane++) begin: links\n"
     "        localparam integer SOURCE=lane/2;\n"
     "        // Direction 0 of die r arrives at die r+1, direction 1 at die r-1, around the ring.\n"
     "        localparam integer RECEIVER=(SOURCE+(lane%2 ? CARD_RANKS-1 : 1))%CARD_RANKS;", 1),
]

EDITS["integrated/die/links/qwen_cdc_stage_commit.sv"] = [
    ("module qwen_cdc_stage_commit #(", "module qwen_cdc_stage_commit import qwen_card_shape::*; #(", 1),
    ("[7:0]", R, 5),
    ("prepared_tag[8],", "prepared_tag[CARD_RANKS],", 1),
    ("held_tag[8],snapshot[8];", "held_tag[CARD_RANKS],snapshot[CARD_RANKS];", 1),
    ("    for(genvar r=0;r<8;r++) begin: ranks", "    for(genvar r=0;r<CARD_RANKS;r++) begin: ranks", 1),
]

EDITS["integrated/die/links/qwen_clocked_decode_control.sv"] = [
    ("module qwen_clocked_decode_control(", "module qwen_clocked_decode_control import qwen_card_shape::*; (", 1),
    ("[7:0]", R, 7),
    ("[2047:0]", "[256*CARD_RANKS-1:0]", 2),
    ("input logic [56:0] stage_tag[8], input logic [17:0] choices[8],",
     "input logic [56:0] stage_tag[CARD_RANKS], input logic [17:0] choices[CARD_RANKS],", 1),
    ("    logic [76:0] proposal[8],agreement;", "    logic [76:0] proposal[CARD_RANKS],agreement;", 1),
    ("    for(genvar r=0;r<8;r++) begin: ranks", "    for(genvar r=0;r<CARD_RANKS;r++) begin: ranks", 1),
]

EDITS["integrated/die/links/qwen_clocked_burst_group.sv"] = [
    ("// Eight numerical dies and 64 local memory ports. The memory and mutable\n"
     "// record interfaces use the clock of the die owning the corresponding bank.",
     "// CARD_RANKS numerical dies with CARD_BANKS local memory ports each (eight and eight by default).\n"
     "// The memory and mutable record interfaces use the clock of the die owning the corresponding bank.\n"
     "// Die r owns memory ports [CARD_BANKS*r +: CARD_BANKS], record port r, the record key\n"
     "// bind_record_keys[256*r +: 256] and the weight key private_weight_keys[256*r +: 256].", 1),
    ("module qwen_clocked_burst_group #(", "module qwen_clocked_burst_group import qwen_card_shape::*; #(", 1),
    ("    input logic clk,rst_n,clear,permit, input logic [7:0] rank_clk,",
     f"    input logic clk,rst_n,clear,permit, input logic {R} rank_clk,", 1),
    ("    input logic [2047:0] bind_record_keys,input logic [255:0] bind_peer_key,",
     "    input logic [256*CARD_RANKS-1:0] bind_record_keys,input logic [255:0] bind_peer_key,", 1),
    ("    input logic [7:0] weight_key_valid,output logic [7:0] weight_key_ready,\n"
     "    input logic [2047:0] private_weight_keys,\n"
     "    output logic [63:0] burst_valid,input logic [63:0] burst_ready,output logic [63:0][1:0] burst_id,\n"
     "    output logic [63:0] burst_metadata,output logic [63:0][47:0] burst_address,\n"
     "    input logic [63:0] rsp_valid,output logic [63:0] rsp_ready,input logic [63:0][1:0] rsp_id,\n"
     "    input logic [63:0][8*DQ_BITS-1:0] rsp_data,input logic [63:0] rsp_last,rsp_error,phy_idle,\n"
     "    input logic [7:0] record_idle,output logic [7:0] cmd_valid,input logic [7:0] cmd_ready,output logic [7:0] cmd_write,\n"
     "    output logic [271:0] cmd_address,output logic [7:0] write_valid,input logic [7:0] write_ready,\n"
     "    output logic [2047:0] write_data,output logic [7:0] write_last,input logic [7:0] ack_valid,ack_error,output logic [7:0] ack_ready,\n"
     "    input logic [7:0] read_valid,read_last,read_error,input logic [2047:0] read_data,output logic [7:0] read_ready,\n"
     "    output logic [7:0] abort_rank,output logic result_valid,input logic result_ready,",
     f"    input logic {R} weight_key_valid,output logic {R} weight_key_ready,\n"
     "    input logic [256*CARD_RANKS-1:0] private_weight_keys,\n"
     f"    output logic [{G}-1:0] burst_valid,input logic [{G}-1:0] burst_ready,output logic [{G}-1:0][1:0] burst_id,\n"
     f"    output logic [{G}-1:0] burst_metadata,output logic [{G}-1:0][47:0] burst_address,\n"
     f"    input logic [{G}-1:0] rsp_valid,output logic [{G}-1:0] rsp_ready,input logic [{G}-1:0][1:0] rsp_id,\n"
     f"    input logic [{G}-1:0][8*DQ_BITS-1:0] rsp_data,input logic [{G}-1:0] rsp_last,rsp_error,phy_idle,\n"
     f"    input logic {R} record_idle,output logic {R} cmd_valid,input logic {R} cmd_ready,output logic {R} cmd_write,\n"
     f"    output logic [CARD_RANKS*KV_ADDRESS_BITS-1:0] cmd_address,output logic {R} write_valid,input logic {R} write_ready,\n"
     f"    output logic [256*CARD_RANKS-1:0] write_data,output logic {R} write_last,input logic {R} ack_valid,ack_error,output logic {R} ack_ready,\n"
     f"    input logic {R} read_valid,read_last,read_error,input logic [256*CARD_RANKS-1:0] read_data,output logic {R} read_ready,\n"
     f"    output logic {R} abort_rank,output logic result_valid,input logic result_ready,", 1),
    ("    ,output logic [7:0] probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [7:0][127:0] probe_operand,\n"
     "    output logic [7:0][5:0] probe_layer,output logic [15:0] probe_sent,output logic [7:0] probe_stage_commit,probe_live",
     f"    ,output logic {R} probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic {R}[127:0] probe_operand,\n"
     f"    output logic {R}[5:0] probe_layer,output logic [2*CARD_RANKS-1:0] probe_sent,output logic {R} probe_stage_commit,probe_live", 1),
    ("    logic [7:0] rank_live,rank_reset_n,ready_bind,ready_start,local_bind,local_start;\n"
     "    logic [7:0] embed_offer,embed_accept,prepared,stage_accept,errors,prefix_present,token_present,prefix_take,token_take;\n"
     "    logic [56:0] stage_tag[8],commit_tag;\n"
     "    logic [17:0] choices[8];\n"
     "    logic [7:0] rank_keyed;\n"
     "    logic [31:0] generation;\n"
     "    logic [2047:0] record_keys;",
     f"    logic {R} rank_live,rank_reset_n,ready_bind,ready_start,local_bind,local_start;\n"
     f"    logic {R} embed_offer,embed_accept,prepared,stage_accept,errors,prefix_present,token_present,prefix_take,token_take;\n"
     "    logic [56:0] stage_tag[CARD_RANKS],commit_tag;\n"
     "    logic [17:0] choices[CARD_RANKS];\n"
     f"    logic {R} rank_keyed;\n"
     "    logic [31:0] generation;\n"
     "    logic [256*CARD_RANKS-1:0] record_keys;", 1),
    ("    logic [15:0] tx_valid,tx_ready,rx_valid,rx_ready;\n    logic [4095:0] tx_data,rx_data;",
     "    logic [2*CARD_RANKS-1:0] tx_valid,tx_ready,rx_valid,rx_ready;\n    logic [512*CARD_RANKS-1:0] tx_data,rx_data;", 1),
    ("    for(genvar r=0;r<8;r++) begin: dies\n"
     "        logic [7:0] memory_idle,payload_slot,raw_valid,raw_last,payload_request,raw_ready;\n"
     "        logic [255:0] payload_page,meta_block;\n"
     "        logic [16383:0] raw_data;\n"
     "        logic [7:0] meta_accept,meta_valid,meta_last,meta_idle,meta_req,meta_ready,port_error;\n"
     "        logic [4095:0] meta_data;\n"
     "        logic arithmetic_error,halted;\n"
     "        logic [7:0] bank_key_ready;",
     "    for(genvar r=0;r<CARD_RANKS;r++) begin: dies\n"
     "        logic [CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last,payload_request,raw_ready;\n"
     "        logic [CARD_BANKS*32-1:0] payload_page,meta_block;\n"
     "        logic [CARD_BANKS*2048-1:0] raw_data;\n"
     "        logic [CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle,meta_req,meta_ready,port_error;\n"
     "        logic [CARD_BANKS*512-1:0] meta_data;\n"
     "        logic arithmetic_error,halted;\n"
     "        logic [CARD_BANKS-1:0] bank_key_ready;", 1),
    ("        for(genvar b=0;b<8;b++) begin: banks\n            localparam integer P=8*r+b;",
     "        for(genvar b=0;b<CARD_BANKS;b++) begin: banks\n            localparam integer P=CARD_BANKS*r+b;", 1),
    (".bind_rank(3'(r)),", ".bind_rank(RANK_BITS'(r)),", 1),
    (".cmd_address(cmd_address[34*r+:34]),", ".cmd_address(cmd_address[KV_ADDRESS_BITS*r+:KV_ADDRESS_BITS]),", 1),
]

EDITS["integrated/die/links/qwen_clocked_serving_group.sv"] = [
    ("module qwen_clocked_serving_group #(", "module qwen_clocked_serving_group import qwen_card_shape::*; #(", 1),
    ("    input logic [7:0] rank_online, withdraw,", f"    input logic {R} rank_online, withdraw,", 1),
    ("    output logic [7:0] rank_permitted,output logic protected_use,\n"
     "    input logic [7:0] rank_clk,input logic [2047:0] bind_record_keys,input logic [255:0] bind_peer_key,",
     f"    output logic {R} rank_permitted,output logic protected_use,\n"
     f"    input logic {R} rank_clk,input logic [256*CARD_RANKS-1:0] bind_record_keys,input logic [255:0] bind_peer_key,", 1),
    ("    input logic [7:0] weight_key_valid,output logic [7:0] weight_key_ready,\n"
     "    input logic [2047:0] private_weight_keys,\n"
     "    output logic [63:0] burst_valid, input logic [63:0] burst_ready,output logic [63:0][1:0] burst_id,\n"
     "    output logic [63:0] burst_metadata,output logic [63:0][47:0] burst_address,\n"
     "    input logic [63:0] rsp_valid,output logic [63:0] rsp_ready,input logic [63:0][1:0] rsp_id,\n"
     "    input logic [63:0][8*DQ_BITS-1:0] rsp_data,input logic [63:0] rsp_last,rsp_error,phy_idle,\n"
     "    input logic [7:0] record_idle,output logic [7:0] cmd_valid,input logic [7:0] cmd_ready,output logic [7:0] cmd_write,\n"
     "    output logic [271:0] cmd_address,output logic [7:0] write_valid,input logic [7:0] write_ready,\n"
     "    output logic [2047:0] write_data,output logic [7:0] write_last,input logic [7:0] ack_valid,ack_error,output logic [7:0] ack_ready,\n"
     "    input logic [7:0] read_valid,read_last,read_error,input logic [2047:0] read_data,output logic [7:0] read_ready,\n"
     "    output logic [7:0] abort_rank,",
     f"    input logic {R} weight_key_valid,output logic {R} weight_key_ready,\n"
     "    input logic [256*CARD_RANKS-1:0] private_weight_keys,\n"
     f"    output logic [{G}-1:0] burst_valid, input logic [{G}-1:0] burst_ready,output logic [{G}-1:0][1:0] burst_id,\n"
     f"    output logic [{G}-1:0] burst_metadata,output logic [{G}-1:0][47:0] burst_address,\n"
     f"    input logic [{G}-1:0] rsp_valid,output logic [{G}-1:0] rsp_ready,input logic [{G}-1:0][1:0] rsp_id,\n"
     f"    input logic [{G}-1:0][8*DQ_BITS-1:0] rsp_data,input logic [{G}-1:0] rsp_last,rsp_error,phy_idle,\n"
     f"    input logic {R} record_idle,output logic {R} cmd_valid,input logic {R} cmd_ready,output logic {R} cmd_write,\n"
     f"    output logic [CARD_RANKS*KV_ADDRESS_BITS-1:0] cmd_address,output logic {R} write_valid,input logic {R} write_ready,\n"
     f"    output logic [256*CARD_RANKS-1:0] write_data,output logic {R} write_last,input logic {R} ack_valid,ack_error,output logic {R} ack_ready,\n"
     f"    input logic {R} read_valid,read_last,read_error,input logic [256*CARD_RANKS-1:0] read_data,output logic {R} read_ready,\n"
     f"    output logic {R} abort_rank,", 1),
    ("    ,output logic probe_prefix_retire, output logic [7:0] probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [7:0][127:0] probe_operand,\n"
     "    output logic [7:0][5:0] probe_layer,output logic [15:0] probe_sent,output logic [7:0] probe_stage_commit,probe_live",
     f"    ,output logic probe_prefix_retire, output logic {R} probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic {R}[127:0] probe_operand,\n"
     f"    output logic {R}[5:0] probe_layer,output logic [2*CARD_RANKS-1:0] probe_sent,output logic {R} probe_stage_commit,probe_live", 1),
]

# Deployment identity of the lab card: SHA-256 of
#   "NDIE-LAB-1/Qwen3-8B-W8/greedy/<ranks>x<ports>/ranks:" + bytes(range(ranks)) + MODEL + LAYOUT + PAGE_ROOTS
# (treaty/make_fixtures.py GROUP). 8 x 64 is the enrolled identity; 16 x 64 is this work's proposal.
EDITS["integrated/treaty/qwen_field_authority.sv"] = [
    ("module qwen_field_authority #(", "module qwen_field_authority import qwen_card_shape::*; #(", 1),
    ("    input logic [7:0] rank_online, withdraw,", f"    input logic {R} rank_online, withdraw,", 1),
    ("    output logic [7:0] rank_permitted,output logic protected_use", f"    output logic {R} rank_permitted,output logic protected_use", 1),
    ("    localparam logic [255:0] DEPLOYMENT=256'hbab585a1b674e5aa936f6d789961ad047ff0fe6ecd128569dd95b712a1f7a16b;",
     "    // The deployment commitment names the ordered rank membership, so each card shape has its own.\n"
     "    // Eight ranks: the enrolled lab identity (unchanged). Sixteen ranks: the same formula of\n"
     "    // treaty/make_fixtures.py with \"16x64\" and ranks 0..15 (a lab proposal, not an enrolled identity).\n"
     "    localparam logic [255:0] DEPLOYMENT=CARD_RANKS==8 ?\n"
     "        256'hbab585a1b674e5aa936f6d789961ad047ff0fe6ecd128569dd95b712a1f7a16b :\n"
     "        256'h9299004d9253123783f712d2109b351b3d02d686fc1437108fc8a25ea6be650e;\n"
     "    if (!((CARD_RANKS==8 && CARD_BANKS==8) || (CARD_RANKS==16 && CARD_BANKS==4))) begin: deployment_shape\n"
     "        initial $fatal(1,\"no deployment identity for this card shape\");\n"
     "    end", 1),
    ("    logic [2:0] grant_rank;", "    logic [RANK_BITS-1:0] grant_rank;", 1),
    (".rank_online(rank_online & {8{current}}),", ".rank_online(rank_online & {CARD_RANKS{current}}),", 1),
]

EDITS["integrated/treaty/signed_home_lease.sv"] = [
    ("module signed_home_lease #(", "module signed_home_lease import qwen_card_shape::*; #(", 1),
    ("    output logic [2:0] grant_rank, output logic [127:0] grant_boot,",
     "    output logic [RANK_BITS-1:0] grant_rank, output logic [127:0] grant_boot,", 1),
    ("    assign grant_rank=message[194:192];",
     "    // The grant names its rank in a 64-bit big-endian field; every bit above the rank index must be zero.\n"
     "    assign grant_rank=message[192+:RANK_BITS];", 1),
    ("                  message[255:195]=='0 && message[191:0]=='0 && grant_ready;",
     "                  message[255:192+RANK_BITS]=='0 && message[191:0]=='0 && grant_ready;", 1),
]

EDITS["integrated/renewable_group.sv"] = [
    ("module renewable_group #(", "module renewable_group import qwen_card_shape::*; #(", 1),
    ("module home_lease_bank #(", "module home_lease_bank import qwen_card_shape::*; #(", 1),
    ("[7:0]", R, 5),
    ("    input logic [2:0] grant_rank,", "    input logic [RANK_BITS-1:0] grant_rank,", 2),
    ("    logic [63:0] last_serial[8], deadline[8];", "    logic [63:0] last_serial[CARD_RANKS], deadline[CARD_RANKS];", 1),
    ("    for (genvar r=0;r<8;r++) begin: check_rank", "    for (genvar r=0;r<CARD_RANKS;r++) begin: check_rank", 1),
    ("            for (int r=0;r<8;r++) begin last_serial[r]<=0; deadline[r]<=0; end",
     "            for (int r=0;r<CARD_RANKS;r++) begin last_serial[r]<=0; deadline[r]<=0; end", 1),
]

T = "integrated/die/memory/test_group.cpp"
EDITS[T] = [
    ("using Flit=std::array<uint32_t,8>;\n",
     "using Flit=std::array<uint32_t,8>;\n"
     "// Card shape: must equal the QWEN_CARD_RANKS and QWEN_CARD_BANKS the model was generated with\n"
     "// (the constructor checks the port widths). The defaults are the original 8 x 8.\n"
     "#ifndef CARD_RANKS\n#define CARD_RANKS 8\n#endif\n#ifndef CARD_BANKS\n#define CARD_BANKS 8\n#endif\n"
     "constexpr unsigned RANKS=CARD_RANKS,BANKS=CARD_BANKS,LANES=2*RANKS,PORTS=RANKS*BANKS;\n"
     "constexpr unsigned KV_ADDRESS_BITS=31+(RANKS==16 ? 4 : 3);   // {rank, layer[5:0], position[14:0], 10'b0}\n"
     "constexpr uint32_t RANK_MASK=(1u<<RANKS)-1;\n"
     "static_assert((RANKS==8 || RANKS==16) && PORTS==64,\"the harness drives 64 memory ports on 8 or 16 dies\");\n"
     "constexpr unsigned phase_flits(unsigned half_bytes){\n"
     "    unsigned flits=0;\n"
     "    for(unsigned at=0;at<half_bytes;at+=1024)flits+=1+(half_bytes-at<1024 ? half_bytes-at : 1024)/32;\n"
     "    return flits;\n"
     "}\n"
     "constexpr unsigned layer_flits=(RANKS-1)*(3*phase_flits(4096/RANKS)+phase_flits(12288/RANKS)),winner_flits=2*(RANKS-1);\n"
     "static_assert(RANKS!=8 || (layer_flits==707 && winner_flits==14),\"eight-rank ring counts\");\n"
     "constexpr const char* rank_word=RANKS==8 ? \"eight\" : \"sixteen\";\n"
     "// Bits [offset, offset+width) of a model port of any Verilator width class.\n"
     "template<class V> static uint64_t field(const V& value,unsigned offset,unsigned width){\n"
     "    if constexpr(std::is_integral_v<V>) return (uint64_t(value)>>offset)&((uint64_t(1)<<width)-1);\n"
     "    else{\n"
     "        uint64_t result=0;\n"
     "        for(unsigned i=0;i<width;i++)result|=uint64_t((value[(offset+i)/32]>>((offset+i)%32))&1u)<<i;\n"
     "        return result;\n"
     "    }\n"
     "}\n", 1),
    ("#include <string>\n", "#include <string>\n#include <type_traits>\n", 1),
    ("    static constexpr unsigned beat_bytes=sizeof(Device{}.rsp_data)/64;", "    static constexpr unsigned beat_bytes=sizeof(Device{}.rsp_data)/PORTS;", 1),
    ("    uint8_t keyed_ranks=0;\n    std::array<uint64_t,64> tag_bursts{};", "    uint32_t keyed_ranks=0;\n    std::array<uint64_t,PORTS> tag_bursts{};", 1),
    ("    std::array<Port,64> ports{};\n    std::array<Peer,16> links{};\n    std::array<History,8> history{};",
     "    std::array<Port,PORTS> ports{};\n    std::array<Peer,LANES> links{};\n    std::array<History,RANKS> history{};", 1),
    ("        dest(args[3]),embedding(std::stoull(args[4])) {\n",
     "        dest(args[3]),embedding(std::stoull(args[4])) {\n"
     "        check(sizeof(d.write_data)==32*RANKS && sizeof(d.burst_address)==6*PORTS && sizeof(d.private_weight_keys)==32*RANKS,\"harness card shape differs from the model\");\n", 1),
    ("d.weight_key_valid=0;std::fill_n(&d.private_weight_keys[0],64,0);", "d.weight_key_valid=0;std::fill_n(&d.private_weight_keys[0],8*RANKS,0);", 1),
    ("for(unsigned i=0;i<64;i++)d.bind_record_keys[i]=0x10203040u+i;", "for(unsigned i=0;i<8*RANKS;i++)d.bind_record_keys[i]=0x10203040u+i;", 2),
    ("        d.rank_online=255;", "        d.rank_online=RANK_MASK;", 1),
    ("    static unsigned sink(unsigned lane){return 2*((lane/2+(lane%2 ? 7 : 1))%8)+lane%2;}",
     "    static unsigned sink(unsigned lane){return 2*((lane/2+(lane%2 ? RANKS-1 : 1))%RANKS)+lane%2;}", 1),
    ("        const unsigned rate=23+rank;",
     "        // Rank clocks run at 23/31 to 30/31 of the management clock. Sixteen ranks span the same\n"
     "        // range: ranks 2k and 2k+1 share the rate of eight-rank die k, at different phases.\n"
     "        const unsigned rate=23+rank*8/RANKS;", 1),
    ("        d.weight_key_valid=permitted() ? uint8_t(~keyed_ranks) & d.weight_key_ready : 0;\n"
     "        for(unsigned r=0;r<8;r++){",
     "        d.weight_key_valid=permitted() ? (~keyed_ranks & RANK_MASK) & d.weight_key_ready : 0;\n"
     "        for(unsigned r=0;r<RANKS;r++){", 1),
    ("        for(unsigned b=0;b<64;b++) {\n            uint64_t bit=uint64_t(1)<<b;\n            auto& p=ports[b];p.selected=4;",
     "        for(unsigned b=0;b<PORTS;b++) {\n            uint64_t bit=uint64_t(1)<<b;\n            auto& p=ports[b];p.selected=4;", 1),
    ("        for(unsigned i=0;i<16;i++) {\n            if(!links[i].full) {", "        for(unsigned i=0;i<LANES;i++) {\n            if(!links[i].full) {", 1),
    ("        for(unsigned r=0;r<8;r++){\n            auto& h=history[r];unsigned b=1u<<r;\n            if(h.phase==Phase::Idle){",
     "        for(unsigned r=0;r<RANKS;r++){\n            auto& h=history[r];unsigned b=1u<<r;\n            if(h.phase==Phase::Idle){", 1),
    ("        for(unsigned b=0;b<64;b++) {\n            if(!rank_edge(b/8))continue;", "        for(unsigned b=0;b<PORTS;b++) {\n            if(!rank_edge(b/BANKS))continue;", 1),
    ("                if(d.abort_rank & (1u<<(b/8)))++stale;", "                if(d.abort_rank & (1u<<(b/BANKS)))++stale;", 1),
    ("                check(keyed_ranks==255,\"weight or metadata request before all eight key deliveries\");",
     "                check(keyed_ranks==RANK_MASK,\"weight or metadata request before all rank key deliveries\");", 1),
    ("        for(unsigned i=0;i<16;i++){\n#ifdef QWEN_CLOCKED", "        for(unsigned i=0;i<LANES;i++){\n#ifdef QWEN_CLOCKED", 1),
    ("        for(unsigned r=0;r<8;r++){\n            auto& h=history[r];unsigned b=1u<<r;\n            if(!rank_edge(r))continue;",
     "        for(unsigned r=0;r<RANKS;r++){\n            auto& h=history[r];unsigned b=1u<<r;\n            if(!rank_edge(r))continue;", 1),
    ("                uint64_t address=packed(&d.cmd_address[0],r,34);", "                uint64_t address=field(d.cmd_address,KV_ADDRESS_BITS*r,KV_ADDRESS_BITS);", 1),
    ("        for(unsigned r=0;r<8;r++)if(rank_edge(r))rising|=1u<<r;", "        for(unsigned r=0;r<RANKS;r++)if(rank_edge(r))rising|=1u<<r;", 1),
    ("        auto accepted=uint8_t(rising & d.weight_key_valid & d.weight_key_ready);\n"
     "        check(!accepted || (permitted() && d.rank_permitted==255),\"key accepted outside grant\");",
     "        auto accepted=uint32_t(rising & d.weight_key_valid & d.weight_key_ready) & RANK_MASK;\n"
     "        check(!accepted || (permitted() && d.rank_permitted==RANK_MASK),\"key accepted outside grant\");", 1),
    ("        for(unsigned rank=0;rank<8;rank++){\n"
     "            send(field_fixture::rank0+rank*1580,true);\n"
     "            check(d.rank_permitted==((1u<<(rank+1))-1) && permitted()==(rank==7),\"rank lease ownership\");",
     "        for(unsigned rank=0;rank<RANKS;rank++){\n"
     "            send(field_fixture::rank0+rank*1580,true);\n"
     "            check(d.rank_permitted==((1u<<(rank+1))-1) && permitted()==(rank==RANKS-1),\"rank lease ownership\");", 1),
    ("        std::array<unsigned,8> seen{},local{};\n        std::array<std::ofstream,8> outputs;\n        for(unsigned r=0;r<8;r++){",
     "        std::array<unsigned,RANKS> seen{},local{};\n        std::array<std::ofstream,RANKS> outputs;\n        for(unsigned r=0;r<RANKS;r++){", 1),
    ("        std::array<uint64_t,64> start_requests{};\n        for(unsigned b=0;b<64;b++)start_requests[b]=ports[b].sequence;",
     "        std::array<uint64_t,PORTS> start_requests{};\n        for(unsigned b=0;b<PORTS;b++)start_requests[b]=ports[b].sequence;", 1),
    ("        std::array<unsigned,8> vocabulary_starts{};", "        std::array<unsigned,RANKS> vocabulary_starts{};", 1),
    ("            check(permitted() && d.rank_permitted==255 && d.treaty_current,", "            check(permitted() && d.rank_permitted==RANK_MASK && d.treaty_current,", 1),
    ("            for(unsigned r=0;r<8;r++){\n                if(!rank_edge(r))continue;\n                if(d.probe_vocabulary_start",
     "            for(unsigned r=0;r<RANKS;r++){\n                if(!rank_edge(r))continue;\n                if(d.probe_vocabulary_start", 1),
    ("                    check(((d.probe_layer>>(6*r))&63)==1+local[r]/512 && local[r]<35*512,\"wrong internal layer\");",
     "                    check(field(d.probe_layer,6*r,6)==1+local[r]/512 && local[r]<35*512,\"wrong internal layer\");", 1),
    ("authenticated 4096 embedding components on all eight dies at \"", "authenticated 4096 embedding components on all \"<<rank_word<<\" dies at \"", 1),
    ("                check(flits-initial_flits==16*(36*707+14*heads*final_gathers),\"incomplete authenticated ring\");",
     "                check(flits-initial_flits==LANES*(36*layer_flits+winner_flits*heads*final_gathers),\"incomplete authenticated ring\");", 1),
    ("                for(unsigned r=0;r<8;r++){\n                    auto& h=history[r];\n                    check(local[r]==35*512",
     "                for(unsigned r=0;r<RANKS;r++){\n                    auto& h=history[r];\n                    check(local[r]==35*512", 1),
    ("                for(unsigned b=0;b<64;b++)check(ports[b].sequence>start_requests[b],\"unused model port\");",
     "                for(unsigned b=0;b<PORTS;b++)check(ports[b].sequence>start_requests[b],\"unused model port\");", 1),
    ("<<clock-began<<\" \"<<heads*8<<\" \"<<flits-initial_flits", "<<clock-began<<\" \"<<heads*RANKS<<\" \"<<flits-initial_flits", 1),
]

for name, edits in EDITS.items():
    text = (base / name).read_text()
    for old, new, count in edits:
        found = text.count(old)
        if found != count:
            raise SystemExit(f"{name}: expected {count} of {old[:80]!r}, found {found}")
        text = text.replace(old, new)
    (out / name).parent.mkdir(parents=True, exist_ok=True)
    (out / name).write_text(text)
    print(f"{name}: {len(edits)} edits")
