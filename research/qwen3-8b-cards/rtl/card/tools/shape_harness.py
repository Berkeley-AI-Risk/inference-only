"""Rewrite the testbench top, the C++ harness and the bank page model (work/base) into their
shape-generic forms (work/src). Exact replacements with required occurrence counts.
usage: python3 shape_harness.py BASE_DIR OUT_DIR
"""
import sys
from pathlib import Path

base, out = Path(sys.argv[1]), Path(sys.argv[2])
G = "CARD_RANKS*CARD_BANKS"
EDITS = {}

EDITS["integrated/die/qwen_compute_group_tb.sv"] = [
    ("module qwen_compute_group_tb #(", "module qwen_compute_group_tb import qwen_card_shape::*; #(", 1),
    ("    input logic [2047:0] bind_record_keys,input logic [255:0] bind_peer_key,",
     "    input logic [256*CARD_RANKS-1:0] bind_record_keys,input logic [255:0] bind_peer_key,", 1),
    ("    input logic [7:0] in_valid,output logic [7:0] in_ready,input logic [1023:0] original,\n"
     "    input logic [63:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [63:0] payload_request,raw_ready,\n"
     "    output logic [2047:0] payload_page,input logic [131071:0] raw_data,\n"
     "    input logic [63:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [32767:0] meta_data,\n"
     "    output logic [63:0] meta_req,meta_ready,output logic [2047:0] meta_block,\n"
     "    input logic [7:0] record_idle,output logic [7:0] cmd_valid,input logic [7:0] cmd_ready,output logic [7:0] cmd_write,\n"
     "    output logic [8*(34+TWO_TAPES)-1:0] cmd_address,output logic [7:0] write_valid,input logic [7:0] write_ready,\n"
     "    output logic [2047:0] write_data,output logic [7:0] write_last,input logic [7:0] ack_valid,ack_error,output logic [7:0] ack_ready,\n"
     "    input logic [7:0] read_valid,read_last,read_error,input logic [2047:0] read_data,output logic [7:0] read_ready,\n"
     "    output logic abort_memory,output logic [15:0] tx_valid,input logic [15:0] tx_ready,output logic [4095:0] tx_data,\n"
     "    input logic [15:0] rx_valid,output logic [15:0] rx_ready,input logic [4095:0] rx_data,\n"
     "    output logic [7:0] out_valid,input logic [7:0] out_ready,output logic [1023:0] out_data,output logic out_last,done,fault,\n"
     "    output logic [7:0] probe_embedding_fire,probe_local_fire,output logic [7:0][127:0] probe_embedding_words,probe_local_words,\n"
     "    output logic [7:0][5:0] probe_local_layer,output logic probe_public_valid,probe_public_ready,output logic [17:0] probe_public_token\n"
     ");\n"
     "    logic [7:0] acknowledged;\n"
     "    logic vote_fire;\n"
     "    logic [7:0][17:0] votes,saved_votes;\n"
     "    logic [7:0][127:0] operands;",
     "    input logic [CARD_RANKS-1:0] in_valid,output logic [CARD_RANKS-1:0] in_ready,input logic [128*CARD_RANKS-1:0] original,\n"
     f"    input logic [{G}-1:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [{G}-1:0] payload_request,raw_ready,\n"
     f"    output logic [{G}*32-1:0] payload_page,input logic [{G}*2048-1:0] raw_data,\n"
     f"    input logic [{G}-1:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [{G}*512-1:0] meta_data,\n"
     f"    output logic [{G}-1:0] meta_req,meta_ready,output logic [{G}*32-1:0] meta_block,\n"
     "    input logic [CARD_RANKS-1:0] record_idle,output logic [CARD_RANKS-1:0] cmd_valid,input logic [CARD_RANKS-1:0] cmd_ready,output logic [CARD_RANKS-1:0] cmd_write,\n"
     "    output logic [CARD_RANKS*(KV_ADDRESS_BITS+TWO_TAPES)-1:0] cmd_address,output logic [CARD_RANKS-1:0] write_valid,input logic [CARD_RANKS-1:0] write_ready,\n"
     "    output logic [256*CARD_RANKS-1:0] write_data,output logic [CARD_RANKS-1:0] write_last,input logic [CARD_RANKS-1:0] ack_valid,ack_error,output logic [CARD_RANKS-1:0] ack_ready,\n"
     "    input logic [CARD_RANKS-1:0] read_valid,read_last,read_error,input logic [256*CARD_RANKS-1:0] read_data,output logic [CARD_RANKS-1:0] read_ready,\n"
     "    output logic abort_memory,output logic [2*CARD_RANKS-1:0] tx_valid,input logic [2*CARD_RANKS-1:0] tx_ready,output logic [512*CARD_RANKS-1:0] tx_data,\n"
     "    input logic [2*CARD_RANKS-1:0] rx_valid,output logic [2*CARD_RANKS-1:0] rx_ready,input logic [512*CARD_RANKS-1:0] rx_data,\n"
     "    output logic [CARD_RANKS-1:0] out_valid,input logic [CARD_RANKS-1:0] out_ready,output logic [128*CARD_RANKS-1:0] out_data,output logic out_last,done,fault,\n"
     "    output logic [CARD_RANKS-1:0] probe_embedding_fire,probe_local_fire,output logic [CARD_RANKS-1:0][127:0] probe_embedding_words,probe_local_words,\n"
     "    output logic [CARD_RANKS-1:0][5:0] probe_local_layer,output logic probe_public_valid,probe_public_ready,output logic [17:0] probe_public_token\n"
     ");\n"
     "    logic [CARD_RANKS-1:0] acknowledged;\n"
     "    logic vote_fire;\n"
     "    logic [CARD_RANKS-1:0][17:0] votes,saved_votes;\n"
     "    logic [CARD_RANKS-1:0][127:0] operands;", 1),
    ("    assign out_valid={8{probe_public_valid}} & ~acknowledged;", "    assign out_valid={CARD_RANKS{probe_public_valid}} & ~acknowledged;", 1),
    ("    for(genvar r=0;r<8;r++) assign out_data", "    for(genvar r=0;r<CARD_RANKS;r++) assign out_data", 1),
]

EDITS["integrated/ffn/ffn_memory.hpp"] = [
    ('#include "../../memory-fabric/validation/raw-width/memory_service.hpp"\n',
     '#include "../../memory-fabric/validation/raw-width/memory_service.hpp"\n'
     '// Card shape (dies on the ring, model banks per die). The defaults are the original 8 x 8.\n'
     '#ifndef CARD_RANKS\n#define CARD_RANKS 8\n#endif\n#ifndef CARD_BANKS\n#define CARD_BANKS 8\n#endif\n', 1),
    ("    void append(unsigned rank,unsigned bank,uint64_t weights,uint64_t scales,\n"
     "                unsigned tiles=384,unsigned parts=2) {\n"
     "        std::vector<unsigned> records;\n"
     "        unsigned previous=~0u;\n"
     "        for (unsigned t=rank*tiles/8;t<(rank+1)*tiles/8;++t) if (t%8==bank) {",
     "    // Rank r owns tiles [floor(r*tiles/RANKS), floor((r+1)*tiles/RANKS)); Key and Value (kv) are\n"
     "    // cut into the model's eight key/value heads and rank r owns head r/(RANKS/8). Bank b owns\n"
     "    // the tiles t with t mod BANKS == b. The image slot of a tile does not depend on the shape.\n"
     "    void append(unsigned rank,unsigned bank,uint64_t weights,uint64_t scales,\n"
     "                unsigned tiles=384,unsigned parts=2,bool kv=false) {\n"
     "        std::vector<unsigned> records;\n"
     "        unsigned previous=~0u;\n"
     "        const unsigned slices=kv ? 8 : CARD_RANKS, slice=kv ? rank/(CARD_RANKS/8) : rank;\n"
     "        for (unsigned t=slice*tiles/slices;t<(slice+1)*tiles/slices;++t) if (t%CARD_BANKS==bank) {", 1),
]

H = "integrated/kv/test_attention_group.cpp"
EDITS[H] = [
    ('constexpr unsigned flits_per_lane=full_layer ? 707 : 119;\n',
     '// Card shape. CARD_RANKS and CARD_BANKS (ffn_memory.hpp, default 8 and 8) must equal the\n'
     '// QWEN_CARD_RANKS and QWEN_CARD_BANKS the model was generated with; the constructor checks the port widths.\n'
     'constexpr unsigned RANKS=CARD_RANKS,BANKS=CARD_BANKS,LANES=2*RANKS,GROUP_BANKS=RANKS*BANKS;\n'
     'constexpr unsigned RANK_BITS=RANKS==16 ? 4 : 3;\n'
     'constexpr unsigned KV_ADDRESS_BITS=31+RANK_BITS;   // {rank, layer[5:0], position[14:0], 10\'b0}\n'
     'constexpr uint32_t RANK_MASK=(1u<<RANKS)-1,TOP_RANK=1u<<(RANKS-1);\n'
     'static_assert((RANKS==8 || RANKS==16) && GROUP_BANKS==64,"the harness drives 64 model banks on 8 or 16 dies");\n'
     '// One ring frame is a header flit and up to 1,024 payload bytes; a phase forwards one half-shard.\n'
     'constexpr unsigned phase_flits(unsigned half_bytes){\n'
     '    unsigned flits=0;\n'
     '    for(unsigned at=0;at<half_bytes;at+=1024)flits+=1+(half_bytes-at<1024 ? half_bytes-at : 1024)/32;\n'
     '    return flits;\n'
     '}\n'
     'constexpr unsigned flits_per_lane=(RANKS-1)*(full_layer ? 3*phase_flits(4096/RANKS)+phase_flits(12288/RANKS) : phase_flits(4096/RANKS));\n'
     'constexpr unsigned winner_flits=2*(RANKS-1);\n'
     'static_assert(RANKS!=8 || (flits_per_lane==(full_layer ? 707u : 119u) && winner_flits==14),"eight-rank ring counts");\n'
     '// Bits [offset, offset+width) of a model port of any Verilator width class.\n'
     'template<class T> static uint64_t field(const T &value,unsigned offset,unsigned width){\n'
     '    if constexpr(std::is_integral_v<T>) return (uint64_t(value)>>offset)&((uint64_t(1)<<width)-1);\n'
     '    else{\n'
     '        uint64_t result=0;\n'
     '        for(unsigned i=0;i<width;i++)result|=uint64_t((value[(offset+i)/32]>>((offset+i)%32))&1u)<<i;\n'
     '        return result;\n'
     '    }\n'
     '}\n', 1),
    ('#include <map>\n', '#include <map>\n#include <type_traits>\n', 1),
    ("        for(unsigned op=0;op<3;op++)bank.append(rank,local,matrix[2*op],matrix[2*op+1],op==0 ? 128 : 32);",
     "        for(unsigned op=0;op<3;op++)bank.append(rank,local,matrix[2*op],matrix[2*op+1],op==0 ? 128 : 32,2,op!=0);", 1),
    ("    std::array<Storage,8> store;", "    std::array<Storage,RANKS> store;", 1),
    ("d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=255;d.links_idle=1;\n"
     "        d.raw_valid=1;", "d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=RANK_MASK;d.links_idle=1;\n"
     "        d.raw_valid=1;", 1),
    ("        demand(model && metadata,\"model files\");",
     "        demand(sizeof(d.bind_record_keys)==32*RANKS && sizeof(d.raw_data)==256*GROUP_BANKS && sizeof(d.tx_data)==32*LANES,\n"
     "               \"harness card shape differs from the model\");\n"
     "        demand(model && metadata,\"model files\");", 1),
    ("        for(unsigned i=0;i<32;i++)demand(!d.out_data[i],\"unqualified output bus\");",
     "        for(unsigned i=0;i<4*RANKS;i++)demand(!d.out_data[i],\"unqualified output bus\");", 1),
    ("d.bind_valid=1;d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=255;\n"
     "        for(unsigned j=0;j<8;j++)d.bind_peer_key[j]=0x01020304u+key+j;\n"
     "        for(unsigned j=0;j<64;j++)d.bind_record_keys[j]=0x10203040u+j;",
     "d.bind_valid=1;d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=RANK_MASK;\n"
     "        for(unsigned j=0;j<8;j++)d.bind_peer_key[j]=0x01020304u+key+j;\n"
     "        for(unsigned j=0;j<8*RANKS;j++)d.bind_record_keys[j]=0x10203040u+j;", 1),
    ("        d.links_idle=1;d.record_idle=127;d.eval();demand(!d.bind_ready,\"rank drain bypass\");tick();\n"
     "        d.record_idle=255;d.memory_idle^=uint64_t(1)<<49;",
     "        d.links_idle=1;d.record_idle=RANK_MASK^TOP_RANK;d.eval();demand(!d.bind_ready,\"rank drain bypass\");tick();\n"
     "        d.record_idle=RANK_MASK;d.memory_idle^=uint64_t(1)<<49;", 1),
    ("std::fill_n(&d.bind_record_keys[0],64,0);", "std::fill_n(&d.bind_record_keys[0],8*RANKS,0);", 1),
    ("        d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=255;d.links_idle=1;\n"
     "        d.bind_valid=1;d.bind_generation=generation;",
     "        d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=RANK_MASK;d.links_idle=1;\n"
     "        d.bind_valid=1;d.bind_generation=generation;", 1),
    ("        std::array<Bank,64> banks;std::array<Link,16> links;\n"
     "        std::array<unsigned,8> loaded{},received{};\n"
     "        std::array<unsigned,16> sends{};\n"
     "        std::array<Bytes,8> results;\n"
     "        for(unsigned b=0;b<64;b++) {\n"
     "            if(token_service && b%8==0) banks[b].pages.push_back((embedding+uint64_t(token)*8192)/PAGE);\n"
     "            for(auto &desc:layers) desc.plan(banks[b],b/8,b%8,rotary+pos*256);\n"
     "            if (token_output) {\n"
     "                if (b%8==0) for(unsigned p=final_norm/PAGE;p<=(final_norm+8191)/PAGE;p++)\n"
     "                    banks[b].pages.push_back(p);\n"
     "                banks[b].append(b/8,b%8,head_codes,head_scales,4748,2);",
     "        std::array<Bank,GROUP_BANKS> banks;std::array<Link,LANES> links;\n"
     "        std::array<unsigned,RANKS> loaded{},received{};\n"
     "        std::array<unsigned,LANES> sends{};\n"
     "        std::array<Bytes,RANKS> results;\n"
     "        for(unsigned b=0;b<GROUP_BANKS;b++) {\n"
     "            if(token_service && b%BANKS==0) banks[b].pages.push_back((embedding+uint64_t(token)*8192)/PAGE);\n"
     "            for(auto &desc:layers) desc.plan(banks[b],b/BANKS,b%BANKS,rotary+pos*256);\n"
     "            if (token_output) {\n"
     "                if (b%BANKS==0) for(unsigned p=final_norm/PAGE;p<=(final_norm+8191)/PAGE;p++)\n"
     "                    banks[b].pages.push_back(p);\n"
     "                banks[b].append(b/BANKS,b%BANKS,head_codes,head_scales,4748,2);", 1),
    ("        std::array<unsigned,8> next_layer{}, local_beats{};\n"
     "        std::array<Bytes,8> local_capture;",
     "        std::array<unsigned,RANKS> next_layer{}, local_beats{};\n"
     "        std::array<Bytes,RANKS> local_capture;", 1),
    ("        d.record_idle=255;d.layer=(token_output", "        d.record_idle=RANK_MASK;d.layer=(token_output", 1),
    ("const auto receive_lane=[](unsigned lane){return 2*((lane/2+(lane%2?7:1))%8)+lane%2;};",
     "const auto receive_lane=[](unsigned lane){return 2*((lane/2+(lane%2?RANKS-1:1))%RANKS)+lane%2;};", 1),
    ("            for(unsigned r=0;r<8;r++){\n                unsigned bit=1u<<r;auto &s=store[r];\n                if(token_service) {",
     "            for(unsigned r=0;r<RANKS;r++){\n                unsigned bit=1u<<r;auto &s=store[r];\n                if(token_service) {", 1),
    ("(r!=7 || received[r]!=result_words-1 || held>=17)", "(r!=RANKS-1 || received[r]!=result_words-1 || held>=17)", 1),
    ("            for(unsigned l=0;l<16;l++){\n                if(!links[l].full)", "            for(unsigned l=0;l<LANES;l++){\n                if(!links[l].full)", 1),
    ("loaded[0]==512 && loaded[7]==512 &&", "loaded[0]==512 && loaded[RANKS-1]==512 &&", 1),
    ("                for(unsigned r=0;r<8;r++){\n                    const unsigned vote=",
     "                for(unsigned r=0;r<RANKS;r++){\n                    const unsigned vote=", 1),
    ("                for(unsigned r=0;r<8;r++){\n                    demand(received[r]==result_words",
     "                for(unsigned r=0;r<RANKS;r++){\n                    demand(received[r]==result_words", 1),
    ("                for(unsigned l=0;l<16;l++)demand(sends[l]==model_layers*flits_per_lane+(token_output ? 14u : 0u) && !links[l].full,\"neighbor coverage\");",
     "                for(unsigned l=0;l<LANES;l++)demand(sends[l]==model_layers*flits_per_lane+(token_output ? winner_flits : 0u) && !links[l].full,\"neighbor coverage\");", 1),
    ("                if(held==9){d.out_ready=255;d.permit=0;", "                if(held==9){d.out_ready=RANK_MASK;d.permit=0;", 1),
    ("            if((d.out_valid&128) && received[7]==result_words-1 && !(d.out_ready&128))++held;",
     "            if((d.out_valid&TOP_RANK) && received[RANKS-1]==result_words-1 && !(d.out_ready&TOP_RANK))++held;", 1),
    ("            for(unsigned r=0;r<8;r++){\n                unsigned bit=1u<<r;auto &s=store[r];\n                if(d.in_valid & d.in_ready & bit)",
     "            for(unsigned r=0;r<RANKS;r++){\n                unsigned bit=1u<<r;auto &s=store[r];\n                if(d.in_valid & d.in_ready & bit)", 1),
    ("                    unsigned local_layer=(d.probe_local_layer>>(6*r))&63;",
     "                    unsigned local_layer=field(d.probe_local_layer,6*r,6);", 1),
    ("                    s.address=0;\n"
     "                    for(unsigned i=0;i<35;i++){\n"
     "                        unsigned off=35*r+i;\n"
     "                        s.address|=uint64_t((d.cmd_address[off/32]>>(off%32))&1u)<<i;\n"
     "                    }\n"
     "                    demand((s.address>>34)==slot,\"K/V command selected another tape\");\n"
     "                    s.beat=0;\n"
     "#else\n"
     "                    unsigned off=34*r;\n"
     "                    uint64_t packed=d.cmd_address[off/32]|(uint64_t(d.cmd_address[off/32+1])<<32);\n"
     "                    s.address=(packed>>(off%32))&0x3ffffffffULL;s.beat=0;\n"
     "#endif",
     "                    s.address=field(d.cmd_address,(KV_ADDRESS_BITS+1)*r,KV_ADDRESS_BITS+1);\n"
     "                    demand((s.address>>KV_ADDRESS_BITS)==slot,\"K/V command selected another tape\");\n"
     "                    s.beat=0;\n"
     "#else\n"
     "                    s.address=field(d.cmd_address,KV_ADDRESS_BITS*r,KV_ADDRESS_BITS);s.beat=0;\n"
     "#endif", 1),
    ("(s.address & 0x3ffffffffULL)==((uint64_t(r)*64+first_layer+layer)*32768+row)*1024",
     "(s.address & ((uint64_t(1)<<KV_ADDRESS_BITS)-1))==((uint64_t(r)*64+first_layer+layer)*32768+row)*1024", 1),
    ("            for(unsigned l=0;l<16;l++){\n                auto &link=links[l];", "            for(unsigned l=0;l<LANES;l++){\n                auto &link=links[l];", 1),
    ("if(l==0 && sends[l]==(token_output ? model_layers*flits_per_lane : full_layer ? 588u : 0u)){",
     "if(l==0 && sends[l]==(token_output ? model_layers*flits_per_lane : full_layer ? flits_per_lane-(RANKS-1)*phase_flits(4096/RANKS) : 0u)){", 1),
    ("                    if(l==0 && sends[l]==(full_layer ? 238u : 0u)){",
     "                    if(l==0 && sends[l]==(full_layer ? 2*(RANKS-1)*phase_flits(4096/RANKS) : 0u)){", 1),
    ("            for(unsigned b=0;b<64;b++){\n                auto &p=banks[b];uint64_t bit=uint64_t(1)<<b;",
     "            for(unsigned b=0;b<GROUP_BANKS;b++){\n                auto &p=banks[b];uint64_t bit=uint64_t(1)<<b;", 1),
]

# Step 0: synthetic 36-layer controller replay (die_layers_tb with test_layer_replay.cpp).
EDITS["integrated/die/die_layers_tb.sv"] = [
    ("module die_layers_tb(", "module die_layers_tb import qwen_card_shape::*; (", 1),
    ("[7:0]", "[CARD_RANKS-1:0]", 32),
    ("input logic [1023:0] original,", "input logic [128*CARD_RANKS-1:0] original,", 1),
    ("    output logic [15:0] tx_valid,input logic [15:0] tx_ready,output logic [4095:0] tx_data,\n"
     "    input logic [15:0] rx_valid,output logic [15:0] rx_ready,input logic [4095:0] rx_data,",
     "    output logic [2*CARD_RANKS-1:0] tx_valid,input logic [2*CARD_RANKS-1:0] tx_ready,output logic [512*CARD_RANKS-1:0] tx_data,\n"
     "    input logic [2*CARD_RANKS-1:0] rx_valid,output logic [2*CARD_RANKS-1:0] rx_ready,input logic [512*CARD_RANKS-1:0] rx_data,", 1),
    ("    logic [15:0] core_tx_valid,core_tx_ready,core_rx_valid,core_rx_ready;\n"
     "    logic [4095:0] core_tx_data,core_rx_data;",
     "    logic [2*CARD_RANKS-1:0] core_tx_valid,core_tx_ready,core_rx_valid,core_rx_ready;\n"
     "    logic [512*CARD_RANKS-1:0] core_tx_data,core_rx_data;", 1),
    ("    assign out_valid={8{announced && !fault}} & ~acknowledged;", "    assign out_valid={CARD_RANKS{announced && !fault}} & ~acknowledged;", 1),
    ("    for(genvar r=0;r<8;r++)begin: dies", "    for(genvar r=0;r<CARD_RANKS;r++)begin: dies", 1),
    (".rank_id(3'(r)),", ".rank_id(RANK_BITS'(r)),", 1),
]

EDITS["integrated/die/memory/qwen_peer_link_guard.sv"] = [
    ("module qwen_peer_link_guard #(", "module qwen_peer_link_guard import qwen_card_shape::*; #(", 1),
    ("[15:0]", "[2*CARD_RANKS-1:0]", 9),
    ("[4095:0]", "[512*CARD_RANKS-1:0]", 4),
    ("    for(genvar source=0;source<16;source++) begin: lanes\n"
     "        localparam integer DEST=2*((source/2+(source%2==0 ? 1 : 7))%8)+source%2;",
     "    for(genvar source=0;source<2*CARD_RANKS;source++) begin: lanes\n"
     "        // Direction 0 of die r arrives at die r+1, direction 1 at die r-1, around the ring.\n"
     "        localparam integer DEST=2*((source/2+(source%2==0 ? 1 : CARD_RANKS-1))%CARD_RANKS)+source%2;", 1),
]

T = "integrated/kv/test_layer_replay.cpp"
EDITS[T] = [
    ("double sc_time_stamp(){return 0;}\n",
     "double sc_time_stamp(){return 0;}\n"
     "// Card ranks: must equal the QWEN_CARD_RANKS the model was generated with (checked at start).\n"
     "#ifndef CARD_RANKS\n#define CARD_RANKS 8\n#endif\n"
     "constexpr unsigned RANKS=CARD_RANKS,LANES=2*RANKS;\n"
     "constexpr unsigned Q_GROUPS=512/RANKS,FFN_GROUPS=1536/RANKS;   // 128-bit groups of one rank's shard\n"
     "constexpr unsigned phase_flits(unsigned half_bytes){\n"
     "    unsigned flits=0;\n"
     "    for(unsigned at=0;at<half_bytes;at+=1024)flits+=1+(half_bytes-at<1024 ? half_bytes-at : 1024)/32;\n"
     "    return flits;\n"
     "}\n"
     "constexpr unsigned layer_flits=(RANKS-1)*(3*phase_flits(4096/RANKS)+phase_flits(12288/RANKS)),winner_flits=2*(RANKS-1);\n"
     "static_assert(RANKS!=8 || (layer_flits==707 && winner_flits==14),\"eight-rank ring counts\");\n", 1),
    ("    Vdecoder_layer_schedule d;\n",
     "    Vdecoder_layer_schedule d;\n"
     "    must(sizeof(d.original)==16*RANKS && sizeof(d.tx_data)==32*LANES,\"driver ranks differ from the model\");\n", 1),
    ("    std::array<Matrix,8> matrix{};\n    std::array<Link,16> links{};\n    std::array<unsigned,8> inputs{},heads{},outputs{};",
     "    std::array<Matrix,RANKS> matrix{};\n    std::array<Link,LANES> links{};\n    std::array<unsigned,RANKS> inputs{},heads{},outputs{};", 1),
    ("    std::array<unsigned,8> vocab_words{};\n    auto shard_token=[](unsigned rank){return (rank*4748/8)*32+17;};",
     "    std::array<unsigned,RANKS> vocab_words{};\n    auto shard_token=[](unsigned rank){return (rank*4748/RANKS)*32+17;};", 1),
    ("for(unsigned r=0;r<8;r++)", "for(unsigned r=0;r<RANKS;r++)", 5),
    ("            if(inputs[r]==512 && heads[r]<64){d.heads_valid|=bit;if(heads[r]==63)d.heads_last|=bit;}\n"
     "            set_row(d.heads_row,r,512*r+8*heads[r]);",
     "            if(inputs[r]==512 && heads[r]<Q_GROUPS){d.heads_valid|=bit;if(heads[r]==Q_GROUPS-1)d.heads_last|=bit;}\n"
     "            set_row(d.heads_row,r,8*Q_GROUPS*r+8*heads[r]);", 1),
    ("            if(!m.active && heads[r]==64)d.matrix_ready|=bit;", "            if(!m.active && heads[r]==Q_GROUPS)d.matrix_ready|=bit;", 1),
    ("            unsigned groups=m.op==4 || m.op==5 ? 192 : 64;", "            unsigned groups=m.op==4 || m.op==5 ? FFN_GROUPS : Q_GROUPS;", 1),
    ("d.out_ready=(first_offer && cycles>=first_offer+17) ? 255 : 0;", "d.out_ready=(first_offer && cycles>=first_offer+17) ? (1u<<RANKS)-1 : 0;", 1),
    ("        auto recipient=[](unsigned lane){return 2*((lane/2+(lane%2?7:1))%8)+lane%2;};",
     "        auto recipient=[](unsigned lane){return 2*((lane/2+(lane%2?RANKS-1:1))%RANKS)+lane%2;};", 1),
    ("for(unsigned l=0;l<16;l++){", "for(unsigned l=0;l<LANES;l++){", 2),
    ("                unsigned op=(d.matrix_op>>(3*r))&7;", "                unsigned op=unsigned(uint64_t(d.matrix_op)>>(3*r))&7;", 1),
    ("heads[r]==64 && outputs[r]==0", "heads[r]==Q_GROUPS && outputs[r]==0", 1),
    ("                must(wire_flits==16*707,\"incorrect prefix ring count\");", "                must(wire_flits==LANES*layer_flits,\"incorrect prefix ring count\");", 1),
    ("            must(accepted_first==8*512 && accepted_local==(layers-1)*8*512,\"operand count\");",
     "            must(accepted_first==RANKS*512 && accepted_local==(layers-1)*RANKS*512,\"operand count\");", 1),
    ("                must(wire_flits==16*(707+14),\"incorrect full head ring count\");",
     "                must(wire_flits==LANES*(layer_flits+winner_flits),\"incorrect full head ring count\");", 1),
    ("must(inputs[r]==512 && heads[r]==64 && matrix[r].starts==4,\"incomplete layer\");",
     "must(inputs[r]==512 && heads[r]==Q_GROUPS && matrix[r].starts==4,\"incomplete layer\");", 1),
    ("            for(unsigned src=0;src<16;src++)if(links[src].full){", "            for(unsigned src=0;src<LANES;src++)if(links[src].full){", 1),
    ("<<\" received at all eight dies\\n\";", "<<\" received at all \"<<RANKS<<\" dies, link flits \"<<wire_flits<<\"\\n\";", 1),
]

for name, edits in EDITS.items():
    text = (base / name).read_text()
    for old, new, count in edits:
        found = text.count(old)
        if found != count:
            raise SystemExit(f"{name}: expected {count} of {old[:80]!r}, found {found}")
        text = text.replace(old, new)
    (out / name).write_text(text)
    print(f"{name}: {len(edits)} edits")
