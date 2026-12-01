// Exercise private SRAM turnover through every layer with synthetic projection
// replies. The trained stack separately supplies the complete matrix engines.
#ifdef SEPARATE_COMPUTE_DIES
#include "Vdie_layers_tb.h"
using Vdecoder_layer_schedule=Vdie_layers_tb;
#else
#include "Vdecoder_layer_schedule.h"
#endif
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>

double sc_time_stamp(){return 0;}
// Card ranks: must equal the QWEN_CARD_RANKS the model was generated with (checked at start).
#ifndef CARD_RANKS
#define CARD_RANKS 8
#endif
constexpr unsigned RANKS=CARD_RANKS,LANES=2*RANKS;
constexpr unsigned Q_GROUPS=512/RANKS,FFN_GROUPS=1536/RANKS;   // 128-bit groups of one rank's shard
constexpr unsigned phase_flits(unsigned half_bytes){
    unsigned flits=0;
    for(unsigned at=0;at<half_bytes;at+=1024)flits+=1+(half_bytes-at<1024 ? half_bytes-at : 1024)/32;
    return flits;
}
constexpr unsigned layer_flits=(RANKS-1)*(3*phase_flits(4096/RANKS)+phase_flits(12288/RANKS)),winner_flits=2*(RANKS-1);
static_assert(RANKS!=8 || (layer_flits==707 && winner_flits==14),"eight-rank ring counts");
static void must(bool condition,const std::string &message){
    if(!condition) throw std::runtime_error(message);
}
static uint16_t bf(unsigned value){
    float x=float(value);uint32_t bits;std::memcpy(&bits,&x,4);return bits>>16;
}
static unsigned original(unsigned rank,unsigned coordinate){return 1+(coordinate*7+coordinate/8*3+rank*5)%13;}
template<class V> static void set_row(V &v,unsigned rank,unsigned row){
    for(unsigned i=0;i<18;i++){
        unsigned bit=18*rank+i,mask=1u<<(bit%32);
        if(row&(1u<<i)) v[bit/32]|=mask;else v[bit/32]&=~mask;
    }
}
static void check_word(const uint32_t *word,unsigned rank,unsigned index,unsigned offset){
    for(unsigned lane=0;lane<8;lane++)
        must(uint16_t(word[lane/2]>>(16*(lane%2)))==bf(original(rank,8*index+lane)+offset),
             "residual mismatch at rank "+std::to_string(rank)+" word "+std::to_string(index)+" lane "+std::to_string(lane));
}
struct Matrix {unsigned op=0,inputs=0,outputs=0,starts=0;bool active=false,completed=false;};
struct Link {std::array<uint32_t,8> word{};bool full=false;};
int main(int argc,char **argv){
 try{
    bool matched_final=false, prefix=false, cancel_prefix=false, cancel_link=false;
#ifdef SEPARATE_COMPUTE_DIES
    cancel_prefix=argc==2 && std::string(argv[1])=="final-prefix-clear";
    cancel_link=argc==2 && std::string(argv[1])=="final-link-clear";
    matched_final=cancel_link || cancel_prefix || (argc==2 && (std::string(argv[1])=="final-prefix" || std::string(argv[1])=="final-head"));
    prefix=cancel_prefix || (matched_final && std::string(argv[1])=="final-prefix");
#endif
    const bool vocabulary=!prefix && (matched_final || (argc==2 && std::string(argv[1])=="independent-token"));
    const bool independent=matched_final || vocabulary || (argc==2 && std::string(argv[1])=="independent");
    must(argc==1 || independent,"expected optional independent test mode");
    Vdecoder_layer_schedule d;
    must(sizeof(d.original)==16*RANKS && sizeof(d.tx_data)==32*LANES,"driver ranks differ from the model");
#ifdef SEPARATE_COMPUTE_DIES
    d.prefix_only=prefix;d.prefix_ready=0;d.phy_idle=1;
#endif
    d.rst_n=d.clear=d.start=d.original_fire=d.heads_valid=d.winner_valid=0;
    d.matrix_ready=d.matrix_in_ready=d.matrix_valid=d.matrix_last=d.matrix_done=d.rx_valid=d.tx_ready=d.out_ready=0;
    d.next_layer_ready=0;d.generation=85273;d.position=16;d.layer=0;d.more_layers=1;
    for(unsigned i=0;i<8;i++)d.peer_key[i]=905+i;
    auto tick=[&](){d.clk=1;d.eval();d.clk=0;d.eval();};
    tick();tick();d.rst_n=1;
#ifdef SEPARATE_COMPUTE_DIES
    tick();must(d.peer_idle,"cold link guard did not open");
#endif
    d.start=1;tick();d.start=0;
    std::array<Matrix,RANKS> matrix{};
    std::array<Link,LANES> links{};
    std::array<unsigned,RANKS> inputs{},heads{},outputs{};
    unsigned layer=0,completed_layers=0,cycles=0,handoffs=0,accepted_first=0,accepted_local=0;
    unsigned largest_local_gap=0,largest_vocab_gap=0;
    std::array<unsigned,RANKS> vocab_words{};
    auto shard_token=[](unsigned rank){return (rank*4748/RANKS)*32+17;};
    #ifdef SEPARATE_COMPUTE_DIES
    const unsigned layers=matched_final ? 1 : 36;
#else
    const unsigned layers=vocabulary ? 3 : 36;
#endif
    unsigned wire_flits=0, prefix_holds=0, first_offer=0, retired_old=0;
    for(;cycles<5000000;cycles++){
#ifdef SEPARATE_COMPUTE_DIES
        d.prefix_ready=prefix_holds==17;
#endif
        d.layer=matched_final ? 35 : layer;d.more_layers=layer+1<layers;d.next_layer_ready=cycles%19==1;
        d.original_fire=d.heads_valid=d.heads_last=d.out_ready=d.winner_valid=0;
        d.matrix_ready=d.matrix_in_ready=d.matrix_valid=d.matrix_last=d.matrix_done=d.rx_valid=d.tx_ready=0;
        for(unsigned r=0;r<RANKS;r++){
            unsigned bit=1u<<r;auto &m=matrix[r];
            if(inputs[r]==512 && heads[r]<Q_GROUPS){d.heads_valid|=bit;if(heads[r]==Q_GROUPS-1)d.heads_last|=bit;}
            set_row(d.heads_row,r,8*Q_GROUPS*r+8*heads[r]);
            std::fill_n(&d.heads_data[4*r],4,0x3f803f80u);
            if(!m.active && heads[r]==Q_GROUPS)d.matrix_ready|=bit;
            if(m.completed)d.matrix_done|=bit;
            unsigned required=m.op==5 ? 0 : m.op==6 ? 1536 : 512;
            if(m.active && m.inputs<required && (cycles+r)%9!=4 &&
               (m.op!=7 || r!=2 || cycles%123<24))d.matrix_in_ready|=bit;
            if(m.op==7 && m.active && m.inputs==512)d.winner_valid|=bit;
            set_row(d.winner_token,r,shard_token(r));
            const unsigned shift=16*(r%2);
            d.winner_score[r/2]=(d.winner_score[r/2]&~(0xffffu<<shift))|
                                (unsigned(bf(r==3 ? 10 : 2))<<shift);
            unsigned groups=m.op==4 || m.op==5 ? FFN_GROUPS : Q_GROUPS;
            if(m.op!=7 && m.active && m.inputs==required && m.outputs<groups){
                d.matrix_valid|=bit;if(m.outputs+1==groups)d.matrix_last|=bit;
                set_row(d.matrix_row,r,8*(groups*r+m.outputs));
                uint32_t value=m.op==6 ? 0x40004000u : m.op==4 ? 0u : 0x3f803f80u;
                std::fill_n(&d.matrix_word[4*r],4,value);
            }
            if((cycles+3*r)%7!=4)d.out_ready|=bit;
        }
#ifdef SEPARATE_COMPUTE_DIES
        if(matched_final && !prefix)d.out_ready=(first_offer && cycles>=first_offer+17) ? (1u<<RANKS)-1 : 0;
#endif
        auto recipient=[](unsigned lane){return 2*((lane/2+(lane%2?RANKS-1:1))%RANKS)+lane%2;};
        for(unsigned l=0;l<LANES;l++){
            if(links[l].full){
                unsigned dest=recipient(l);
                d.rx_valid|=1u<<dest;std::copy_n(links[l].word.begin(),8,&d.rx_data[8*dest]);
            }else if((cycles+l)%9!=5)d.tx_ready|=1u<<l;
        }
        d.eval();
        for(unsigned r=0;r<RANKS;r++){
            if(inputs[r]>=512 || (cycles+5*r)%13==0)continue;
            unsigned bit=1u<<r;
            if(d.local_input){
                if(independent && r==5 && cycles%97<57)continue;
                if(!(d.local_valid&bit))continue;
                std::copy_n(&d.local_words[4*r],4,&d.original[4*r]);
                check_word(&d.original[4*r],r,inputs[r],3*layer);
                ++accepted_local;
            }else{
                must(layer==0,"external input on later layer");
                for(unsigned w=0;w<4;w++)d.original[4*r+w]=
                    bf(original(r,8*inputs[r]+2*w))|(uint32_t(bf(original(r,8*inputs[r]+2*w+1)))<<16);
                ++accepted_first;
            }
            d.original_fire|=bit;
        }
        d.eval();must(!d.fault,"controller fault at layer "+std::to_string(layer));
        bool restart=d.next_layer_valid && d.next_layer_ready;
        for(unsigned r=0;r<RANKS;r++){
            unsigned bit=1u<<r;auto &m=matrix[r];m.completed=false;
            if(d.original_fire&bit)inputs[r]++;
            if(d.heads_valid & d.heads_ready & bit)heads[r]++;
            if(d.matrix_start & d.matrix_ready & bit){
                unsigned op=unsigned(uint64_t(d.matrix_op)>>(3*r))&7;
                must(!m.active && op==3+m.starts,"projection order");
                m.op=op;m.inputs=m.outputs=0;m.active=true;m.starts++;
            }
            if(d.matrix_in_valid & d.matrix_in_ready & bit){
                if(m.op==7){
                    check_word(&d.matrix_input[4*r],r,m.inputs,3*layers);
                    vocab_words[r]++;
                }else if(m.op==4)check_word(&d.matrix_input[4*r],r,m.inputs,3*layer+1);
                else for(unsigned j=0;j<4;j++)
                    must(d.matrix_input[4*r+j]==(m.op==3?0x3f803f80u:0u),"gathered projection operand");
                m.inputs++;
            }
            if(d.matrix_valid & d.matrix_take & bit){
                m.outputs++;
                if(d.matrix_last&bit){m.active=false;m.completed=true;}
            }
            if(d.winner_valid & d.winner_ready & bit){m.active=false;m.completed=true;}
            if(d.out_valid & bit)must(!prefix && layer==layers-1,"intermediate layer published");
            if(d.out_valid & d.out_ready & bit){
                if(vocabulary){
                    must(outputs[r]==0 && d.out_last && d.out_data[4*r]==shard_token(3) &&
                         d.out_data[4*r+1]==0 && d.out_data[4*r+2]==0 && d.out_data[4*r+3]==0,
                         "wrong published synthetic token");
                }else{
                    check_word(&d.out_data[4*r],r,outputs[r],3*layers);
                    must(bool(d.out_last)==(outputs[r]==511),"final output order");
                }
                outputs[r]++;
            }
        }
        if(vocabulary){
            auto bounds=std::minmax_element(vocab_words.begin(),vocab_words.end());
            largest_vocab_gap=std::max(largest_vocab_gap,*bounds.second-*bounds.first);
        }
        if(d.local_input){
            auto bounds=std::minmax_element(inputs.begin(),inputs.end());
            largest_local_gap=std::max(largest_local_gap,*bounds.second-*bounds.first);
        }
        for(unsigned l=0;l<LANES;l++){
            auto &link=links[l];unsigned bit=1u<<l;
            if(d.tx_valid & d.tx_ready & bit){++wire_flits;link.full=true;std::copy_n(&d.tx_data[8*l],8,link.word.begin());}
            else if((d.rx_valid & d.rx_ready)&(1u<<recipient(l)))link.full=false;
        }
#ifdef SEPARATE_COMPUTE_DIES
        if(matched_final && !first_offer && (prefix ? d.prefix_complete : d.all_winners_valid))
            first_offer=cycles;
        if(d.prefix_complete){
            must(prefix && !d.done && !d.out_valid && !d.matrix_start,"bad prefix publication or new matrix op");
            if(cancel_prefix && prefix_holds==5){
                d.clear=1;d.prefix_ready=1;d.eval();
                must(!d.prefix_complete && !d.out_valid && !d.fault,"CLEAR lost to a held prefix");
                tick();d.clear=0;
                for(unsigned i=0;i<8;i++){
                    d.eval();must(!d.prefix_complete && !d.done && !d.out_valid && !d.fault,"stale completion after CLEAR");tick();
                }
                std::cout<<"CLEAR suppressed held prefix after all eight final residuals at "<<first_offer<<" clocks\n";
                return 0;
            }
            if(d.prefix_ready){
                for(unsigned r=0;r<RANKS;r++)
                    must(inputs[r]==512 && heads[r]==Q_GROUPS && outputs[r]==0 && matrix[r].starts==4 &&
                         !vocab_words[r],"incomplete private final layer");
                must(wire_flits==LANES*layer_flits,"incorrect prefix ring count");
                tick();must(!d.prefix_complete && !d.out_valid,"prefix completed twice");
                std::cout<<"Final prefix retired; vocabulary starts 0, link flits "<<wire_flits
                         <<", all-eight offer clock "<<first_offer<<", held clocks "<<prefix_holds<<", synthetic-workload clocks "<<cycles<<"\n";
                return 0;
            }
            ++prefix_holds;
        }
#endif
        if(d.done){
            completed_layers++;must(completed_layers==layers && handoffs==layers-1,"layer count");
            for(auto n:outputs)must(n==(vocabulary ? 1u : 512u),"rank omitted final result");
            if(vocabulary){
                for(auto n:vocab_words)must(n==512,"incomplete private vocabulary input");
                must(largest_vocab_gap>=32,"missing asynchronous vocabulary input progress");
                std::cout<<"Largest vocabulary input lead "<<largest_vocab_gap<<" words, final token "
                         <<shard_token(3)<<" received at all "<<RANKS<<" dies, link flits "<<wire_flits<<"\n";
            }
            must(accepted_first==RANKS*512 && accepted_local==(layers-1)*RANKS*512,"operand count");
            if(independent && layers>1)must(largest_local_gap>=32,"receiver did not advance its own residual address");
            if(cancel_link)must(retired_old>0,"missing late word trial");
            if(matched_final){
                for(const auto& m:matrix)must(m.starts==5,"missing final vocabulary");
                must(wire_flits==LANES*(layer_flits+winner_flits),"incorrect full head ring count");
                std::cout<<"Final head retired; vocabulary starts 8, link flits "<<wire_flits
                         <<", all-eight offer clock "<<first_offer<<", synthetic-workload clocks "<<cycles<<"\n";
            }
            std::cout<<"Largest private input lead "<<largest_local_gap<<" words\n";
            std::cout<<layers<<" layers, "<<handoffs<<" private handoffs, "<<accepted_local*8
                     <<" BF16 internal operands and "<<cycles<<" synthetic-workload clocks\n";return 0;
        }
        if(restart){
            for(unsigned r=0;r<RANKS;r++)must(inputs[r]==512 && heads[r]==Q_GROUPS && matrix[r].starts==4,"incomplete layer");
            inputs={};heads={};matrix={};completed_layers++;handoffs++;
        }
        tick();if(restart)layer++;
#ifdef SEPARATE_COMPUTE_DIES
        if(cancel_link && !retired_old && wire_flits>=32 &&
           std::any_of(links.begin(),links.end(),[](const Link& l){return l.full;})){
            // Words already accepted by the modeled link remain in flight.
            // The external idle wire stays high even while those words are withheld.
            d.clear=1;d.rx_valid=d.tx_ready=d.original_fire=d.heads_valid=0;
            d.matrix_valid=d.matrix_ready=d.matrix_done=d.out_ready=0;d.eval();
            must(!d.peer_idle && !d.tx_valid && !d.out_valid,"CLEAR allowed another group operation");
            tick();d.clear=0;
            for(unsigned delay=0;delay<40;delay++){
                d.start=(delay==7);d.eval();
                must(!d.peer_idle && !d.tx_valid && !d.out_valid && !d.matrix_start && !d.fault,
                     "early reuse while physical link was still busy");
                tick();
            }
            d.start=0;
            for(unsigned src=0;src<LANES;src++)if(links[src].full){
                unsigned dest=recipient(src);
                d.rx_valid=1u<<dest;std::copy_n(links[src].word.begin(),8,&d.rx_data[8*dest]);d.eval();
                must((d.rx_ready & d.rx_valid) && !d.peer_idle && !d.out_valid && !d.tx_valid && !d.fault,
                     "old physical word did not drain");
                tick();links[src].full=false;++retired_old;
            }
            d.rx_valid=0;tick();must(d.peer_idle && !d.fault,"physical drain did not finish");
            ++d.generation;d.start=1;tick();d.start=0;
            heads={};inputs={};matrix={};outputs={};vocab_words={};
            completed_layers=handoffs=accepted_first=accepted_local=wire_flits=first_offer=0;
            std::cout<<"Drained "<<retired_old<<" late ring words after CLEAR despite forty idle indications; replacement generation "
                     <<d.generation<<" started\n";
        }
#endif
    }
    throw std::runtime_error("timeout at layer "+std::to_string(layer));
 }catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
}
