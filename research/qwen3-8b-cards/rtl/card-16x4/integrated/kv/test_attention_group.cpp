#ifdef WHOLE_DIE_TEST
#include "Vqwen_compute_group_tb.h"
using Vresidual_attention_group=Vqwen_compute_group_tb;
#else
#include "Vresidual_attention_group.h"
#endif
#include "../ffn/ffn_memory.hpp"
#include <filesystem>
#include <map>
#include <type_traits>
#ifndef FFN_HOST_THREADS
#define FFN_HOST_THREADS 1
#endif
double sc_time_stamp(){return 0.0;}
using Flit=std::array<uint32_t,8>;
#ifdef COMPLETE_LAYER_TEST
constexpr bool full_layer=true;
#else
constexpr bool full_layer=false;
#endif
// Card shape. CARD_RANKS and CARD_BANKS (ffn_memory.hpp, default 8 and 8) must equal the
// QWEN_CARD_RANKS and QWEN_CARD_BANKS the model was generated with; the constructor checks the port widths.
constexpr unsigned RANKS=CARD_RANKS,BANKS=CARD_BANKS,LANES=2*RANKS,GROUP_BANKS=RANKS*BANKS;
constexpr unsigned RANK_BITS=RANKS==16 ? 4 : 3;
constexpr unsigned KV_ADDRESS_BITS=31+RANK_BITS;   // {rank, layer[5:0], position[14:0], 10'b0}
constexpr uint32_t RANK_MASK=(1u<<RANKS)-1,TOP_RANK=1u<<(RANKS-1);
static_assert((RANKS==8 || RANKS==16) && GROUP_BANKS==64,"the harness drives 64 model banks on 8 or 16 dies");
// One ring frame is a header flit and up to 1,024 payload bytes; a phase forwards one half-shard.
constexpr unsigned phase_flits(unsigned half_bytes){
    unsigned flits=0;
    for(unsigned at=0;at<half_bytes;at+=1024)flits+=1+(half_bytes-at<1024 ? half_bytes-at : 1024)/32;
    return flits;
}
constexpr unsigned flits_per_lane=(RANKS-1)*(full_layer ? 3*phase_flits(4096/RANKS)+phase_flits(12288/RANKS) : phase_flits(4096/RANKS));
constexpr unsigned winner_flits=2*(RANKS-1);
static_assert(RANKS!=8 || (flits_per_lane==(full_layer ? 707u : 119u) && winner_flits==14),"eight-rank ring counts");
// Bits [offset, offset+width) of a model port of any Verilator width class.
template<class T> static uint64_t field(const T &value,unsigned offset,unsigned width){
    if constexpr(std::is_integral_v<T>) return (uint64_t(value)>>offset)&((uint64_t(1)<<width)-1);
    else{
        uint64_t result=0;
        for(unsigned i=0;i<width;i++)result|=uint64_t((value[(offset+i)/32]>>((offset+i)%32))&1u)<<i;
        return result;
    }
}
using Packet=std::array<uint8_t,576>;
#ifdef DECODER_STACK_TEST
constexpr unsigned model_layers=36;
#else
constexpr unsigned model_layers=1;
#endif
#ifdef TOKEN_OUTPUT_TEST
constexpr bool token_output=true;
#else
constexpr bool token_output=false;
#endif
#ifdef TOKEN_SERVICE_TEST
constexpr bool token_service=true;
#else
constexpr bool token_service=false;
#endif
constexpr unsigned first_layer=token_output ? 36-model_layers : 0;
constexpr unsigned result_words=token_output ? 1 : 512;
enum class Arm { Clean,ReplayHeader,WrongTag,BadRecord,Withdraw,ClearLocal,BadEmbedding,ClearEmbedding, ClearPeerEmbedding, ClearAfterEmbedding };
enum class Bus { Idle,Write,Ack,Read };
struct Storage {
    std::map<uint64_t,Packet> rows;
    Bus state=Bus::Idle;
    Packet packet{};
    unsigned beat=0,writes=0,reads=0;
    uint64_t address=0;
};
struct Link {bool full=false;Flit word{};};
struct LayerBanks {
    uint64_t norm,qnorm,knorm,ffn_norm;
    std::array<uint64_t,14> matrix;
    void plan(Bank &bank,unsigned rank,unsigned local,uint64_t rotary_line) const {
        auto norm_pages=[&](uint64_t offset){
            if(!local)for(unsigned page=offset/PAGE;page<=(offset+8191)/PAGE;page++)bank.pages.push_back(page);
        };
        norm_pages(norm);
        for(unsigned op=0;op<3;op++)bank.append(rank,local,matrix[2*op],matrix[2*op+1],op==0 ? 128 : 32,2,op!=0);
        if(!local)for(auto offset:{qnorm,knorm,rotary_line})bank.pages.push_back(offset/PAGE);
        if(full_layer){
            bank.append(rank,local,matrix[6],matrix[7],128);
            norm_pages(ffn_norm);
            for(unsigned op=4;op<=6;op++)
                bank.append(rank,local,matrix[2*op],matrix[2*op+1],op==6 ? 128 : 384,op==6 ? 6 : 2);
        }
    }
};
struct Group {
    Vresidual_attention_group d;
    std::ifstream model,metadata;
    std::filesystem::path dest;
    uint64_t embedding,rotary,clock=0;
    std::array<LayerBanks,model_layers> layers{};
    uint64_t final_norm=0,head_codes=0,head_scales=0;
    uint32_t last_token=0;
    std::filesystem::path reference_inputs;
    std::array<Storage,RANKS> store;
#ifdef RESIDENT_SERVICE_TEST
    unsigned slot=0;
    void select(unsigned tape){slot=tape;d.job_tape=tape;d.bind_tape=tape;}
    void cancel_and_drain(){
        d.clear_tapes=1u<<slot;d.start=1;d.eval();fence();tick();
        d.clear_tapes=0;d.job_tape=1-slot;
        d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=RANK_MASK;d.links_idle=1;
        d.raw_valid=1;d.meta_valid=2;d.ack_valid=4;d.read_valid=8;d.rx_valid=16;
        for(unsigned i=0;i<5;i++){d.eval();demand(!d.fault,"canceled traffic faulted survivor");fence();tick();}
        d.raw_valid=d.meta_valid=d.ack_valid=d.read_valid=d.rx_valid=0;
        d.start=0;tick();tick();d.eval();demand(d.start_ready && !d.fault,"survivor blocked after drain");
        d.job_tape=slot;d.eval();demand(!d.start_ready,"cleared tape remained eligible");
    }
#endif
    Flit prior_header{}, prior_tag_header{};
    bool stop_after_layer0=false,stopped=false;
    Group(char **v):model(v[1],std::ios::binary),metadata(v[2],std::ios::binary),dest(v[3]),
        embedding(std::stoull(v[5])),rotary(std::stoull(v[6])){
        auto &first=layers[0];
        first.norm=std::stoull(v[4]);
        for(unsigned i=0;i<6;i++)first.matrix[i]=std::stoull(v[7+i]);
        first.qnorm=std::stoull(v[13]);first.knorm=std::stoull(v[14]);
        if(full_layer){
            for(unsigned i=0;i<8;i++)first.matrix[6+i]=std::stoull(v[15+i]);
            first.ffn_norm=std::stoull(v[23]);
        }
        if(model_layers>1){
            std::ifstream layout(v[24]);
            for(unsigned i=1;i<model_layers;i++){
                auto &layer=layers[i];
                layout>>layer.norm>>layer.qnorm>>layer.knorm>>layer.ffn_norm;
                for(auto &offset:layer.matrix)layout>>offset;
                demand(bool(layout),"incomplete stack memory layout");
            }
            std::string extra;demand(!(layout>>extra),"unexpected stack layout");
        }
        if (token_output) {
            unsigned arg=model_layers>1 ? 25 : 24;
            final_norm=std::stoull(v[arg]);head_codes=std::stoull(v[arg+1]);head_scales=std::stoull(v[arg+2]);
            reference_inputs=v[arg+3];
        }
        demand(sizeof(d.bind_record_keys)==32*RANKS && sizeof(d.raw_data)==256*GROUP_BANKS && sizeof(d.tx_data)==32*LANES,
               "harness card shape differs from the model");
        demand(model && metadata,"model files");d.rst_n=d.clear=d.permit=d.start=d.bind_valid=d.in_valid=d.out_ready=0;
        d.raw_valid=d.meta_valid=d.rx_valid=d.tx_ready=d.ack_valid=d.read_valid=d.read_error=d.ack_error=0;
#ifdef RESIDENT_SERVICE_TEST
        select(0);d.clear_tapes=0;
#endif
        tick();tick();d.rst_n=d.permit=1;
    }
    void tick(){d.clk=1;d.eval();d.clk=0;d.eval();++clock;}
    void quiet(){
        demand(!d.out_valid && !d.done && !d.out_last,"unqualified delivery");
        for(unsigned i=0;i<4*RANKS;i++)demand(!d.out_data[i],"unqualified output bus");
    }
    void fence(){
        quiet();
        demand(!d.tx_valid && !d.rx_ready && !d.start_ready && !d.in_ready && !d.payload_request && !d.meta_req &&
               !d.cmd_valid && !d.write_valid && !d.read_ready && !d.ack_ready && d.abort_memory,"group fault fence");
    }
    void bind(uint32_t generation,unsigned key,bool clear){
        d.clear=clear;d.permit=1;d.bind_valid=d.start=d.raw_valid=d.meta_valid=d.in_valid=d.out_ready=0;
        d.rx_valid=d.ack_valid=d.read_valid=0;d.eval();
        if(clear){fence();tick();d.clear=0;}
        d.bind_generation=generation;d.bind_valid=1;d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=RANK_MASK;
        for(unsigned j=0;j<8;j++)d.bind_peer_key[j]=0x01020304u+key+j;
        for(unsigned j=0;j<8*RANKS;j++)d.bind_record_keys[j]=0x10203040u+j;
        d.links_idle=0;d.eval();demand(!d.bind_ready,"link drain bypass");tick();
        d.links_idle=1;d.record_idle=RANK_MASK^TOP_RANK;d.eval();demand(!d.bind_ready,"rank drain bypass");tick();
        d.record_idle=RANK_MASK;d.memory_idle^=uint64_t(1)<<49;d.eval();demand(!d.bind_ready,"model drain bypass");tick();
        d.memory_idle=~uint64_t(0);d.eval();demand(d.bind_ready && !d.fault,"bind");tick();
        d.bind_valid=0;d.bind_generation=12345;
        std::fill_n(&d.bind_peer_key[0],8,0);std::fill_n(&d.bind_record_keys[0],8*RANKS,0);
        d.eval();demand(d.start_ready && !d.fault,"fresh job blocked");
    }
    void bad_binding(unsigned kind,uint32_t generation){
        d.permit=1;d.clear=1;d.bind_valid=d.start=d.rx_valid=d.ack_valid=d.read_valid=d.raw_valid=d.meta_valid=0;
        d.eval();fence();tick();d.clear=0;
        d.memory_idle=d.meta_idle=~uint64_t(0);d.record_idle=RANK_MASK;d.links_idle=1;
        d.bind_valid=1;d.bind_generation=generation;
        if(kind==0)d.raw_valid=uint64_t(1)<<55;
        if(kind==1)d.meta_valid=uint64_t(1)<<19;
        if(kind==2)d.read_valid=4;
        // Kind 3 presents the already consumed generation on fully drained links.
        d.eval();demand(d.fault && !d.bind_ready,"group accepted invalid binding");fence();tick();
        d.raw_valid=d.meta_valid=d.read_valid=d.bind_valid=0;d.eval();demand(d.fault,"bind failure lost");
    }
    void invalid_token() {
#ifdef TOKEN_SERVICE_TEST
        d.token=151936;d.start=1;d.eval();
        demand(d.fault && !d.start_ready,"out-of-vocabulary token admitted");fence();tick();
        d.start=0;d.eval();demand(d.fault,"invalid token refusal lost");
#endif
    }
    void run(unsigned pos,unsigned token,Arm mode,const std::string &label){
        const auto begin=clock;
        Bytes residual;
        if (first_layer) {
            std::ifstream fixture(reference_inputs/("position-"+std::to_string(pos)+".bin"),std::ios::binary);
            demand(bool(fixture),"missing layer input");residual=read_at(fixture,0,8192);
        } else residual=read_at(model,embedding+uint64_t(token)*8192,8192);
        uint64_t first_visible=0,last_accepted=0;
#ifdef WHOLE_DIE_TEST
        bool public_accepted=false;
#endif
        bool embedding_seen=false;
        std::array<Bank,GROUP_BANKS> banks;std::array<Link,LANES> links;
        std::array<unsigned,RANKS> loaded{},received{};
        std::array<unsigned,LANES> sends{};
        std::array<Bytes,RANKS> results;
        for(unsigned b=0;b<GROUP_BANKS;b++) {
            if(token_service && b%BANKS==0) banks[b].pages.push_back((embedding+uint64_t(token)*8192)/PAGE);
            for(auto &desc:layers) desc.plan(banks[b],b/BANKS,b%BANKS,rotary+pos*256);
            if (token_output) {
                if (b%BANKS==0) for(unsigned p=final_norm/PAGE;p<=(final_norm+8191)/PAGE;p++)
                    banks[b].pages.push_back(p);
                banks[b].append(b/BANKS,b%BANKS,head_codes,head_scales,4748,2);
            }
        }
#ifdef DECODER_STACK_TEST
        std::array<unsigned,RANKS> next_layer{}, local_beats{};
        std::array<Bytes,RANKS> local_capture;
        next_layer.fill(1);
#endif
        for(auto &s:store){s.state=Bus::Idle;s.beat=s.reads=s.writes=0;}
        d.record_idle=RANK_MASK;d.layer=(token_output || model_layers>1) ? 55 : 0;d.position=token_service ? 32767 : pos;d.links_idle=1;
#ifdef TOKEN_SERVICE_TEST
        d.token=token;
#endif
        d.start=1;d.eval();demand(d.start_ready,"admission");
        tick();d.start=0;
#ifdef RESIDENT_SERVICE_TEST
        d.job_tape=1-slot;
#endif
        d.position=233;d.layer=32;
#ifdef TOKEN_SERVICE_TEST
        d.token=151935;
#endif
        std::ofstream wire(dest/(label+".wire"),std::ios::binary);
        demand(bool(wire),"wire file");
        unsigned held=0;bool injected=false;const auto receive_lane=[](unsigned lane){return 2*((lane/2+(lane%2?RANKS-1:1))%RANKS)+lane%2;};
        auto stats=[&](){
            wire.flush();demand(wire.good(),"capture flush");
            unsigned writes=0,reads=0,flits=0;
            for(auto &s:store){writes+=s.writes;reads+=s.reads;}
            for(auto n:sends)flits+=n;
            if (token_output && mode==Arm::Clean) {
                demand(first_visible && last_accepted>=first_visible,"token timing sequence");
                std::ofstream times(dest/(label+".times"));
                times<<first_visible<<" "<<last_accepted<<" "<<clock-begin<<"\n";
                demand(times.good(),"timing file");
            }
            std::cout<<label<<" "<<clock-begin<<" "<<writes<<" "<<reads<<" "<<flits<<" "<<held<<std::endl;
        };
        // STAGE PROBE (card owner, 2026-11-29): observation only. Every STAGE_PROBE clocks,
        // print cumulative model-bank requests, link flits and K/V record writes and reads, and for
        // the window the clocks in which any payload read, any metadata read, any K/V record bus
        // or any link word was active, plus the summed active payload and metadata banks.
        // Nothing driven into the design changes.
#ifndef STAGE_PROBE
#define STAGE_PROBE 500
#endif
        uint64_t probe_raw=0,probe_root=0,probe_store=0,probe_link=0,probe_raw_banks=0,probe_root_banks=0;
        while(clock-begin<uint64_t(model_layers)*(full_layer ? 1400000u : 450000u)+(token_output ? 3500000u : 0u)){
            {
                unsigned nraw=0,nroot=0;
                for(auto &p:banks){nraw+=p.raw.active();nroot+=p.roots.active();}
                probe_raw_banks+=nraw;probe_root_banks+=nroot;probe_raw+=nraw!=0;probe_root+=nroot!=0;
                probe_store+=std::any_of(store.begin(),store.end(),[](const Storage &s){return s.state!=Bus::Idle;});
                probe_link+=std::any_of(links.begin(),links.end(),[](const Link &l){return l.full;});
                if(clock>begin && (clock-begin)%STAGE_PROBE==0){
                    unsigned issued=0,flits=0,writes=0,reads=0;
                    for(auto &p:banks)issued+=p.issued;
                    for(auto n:sends)flits+=n;
                    for(auto &s:store){writes+=s.writes;reads+=s.reads;}
                    std::cerr<<"PROBE "<<label<<" "<<clock-begin<<" "<<issued<<" "<<flits<<" "<<writes<<" "<<reads
                             <<" "<<probe_raw<<" "<<probe_root<<" "<<probe_store<<" "<<probe_link
                             <<" "<<probe_raw_banks<<" "<<probe_root_banks<<" "<<loaded[0]<<"\n";
                    probe_raw=probe_root=probe_store=probe_link=probe_raw_banks=probe_root_banks=0;
                }
            }
            if(clock>begin && (clock-begin)%50000==0){
                std::cerr<<label<<" clock "<<clock-begin<<", rank-0 inputs "<<loaded[0]
                         <<", bank-0 requests "<<banks[0].issued<<", records written "<<store[0].writes
                         <<", link-0 flits "<<sends[0]<<", received vectors "<<received[0]<<"\n";
            }
            drive_banks(d,banks,clock);
            d.in_valid=d.out_ready=d.record_idle=d.cmd_ready=d.write_ready=d.ack_valid=d.read_valid=d.read_last=0;
            d.tx_ready=d.rx_valid=0;
            for(unsigned r=0;r<RANKS;r++){
                unsigned bit=1u<<r;auto &s=store[r];
                if(token_service) {
                    d.in_valid|=bit;std::fill_n(&d.original[4*r],4,0xff83ff83u);
                } else if(loaded[r]<512 && (clock+3*r)%13!=3){
                    d.in_valid|=bit;std::memcpy(&d.original[4*r],residual.data()+16*loaded[r],16);
                }
                if(model_layers>1 && loaded[r]==512){
                    // Hostile extra activation traffic must never enter an internal layer.
                    d.in_valid|=bit;std::fill_n(&d.original[4*r],4,0xff83ff83u);
                }
                if(mode!=Arm::Withdraw && (r!=RANKS-1 || received[r]!=result_words-1 || held>=17) && (clock+r)%9!=4)d.out_ready|=bit;
                if(s.state==Bus::Idle){d.record_idle|=bit;if((clock+r)%7!=1)d.cmd_ready|=bit;}
                if(s.state==Bus::Write && (clock+r)%5!=1)d.write_ready|=bit;
                if(s.state==Bus::Ack && (clock+r)%3!=1)d.ack_valid|=bit;
                if(s.state==Bus::Read && (clock+r)%6!=2){
                    d.read_valid|=bit;if(s.beat==17)d.read_last|=bit;
                    auto *dst=reinterpret_cast<uint8_t*>(&d.read_data[8*r]);
                    std::reverse_copy(s.packet.data()+32*s.beat,s.packet.data()+32*(s.beat+1),dst);
                }
            }
            for(unsigned l=0;l<LANES;l++){
                if(!links[l].full){if((clock+l)%7!=3)d.tx_ready|=1u<<l;}
                else{
                    unsigned dest_lane=receive_lane(l);
                    d.rx_valid|=1u<<dest_lane;std::copy_n(links[l].word.begin(),8,&d.rx_data[dest_lane*8]);
                }
            }
            d.links_idle=std::none_of(links.begin(),links.end(),[](const Link &l){return l.full;});d.eval();
#ifdef RESIDENT_SERVICE_TEST
            if(d.probe_public_valid) demand(d.result_tape==slot,"public token returned to wrong tape");
            if(mode==Arm::ClearPeerEmbedding && !injected && banks[0].raw.used>=512){
                demand(banks[0].raw.active() && !d.fault,"parked CLEAR boundary");
                d.clear_tapes=1u<<(1-slot);d.eval();demand(!d.abort_memory && !d.fault,"parked CLEAR interrupted active job");
                injected=true;
            } else if (mode==Arm::ClearPeerEmbedding && d.clear_tapes) {d.clear_tapes=0;d.eval();}
            if(mode==Arm::ClearAfterEmbedding && banks[0].raw.active() && banks[0].raw.used==512) {
                demand(!d.probe_public_valid,"early token");cancel_and_drain();stats();return;
            }
            if(mode==Arm::ClearPeerEmbedding && loaded[0]==512 && loaded[RANKS-1]==512 &&
               std::all_of(loaded.begin(),loaded.end(),[](unsigned n){return n==512;})) {
                demand(injected && !d.fault && embedding_seen,"survivor lost trained embedding");
                stats();return;
            }
#endif
            if(token_service) demand(!d.in_ready,"host activation port accepted a service operand");
            if(mode==Arm::ClearEmbedding && banks[0].raw.used>=8192 && !banks[0].pages.empty()) {
                demand(store[0].writes==0 && !d.out_valid && !sends[0] && !loaded[0],"late embedding CLEAR");
                d.clear=1;d.eval();fence();tick();stats();return;
            }
            if(d.fault){
                demand(injected && !std::any_of(received.begin(),received.end(),[](unsigned n){return n!=0;}),"unexpected or late fault");
                fence();tick();d.eval();demand(d.fault,"fault lost");stats();return;
            }
            if(d.out_valid && !first_visible) first_visible=clock-begin;
#ifdef WHOLE_DIE_TEST
            if(d.probe_public_valid && d.probe_public_ready){
                demand(!public_accepted && mode==Arm::Clean,"invalid or duplicate public token");
                for(unsigned r=0;r<RANKS;r++){
                    const unsigned vote=received[r] ? results[r][0]+(unsigned(results[r][1])<<8)+
                        (unsigned(results[r][2])<<16) : d.out_data[4*r];
                    demand(vote==d.probe_public_token,"physical vote differs from scalar result");
                }
                std::ofstream observation(dest/(label+".public-token"));
                observation<<d.probe_public_token<<" "<<clock-begin;
#ifdef RESIDENT_SERVICE_TEST
                observation<<" "<<unsigned(d.result_tape);
#endif
                observation<<"\n";
                demand(observation.good(),"public token capture");public_accepted=true;
            }
#endif
            if(d.done){
#ifdef WHOLE_DIE_TEST
                demand(public_accepted,"completion without accepted scalar result");
#endif
                demand(mode==Arm::Clean && held>=17,"unexpected done");
                for(unsigned r=0;r<RANKS;r++){
                    demand(received[r]==result_words && loaded[r]==512 && store[r].writes==model_layers && store[r].reads==model_layers*(pos+1),"rank accounting");
                    std::ofstream out(dest/(label+"-"+std::to_string(r)+".bin"),std::ios::binary);
                    demand(results[r].size()==16*result_words,"output width");
                    if (token_output) {
                        uint32_t value;std::memcpy(&value,results[r].data(),4);
                        demand(value<151936 && std::all_of(results[r].begin()+4,results[r].end(),
                               [](uint8_t byte){return !byte;}),"token encoding");
                        if(!r) last_token=value;
                        demand(value==last_token,"dies disagree on published token");
                    }
                    demand(bool(out.write(reinterpret_cast<const char *>(results[r].data()),results[r].size())),"output file");
                }
                for(unsigned l=0;l<LANES;l++)demand(sends[l]==model_layers*flits_per_lane+(token_output ? winner_flits : 0u) && !links[l].full,"neighbor coverage");
                for(auto &p:banks)demand(p.issued==p.pages.size() && !p.raw.active() && !p.roots.active(),"model coverage");
                tick();stats();return;
            }
            if(mode==Arm::Withdraw && d.out_valid){
                ++held;
                if(held==9){d.out_ready=RANK_MASK;d.permit=0;d.eval();fence();tick();stats();return;}
            }
            if((d.out_valid&TOP_RANK) && received[RANKS-1]==result_words-1 && !(d.out_ready&TOP_RANK))++held;
#ifdef DECODER_STACK_TEST
            if(mode==Arm::ClearLocal && local_beats[3]>=17){
                demand(next_layer[3]==1 && !d.out_valid && !d.done,"unexpected partial CLEAR boundary");
                d.clear=1;d.eval();fence();tick();stats();return;
            }
#endif
            for(unsigned r=0;r<RANKS;r++){
                unsigned bit=1u<<r;auto &s=store[r];
                if(d.in_valid & d.in_ready & bit){demand(loaded[r]<512,"external input entered a later layer");++loaded[r];}
#ifdef DECODER_STACK_TEST
#ifdef TOKEN_SERVICE_TEST
                if(d.probe_embedding_fire & bit) {
                    demand(loaded[r]<512 && !d.out_valid &&
                           !std::memcmp(&d.probe_embedding_words[4*r],residual.data()+16*loaded[r],16),
                           "authenticated embedding word or order");
                    ++loaded[r];
                }
#endif
                if(d.probe_local_fire & bit){
#ifdef WHOLE_DIE_TEST
                    unsigned local_layer=field(d.probe_local_layer,6*r,6);
#else
                    unsigned local_layer=d.probe_local_layer;
#endif
                    demand(!d.out_valid && !d.done && local_layer==next_layer[r] && next_layer[r]<model_layers,
                           "internal residual layer identity");
                    const auto *word=reinterpret_cast<const uint8_t*>(&d.probe_local_words[4*r]);
                    local_capture[r].insert(local_capture[r].end(),word,word+16);
                    if(++local_beats[r]==512){
                        auto filename=label+"-to-"+std::to_string(next_layer[r])+"-"+std::to_string(r)+".bin";
                        wire.flush();std::ofstream output(dest/filename,std::ios::binary);
                        demand(bool(output.write(reinterpret_cast<const char*>(local_capture[r].data()),8192)),"handoff file");
                        local_capture[r].clear();local_beats[r]=0;next_layer[r]++;
                    }
                }
                if(d.out_valid & bit)demand(next_layer[r]==model_layers && local_beats[r]==0,"premature publication");
#endif
                if(d.out_valid & d.out_ready & bit){
                    const auto *data=reinterpret_cast<const uint8_t*>(&d.out_data[4*r]);
                    demand(bool(d.out_last)==(received[r]==result_words-1),"output order");
                    last_accepted=clock-begin;
                    results[r].insert(results[r].end(),data,data+16);++received[r];
                }
                if(d.cmd_valid & d.cmd_ready & bit){
#ifdef RESIDENT_SERVICE_TEST
                    s.address=field(d.cmd_address,(KV_ADDRESS_BITS+1)*r,KV_ADDRESS_BITS+1);
                    demand((s.address>>KV_ADDRESS_BITS)==slot,"K/V command selected another tape");
                    s.beat=0;
#else
                    s.address=field(d.cmd_address,KV_ADDRESS_BITS*r,KV_ADDRESS_BITS);s.beat=0;
#endif
                    bool write=d.cmd_write & bit;
                    unsigned layer=write ? s.writes : s.reads/(pos+1);
                    unsigned row=write ? pos : s.reads%(pos+1);
                    demand(layer<model_layers && (s.address & ((uint64_t(1)<<KV_ADDRESS_BITS)-1))==((uint64_t(r)*64+first_layer+layer)*32768+row)*1024,"record address");
                    if(write){
                        demand(s.reads==s.writes*(pos+1),"append before previous scan");
                        ++s.writes;s.packet={};s.state=Bus::Write;
                    }
                    else{
                        demand(s.writes==layer+1,"read before append");++s.reads;s.packet=s.rows.at(s.address);
                        if(r==6 && mode==Arm::BadRecord){s.packet.back()^=1;injected=true;}
                        s.state=Bus::Read;
                    }
                }else if(d.write_valid & d.write_ready & bit){
                    demand(bool(d.write_last&bit)==(s.beat==17),"bad write burst");
                    const auto *raw=reinterpret_cast<const uint8_t*>(&d.write_data[8*r]);
                    std::reverse_copy(raw,raw+32,s.packet.data()+32*s.beat);
                    if(++s.beat==18){s.rows[s.address]=s.packet;s.state=Bus::Ack;}
                }else if(d.ack_valid & d.ack_ready & bit)s.state=Bus::Idle;
                else if((d.read_valid & d.read_ready & bit) && ++s.beat==18)s.state=Bus::Idle;
            }
            if(token_service && !embedding_seen &&
               std::all_of(loaded.begin(),loaded.end(),[](unsigned n){return n==512;})) {
                embedding_seen=true;
                std::ofstream mark(dest/(label+".embedding"));
                mark<<token<<" "<<pos<<" "<<clock-begin<<"\n";demand(mark.good(),"embedding receipt");
                std::cerr<<label<<" verified 4096 trained embedding components on each die at clock "<<clock-begin<<"\n";
            }
#ifdef DECODER_STACK_TEST
            // LAYER-0 STOP (card owner, 2026-11-29, internal review): observation only. With
            // QWEN_STOP_AFTER_LAYER0 set, end a clean job once every die has taken back its complete
            // layer-1 input. Nothing driven into the design changes before the stop.
            if(stop_after_layer0 && mode==Arm::Clean &&
               std::all_of(next_layer.begin(),next_layer.end(),[](unsigned n){return n>=2;})){
                wire.flush();demand(wire.good() && embedding_seen && !d.fault,"layer-0 stop capture");
                unsigned writes=0,reads=0,flits=0,issued=0;
                for(auto &s:store){writes+=s.writes;reads+=s.reads;}
                for(auto n:sends)flits+=n;
                for(auto &p:banks)issued+=p.issued;
                std::ofstream pages(dest/(label+".pages"));
                for(auto &p:banks)pages<<p.issued<<" "<<p.pages.size()<<"\n";
                demand(pages.good(),"page count file");
                // Every stored K/V record: 8-byte little-endian address, then the 576-byte record.
                std::ofstream records(dest/(label+".records"),std::ios::binary);
                for(auto &s:store)for(auto &row:s.rows){
                    records.write(reinterpret_cast<const char*>(&row.first),8);
                    records.write(reinterpret_cast<const char*>(row.second.data()),row.second.size());
                }
                demand(records.good(),"record file");
                std::cerr<<label<<" stopped after layer 0 at clock "<<clock-begin<<", pages issued "<<issued<<"\n";
                std::cout<<label<<" "<<clock-begin<<" "<<writes<<" "<<reads<<" "<<flits<<" "<<held<<std::endl;
                stopped=true;return;
            }
#endif
            for(unsigned l=0;l<LANES;l++){
                auto &link=links[l];unsigned b=1u<<l,db=1u<<receive_lane(l);
                if(d.tx_valid & d.tx_ready & b){
                    demand(!link.full,"link overflow");link.full=true;std::copy_n(&d.tx_data[8*l],8,link.word.begin());
                    uint8_t id=l;wire.write(reinterpret_cast<char*>(&id),1);
                    std::array<uint8_t,32> bytes;
                    auto *raw=reinterpret_cast<const uint8_t*>(link.word.data());
                    std::reverse_copy(raw,raw+32,bytes.begin());wire.write(reinterpret_cast<char*>(bytes.data()),32);
                    // Attack a final projection packet after three real exchanges. For tag-only
                    // substitution attack the long FFN product after attention and its output projection.
                    if(l==0 && sends[l]==(token_output ? model_layers*flits_per_lane : full_layer ? flits_per_lane-(RANKS-1)*phase_flits(4096/RANKS) : 0u)){
                        if(label=="first")prior_header=link.word;
                        if(mode==Arm::ReplayHeader){link.word=prior_header;injected=true;}
                    }
                    if(l==0 && sends[l]==(full_layer ? 2*(RANKS-1)*phase_flits(4096/RANKS) : 0u)){
                        if(label=="first")prior_tag_header=link.word;
                        if(mode==Arm::WrongTag){std::copy_n(prior_tag_header.begin(),4,link.word.begin());injected=true;}
                    }
                    ++sends[l];
                }else if(d.rx_valid & d.rx_ready & db){demand(link.full,"link underflow");link.full=false;}
            }
            for(unsigned b=0;b<GROUP_BANKS;b++){
                auto &p=banks[b];uint64_t bit=uint64_t(1)<<b;
                if(d.raw_valid & d.raw_ready & bit)p.raw.used+=256;
                if(d.meta_valid & d.meta_ready & bit)p.roots.used+=64;
                if(d.payload_request & bit){
                    unsigned page=d.payload_page[b];if(p.issued>=p.pages.size() || p.pages[p.issued]!=page)
                        throw std::runtime_error("model bank "+std::to_string(b)+" request "+std::to_string(p.issued)+
                            " page "+std::to_string(page)+" expected "+
                            (p.issued<p.pages.size()?std::to_string(p.pages[p.issued]):"end"));
                    ++p.issued;
                    auto bytes=read_at(model,uint64_t(page)*PAGE,PAGE);
                    if(mode==Arm::BadEmbedding && b==48 && p.issued==1) {
                        bytes[(embedding+uint64_t(token)*8192)%PAGE+31]^=1;injected=true;
                    }
                    p.raw.begin(page,std::move(bytes));
                }
                if(d.meta_req & d.meta_accept & bit){
                    unsigned block=d.meta_block[b];p.roots.begin(block,read_at(metadata,uint64_t(block)*PAGE,META));
                }
            }
            tick();
        }
        throw std::runtime_error("attention group timeout at "+label);
    }
};
int main(int argc,char **argv){
    try{
        demand(argc==(model_layers>1 ? 25 : full_layer ? 24 : 15)+(token_output ? 4 : 0),"wrong number of model offsets");
        Verilated::threadContextp()->threads(FFN_HOST_THREADS);
        auto sim=std::make_unique<Group>(argv);
#ifdef RESIDENT_SERVICE_TEST
        const bool bringup=argc>0 && std::getenv("QWEN_RESIDENT_BRINGUP");
        sim->select(0);sim->bind(65537,0,false);
        sim->select(1);sim->bind(65537,0,false);
        sim->select(0);sim->run(0,11,Arm::ClearAfterEmbedding,"active-clear");
        sim->select(1);
        if(bringup){
            sim->select(0);sim->bind(65538,0,false);sim->select(1);
            sim->run(0,9707,Arm::ClearPeerEmbedding,"parked-clear");
        }else{
            sim->stop_after_layer0=std::getenv("QWEN_STOP_AFTER_LAYER0")!=nullptr;
            sim->run(0,9707,Arm::Clean,"first");
            if(sim->stopped){sim->d.final();return 0;}
            const auto first_b_token=sim->last_token;
            sim->select(0);sim->bind(65538,0,false);
            sim->run(0,9707,Arm::Clean,"other");
            sim->select(1);sim->run(1,first_b_token,Arm::Clean,"second");
        }
        sim->d.final();return 0;
#endif
        if (token_output) {
            if(token_service) {
                sim->bind(1,0,false);sim->invalid_token();
#ifdef WHOLE_DIE_TEST
                sim->bad_binding(3,1);
                for(unsigned kind=0;kind<3;kind++)sim->bad_binding(kind,2);
                std::cerr<<"Verified stale generation and three outstanding-return bind refusals\n";
#endif
                sim->bind(2,0,true);sim->run(0,9707,Arm::BadEmbedding,"corrupt-embedding");
                sim->bind(3,0,true);sim->run(0,9707,Arm::ClearEmbedding,"clear-embedding");
            }
            sim->bind(65537,0,token_service);
            sim->run(0,9707,Arm::Clean,"first");
            sim->run(1,sim->last_token,Arm::Clean,"second");
            if (first_layer) {
                sim->bind(131073,0,true);sim->run(0,9707,Arm::ReplayHeader,"old-winner-frame");
                sim->bind(131074,31,true);sim->run(0,9707,Arm::Withdraw,"withdraw-winner");
            }
            sim->d.final();return 0;
        }
        sim->bind(1,0,false);
        if(model_layers>1){
            sim->run(0,9707,Arm::ClearLocal,"clear-local");
            sim->bind(2,31,true);sim->run(0,9707,Arm::Clean,"first");sim->run(1,11,Arm::Clean,"second");
            sim->d.final();return 0;
        }
        sim->run(0,9707,Arm::Clean,"first");sim->run(1,11,Arm::Clean,"second");
        sim->bind(65537,0,true);sim->run(0,9707,Arm::ReplayHeader,"prior-generation");
        sim->bind(65538,31,true);sim->run(0,9707,Arm::WrongTag,"wrong-tag");
        sim->bind(65539,31,true);sim->run(0,9707,Arm::BadRecord,"bad-record");
        sim->bind(65540,31,true);sim->run(0,9707,Arm::Withdraw,"withdraw");
        for(unsigned kind=0;kind<3;kind++)sim->bad_binding(kind,65541);
        sim->bind(65541,31,true);sim->run(0,9707,Arm::Clean,"after-clear");
        sim->d.final();
    }catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
}
