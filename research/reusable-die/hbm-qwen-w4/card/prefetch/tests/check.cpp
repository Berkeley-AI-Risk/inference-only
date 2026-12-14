// C++17 schedule scoreboard. No trained data or external model needed.
#include "Vobserve.h"
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
using Row = std::array<uint32_t,80>;
using Head = std::array<uint32_t,64>;
static unsigned layer, position, elapsed, sequence, rng=0xa751c23e;
static unsigned total_requests, checked_pairs, query_beats, starts, stall_src, stall_sink, stalled_rsp;
static unsigned wiped, aborted, rejected, early, late, prefetched;
static uint32_t random_bits() {
    rng^=rng<<13; rng^=rng>>17; rng^=rng<<5;
    return rng;
}
static void check(bool pass, const char *why) {
    if(!pass) throw std::runtime_error("layer "+std::to_string(layer)+" position "+
        std::to_string(position)+" cycle "+std::to_string(elapsed)+" "+why);
}
static void low(Vobserve &d){d.clk=0;d.eval();}
static void edge(Vobserve &d){d.clk=1;d.eval();}
static void tick(Vobserve &d){low(d);edge(d);}
static void quiet(Vobserve &d){
    check(!d.done && !d.kv_valid && !d.kv_rsp_ready && !d.returned_dirty,"late access or pending read data");
    for(unsigned i=0;i<512;++i) check(d.result[i]==0,"stale attention output");
}
static void wipe(Vobserve &d,bool cold=false){
    d.enable=d.start=d.flip_payload=d.flip_check=d.kv_ready=d.kv_rsp_valid=0;
    if(cold){
        d.wipe=0;d.rst_n=0;d.soil=1;
        for(int i=0;i<2048;++i){d.probe=i;tick(d);check(d.dirty==255,"poison initialization");}
        d.soil=0;d.wipe=1;tick(d);d.rst_n=1;
    }
    d.wipe=1;
    for(int t=0;t<4096;t++){
        d.probe=t&2047;tick(d);quiet(d);
        check(!d.dirty && !d.fault,"wipe left bank data, parity, or fault");
    }
    d.wipe=0;tick(d);quiet(d);++wiped;
}
// Different blocks, positions, layers and runs have distinct lane patterns.
static Head pattern(unsigned stream,unsigned p) {
    Head h{};
    for(unsigned i=0;i<64;i++){
        uint32_t marker=i | (stream<<6) | (p<<10) | (layer<<22);
        h[i]=(marker*0x9e3779b9u) ^ (sequence*0x87654023u);
    }
    return h;
}
static Row framed(unsigned stream,unsigned p,unsigned rank,unsigned session){
    Row w{};auto h=pattern(stream,p);
    std::copy(h.begin(),h.end(),w.begin());
    w[64]=p | ((stream&1)<<16);
    w[65]=(rank<<14) | (rank<<12) | (layer<<6) | ((stream>>1)<<2);
    w[66]=session;w[67]=0xcafe0149;
    return w;
}
static uint16_t query(unsigned q,unsigned i) {
    auto h=pattern(4+q,position);
    return uint16_t(h[i/2]>>(16*(i%2)));
}
static void install(Vobserve &d){
    d.layer=layer;
    for(unsigned j=0;j<12;j++){
        auto h=pattern((j+4)%12,position);
        std::copy(h.begin(),h.end(),&d.qkv[64*j]);
    }
}
enum Mode {GOOD,FLIP_DATA,FLIP_PARITY,STALE,WRONG_LAYER,RESTART,CANCEL_READ,CANCEL_SEND};
static void transaction(Vobserve &d,unsigned delay,Mode mode){
    std::array<Row,4> current{};
    std::deque<Row> queue;
    unsigned requests=0,q=0,k=0,v=0;
    bool rsp=false,blocked=false,injected=false,launched=false,poisoned=false;
    bool stalled=false; unsigned addr=0,wr=0;
    Row held{};
    d.position=position;d.enable=1;
    const unsigned history=position*4;
    // Leave the parent rank's layer index and QKV at the previous layer
    // until start. Earlier historical reads must use the new work layer.
    for(elapsed=0;elapsed<400*position+12000;elapsed++){
        d.start=d.flip_payload=d.flip_check=0;
        if(elapsed==delay) {
            install(d);d.start=1;
            if(mode==WRONG_LAYER){d.layer^=1;injected=true;}
            if(mode==GOOD){
                if(requests<history) ++early;
                if(history && requests==history) ++late;
                if(layer && requests) ++prefetched;
            }
        }
        if(mode==RESTART && elapsed==delay+1){d.start=1;injected=true;}
        if(!rsp && !queue.empty() && (random_bits()&3)) rsp=true;
        d.kv_ready=queue.size()<31 && (random_bits()&7)>=2;
        d.kv_rsp_valid=rsp;
        if(rsp) std::copy(queue.front().begin(),queue.front().end(),&d.kv_rdata[0]);
        if(d.kv_rsp_valid && mode==STALE && !injected) d.kv_rdata[66]^=1;
        if((mode==FLIP_DATA || mode==FLIP_PARITY) && q==1 && !injected){
            d.flip_payload=mode==FLIP_DATA;d.flip_check=mode==FLIP_PARITY;injected=true;
        }
        low(d);
        if((mode==CANCEL_READ && requests>=3 && !queue.empty()) ||
           (mode==CANCEL_SEND && d.feeding && v==1)){
            check(!d.fault && !d.done,"invalid interruption point");
            // Force a session wipe before the edge with a live transaction.
            d.wipe=1;d.eval();check(!d.keys && !d.values && !d.kv_valid && !d.kv_rsp_ready,"late transfer");
            edge(d);quiet(d);wipe(d);++aborted;return;
        }
        if(stalled) check(d.kv_valid && addr==d.kv_addr && wr==d.kv_write &&
            std::equal(held.begin(),held.end(),&d.kv_wdata[0]),"stalled request changed");
        stalled=d.kv_valid && !d.kv_ready;
        if(stalled){
            ++stall_src;addr=d.kv_addr;wr=d.kv_write;
            std::copy_n(&d.kv_wdata[0],80,held.begin());
        }
        if(rsp && d.kv_rsp_ready){
            if(mode==STALE && !injected) injected=true;
            queue.pop_front();rsp=false;
        } else if(rsp) ++stalled_rsp;
        if(d.kv_valid && d.kv_ready){
            check(requests<history+8,"excess request");
            unsigned stream=requests%4;
            unsigned p=requests<history ? requests/4 : position;
            bool write=requests>=history && requests<history+4;
            unsigned expected=(layer*4+stream)*4096+p;
            check(d.kv_addr==expected && d.kv_write==write,"address, order or direction");
            auto row=framed(stream,p,d.rank_id,d.session);
            if(write){
                check(elapsed>delay && std::equal(row.begin(),row.end(),&d.kv_wdata[0]),"current record mismatch");
                std::copy_n(&d.kv_wdata[0],80,current[stream].begin());
                queue.emplace_back();
            } else queue.push_back(p==position ? current[stream] : row);
            ++requests;++total_requests;
        }
        if(d.take_query){
            check(!launched && q<128 && d.qindex==q && requests==history+8 && queue.empty(),"query before fill, repeat or index");
            for(unsigned i=0;i<4;i++){
                unsigned head=2*i+q/64;
                check(uint16_t(d.lo>>(16*i))==query(head,q%64) &&
                      uint16_t(d.hi>>(16*i))==query(head,64+q%64),"query pair mismatch");
            }
            ++q;++query_beats;
        }
        if(d.take_start){
            check(!launched && q==128 && d.size==position+1,"launch");
            launched=true;++starts;
        }
        if(d.feeding && !d.keys && !d.values) ++stall_sink;
        if(d.damaged && d.feeding){
            check(!d.keys && !d.values && injected,"corrupted group accepted");poisoned=true;
        }
        if(d.keys || d.values){
            bool val=d.values!=0;
            check(launched && (val ? d.values==3 && d.valueready==3 && !d.keys :
                              d.keys==3 && d.keyready==3),"unaligned rank transfer");
            check(!val || k==1+(position+1)/2,"keys not complete");
            check(val ? v<1+position/2 : v==0 && k<1+(position+1)/2,"excess group");
            for(unsigned head=0;head<2;head++) for(unsigned half=0;half<2;half++){
                Head want{};
                if(!val && k==0){
                    if(!half) want=pattern(head,position);
                } else {
                    unsigned p=2*(val ? v : k-1)+half;
                    if(p<position+val) want=pattern(head+(val?2:0),p);
                }
                check(std::equal(want.begin(),want.end(),&d.data[(2*head+half)*64]),"wrong order, current or padding");
            }
            if(val) ++v; else ++k;
            ++checked_pairs;
        }
        edge(d);
        if(d.fault){
            check(injected && !d.done,"unexpected fault");
            if(mode==FLIP_DATA || mode==FLIP_PARITY) check(poisoned && v==0,"bad parity escaped");
            d.start=d.flip_check=d.flip_payload=d.kv_rsp_valid=0;
            for(int j=0;j<5;j++){tick(d);check(d.fault && !d.done && !d.kv_valid,"fault not sticky");}
            ++rejected;wipe(d);return;
        }
        if(d.done){
            check(mode==GOOD && launched && requests==history+8 && queue.empty(),"bad completion");
            check(v==1+position/2 && k==1+(position+1)/2,"incomplete transfer");
            for(unsigned i=0;i<512;i++) check(d.result[i]==0xf0325a96,"result mismatch");
            if(position==4095){
                for(unsigned i=0;i<2048;i++){
                    d.probe=i;low(d);check(d.dirty==255,"full context did not fill every entry");
                }
            }
            return;
        }
    }
    throw std::runtime_error("timeout");
}
static void begin(Vobserve &d,unsigned pos){
    layer=0;position=pos;d.rank_id=sequence%4;d.session=0x00120000+(++sequence);
}
int main() try {
    auto dut=std::make_unique<Vobserve>(); auto &d=*dut;
    wipe(d,true);
    unsigned runs=0;
    for(unsigned p:{0,1,2,3,4,5,7,30,31,32,127,128,255,256,2047,2048,4094,4095}){
        begin(d,p);
        unsigned total=p==7 ? 36 : 1;
        for(layer=0;layer<total;layer++){
            unsigned delay=p==0 ? 0 : p==7 ? (layer%2 ? 510 : 7) : p<6 && (p&1) ? 550 : p+1;
            transaction(d,delay,GOOD);++runs;
        }
        if(total==36) for(int j=0;j<16;j++){tick(d);check(!d.kv_valid && !d.done && !d.fault,"past layer 35");}
        wipe(d);
    }
    for(auto mode:{FLIP_DATA,FLIP_PARITY,STALE,WRONG_LAYER,RESTART,CANCEL_READ,CANCEL_SEND}){
        begin(d,7);transaction(d,2,mode);
    }
    begin(d,3);transaction(d,100,GOOD);++runs;wipe(d);
    check(early && late && prefetched,"missing start schedule");
    check(stall_src && stall_sink,"missing HBM request or consumer stall");
    check(stalled_rsp,"missing response stall");
    check(aborted==2 && rejected==5,"negative controls");
    std::cout<<"PASS complete_layers="<<runs<<" max_position=4095 consecutive_layers=36 early="<<early
        <<" late="<<late<<" prefetched_next="<<prefetched<<" probes_per_wipe=32768 wipes="<<wiped
        <<" aborts="<<aborted<<" rejects="<<rejected<<" requests="<<total_requests
        <<" query_beats="<<query_beats<<" launches="<<starts<<" paired_groups="<<checked_pairs
        <<" request_stalls="<<stall_src<<" response_stalls="<<stalled_rsp<<" consumer_stalls="<<stall_sink<<"\n";
    d.final();return 0;
} catch(const std::exception &e){std::cerr<<"FAIL "<<e.what()<<"\n";return 1;}
