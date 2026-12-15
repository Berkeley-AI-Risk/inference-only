// Deterministic protocol and payload test derived from history-guard/check.cpp.
// Simulated credentials only. The alternate ciphertext comes from a separate
// fixture with identical identity and different inputs, never a DUT poke.
#include "Vhistory_probe.h"
#include <algorithm>
#include <array>
#include <deque>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_map>
using Dut=Vhistory_probe;
using Row=std::array<uint32_t,160>;
static std::unordered_map<unsigned,Row> memory;
static Row other;
static unsigned pos,layer,t,seed=1;
static unsigned launches,queries,early,late,groups,stalls,waits,blocked;
static uint64_t previous_result;
static void check(bool ok,const char* why){
    if(!ok) throw std::runtime_error(std::to_string(pos)+"/"+std::to_string(layer)+
        " cycle "+std::to_string(t)+" "+why);
}
static void low(Dut& d){d.clk=0;d.eval();}
static void edge(Dut& d){d.clk=1;d.eval();}
static void tick(Dut& d){low(d);edge(d);}
static void result(Dut& d,uint64_t expect){
    for(unsigned i=0;i<512;i++) check(d.result[i]==uint32_t(expect>>(32*(i%2))),"result bits");
}
static void quiet(Dut& d){
    check(!d.done && !d.launch && !d.keys && !d.values && !d.fetch &&
          !d.result_valid && !d.returned,"unexpected consumption");
}
static void wipe(Dut& d){
    pos=layer=0;memory.clear();previous_result=0;
    d.enable=d.kv_ready=d.kv_rsp_valid=d.start=0;
    d.wipe=1;tick(d);d.rst_n=1;
    for(int i=0;i<4096;i++){
        tick(d);quiet(d);
        check(!d.fault && !d.busy && !d.offer && !d.captured && !d.last_q &&
              !d.kv_valid && !d.kv_rsp_ready,"wipe");
    }
    d.wipe=0;tick(d);d.rank_id=2;d.session=0x134abcde;
    result(d,0);
}
// Streams 0..3 are K0,K1,V0,V1. Streams 4..11 are query heads.
static uint32_t word(unsigned stream,unsigned p,unsigned i){
    return (i | (stream<<6) | (p<<10) | (layer<<22))*0x9e3779b9u ^ (seed*0x87654023u);
}
static void install(Dut& d){
    d.layer=layer;
    for(unsigned j=0;j<12;j++) for(unsigned i=0;i<64;i++)
        d.qkv[64*j+i]=word((j+4)%12,pos,i);
}
enum Mode {OK,CAPTURE,OLD,CURRENT,BAD_TAG,PARTIAL,FULL,DISABLE};
static void run(Dut& d,Mode mode=OK){
    std::deque<Row> queue;
    unsigned n=0,q=0,k=0,v=0,seals=0,stores=0,commits=0,checks=0;
    bool injected=false,started=false,held=false;
    unsigned old=2*pos;
    d.enable=1;d.position=pos;
    unsigned delay=layer%3==0 ? 0 : layer%3==1 ? 75 : 210;
    unsigned wait=0,back=0;
    uint64_t last=0;
    for(t=0;t<5000;t++){
        d.start=t==delay;
        if(d.start) install(d);
        d.kv_ready=wait>=1+n%3;
        d.kv_rsp_valid=!queue.empty() && !back;
        if(back) --back;
        if(d.kv_rsp_valid) std::copy(queue.front().begin(),queue.front().end(),&d.kv_rdata[0]);
        if((mode==PARTIAL && q==32) || (mode==FULL && q==128) || (mode==DISABLE && q==64)){
            d.enable=0;d.wipe=mode!=DISABLE;low(d);
            check(d.busy && !d.offer && !d.kv_valid && !d.kv_rsp_ready,"late cancel");
            quiet(d);edge(d);quiet(d);result(d,0);
            check(!d.busy,"guard survived cancellation");
            if(mode==DISABLE){
                d.enable=1;d.start=1;tick(d);quiet(d);
                check(d.fault && d.guard_fault && !d.kv_valid && !d.offer,"silent retry");
            }else check(!d.captured && !d.last_q,"gated wipe missed");
            return;
        }
        low(d);
        check(!d.fault && d.captured==q,"gated query count");
        result(d,previous_result);
        bool verified=checks==old+2 && stores==old+2 && commits==2 && seals==2 &&
                      n==old+4 && queue.empty() && !d.busy;
        if(d.launch || d.fetch || d.keys || d.values || d.result_valid || d.returned)
            check(verified && q==128 && !injected,"verification bypass");
        if(d.seal || d.offer) check(t>delay && checks>=old,"before start/history checks");
        if(d.offer){
            check(!started && q<128 && d.qindex==q,"query order");
            for(unsigned i=0;i<4;i++) for(unsigned h=0;h<2;h++){
                unsigned j=q%64+64*h;
                check(uint16_t((h?d.hi:d.lo)>>(16*i))==
                      uint16_t(word(4+2*i+q/64,pos,j/2)>>(16*(j%2))),"query bits");
            }
            if(d.qready){
                if(verified) ++late; else ++early;
                last=d.hi;++q;++queries;
            }else ++stalls;
        }else check(!held,"withdrawn stalled query");
        held=d.offer && !d.qready;
        if(d.launch){
            check(!started && d.size==pos+1 && d.last_q==last,"launch");
            if(d.aready){started=true;++launches;}else ++blocked;
        }
        if(d.fetch || d.keys || d.values || d.result_valid || d.returned)
            check(started,"use before launch");
        if(d.keys || d.values){
            bool val=d.values!=0;
            check(val ? d.values==3 && !d.keys && d.valueready==3 :
                        d.keys==3 && d.keyready==3,"paired handshake");
            check(val ? k==1+(pos+1)/2 && v<1+pos/2 : v==0 && k<1+(pos+1)/2,"pair schedule");
            for(unsigned h=0;h<2;h++) for(unsigned b=0;b<2;b++){
                bool first=!val && !k;
                unsigned p=first ? pos : 2*(val ? v : k-1)+b;
                bool use=first ? !b : p<pos+val;
                for(unsigned i=0;i<64;i++)
                    check(d.data[(h*2+b)*64+i]==(use ? word(h+2*val,p,i) : 0),"K/V bits");
            }
            if(val) ++v; else ++k;
            ++groups;
        }
        if(d.kv_rsp_valid && d.kv_rsp_ready){queue.pop_front();back=1;}
        if(d.kv_valid && !d.kv_ready){++wait;++waits;}
        if(d.kv_valid && d.kv_ready){
            unsigned s=(n%2)*2,p=n<old ? n/2 : pos,a=(layer*4+s)*4096+p;
            bool write=n>=old && n<old+2;
            check(n<old+4 && d.kv_addr==a && d.kv_write==write,"order/address");
            if(write){
                check(t>delay && !memory.count(a),"unexpected write");
                std::copy_n(&d.kv_wdata[0],160,memory[a].begin());
                if(mode==CAPTURE && s==2) other=memory[a];
                queue.emplace_back();
                // Hold the first acknowledgement on selected layers so all
                // queries finish before the fresh records can be reread.
                if(!s && layer%3==1) back=160;
            }else{
                Row row=memory.at(a);
                if(s==2 && p==0 && (mode==OLD || mode==CURRENT)){
                    check(!injected && row!=other,"bad replay fixture");
                    unsigned at=mode==OLD ? 0 : 80;
                    std::copy_n(other.begin()+at,80,row.begin()+at);injected=true;
                }
                if(mode==BAD_TAG && !injected){row[144]^=1;injected=true;}
                queue.push_back(row);
            }
            wait=0;++n;
        }
        seals+=d.seal;stores+=d.store;commits+=d.committing;checks+=d.checking;
        bool publish=d.result_valid && d.returned;
        edge(d);
        if(d.fault){
            quiet(d);result(d,0);
            check(injected && !started && (mode==BAD_TAG ? d.record_fault :
                  (d.guard_fault && !d.record_fault)),"wrong rejection source");
            check(mode==OLD ? q==0 && !seals : mode==CURRENT ? q==128 : q>0,"rejection timing");
            d.start=d.kv_rsp_valid=0;
            for(int i=0;i<7;i++){
                tick(d);quiet(d);check(d.fault && !d.offer && !d.kv_valid,"fault not sticky");
            }
            return;
        }
        check(bool(d.done)==publish,"result timing");
        if(d.done){
            check((mode==OK || mode==CAPTURE) && started && !d.captured &&
                  v==1+pos/2 && k==1+(pos+1)/2,"unexpected completion");
            result(d,last);previous_result=last;
            return;
        }
    }
    throw std::runtime_error("timeout");
}
static void step(Dut& d){
    for(layer=0;layer<36;layer++) run(d);
    d.enable=d.start=d.kv_rsp_valid=0;tick(d);tick(d);
    quiet(d);check(!d.fault && !d.kv_valid,"position boundary");
    previous_result=0;layer=0;++pos;
}
int main() try {
    auto dut=std::make_unique<Dut>();auto& d=*dut;
    d.rst_n=0;wipe(d);step(d);step(d);run(d);
    check(launches==73 && queries==73*128 && groups==36*5+4 &&
          early && late && stalls && blocked && waits,"coverage");
    std::cout<<"PASS positions=0,1,2 launches="<<launches<<" queries="<<queries
             <<" before_verification="<<early<<" after_verification="<<late
             <<" kv_groups="<<groups<<" q_stalls="<<stalls<<" launch_stalls="<<blocked
             <<" request_stalls="<<waits<<std::endl;
    seed=2;wipe(d);run(d,CAPTURE);seed=1;
    for(auto mode:{OLD,CURRENT,BAD_TAG,PARTIAL,FULL,DISABLE}){
        wipe(d);if(mode==OLD) step(d);
        run(d,mode);
    }
    wipe(d);run(d);d.final();
    std::cout<<"PASS history_replay=1 current_replay=1 tag_reject=1 "
                "wipe_at_q=32,128 enable_loss_at_q=64 restart=1\n";
    return 0;
} catch(const std::exception& e){std::cerr<<"FAIL "<<e.what()<<"\n";return 1;}
