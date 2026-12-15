// Saturate one weight channel of the unchanged HBM model without compute
// or history. The second run omits local requests as an optimistic what-if.
#include "q533_hbm.hpp"
#include <iostream>
#include <stdexcept>

namespace {
struct Ports {
    bool h_live=true;
    bool h_kv_valid=false,h_kv_ready=false,h_kv_write=false;
    bool h_kv_rsp_ready=false,h_kv_rsp_valid=false,h_kv_rsp_err=false,h_kv_rsp_write=false;
    uint32_t h_kv_addr=0,h_kv_rsp_addr=0,h_kv_wdata[160]{},h_kv_rdata[160]{};
    uint32_t h_req_valid[4]{},h_req_tag[4]{},h_req_local[4]{},h_req_ready[4]{},h_req_addr[128]{};
    uint32_t h_rsp_valid[4]{},h_rsp_tag[4]{},h_rsp_err[4]{},h_rsp_addr[128]{},h_rsp_data[2048]{};
};
struct Request { unsigned addr; bool tag,local; };

void run(bool bypass) {
    std::vector<Request> stream;
    for(unsigned addr=0;addr<230976;addr++) {
        if(addr%256==0) stream.push_back({addr/256,true,false});
        bool local=addr/5888<36 && addr%5888<1308;
        if(!local || !bypass) stream.push_back({addr,false,local});
    }
    q533::HBM<> mem([](unsigned lane,bool tag,uint32_t addr,uint32_t* data) {
        if(lane) throw std::runtime_error("unexpected channel");
        *data=2*addr+tag;
    });
    Ports d;
    unsigned clk=0;
    size_t sent=0,received=0;
    while(received<stream.size()) {
        if(clk>1000000) throw std::runtime_error("timeout");
        mem.drive(d,clk);
        if(d.h_rsp_valid[0]&1) {
            auto r=stream.at(received++);
            if(received>sent || r.tag!=(d.h_rsp_tag[0]&1) || d.h_rsp_addr[0]!=r.addr ||
               d.h_rsp_data[0]!=2*r.addr+r.tag)
                throw std::runtime_error("out-of-order response");
        }
        d.h_req_valid[0]=sent<stream.size();
        if(d.h_req_valid[0]) {
            auto r=stream.at(sent);
            d.h_req_addr[0]=r.addr;
            d.h_req_tag[0]=r.tag;
            d.h_req_local[0]=r.local;
            if(d.h_req_ready[0]&1) ++sent;
        }
        mem.sample(d,clk++);
    }
    auto s=mem.stats;
    if(!mem.empty() || s.weight_bytes!=184791*64 || s.local_bytes!=(bypass?0:47088*64) ||
       s.weight_reads!=stream.size() || s.row_misses!=5982)
        throw std::runtime_error("traffic");
    std::cout<<(bypass?"external_only":"ordered")<<" clocks="<<clk
             <<" external="<<s.weight_bytes/64<<" local="<<s.local_bytes/64
             <<" misses="<<s.row_misses<<" refresh_stalls="<<s.refresh_stalls<<"\n";
}
}

int main() {
    run(false);
    run(true);
}
