#pragma once
#include "../../memory-fabric/validation/raw-width/memory_service.hpp"

struct Bank {
    Return raw{256}, roots{64};
    std::vector<unsigned> pages;
    unsigned issued=0, codes=0;

    void append(unsigned rank,unsigned bank,uint64_t weights,uint64_t scales,
                unsigned tiles=384,unsigned parts=2) {
        std::vector<unsigned> records;
        unsigned previous=~0u;
        for (unsigned t=rank*tiles/8;t<(rank+1)*tiles/8;++t) if (t%8==bank) {
            unsigned sp=(scales+128*t)/PAGE;
            if (previous!=sp) pages.push_back(sp);
            previous=sp;
            unsigned first=weights/PAGE+((t%4)*(tiles/4)+t/4)*parts;
            for(unsigned part=0;part<parts;part++) records.push_back(first+part);
        }
        pages.insert(pages.end(),records.begin(),records.end());
    }
};

template<class D, size_t N>
void drive_banks(D &dut,std::array<Bank,N> &banks,uint64_t cycle){
    dut.raw_valid=dut.raw_last=dut.meta_valid=dut.meta_last=0;
    dut.payload_slot=dut.meta_accept=dut.meta_idle=dut.memory_idle=0;
    for(unsigned b=0;b<N;b++){
        auto &p=banks[b];auto &raw=p.raw;auto &root=p.roots;
        if(raw.due.size()+root.due.size()<4 && !root.issue(cycle)) raw.issue(cycle);
        if((cycle+b)%5<4) for(unsigned i=0;i<8;i++) if(!root.transfer(8,cycle)) raw.transfer(8,cycle);
        uint64_t bit=uint64_t(1)<<b;
        if(!raw.active()) dut.payload_slot|=bit;
        if(!root.active()){dut.meta_idle|=bit;dut.meta_accept|=bit;}
        if(!raw.active() && !root.active()) dut.memory_idle|=bit;
        if(raw.valid()){
            dut.raw_valid|=bit;if(raw.last()) dut.raw_last|=bit;
            std::memcpy(&dut.raw_data[64*b],raw.assembled.data(),256);
        }
        if(root.valid()){
            dut.meta_valid|=bit;if(root.last()) dut.meta_last|=bit;
            std::reverse_copy(root.assembled.begin(),root.assembled.begin()+64,
                              reinterpret_cast<uint8_t*>(&dut.meta_data[16*b]));
        }
    }
}
