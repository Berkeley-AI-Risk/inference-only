#pragma once
#include "../../memory-fabric/validation/raw-width/memory_service.hpp"
// Card shape (dies on the ring, model banks per die). The defaults are the original 8 x 8.
#ifndef CARD_RANKS
#define CARD_RANKS 8
#endif
#ifndef CARD_BANKS
#define CARD_BANKS 8
#endif

struct Bank {
    Return raw{256}, roots{64};
    std::vector<unsigned> pages;
    unsigned issued=0, codes=0;

    // Rank r owns tiles [floor(r*tiles/RANKS), floor((r+1)*tiles/RANKS)); Key and Value (kv) are
    // cut into the model's eight key/value heads and rank r owns head r/(RANKS/8). Bank b owns
    // the tiles t with t mod BANKS == b. The image slot of a tile does not depend on the shape.
    void append(unsigned rank,unsigned bank,uint64_t weights,uint64_t scales,
                unsigned tiles=384,unsigned parts=2,bool kv=false) {
        std::vector<unsigned> records;
        unsigned previous=~0u;
        const unsigned slices=kv ? 8 : CARD_RANKS, slice=kv ? rank/(CARD_RANKS/8) : rank;
        for (unsigned t=slice*tiles/slices;t<(slice+1)*tiles/slices;++t) if (t%CARD_BANKS==bank) {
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
