// Exercise the accelerated RMS reduction against sequential IEEE binary32 additions.
#include "Vq533_ordered8.h"
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <random>
#include <stdexcept>

static float value(uint32_t bits) { float x; std::memcpy(&x,&bits,4); return x; }
static uint32_t bits(float x) { uint32_t b; std::memcpy(&b,&x,4); return b; }

int main() {
    Vq533_ordered8 u;
    std::mt19937 gen(533);
    unsigned total=0, nonterminal=0, faults=0, fast=0;
    for(int t=0;t<100000;t++) {
        const unsigned e=gen()%255;
        u.acc=(e<<23)|(gen()&0x7fffff);
        for(int k=0;k<8;k++) {
            uint32_t term;
            switch(t%5) {
                case 0: term=gen()%0x7f800000u; break;
                case 1: term=gen()%0x01000000u; break;
                case 2: term=(e>24 ? (e-24)<<23 : 0); break; // half a running ulp
                case 3: term=(e>24 ? (e-24)<<23 : 0)+(gen()&0x7fffff); break;
                default: term=((e>=8 ? (e-8)<<23 : 0)|(gen()&0x7fffff)); break;
            }
            u.terms[k]=term;
        }
        for(unsigned i=0;i<8;) {
            u.offset=i;
            u.eval();
            unsigned end=u.next_offset;
            if(end<=i || end>8) throw std::runtime_error("progress");
            float x=value(u.acc);
            for(unsigned j=i;j<end;j++) x=x+value(u.terms[j]);
            total++;
            if(!std::isfinite(x)) {
                if(!u.fault) throw std::runtime_error("undetected overflow");
                faults++;
                break;
            }
            if(u.fault || u.next_sum!=bits(x)) throw std::runtime_error("ordered sum differs");
            if(end==8 && i==0) fast++;
            if(end<8) nonterminal++;
            u.acc=u.next_sum;
            i=end;
        }
    }
    std::cout<<"ordered8 groups=100000 steps="<<total<<" partial="<<nonterminal
             <<" complete_first="<<fast<<" overflows="<<faults<<" mismatches=0\n";
}
