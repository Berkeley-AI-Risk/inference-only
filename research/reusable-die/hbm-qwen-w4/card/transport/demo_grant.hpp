#pragma once
#include "gcm_reference.hpp"
#include <openssl/sha.h>

static Frame grant_for(uint32_t session,uint32_t lifetime,int flip=-1) {
    Key key{};
    constexpr char domain[]="q533/research/authority/v1";
    SHA256(reinterpret_cast<const Byte*>(domain),sizeof(domain)-1,key.data());
    Frame p{};
    auto digest=[&](int off,const char *hex) {
        int n=int(std::strlen(hex))/2;
        for(int i=0;i<n;++i) {
            unsigned b;
            check(std::sscanf(hex+2*i,"%2x",&b)==1,"hex digest");
            p[off+n-1-i]=Byte(b);
        }
    };
    auto word=[&](int off,uint32_t x) {
        for(int i=0;i<4;i++) p[off+i]=Byte(x>>(8*i));
    };
    digest(0,"611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df");
    digest(32,"47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a");
    digest(64,"513533332d57342d44454d4f00000001");
    word(80,session);
    word(84,lifetime);
    word(88,0x00010001);
    if(flip>=0) p.at(flip)^=1; // negative controls, never enabled in the CLI
    return reference(key,{session,3,3,63,15,0,0},p);
}
