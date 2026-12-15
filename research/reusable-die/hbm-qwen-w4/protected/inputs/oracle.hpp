#pragma once
#include <string>
#include "gcm_reference.hpp"
#include <openssl/core_names.h>
static Key read_key(const uint32_t* in){
    Key k{};
    for(int j=0;j<32;j++) k[31-j]=Byte(in[j/4]>>(8*(j%4)));
    return k;
}
template<class Model> static Key kmac(const Model& d,int slot){
    Key root=read_key(&d.master[0]),out{};
    Byte msg[57]={'W','4','K','1',Byte(slot)};
    auto pack=[&](int i,uint32_t w){for(int k=0;k<4;k++) msg[i+k]=Byte(w>>(8*k));};
    pack(5,d.session);
    for(int i=0;i<4;i++) pack(9+4*i,d.device_id[i]);
    for(int i=0;i<8;i++) pack(25+4*i,d.sample[i]);
    EVP_MAC* mac=EVP_MAC_fetch(nullptr,"KMAC-256",nullptr);
    check(mac != nullptr,"OpenSSL KMAC-256 provider");
    auto ctx=EVP_MAC_CTX_new(mac);
    size_t len=32,n=0;
    OSSL_PARAM params[]={OSSL_PARAM_construct_size_t(OSSL_MAC_PARAM_SIZE,&len),OSSL_PARAM_construct_end()};
    check(ctx && EVP_MAC_init(ctx,root.data(),32,params)==1 &&
          EVP_MAC_update(ctx,msg,sizeof msg)==1 &&
          EVP_MAC_final(ctx,out.data(),&n,32)==1 && n==32,"OpenSSL KMAC");
    EVP_MAC_CTX_free(ctx);EVP_MAC_free(mac);return out;
}
template<class Model> static void frame(Model& d,int life=200,int wrong=0){
    Frame p{};
    auto val=[&](int at,const std::string& s){
        for(unsigned i=0;i<s.size()/2;i++) p[at+i]=std::stoul(s.substr(s.size()-2-2*i,2),nullptr,16);
    };
    val(0,"611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df");
    val(32,"47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a");
    auto word=[&](int off,uint32_t w){for(int j=0;j<4;j++) p[off+j]=Byte(w>>(8*j));};
    for(int j=0;j<4;j++) word(64+4*j,d.device_id[j]);
    word(80,d.session);word(84,life);word(88,0x10001);
    if(wrong==1) p[64]^=1;
    Key auth=read_key(&d.authority[0]);if(wrong==2) auth[0]^=1;
    auto sealed=reference(auth,{d.session,3,3,63,15,0,0},p);
    for(int i=0;i<80;i++){
        d.grant_data[i]=0;
        for(int j=0;j<4;j++) d.grant_data[i]|=uint32_t(sealed[4*i+j])<<(8*j);
    }
}
