#pragma once
// OpenSSL independently produces the whole wire image. The K14 redundancy
// uses a bit-serial GF(2^128) multiply to avoid sharing the RTL multiplier.
#include <openssl/evp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
using Byte=uint8_t;
using Key=std::array<Byte,32>;
using Block=std::array<Byte,16>;
using Frame=std::array<Byte,320>;

static int cases=0;
static void check(bool ok, const char *where) {
    if (!ok) { std::fprintf(stderr,"case %d FAILED %s\n",cases,where); std::exit(1); }
}
struct Id {
    uint32_t session;
    int src,dst,layer,kind,position,index;
    Block header() const {
        Block a{0x51,0x57,0x33,0x01,0x57,0x34};
        for(int i=0;i<4;++i) a[6+i]=Byte(session>>(24-i*8));
        a[10]=Byte((src<<6)|(dst<<4)|kind);
        a[11]=Byte(0x40|layer);
        a[12]=Byte(position>>8); a[13]=Byte(position);
        a[14]=Byte(index>>8); a[15]=Byte(index);
        return a;
    }
};
static Block multiply(const Block &x,Block y) {
    Block r{};
    for(int i=0;i<128;i++) {
        if(x[i/8]&(128>>(i%8))) for(int j=0;j<16;j++) r[j]^=y[j];
        bool reduce=y[15]&1;
        for(int j=15;j>0;j--) y[j]=Byte((y[j]>>1)|(y[j-1]<<7));
        y[0]>>=1;
        if(reduce) y[0]^=0xe1;
    }
    return r;
}
static Block redundancy(const Key &key,const Frame &data,int pos) {
    Block one{},m{},y{};
    one[15]=1;
    auto *c=EVP_CIPHER_CTX_new();
    int n;
    check(c && EVP_EncryptInit_ex(c,EVP_aes_256_ecb(),nullptr,key.data(),nullptr)==1 &&
          EVP_CIPHER_CTX_set_padding(c,0)==1 &&
          EVP_EncryptUpdate(c,m.data(),&n,one.data(),16)==1 && n==16,"K14 key");
    EVP_CIPHER_CTX_free(c);
    y[14]=Byte(pos>>8); y[15]=Byte(pos);
    for(int i=0;i<16;++i) {
        for(int j=0;j<16;j++) y[j]^=data[16*i+j];
        y=multiply(y,m);
    }
    uint64_t f=pos;
    for(int i=0;i<32;++i) {
        uint64_t w=0;
        for(int j=0;j<8;j++) w|=uint64_t(data[i*8+j])<<(8*j);
        f^=i ? ((w<<i)|(w>>(64-i))) : w;
    }
    for(int i=0;i<8;++i) y[15-i]=Byte(f>>(i*8));
    return y;
}
static Frame reference(const Key &key,const Id &id,const Frame &data,int flip=-1) {
    auto a=id.header(), block=redundancy(key,data,id.position);
    if(flip>=0) block[flip]^=1;
    Frame w{};
    int n;
    auto *c=EVP_CIPHER_CTX_new();
    check(c && EVP_EncryptInit_ex(c,EVP_aes_256_gcm(),nullptr,key.data(),a.data()+4)==1 &&
          EVP_EncryptUpdate(c,nullptr,&n,a.data(),16)==1 &&
          EVP_EncryptUpdate(c,w.data(),&n,data.data(),256)==1 && n==256 &&
          EVP_EncryptUpdate(c,w.data()+272,&n,block.data(),16)==1 && n==16 &&
          EVP_EncryptFinal_ex(c,w.data()+256,&n)==1 && n==0 &&
          EVP_CIPHER_CTX_ctrl(c,EVP_CTRL_GCM_GET_TAG,16,w.data()+256)==1,"GCM");
    EVP_CIPHER_CTX_free(c);
    std::copy(a.begin(),a.end(),w.begin()+288);
    return w;
}
