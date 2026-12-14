#include "Vq533_admission.h"
#include "Vq533_admission___024root.h"
#include "demo_grant.hpp"
using Top=Vq533_admission;

static int sweeps=0;
static void tick(Top &t) {
    t.clk=0; t.eval(); t.clk=1; t.eval(); t.clk=0; t.eval();
}
static void sweep(Top &t,uint32_t expected,bool faulted) {
    for(int i=0;i<4096;++i) {
        t.eval();
        check(!t.permit && !t.grant_ready && t.session==expected &&
              t.erase_idx==i && t.fault==faulted,"scrub bounds");
        tick(t);
    }
    ++sweeps;
    check(t.grant_ready && !t.permit && !t.fault && t.session==expected,"end of scrub");
}
static void boot(Top &t,unsigned epoch) {
    t.por_n=0; t.clear=0; t.revoke=0; t.grant_valid=0; t.boot_epoch=epoch;
    tick(t);
    t.por_n=1; sweep(t,(epoch<<16)|1,false);
}
static Frame fixture(const char *path) {
    Frame w{};
    auto *f=std::fopen(path,"rb");
    check(f && std::fread(w.data(),1,w.size(),f)==w.size() &&
          std::fgetc(f)==EOF && std::fclose(f)==0,"fixture input");
    return w;
}
static void submit(Top &t,const Frame &w) {
    ++cases;
    for(int i=0;i<80;++i) {
        uint32_t x=0;
        for(int j=3;j>=0;--j) x=(x<<8)|w[i*4+j];
        t.grant_data[i]=x;
    }
    t.grant_valid=1; t.eval(); check(t.grant_ready && !t.permit,"grant handshake");
    tick(t); t.grant_valid=0; t.eval();
    check(!t.grant_ready && !t.permit,"frame pending");
}
static void accept(Top &t,const Frame &w) {
    submit(t,w);
    for(int i=0;i<26;++i) {
        check(!t.permit && !t.fault && !t.grant_ready,"early grant");
        tick(t);
    }
    check(t.permit && !t.fault && !t.grant_ready,"missing permission");
}
static void reject(Top &t,const Frame &w) {
    uint32_t s=t.session;
    submit(t,w);
    for(int i=0;i<28 && !t.fault;++i) {
        check(!t.permit && !t.grant_ready,"invalid permission");
        tick(t);
    }
    check(t.fault,"rejected grant did not fault");
    sweep(t,s+1,true);
}
static void locked(Top &t) {
    for(int i=0;i<4200;++i) {
        t.clear=i>4100; t.grant_valid=i>=4096; t.eval();
        if(t.permit || !t.fault || t.grant_ready || t.erase_idx!=std::min(i,4095)) std::fprintf(stderr,"lock cycle %d permit %d fault %d ready %d index %d state %02x gen %04x rail %04x\n",i,t.permit,t.fault,t.grant_ready,t.erase_idx,t.rootp->q533_admission__DOT__state,t.rootp->q533_admission__DOT__gen_q,t.rootp->q533_admission__DOT__gen_n);
        check(!t.permit && t.fault && !t.grant_ready && t.erase_idx==std::min(i,4095),
              "missed lockout or lockout scrub");
        tick(t);
    }
    t.clear=0; t.grant_valid=0;
}
int main(int argc,char **argv) {
    check(argc==3,"two boot grants");
    Top t;
    auto first=fixture(argv[1]),second=fixture(argv[2]);
    boot(t,1);
    accept(t,first);
    for(int i=0;i<23;++i) {
        check(t.permit && t.rootp->q533_admission__DOT__budget_q==UINT32_MAX-i,
              "full-width budget arithmetic");
        tick(t);
    }
    t.clear=1; t.eval(); check(!t.permit && !t.grant_ready,"clear gate");
    for(int i=0;i<7;++i) tick(t);
    t.clear=0; sweep(t,65538,false);
    reject(t,first);
    accept(t,grant_for(t.session,1024));
    t.revoke=1; t.eval(); check(!t.permit,"revocation gate");
    for(int i=0;i<6;++i) tick(t);
    t.revoke=0; sweep(t,65540,true);
    accept(t,grant_for(t.session,100));
    t.grant_valid=1; t.eval();
    check(!t.permit && !t.grant_ready,"duplicate gate");
    tick(t); t.grant_valid=0; sweep(t,65541,true);
    for(uint32_t life : {1u,2u,5u,257u}) {
        uint32_t s=t.session;
        accept(t,grant_for(s,life));
        for(uint32_t i=0;i<life;++i) { check(t.permit,"premature expiry"); tick(t); }
        sweep(t,s+1,true);
    }
    std::printf("boot 1 full budget prefix 23 clear/revoke/duplicate blocked short lifetimes 1 2 5 257 exact\n");
    boot(t,2);
    accept(t,second); t.clear=1; tick(t); t.clear=0;
    sweep(t,131074,false);
    reject(t,first);
    for(int byte : {0,32,64,80,88,90,92,255}) reject(t,grant_for(t.session,10,byte));
    reject(t,grant_for(t.session,0));
    auto wire=grant_for(t.session,10); wire[256]^=1; reject(t,wire);
    submit(t,grant_for(t.session,10));
    for(int i=0;i<24;++i) tick(t);
    auto before=t.session;
    t.clear=1; tick(t); t.clear=0; sweep(t,before+1,false);
    std::printf("boot 2 rejected two stale grants, eight authenticated policy mutations, zero lifetime and tag fault, checked abort in flight\n");

    // Simulation-only state perturbations. The design has no override pins.
    t.rootp->q533_admission__DOT__gen_q=65535;
    t.rootp->q533_admission__DOT__gen_n=0;
    tick(t); check(t.session==196607,"saturation setup");
    accept(t,grant_for(t.session,1));
    tick(t); locked(t); check(t.session==196607,"generation wrapped");
    for(int i=0;i<6;++i) {
        boot(t,3+i);
        accept(t,grant_for(t.session,64));
        switch(i) {
            case 0:t.boot_epoch^=1;break;
            case 1:t.rootp->q533_admission__DOT__gen_n^=1; break;
            case 2:t.rootp->q533_admission__DOT__budget_q^=1; break;
            case 3:t.rootp->q533_admission__DOT__erase_n^=1; break;
            case 4:t.rootp->q533_admission__DOT__token^=1; break;
            default:t.rootp->q533_admission__DOT__state^=1; break;
        }
        tick(t); locked(t);
    }
    std::printf("grants %d scrub sweeps %d generation saturation and six fault lockouts PASS\n",cases,sweeps);
    t.final();
}
