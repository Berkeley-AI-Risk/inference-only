// Exercise the actual admission and service RTL with controllable rank pins.
#include "Vq533_service.h"
#include "demo_grant.hpp"
#include <iostream>
using S=Vq533_service;
static unsigned epoch=500,commands=0,stops=0;
static void low(S &s) { s.clk=0;s.eval(); }
static void tick(S &s) { low(s);s.clk=1;s.eval(); }
static void boot(S &s) {
    s.por_n=s.cmd_valid=s.grant_valid=s.clear=s.revoke=s.out_ready=0;
    s.die_ready=15;s.die_complete=s.die_fault=s.link_fault=0;
    s.boot_epoch=++epoch;
    tick(s);s.por_n=1;
    for(int i=0;i<4096;i++){
        low(s);
        check(!s.permit && !s.out_valid && !s.start && !s.cmd_ready && s.erase_idx==i,"sweep");
        tick(s);
    }
    check(s.grant_ready,"grant ready");
    auto w=grant_for((epoch<<16)+1,UINT32_MAX);
    std::memcpy(&s.grant_data[0],w.data(),320);
    s.grant_valid=1;tick(s);s.grant_valid=0;
    for(int i=0;i<30 && !s.permit;i++)tick(s);
    check(s.permit && s.cmd_ready,"permit");
}
static void fire(S &s,unsigned op,unsigned payload,bool launch) {
    s.cmd=op;s.cmd_token=payload;s.cmd_valid=1;low(s);
    check(s.cmd_ready && s.start==launch,"legal launch");
    tick(s);s.cmd_valid=0;low(s);++commands;
}
static void abort_test(S &s) {
    for(int i=0;i<3;i++) {
        tick(s);
        check(!s.permit && !s.out_valid && !s.out_token && !s.start,"unsafe after fault");
    }
    ++stops;
}
static void supply(S &s,unsigned t) {
    uint64_t w=uint64_t(t)*((1ULL<<54)+(1ULL<<36)+(1ULL<<18)+1);
    s.predictions[0]=w;s.predictions[1]=w>>32;s.predictions[2]=t>>10;
    s.die_complete=15;
}
static void finish(S&s,unsigned t,bool publish) {
    supply(s,t);low(s);check(s.retire,"retire");tick(s);s.die_complete=0;
    low(s);check(bool(s.out_valid)==publish && s.out_token==(publish?t:0),"publish");
}
int main(){
    S s;
    for(auto p: {std::pair<unsigned,unsigned>{1,0},{2,0},{3,17},{0,151936},{0,262143}}){
        boot(s);fire(s,p.first,p.second,false);check(s.fault,"illegal command");abort_test(s);
    }
    boot(s);fire(s,0,0,false);fire(s,1,1,false);abort_test(s);
    for(unsigned mode=0;mode<10;mode++){
        boot(s);fire(s,0,9707,false);fire(s,1,0,true);
        supply(s,11);
        if(mode<4) s.die_fault=1<<mode;
        if(mode==4) s.predictions[1]^=1;
        if(mode==5) s.link_fault=1;
        if(mode==6) s.revoke=1;
        if(mode==7) s.clear=1;
        if(mode==8) supply(s,151936);
        if(mode==9) s.por_n=0;
        low(s);check(!s.retire && !s.out_valid,"fault at commit");
        abort_test(s);
    }
    boot(s);fire(s,0,9707,false);fire(s,0,99,true);
    check(s.token==9707,"prompt first");finish(s,11,false);
    check(s.token==99 && s.position==1,"prompt continuation");
    fire(s,1,0,true);supply(s,358);s.die_complete=7;
    for(int i=0;i<21;i++){tick(s);check(!s.out_valid && !s.cmd_ready && !s.retire,"quorum");}
    finish(s,358,true);
    for(int i=0;i<37;i++){tick(s);check(s.out_valid && s.out_token==358 && !s.cmd_ready,"stalled output");}
    s.clear=1;low(s);check(!s.out_valid && !s.out_token,"remove stalled token");
    abort_test(s);
    boot(s);fire(s,0,9707,false);
    for(int i=0;i<4096;i++){
        check(s.position==i,"wrong sequence");
        fire(s,1,0,true);finish(s,(i+1)*3,true);
        s.out_ready=1;tick(s);s.out_ready=0;
        check(s.token==unsigned((i+1)*3) && !s.out_valid,"feedback");
    }
    fire(s,1,0,false);abort_test(s);
    // Neither a held reset nor pulses during admission cooldown can stop
    // the address stream. Dropping the last clear starts a full cooldown.
    for(int cause=0;cause<3;cause++){
        boot(s);
        fire(s,0,9707,false);
        for(unsigned i=0;i<8301;i++){
            s.revoke=cause==1;
            s.clear=cause==0 || (cause==2 && i%10==0);
            low(s);
            check(!s.permit && !s.out_valid && !s.cmd_ready && !s.grant_ready &&
                  s.erase_idx==(i%4096),"held reset or interrupted sweep");
            tick(s);
        }
        s.clear=s.revoke=0;
        for(unsigned i=0;i<4096;i++){
            low(s);check(!s.grant_ready && !s.cmd_ready && !s.out_valid,"short cooldown");tick(s);
        }
        check(s.grant_ready && !s.fault,"rearm");
    }
    for(int cause=0;cause<2;cause++){
        boot(s);
        if(cause==0) fire(s,1,0,false);
        else {
            fire(s,0,9707,false);fire(s,1,0,true);s.die_fault=8;
            tick(s);s.die_fault=0;
        }
        check(s.fault,"missing sticky status");
        for(int i=0;i<4200 && !s.grant_ready;i++) tick(s);
        check(s.grant_ready && s.session==((epoch<<16)|2),"regrant unavailable");
        auto w=grant_for(s.session,UINT32_MAX);
        std::memcpy(&s.grant_data[0],w.data(),320);
        s.grant_valid=1;tick(s);s.grant_valid=0;
        for(int i=0;i<30 && !s.permit;i++) tick(s);
        check(!s.fault && s.permit && s.cmd_ready && !s.position && !s.out_valid,"stale fault on regrant");
        fire(s,0,42,false);fire(s,1,0,true);finish(s,29,true);
    }
    std::cout<<"PASS continuous sweep under held clear, held revoke and pulsed clear, 2 warm regrants\n";
    std::cout<<"PASS real service and grant RTL, synthetic die pins. commands "<<commands
        <<" blocked "<<stops<<" positions 4096, quorum, prompt suppression, backpressure and feedback\n";
}
