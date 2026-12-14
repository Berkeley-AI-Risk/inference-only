// Drive four actual exchange engines and one actual ciphertext fabric.
#include "Vq533_exchange_test.h"
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <random>
#include <vector>
using Top=Vq533_exchange_test;
static int trial=0,cycle=0;
static int writes=0,blocked=0;
static std::mt19937 rng(533);
static void check(bool condition,const char *text) {
    if(!condition) { std::fprintf(stderr,"trial %d edge %d FAILED %s\n",trial,cycle,text); std::exit(1); }
}
static uint32_t word(int packet,int rank,int i) {
    return uint32_t(packet*64+rank*8192+i)*0x7f4a7c15u ^ (0xa69d050du*trial);
}
static void eval(Top &t) {
    t.clk=0; t.eval();
    for(int r=0;r<4;++r) {
        int index=(t.rd_index>>(r*5))&31;
        check(index==0 || index<t.packets,"read index");
        for(int i=0;i<64;i++) t.rd_data[64*r+i]=word(index,r,i);
    }
    t.eval();
}
static void edge(Top &t) {
    t.clk=1; t.eval(); t.clk=0; t.eval();
}
static void clear(Top &t) {
    t.wipe=1; t.start=0; t.tamper=0; t.hold_tx=t.hold_rx=0;
    t.bad_route=0; t.save=0; t.enable=1;
    eval(t);
    check(!t.busy && !t.done && !t.sent && !t.received && !t.wr_valid,"clear suppression");
    edge(t);
    check(!t.fault && !t.net_fault,"clear fault");
    t.rst_n=1; t.wipe=0;
}
static void launch(Top &t,int packets,int kind) {
    ++trial;
    cycle=0;
    t.packets=packets; t.kind=kind; t.position=trial+1024;
    t.session=0x78001122; t.layer=trial%36;
    for(int i=0;i<8;i++) t.key[i]=0x10203047u*i^0xae5c239du;
    t.start=0xf; t.hold_tx=0; t.hold_rx=0;
}
static void group(Top &t,int packets,int kind,int mode) {
    launch(t,packets,kind);
    std::vector<int> sends,receives;
    std::array<int,4> count{};
    int n=packets*3;
    for(cycle=0;cycle<7000;cycle++) {
        if(mode==1) t.start=(cycle%9==0 && cycle<=27)?1u<<(cycle/9):0;
        else t.start=cycle==0 ? 15:0;
        t.hold_tx=mode && rng()%4==0 ? 1u<<(rng()%4):0;
        t.hold_rx=mode && rng()%3==0 ? 1u<<(rng()%4):0;
        if(mode==2 && cycle<3100) t.hold_rx=4;
        eval(t);
        check(!t.fault && !t.net_fault,"unexpected fault");
        if(t.sent) {
            check(t.sent==15 && !t.hold_tx && int(sends.size())<n,"TX quartet");
            if(!mode) check(cycle==27*(int(sends.size())+1),"TX latency");
            sends.push_back(cycle);
        }
        if(t.received) {
            check(t.received==15 && !t.hold_rx && receives.size()<sends.size(),"RX quartet");
            int first=sends[receives.size()]+300;
            check(cycle>=first && (mode || cycle==first),"wire delay");
            blocked+=cycle>first;
            receives.push_back(cycle);
        }
        for(int r=0;r<4;r++) {
            bool valid=(t.wr_valid>>r)&1;
            if(!valid) {
                for(int i=0;i<64;i++) check(!t.wr_data[r*64+i],"private lane leak");
                continue;
            }
            int seq=count[r]++;
            int src=(r+3-seq/packets)&3;
            check(seq<n && seq<int(receives.size()) && cycle==receives[seq]+26,"RX retirement");
            check(((t.wr_rank>>(r*2))&3)==unsigned(src),"source rank");
            check(((t.wr_index>>(r*5))&31)==unsigned(seq%packets),"row order");
            for(int i=0;i<64;i++)
                check(t.wr_data[r*64+i]==word(seq%packets,src,i),"payload");
            ++writes;
        }
        if(t.done) {
            check(t.done==15 && !t.busy,"simultaneous done");
            check(int(sends.size())==n && int(receives.size())==n,"all packets");
            for(int c:count) check(c==n,"all verified");
            check(cycle==receives.back()+27,"done pulse timing");
            if(!mode || mode==2)
                std::printf("packets %d mode %d start_to_done %d writes %d\n",packets,mode,cycle-1,4*n);
            edge(t);
            check(!t.done && !t.busy && !t.fault,"idle");
            return;
        }
        edge(t);
    }
    check(false,"collective timeout");
}
static void corrupt(Top &t,int mode) {
    launch(t,8,3);
    int rx=0,wr=0;
    for(cycle=0;cycle<1000;cycle++) {
        t.start=cycle==0 ? 15:0;
        t.save=rx==0;
        t.tamper=rx==1 ? mode:0;
        eval(t);
        check(!t.done && !t.net_fault,"unexpected completion");
        if(t.received) ++rx;
        if(t.wr_valid&1) ++wr;
        if(t.fault) {
            check(t.fault==1 && wr==1 && rx==2,"tainted row released");
            for(int i=0;i<10;i++) {
                edge(t); eval(t);
                check(t.fault==1 && !(t.wr_valid&1) && !t.done,"fault escaped");
            }
            clear(t);
            return;
        }
        edge(t);
    }
    check(false,"missed packet corruption");
}
static void reject(Top &t,int n,int kind,bool duplicate) {
    launch(t,n,kind);
    eval(t); edge(t);
    if(duplicate) { eval(t); edge(t); }
    check(t.fault==15 && !t.wr_valid && !t.sent,"command accepted");
    clear(t);
}
int main() {
    Top t;
    t.rst_n=0; t.packets=0; clear(t);
    group(t,1,2,0); group(t,8,3,0); group(t,24,4,0);
    for(int k=2;k<=7;k++) group(t,k%2?8:24,k,1);
    group(t,24,7,2);
    for(int i=1;i<=5;i++) corrupt(t,i);
    reject(t,0,2,false); reject(t,23,4,false); reject(t,25,7,false);
    reject(t,8,1,false); reject(t,8,8,false); reject(t,24,6,true);
    launch(t,8,3);
    t.bad_route=1;
    for(cycle=0;cycle<40;cycle++) {
        t.start=cycle==0?15:0;
        eval(t); edge(t);
        check(!t.wr_valid && !t.sent,"invalid rotation entered FIFO");
    }
    check(t.net_fault,"rotation fault"); clear(t);
    for(int i=0;i<3;++i) {
        launch(t,24,2);
        for(cycle=0;cycle<402;cycle++) {
            t.start=cycle==0?15:0;
            eval(t); edge(t);
        }
        t.wipe=i==0; t.rst_n=i!=1; t.enable=i!=2;
        eval(t); check(!t.wr_valid && !t.busy && !t.sent && !t.received,"abort gating");
        edge(t); t.wipe=0; t.rst_n=1; t.enable=1;
        group(t,8,5,0);
    }
    std::printf("verified writes %d backpressured quartets %d packet faults 5 command faults 6 route faults 1 interrupted groups 3 PASS\n",writes,blocked);
    t.final();
}
