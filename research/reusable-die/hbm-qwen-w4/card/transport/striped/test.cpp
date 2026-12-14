// Exercise one physical instance of each of four peer exchange engines.
// The simulator reads only the wire and endpoint interfaces.
#include "Vstriped_tb.h"
#include "gcm_reference.hpp"
#include <vector>
using Top=Vstriped_tb;
static int n,edge_no,total_tx,total_wr,held,backpressured,peer_completions;
static std::mt19937 rng(533);
static Key key{};
static std::array<std::vector<Frame>,4> ref;
static uint32_t word(int row,int rank,int i) {
    return uint32_t(row*64+rank*8192+i)*0x7f4a7c15u ^ (0x1379956du*cases);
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
    t.bad_route=0; t.enable=1;
    eval(t);
    check(!t.busy && !t.done && !t.sent && !t.received && !t.wr_valid,"clear suppression");
    edge(t);
    check(!t.fault && !t.net_fault,"clear fault");
    t.rst_n=1; t.wipe=0;
}
static void launch(Top &t,int p,int k) {
    ++cases; t.hold_tx=0; t.hold_rx=0; t.tamper=0;
    t.packets=p; t.kind=k; t.position=cases+1024;
    t.session=0x78001122; t.layer=cases%36;
    for(int i=0;i<8;++i) {
        t.key[i]=0x10203047u*i^0xae5c239du;
        for(int j=0;j<4;j++) key[31-4*i-j]=Byte(t.key[i]>>(8*j));
    }
    for(int r=0;r<4;++r) {
        ref[r].clear();
        for(int s=0;s<p*3;++s) {
            int dest=(r+1+s/p)&3;
            Frame plain{};
            for(int j=0;j<256;++j) plain[j]=Byte(word(s%p,r,j/4)>>(8*(j%4)));
            ref[r].push_back(reference(key,{t.session,r,dest,t.layer,k,t.position,s%p},plain));
        }
    }
    t.start=15;
}
static void check_write(Top &t,int r,int seq,int p) {
    int src=(r+3-seq/p)&3;
    check(((t.wr_rank>>(r*2))&3)==unsigned(src),"source rank");
    check(((t.wr_index>>(r*5))&31)==unsigned(seq%p),"row order");
    for(int i=0;i<64;i++) check(t.wr_data[r*64+i]==word(seq%p,src,i),"payload");
}
static int group(Top &t,int p,int kind,int mode) {
    launch(t,p,kind);
    std::vector<int> sends,receives;
    int count=0;
    for(edge_no=0;edge_no<7000;edge_no++) {
        if(mode==1) t.start=(edge_no%9==0 && edge_no<=27)?1u<<(edge_no/9):0;
        else t.start=edge_no==0 ? 15:0;
        t.hold_tx=mode && rng()%4==0 ? 1u<<(rng()%4):0;
        t.hold_rx=mode && rng()%3==0 ? 1u<<(rng()%4):0;
        if(mode==2 && edge_no<2300) t.hold_rx=4;
        eval(t);
        check(!t.fault && !t.net_fault,"unexpected fault");
        int s=int(sends.size());
        for(int r=0;r<4;++r) if(t.tx_valid&(1<<r)) {
            check(s<p*3 && ((t.tx_dst>>(r*2))&3)==unsigned((r+1+s/p)&3),"wrong destination");
            for(int j=0;j<320;j++) {
                auto byte=Byte(t.tx_data[80*r+j/4]>>(8*(j%4)));
                check(byte==ref[r][s][j],"OpenSSL wire image / stalled TX");
            }
            held+=!t.sent;
        }
        if(t.sent) {
            check(t.sent==15 && !t.hold_tx && s<3*p,"TX quartet");
            if(!mode) check(edge_no==27+27*(s/n)+s%n,"TX schedule");
            sends.push_back(edge_no);
            total_tx+=4;
        }
        if(t.received) {
            check(t.received==15 && !t.hold_rx && receives.size()<sends.size(),"RX quartet");
            int first=sends[receives.size()]+300;
            check(edge_no>=first && (mode || edge_no==first),"wire delay");
            backpressured+=edge_no>first;
            receives.push_back(edge_no);
        }
        if(t.wr_valid) {
            check(t.wr_valid==15 && count<int(receives.size()) &&
                  edge_no==receives[count]+26,"RX retirement");
            for(int r=0;r<4;r++) check_write(t,r,count,p);
            count++; total_wr+=4;
        } else for(int i=0;i<256;i++) check(!t.wr_data[i],"early output");
        if(t.done) {
            check(t.done==15 && !t.busy && count==3*p,"done invariant");
            check(int(sends.size())==count && int(receives.size())==count,"packet coverage");
            check(edge_no==receives.back()+27,"done after last write");
            edge(t);
            check(!t.done && !t.busy && !t.fault,"idle after group");
            return edge_no-1;
        }
        edge(t);
    }
    check(false,"timeout");
    return 0;
}
static void corrupt(Top &t,int mode,int target,int substitute) {
    launch(t,8,3);
    int rx=0,wr=0;
    for(int i=0;i<80;i++) {
        t.replay[i]=0;
        for(int j=0;j<4;++j) t.replay[i]|=uint32_t(ref[3][substitute][4*i+j])<<(8*j);
    }
    for(int i=0;i<1000;i++) {
        t.start=i==0?15:0;
        t.tamper=rx==target ? mode:0;
        eval(t);
        check(!t.done && !t.net_fault,"unexpected completion");
        if(t.received) ++rx;
        if(t.wr_valid&1) {
            check(wr<target,"faulting packet or later packet escaped");
            check_write(t,0,wr++,8);
        }
        if(t.fault) {
            check(t.fault==1 && wr<=target && rx>target,"wrong destination faulted");
            for(int j=0;j<40;j++) {
                edge(t); eval(t);
                // The isolated test does not propagate the service's
                // package-wide clear. Other ranks can finish a group
                // that is already entirely in flight. Rank 0 and the
                // all-ranks commit predicate must never complete.
                check(t.fault==1 && !(t.wr_valid&1) && !(t.done&1),"late result at faulty rank");
                check(!(t.done==15 && !t.fault),"collective accepted after fault");
                if(t.done) { check(t.done==14,"asymmetric healthy peers"); ++peer_completions; }
            }
            clear(t);
            return;
        }
        edge(t);
    }
    check(false,"missed packet corruption");
}
int main(int argc,char**argv) {
    check(argc==2,"pipeline count");
    n=std::atoi(argv[1]);
    Top t;
    t.rst_n=0; t.packets=0; clear(t);
    int a=group(t,1,2,0),b=group(t,8,3,0),c=group(t,24,6,0);
    std::printf("N %d latencies %d %d %d group sum %d\n",n,a,b,c,2*a+b+36*(3*b+c));
    for(int k=2;k<=7;k++) group(t,k%2?8:24,k,1);
    group(t,24,6,2);
    // Replay a previous row and substitute a *future* row, both intact
    // and with the AAD changed to match the expected descriptor.
    for(int i=1;i<=5;i++) corrupt(t,i,1,0);
    for(int i=2;i<=3;i++) corrupt(t,i,0,1);
    for(int i=0;i<3;i++) {
        launch(t,24,6);
        for(int j=0;j<365;j++) {
            t.start=j==0?15:0;
            eval(t); edge(t);
        }
        t.wipe=i==0; t.rst_n=i!=1; t.enable=i!=2;
        eval(t); check(!t.wr_valid && !t.busy && !t.sent && !t.received,"abort gating");
        edge(t); t.wipe=0; t.rst_n=1; t.enable=1;
        group(t,8,5,0);
    }
    launch(t,24,6);
    for(int j=0;j<2;j++) { eval(t); edge(t); }
    check(t.fault==15 && !t.wr_valid,"duplicate start"); clear(t);
    for(int p:{0,23,25,8,8}) {
        launch(t,1,2);
        t.packets=p;
        t.kind=p==8 ? ((cases&1)?1:8) : 2;
        eval(t); edge(t);
        check(t.fault==15 && !t.wr_valid && !t.sent,"bad parameter");
        clear(t);
    }
    launch(t,8,4);
    t.bad_route=1;
    for(int j=0;j<40;j++) {
        t.start=j==0?15:0;
        eval(t); edge(t);
        check(!t.wr_valid && !t.sent,"invalid rotation");
    }
    check(t.net_fault,"missed bad route");
    std::printf("OpenSSL matches %d remote rows %d delayed quartets %d TX held samples %d packet faults 7 healthy-peer completions %d aborts 3 invalid commands 6 route 1 PASS\n",
                total_tx,total_wr,backpressured,held,peer_completions);
    t.final();
}
