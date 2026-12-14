#include "Vw4_record_test.h"
#include "gcm_reference.hpp"
using Top=Vw4_record_test;

static void tick(Top &t) {
    t.clk=0; t.eval(); t.clk=1; t.eval(); t.clk=0; t.eval();
}
static void blank(Top &t) {
    check(!t.out_valid,"premature valid");
    for(int i=0;i<80;++i) check(!t.out_data[i],"payload visible without valid");
}
static void clean(Top &t) {
    blank(t);
    check(!t.fault && !t.residue,"uncleared state");
}
static void submit(Top &t,const Id &id,const Key &key,const Frame &f,bool dec) {
    ++cases;
    t.enable=1; t.decrypt=dec;
    t.session=id.session; t.src=id.src; t.dst=id.dst; t.layer=id.layer;
    t.kind=id.kind; t.position=id.position; t.index=id.index;
    for(int i=0;i<8;++i) {
        uint32_t w=0;
        for(int j=0;j<4;++j) w=(w<<8)|key[i*4+j];
        t.key[7-i]=w;
    }
    for(int i=0;i<80;++i) {
        uint32_t w=0;
        for(int j=3;j>=0;--j) w=(w<<8)|f[i*4+j];
        t.in_data[i]=w;
    }
    t.in_valid=1; t.out_ready=0; t.eval();
    check(t.in_ready,"missing input credit");
    blank(t); tick(t);
    // Keep a different request waiting. It cannot affect the in-flight result.
    t.decrypt^=1; t.session^=1; t.src^=1; t.dst^=1; t.layer^=1; t.kind^=1;
    t.position^=1; t.index^=1;
    for(int i=0;i<8;++i) t.key[i]=~t.key[i];
    for(int i=0;i<80;++i) t.in_data[i]=~t.in_data[i];
    t.eval();
}
static int delay;
static void good(Top &t,const Id &id,const Key &k,const Frame &in,
                 bool dec,const Frame &want,int stall) {
    submit(t,id,k,in,dec);
    for(int i=0;i<delay;i++) {
        check(!t.fault && !t.in_ready,"pipeline error"); blank(t);
        t.out_ready=(i%3)==0; tick(t);
    }
    for(int i=0;i<=stall;i++) {
        t.out_ready=i==stall; t.eval();
        check(t.out_valid && !t.in_ready && !t.fault,"invalid result timing");
        for(int j=0;j<320;j++) if(Byte(t.out_data[j/4]>>(8*(j%4)))!=want[j]) {
            std::fprintf(stderr,"byte %d got %02x expect %02x\n",j,
                         Byte(t.out_data[j/4]>>(8*(j%4))),want[j]);
            check(false,"mismatch");
        }
        tick(t);
    }
    t.in_valid=0; t.eval(); check(t.in_ready,"missing next credit"); clean(t);
}
static void bad(Top &t,const Id &id,const Key &k,const Frame &wire) {
    submit(t,id,k,wire,true);
    t.out_ready=1;
    for(int i=0;i<delay+5;i++) {
        blank(t); check(!t.in_ready,"second input accepted during failure"); tick(t);
    }
    check(t.fault && !t.residue,"missing latched fault or failed cleanup");
    t.enable=0; tick(t); t.enable=1; tick(t);
    check(t.fault && !t.in_ready,"fault disappeared without reset"); blank(t);
    t.in_valid=0; t.wipe=1; tick(t); t.wipe=0; t.eval(); clean(t);
}
int main(int argc,char **argv) {
    check(argc==2,"expected FOLD");
    int fold=std::atoi(argv[1]); delay=15+10*fold;
    Top t;
    t.rst_n=0; t.enable=1; t.wipe=0; t.in_valid=0; tick(t); clean(t);
    t.rst_n=1; t.eval();
    std::mt19937 rng(533);
    Frame p{}; Key k{}; Id d{};
    for(int v=0;v<96;v++) {
        if(v==1) {
            p.fill(0xff); k.fill(0xff); d={0xffffffff,3,3,63,15,65535,65535};
        } else if(v>1) {
            for(auto &b:p) b=Byte(rng());
            for(auto &b:k) b=Byte(rng());
            d={uint32_t(rng()),int(rng()%4),int(rng()%4),int(rng()%36),
               v%16,int(rng()%4096),int(rng()%256)};
        }
        auto w=reference(k,d,p);
        good(t,d,k,p,false,w,v%9); // high plaintext bytes ignored
        std::fill(p.begin()+256,p.end(),0);
        good(t,d,k,w,true,p,v%13);
    }
    std::printf("FOLD %d latency %d issue_interval %d OpenSSL seal/open matches %d\n",
                fold,delay,delay+2,cases);
    const auto w=reference(k,d,p);
    for(int i=0;i<2560;++i) {
        auto x=w;
        x[i/8]^=Byte(1u<<(i%8));
        bad(t,d,k,x);
    }
    for(int i=0;i<16;i++) bad(t,d,k,reference(k,d,p,i));
    auto other=k; other[15]^=1; bad(t,d,other,w);
    for(int i=0;i<7;++i) {
        auto e=d;
        switch(i) {
            case 0:e.session++;break; case 1:e.src^=1;break; case 2:e.dst^=1;break;
            case 3:e.layer^=1;break; case 4:e.kind^=1;break;
            case 5:e.position^=1;break; default:e.index^=1;break;
        }
        bad(t,e,k,w);
        auto h=e.header(); auto x=w;
        std::copy(h.begin(),h.end(),x.begin()+288);
        bad(t,e,k,x);  // rewrite header to match expected descriptor
    }
    std::printf("rejected single-bit corruptions 2560 valid-GCM bad-K14 16 wrong-key 1 replay/relabel 14\n");
    int aborts=0;
    for(int action=0;action<3;++action) for(int op=0;op<2;++op)
        for(int offset=0;offset<=delay+2;++offset) {
            submit(t,d,k,op?w:p,op);
            for(int i=0;i<offset;++i) tick(t);
            t.rst_n=action!=0; t.wipe=action==1; t.enable=action!=2;
            t.out_ready=1; t.eval(); blank(t); check(!t.in_ready,"new input on abort");
            tick(t); clean(t); t.in_valid=0; t.rst_n=1; t.wipe=0; t.enable=1;
            for(int i=0;i<=delay;++i) { tick(t); clean(t); }
            ++aborts;
        }
    good(t,d,k,w,true,p,2);
    std::printf("reset/wipe/disable interruptions %d stale releases 0 recovery 1 PASS\n",aborts);
    t.final();
}
