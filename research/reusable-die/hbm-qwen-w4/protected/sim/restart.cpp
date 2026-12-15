#ifndef Q_THREADS
#define Q_THREADS 1
#endif
#include "Vq533_card.h"
#include "Vq533_card_q533_card.h"
#include "Vq533_card_q533_service.h"
#include "q533_hbm.hpp"
#include "ports.hpp"
#include <iostream>
#include <fstream>
#include <array>
#include <set>
#include <chrono>
#include <memory>
#include <sys/mman.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <cstring>
using namespace std;
using Memory=q533::HBM<128>;
using Model=Vq533_card;
static constexpr size_t lane_size=(230976+903)*64ULL;
static constexpr size_t header=lane_size*128;
static constexpr size_t image_size=header+75968ULL*4160;
static void insist(bool p,string msg) { if(!p) throw runtime_error(msg); }
static const uint8_t *mapping(string path, size_t size) {
    int fd=open(path.c_str(),O_RDONLY);
    struct stat sb{};
    insist(fd>=0 && !fstat(fd,&sb) && size_t(sb.st_size)==size,"size "+path);
    auto data=mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0);
    close(fd);
    insist(data!=MAP_FAILED,"map "+path);
    return static_cast<const uint8_t*>(data);
}
struct Rank {
    const uint8_t *data;
    Memory mem;
    Pins p;
    Rank(int r,Model &d): data(mapping("rank"+to_string(r)+".bin",image_size)),
        mem([this](unsigned lane,bool tag,uint32_t a,uint32_t *out) {
            size_t pos=lane*lane_size;
            if(tag && a<903) pos+=(230976ULL+a)*64;
            else if(!tag && a<230976) pos+=a*64ULL;
            else {
                uint32_t group=tag ? a : a>>8;
                insist(!lane && group>=903 && group<903+75968 && (tag || (a&255)<64),"bad embedding request");
                pos=header+(group-903)*4160ULL+(tag ? 4096 : 64*(a&255));
            }
            memcpy(out,data+pos,64);
        }), p(d,r) {}
    ~Rank(){munmap((void*)data,image_size);}
};
int main(int argc,char**argv) try {
    insist(argc==4,"card short|long|fault-mode grant.bin reference-dir");
    setvbuf(stdout,nullptr,_IOLBF,0);
    string mode=argv[1], ref=argv[3];
    const bool repeat=mode=="+repeat";
    if(repeat) mode="bad-page";
    bool seeded=mode=="long";
    const set<string> attacks={"bad-page","bad-grant","bad-weight","bad-address",
        "bad-kv","stale-kv","revoke","clear","por","duplicate"};
    const bool attack=attacks.count(mode);
    insist(attack,"unsupported test mode");
    auto ctx=make_unique<VerilatedContext>();ctx->threads(Q_THREADS);
    ctx->commandArgs(argc,argv);
    auto dut=make_unique<Model>(ctx.get());auto &d=*dut;
    array<unique_ptr<Rank>,4> ranks;
    auto t0=chrono::steady_clock::now();
    auto seconds=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    for(int i=0;i<4;i++){
        ranks[i]=make_unique<Rank>(i,d);
        auto &m=ranks[i]->mem;
        auto clocks=m.preload(false);
        cerr<<"preload rank="<<i<<" clocks="<<clocks<<" bytes="<<m.startup.weight_bytes<<" at "<<seconds()<<endl;
        if(seeded) {
            ifstream h(ref+"/history"+to_string(i)+".bin",ios::binary);
            for(unsigned j=0;j<36*4*4096;j++) {
                Memory::Record row;
                insist(bool(h.read((char*)row.data(),320)),"history file");
                if((j&4095)!=4095)m.records.emplace(j,row);
            }
        }
    }
    uint64_t clk=0;
    bool damaged=false;
    uint64_t injury=0, last_ciphertext=0;
    Memory::Record old{};
    if(mode=="stale-kv"){
        ifstream previous(ref+"/history0.bin",ios::binary);
        insist(bool(previous.read((char*)old.data(),320)),"old grant K0");
    }
    auto tick=[&] {
        d.clk=0; ctx->time(clk);
        for(auto &r:ranks) r->mem.drive(r->p,clk);
        if(!damaged && mode=="bad-page" && (d.h_rsp_valid[0][0]&1) && !(d.h_rsp_tag[0][0]&1)) {
            d.h_rsp_data[0][0]^=1;damaged=true;
        }
        if(attack && !damaged && d.h_live[0]) {
            auto& r=ranks[3]->p;
            const unsigned lane=17;
            if((r.h_rsp_valid[0]>>lane&1) && !(r.h_rsp_tag[0]>>lane&1)){
                const unsigned a=r.h_rsp_addr[lane];
                if(mode=="bad-weight" && a==1311){
                    r.h_rsp_data[16*lane+14]^=1u<<30;damaged=true;
                } else if(mode=="bad-address" && a==72){
                    r.h_rsp_addr[lane]^=1;damaged=true;
                }
            }
            if(d.h_kv_rsp_valid[0] && !d.h_kv_rsp_write[0] && !d.h_kv_rsp_addr[0]) {
                if(mode=="bad-kv"){d.h_kv_rdata[0][9]^=1;damaged=true;}
                if(mode=="stale-kv"){
                    memcpy(&d.h_kv_rdata[0][0],old.data(),320);
                    damaged=true;
                }
            }
            // Sample the accepted transaction, not combinational wrapper
            // outputs from before the low-phase evaluation. The first write
            // is still outstanding at this edge (HBM eligibility is 120).
            if(ranks[1]->mem.stats.kv_writes==2) {
                if(mode=="revoke"){d.revoke=1;damaged=true;}
                if(mode=="clear"){d.clear=1;damaged=true;}
                if(mode=="por"){d.por_n=0;damaged=true;}
                if(mode=="duplicate"){d.grant_valid=1;damaged=true;}
            }
        }
        if(damaged && !injury) {
            injury=clk;
            cerr<<"injected "<<mode<<" clock="<<clk<<endl;
        }
        if(damaged && !last_ciphertext && (mode=="bad-page" || mode=="bad-weight")) {
            unsigned lane=mode=="bad-page" ? 0 : 17;
            auto& p=ranks[mode=="bad-page"?0:3]->p;
            if((p.h_rsp_valid[0]>>lane&1) && !(p.h_rsp_tag[0]>>lane&1)
                && (p.h_rsp_addr[lane]&63)==63){
                last_ciphertext=clk;
                cerr<<"page complete clock="<<clk<<endl;
            }
        }
        d.eval();
        if(attack) insist(!d.out_valid && !d.out_token,"unsafe release");
        for(auto &r:ranks)r->mem.sample(r->p,clk);
        d.clk=1;d.eval();++clk;
        insist(!d.out_valid && !d.out_token,"unsafe rising edge");
        if(clk%5000==0) cerr<<"cycle "<<clk<<" seconds "<<seconds()<<endl;
    };
    d.por_n=d.clear=d.revoke=d.cmd_valid=d.cmd=d.grant_valid=d.out_ready=0;

    tick();d.por_n=1;
    for(int t=0;t<4200 && !d.grant_ready;t++) {
        tick();insist(!d.out_valid && !d.cmd_ready && !d.h_live[0],"early access");
    }
    insist(d.grant_ready,"admission not ready");
    ifstream g(argv[2],ios::binary);
    insist(bool(g.read((char*)&d.grant_data[0],320)),"grant");
    if(mode=="bad-grant")d.grant_data[0]^=1;
    d.grant_valid=1;tick();d.grant_valid=0;
    for(int i=0;i<100 && !d.cmd_ready && !d.fault;i++)tick();
    if(mode=="bad-grant") {
        insist(d.fault && !d.cmd_ready && !d.out_valid,"grant fault");
        cerr<<"PASS bad-grant"<<endl;d.final();return 0;
    }
    insist(d.cmd_ready,"command not ready");
    cerr<<"admitted "<<clk<<" seconds "<<seconds()<<endl;
    d.cmd_valid=1;d.cmd=0;d.cmd_token=9707;tick();d.cmd_valid=0;

    for(int step=0;step<(seeded?1:2);step++) {
        uint64_t start=clk;
        insist(d.cmd_ready,"step busy");
        d.cmd_valid=1;d.cmd=1;d.cmd_token=0;tick();d.cmd_valid=0;
        if(attack) {
            while(!d.out_valid && !d.fault && !damaged && clk-start<25000) tick();
            insist(damaged && !d.out_valid && !d.out_token,"fault injection missed");
            const bool reset=mode=="por" || mode=="clear";
            // The opener needs all 64 payload beats and internal AES/tag
            // latency. First-beat to last-beat includes row and refresh stalls.
            for(unsigned i=0;!reset && !d.fault && i<1024;i++) tick();
            cerr<<"blocked clock="<<clk<<" fault="<<unsigned(d.fault)
                <<" cmd_ready="<<unsigned(d.cmd_ready)<<endl;
            if(mode=="bad-page" || mode=="bad-weight")
                insist(last_ciphertext && clk>last_ciphertext && clk<=last_ciphertext+128,
                       "fault beyond 128 clocks after final ciphertext");
            insist((reset || d.fault) && !d.cmd_ready && !d.out_valid,"fail closed");
            auto blocked=clk;
            // Withdraw the injection and ensure old traffic cannot escape.

            d.por_n=1;d.clear=d.revoke=d.grant_valid=0;
            unsigned quiet=0;
            do {
                tick();++quiet;
                insist(!d.cmd_ready && !d.out_valid && !d.out_token,"unsafe after injection");
                for(unsigned r=0;r<4;r++) insist(!d.h_live[r],"late request");
            } while(quiet<4200 && !d.grant_ready);
            if(repeat) {
                insist(quiet==4200 && !d.grant_ready && d.fault,"expected repetition lockout");
                cerr<<"PASS +repeat quiet="<<quiet<<" locked=1"<<endl;
                d.final();return 0;
            }
            insist(quiet>=4096 && d.grant_ready,"no clean restart");
            if(reset){
                // The original grant cannot start a new session.
                d.grant_valid=1;tick();d.grant_valid=0;
                for(int i=0;i<100 && !d.fault;i++) tick();
                insist(d.fault && !d.cmd_ready && !d.out_valid,"replayed grant accepted");
            }
            cerr<<"PASS "<<mode<<" injection="<<injury<<" blocked="<<blocked
                <<" page_complete="<<last_ciphertext<<" quiet="<<quiet<<" rejected_old_grant="<<reset<<endl;
            d.final();return 0;
        }
        while(!d.out_valid && !d.fault && clk-start<30000000) tick();
        insist(!d.fault && d.out_valid,"no prediction at clock "+to_string(clk));
        unsigned predicted=d.out_token;
        cout<<"TOKEN "<<step<<" "<<predicted<<" "<<clk-start<<endl;
        cerr<<"TOKEN "<<step<<" "<<predicted<<" "<<clk-start<<" clocks, seconds "<<seconds()<<endl;
        insist(predicted==unsigned(seeded ? 9707 : step?358:11),"wrong greedy token");
        for(int i=0;i<4;i++) {
            auto &s=ranks[i]->mem.stats;
            cout<<"traffic "<<step<<" "<<i<<" "<<s.weight_bytes<<" "<<s.local_bytes<<" "
                <<s.kv_read_bytes<<" "<<s.kv_write_bytes<<" "<<s.missing<<endl;
            insist(!s.missing && s.kv_writes==144,"memory coverage");
            s={};
        }
        d.out_ready=1;tick();d.out_ready=0;
    }
    d.clear=1;tick();insist(!d.cmd_ready && !d.out_valid && !d.out_token,"clear");
    d.final();cerr<<"PASS "<<mode<<endl;return 0;
} catch(const exception &e) {cerr<<"FAIL "<<e.what()<<endl;return 1;}
