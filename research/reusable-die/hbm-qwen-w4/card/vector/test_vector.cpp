// Isolated arithmetic test. This bench drives internal controller ports.
#include "Vq533_vector.h"
#include "Vq533_vector___024root.h"
#ifdef Q533_DUAL_QK
#include "Vq533_vector_q533_norm.h"
#define RMS(R,FIELD) R.__PVT__q533_vector__DOT__rms->__PVT__##FIELD
#define RMS_B(R,FIELD) R.__PVT__q533_vector__DOT__rms_b->__PVT__##FIELD
#else
#define RMS(R,FIELD) R.q533_vector__DOT__rms__DOT__##FIELD
#endif
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>

double sc_time_stamp() { return 0.; }
static std::string where;
static void check(bool x,const std::string& msg) {
    if(!x) throw std::runtime_error(where+" "+msg);
}
static void read(std::istream &src,void *dst,std::size_t n) {
    src.read(static_cast<char*>(dst),n);
    check(bool(src),"short fixture");
}
struct Bench {
    Vq533_vector v;
    uint64_t clocks=0, lanes=0, words=0, cmds=0, controls=0;
    std::map<unsigned,unsigned> latency;
    int gap=16;
    void tick() {
        v.clk=0; v.eval();
        v.clk=1; v.eval();
        v.clk=0; v.eval(); ++clocks;
    }
    void hidden() {
        check(!v.done && !v.rows_ready && !v.winner_score && !v.winner_token,"published during revoke");
        for(int i=0;i<32;i++) check(!v.rd_data[i],"exposed stale vector");
    }
    void reset() {
        v.rst_n=v.permit=v.wr_en=v.start=v.rows_valid=v.clear=0;
        v.rd_idx=v.rd_residual=0;
        for(int i=0;i<4096;i++) tick();
        hidden();
        v.rst_n=v.permit=1; tick();
        check(!v.busy && !v.fault,"failed to clear");
        hidden();
    }
    void compare(std::istream &src,int chunks,bool residual) {
        v.rd_residual=residual;
        for(int i=0;i<chunks;i++) {
            v.rd_idx=i; v.eval();
            uint16_t ref[64]; read(src,ref,sizeof(ref));
            for(int j=0;j<64;j++) {
                uint16_t got=v.rd_data[j/2]>>(16*(j%2));
                check(ref[j]==got,std::string(residual?"residual":"data")+" idx="+std::to_string(64*i+j)+
                    " expected="+std::to_string(ref[j])+" actual="+std::to_string(got));
                words++;
            }
        }
        v.rd_idx=chunks; v.eval();
        for(int i=0;i<32;i++) check(!v.rd_data[i],"out-of-range vector read");
        v.rd_residual=v.rd_idx=0;
    }
    void replay(std::istream &src) {
        for(int c=0;c<136;c++) {
            uint32_t p[7]; read(src,p,sizeof(p));
            auto [rank,op,loads,groups,chunks,id,score]=p;
            where="rank="+std::to_string(rank)+" op="+std::to_string(op)+" command="+std::to_string(c);
            if(c%34==0) reset();
            v.rank_id=rank; v.op=op;
            for(unsigned i=0;i<loads;i++) {
                uint32_t args[2]; read(src,args,sizeof(args));
                v.wr_bank=args[0]; v.wr_en=1;
                for(unsigned j=0;j<args[1];j++) {
                    v.wr_idx=j; read(src,&v.wr_data[0],128); tick();
                    check(!v.fault,"write fault");
                }
            }
            v.wr_en=0; v.start=1; tick(); v.start=0; v.eval();
            check(v.busy && !v.fault,"command denied");
            auto at=clocks;
            for(unsigned g=0;g<groups;g++) {
                check(v.rows_ready,"not ready at burst "+std::to_string(g));
                read(src,&v.row_sums[0],640);
                read(src,&v.row_scales[0],512);
                v.rows_valid=1; tick(); v.rows_valid=0; lanes+=128;
                if(g+1<groups) for(int k=1;k<gap;k++) tick();
                check(!v.fault,"rows fault burst="+std::to_string(g));
            }
            auto tail=clocks;
            while(!v.done) {
                check(!v.fault && v.busy && clocks-tail<6000,
                    "invalid or timeout t="+std::to_string(clocks-at));
                tick();
            }
            if(!latency.count(op)) latency[op]=clocks-at;
            check(latency[op]==clocks-at,"variable latency");
            check(!v.fault && !v.busy && v.winner_token==id && v.winner_score==score,
                  "winner expected="+std::to_string(id)+"/"+std::to_string(score)+
                  " actual="+std::to_string(v.winner_token)+"/"+std::to_string(v.winner_score));
            compare(src,chunks,false);
            if(op<=1) compare(src,64,true);
            tick(); check(!v.done,"done is not a pulse");
            cmds++;
        }
        check(src.peek()==EOF,"unused fixture");
        for(auto [op,n]:latency) std::cout<<"op="<<op<<" clocks_after_start="<<n<<"\n";
    }
    void denied() {
        for(int n=0;n<3;n++) {
            check(v.fault,"missing sticky fault");
            hidden(); tick();
        }
        controls++;
    }
    void fill(bool nan=false) {
        for(int i=0;i<32;i++) v.wr_data[i]=0;
        v.wr_bank=0; v.wr_en=1;
        for(int i=0;i<64;i++) {
            v.wr_idx=i;
            v.wr_data[0]=nan && i==31 ? 0xffc0 : 0;
            tick();
        }
        v.wr_en=0;
    }
    void command(unsigned op) {
        v.op=op; v.start=1; tick(); v.start=0;
    }
    void cancel() {
        v.clear=1; tick(); hidden(); v.clear=0; tick();
    }
    template<std::size_t W, std::size_t D>
    static size_t probe(VlUnpacked<VlWide<W>,D> &mem, bool seed) {
        for(size_t i=0;i<D;i++) for(size_t j=0;j<W;j++) {
            if(seed) mem[i][j]=0xabba0001u+uint32_t(i*W+j);
            else check(mem[i][j]==0,"stale memory after erase");
        }
        return W*D;
    }
    size_t probe_all(bool seed) {
        auto &r=*v.rootp;
        return probe(r.q533_vector__DOT__gather,seed)+probe(r.q533_vector__DOT__norm,seed)
            +probe(r.q533_vector__DOT__qnorm,seed)+probe(r.q533_vector__DOT__knorm,seed)
            +probe(r.q533_vector__DOT__rot,seed)+probe(r.q533_vector__DOT__residual,seed)
            +probe(r.q533_vector__DOT__normalized,seed)+probe(r.q533_vector__DOT__codes,seed)
            +probe(r.q533_vector__DOT__rows,seed)+probe(r.q533_vector__DOT__gate,seed)
#ifdef Q533_DUAL_QK
            +probe(r.q533_vector__DOT__head_b,seed)+probe(r.q533_vector__DOT__rotated,seed)
            +probe(RMS_B(r,squares),seed)+probe(RMS_B(r,values),seed)
#endif
            +probe(r.q533_vector__DOT__head,seed)+probe(RMS(r,squares),seed)
            +probe(RMS(r,values),seed);
    }
    void erase() {
        where="erase";
        for(int cause=0;cause<3;cause++) {
            auto &r=*v.rootp;
            size_t count=probe_all(true);
            r.q533_vector__DOT__wipe=37+cause*211;
            RMS(r,wipe_idx)=511-cause*199;
#ifdef Q533_DUAL_QK
            RMS_B(r,wipe_idx)=97+cause*50;
            constexpr int memories=17;
#else
            constexpr int memories=13;
#endif
#ifdef Q533_RETIMED_RMS
            RMS(r,saved_mean)=0x1ffffffffULL; RMS(r,saved_argument)=0xffffffffu;
#ifdef Q533_DUAL_QK
            RMS_B(r,saved_mean)=0x1ffffffffULL; RMS_B(r,saved_argument)=0xffffffffu;
#endif
#endif
            v.rst_n=(cause!=0); v.clear=(cause==1); v.permit=(cause!=2);
            for(int i=0;i<512;i++) {
                tick(); hidden();
#ifdef Q533_RETIMED_RMS
                check(!RMS(r,saved_mean) && !RMS(r,saved_argument),"stale RMS registers");
#ifdef Q533_DUAL_QK
                check(!RMS_B(r,saved_mean) && !RMS_B(r,saved_argument),"stale second RMS registers");
#endif
#endif
            }
            check(count==probe_all(false),"memory census");
            std::cout<<"erase cause="<<cause<<" memories="<<memories<<" words32="<<count<<" clocks=512 stale=0\n";
            v.rst_n=v.permit=1; v.clear=0; tick(); hidden();
        }
    }
    void negative() {
        where="controls";
        reset(); command(9); denied();
        cancel(); command(0); denied();
        cancel(); command(8); denied();
        cancel(); v.wr_bank=0; v.wr_idx=192; v.wr_en=1; tick(); v.wr_en=0; denied();
        cancel(); v.wr_idx=1; v.wr_en=1; tick(); tick(); v.wr_en=0; denied();
        cancel(); v.rows_valid=1; tick(); v.rows_valid=0; denied();
        cancel(); fill(true); command(2); for(int i=0;i<64;i++) tick(); denied();
        cancel(); fill(); command(2); tick(); command(2); denied();
        cancel(); fill(); command(2);
        for(int i=0;i<140;i++) tick();
        v.permit=0; v.eval(); hidden(); tick(); v.permit=1; tick(); command(5); denied();
        cancel(); fill(); command(2);
        for(int i=0;i<400 && !v.done;i++) tick();
        check(v.done && !v.fault,"zero peak vector failed");
        v.rd_idx=0; v.eval();
        for(int i=0;i<32;i++) check(!v.rd_data[i],"zero input code nonzero");
        command(5);
        for(int i=0;i<128;i++) v.row_scales[i]=0x3f800000;
        v.row_scales[3]=0;
        v.rows_valid=1; tick(); v.rows_valid=0;
        for(int i=0;i<20;i++) tick();
        denied();
        reset();
    }
};
int main(int argc,char **argv) try {
    check(argc==2 || argc==3,"usage: test_vector cases.bin [gap]");
    std::ifstream src(argv[1],std::ios::binary);
    Bench b;
    if(argc==3) b.gap=std::stoi(argv[2]);
    check(b.gap>=16 && b.gap<=512,"gap out of test range");
    b.replay(src); b.negative(); b.erase();
    std::cout<<"vector commands="<<b.cmds<<" input_rows_including_padding="<<b.lanes
             <<" output_words="<<b.words<<" synthetic_head_winners=4 controls="<<b.controls
             <<" mismatches=0\n";
    return 0;
} catch(const std::exception &e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
