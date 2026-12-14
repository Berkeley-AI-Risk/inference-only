#include "Vhbm_die_stream.h"
#include "Vrank_attention.h"
#include "bus.hpp"
#ifdef VALUE_PREFETCH_RTL
#include "Vvalue_read_window.h"
#ifdef TWO_POSITIONS
#include "Vvalue_read_window___024root.h"
#include <cstdlib>
#endif
#endif
#include <cmath>
#include <iostream>
#include <memory>
#include <openssl/sha.h>

using Words=std::vector<uint16_t>;
using Codes=std::vector<int16_t>;
constexpr int nr=4;
double sc_time_stamp(){return 0.0;}
float expand(uint16_t x) { uint32_t v=uint32_t(x)<<16; float f; std::memcpy(&f,&v,4); return f; }
uint16_t bf(float f) { uint32_t v; std::memcpy(&v,&f,4); return (v+0x7fffu+((v>>16)&1u))>>16; }
Words add(const Words &a,const Words &b) {
    require(a.size()==b.size(),"residual width");
    Words r(a.size()); for(size_t i=0;i<a.size();i++) r[i]=bf(expand(a[i])+expand(b[i])); return r;
}
Words norm(const Words &x,const Words &w) {
    require(x.size()%w.size()==0,"norm shape");
    Words y(x.size());
    for(size_t base=0;base<x.size();base+=w.size()){
        float sum=0;
        for(size_t i=0;i<w.size();i++){float a=expand(x[base+i]);sum+=a*a;}
        float inv=1.0f/std::sqrt(sum*(1.0f/float(w.size()))+1e-6f);
        for(size_t i=0;i<w.size();i++) y[base+i]=bf(expand(bf(expand(x[base+i])*inv))*expand(w[i]));
    }
    return y;
}
void rotate(Words &x,const std::vector<float> &rot) {
    Words orig=x;
    for(size_t i=0;i<x.size();i++){
        size_t j=i%128, k=2*(j%64);
        float swapped=expand(orig[i-j+(j+64)%128])*(j<64 ? -1.0f : 1.0f);
        x[i]=bf(expand(bf(expand(orig[i])*rot[k]))+expand(bf(swapped*rot[k+1])));
    }
}
struct Stage {
    int layer,seg;
    std::vector<int64_t> dots;
    std::vector<float> scales;
    Codes act;
    Words gather;
    Stage(const std::string &root,int l,int s,int r):layer(l),seg(s){
        std::string base=root+"/l"+std::to_string(l)+"s"+std::to_string(s);
        auto rs=base+"r"+std::to_string(r);
        dots=file<int64_t>(rs+".dots",rows[s]*128);
        scales=file<float>(rs+".scales",dots.size());
        act=file<int16_t>(base+".act",chunks[s]*64);
        gather=file<uint16_t>(base+".gather",act.size());
    }
};
struct Rank {
    Vhbm_die_stream p;
    Vrank_attention a;
    Bus bus;
#ifdef VALUE_PREFETCH_RTL
    std::array<std::unique_ptr<Vvalue_read_window>,2> value_windows;
    std::array<int,2> value_enqueued{};
#endif
    std::vector<Stage> stages;
    std::array<Words,layers> att_fixture;
    Words residual, local, scaled, query, att_output;
    Codes codes;
    float factor=0;
    int next_row=0;
    bool seg_done=false, attention_done=false;
    Rank(VerilatedContext &ctx,const std::string &root,int r):
        p(&ctx,("proj"+std::to_string(r)).c_str()),a(&ctx,("att"+std::to_string(r)).c_str()),bus(root+"/r"+std::to_string(r)+".mem") {
#ifdef VALUE_PREFETCH_RTL
        for(auto &window:value_windows) {
            window=std::make_unique<Vvalue_read_window>(&ctx);
            window->start=0;
            window->cancel=1;
            tick(*window);
        }
#endif
        for(int l=0;l<layers;l++){
            for(int s=0;s<4;s++) stages.emplace_back(root,l,s,r);
            att_fixture[l]=file<uint16_t>(root+"/l"+std::to_string(l)+"r"+std::to_string(r)+".att",1024+4*context_len*128);
        }
        auto &embedding=stages[0].gather;
        local.assign(embedding.begin()+r*1024,embedding.begin()+(r+1)*1024);
        for(int id=0;id<3;id++) {
            auto &port=id==0 ? p.key : id==1 ? p.model_id : p.layout_id;
            for(int i=0;i<8;i++){
                uint32_t n=0;for(int j=0;j<4;j++) n=(n<<8)|bus.identity[id][4*i+j];port[7-i]=n;
            }
        }
        p.go=p.cfg_we=p.act_we=p.act_loaded=p.rst_n=0;
        a.rst_n=a.clear=a.start=a.query_write=a.key_valid=a.value_valid=a.memory_error=0;
        a.memory_quiescent=a.out_ready=1; a.length=context_len;
        for(int i=0;i<4;i++){p.rsp_valid[i]=p.rsp_tag[i]=0;}
        for(int i=0;i<4;i++){tick(p);tick(a);}
        a.rst_n=p.rst_n=1;tick(a);tick(a);
        for(int s=0;s<4;s++) {cfg(0,s,rows[s]);cfg(1,s,chunks[s]);cfg(2,s,0);}
        cfg(3,0,layers);cfg(4,0,4);cfg(5,0,beats);cfg(6,0,1);cfg(7,0,1);
    }
    template<class T> static void tick(T &d) {d.clk=0; d.eval(); d.clk=1;d.eval(); d.clk=0;d.eval();}
#ifdef VALUE_PREFETCH_RTL
    #ifdef TWO_POSITIONS
    static constexpr int value_width=2;
    std::array<int,4> peak_credits{};
    int first_k=-1, last_k=-1, first_v=-1, last_v=-1;
    void check_window(int depth, int layer, int clk) {
        for(int id=0;id<4;id++){
            const int outstanding=bus.issued[id]-bus.consumed[id];
            require(outstanding>=0 && outstanding<=depth,"K/V credit overflow");
            peak_credits[id]=std::max(peak_credits[id],outstanding);
            if(id<2 && bus.issued[id] && first_k<0) first_k=clk;
            if(id<2 || !((a.value_valid & a.value_ready)>>(id-2) & 1)) continue;
            const int pos=bus.consumed[id];
            require(pos+value_width<=context_len && outstanding>=value_width,"V pair count");
            const auto *expected=&att_fixture[layer][1024+(id*context_len+pos)*128];
            require(!std::memcmp(&a.values[(id-2)*128],expected,512),"V pair order or payload");
            if(first_v<0) first_v=clk;
            last_v=clk;
        }
    }
    #else
    static constexpr int value_width=1;
    #endif
    void start_values(int window) {
        value_enqueued.fill(0);
#ifdef TWO_POSITIONS
        peak_credits.fill(0);
        first_k=last_k=first_v=last_v=-1;
#endif
        for(auto &ptr:value_windows) {
            auto &v=*ptr;
            v.length=context_len/value_width; v.window=window/value_width;
            v.cancel=0; v.start=1; v.request_ready=1; v.returned_valid=0;
            tick(v);
            v.start=0;
        }
    }
    void offer_value(int h,int clk,int layer,bool demand) {
        auto &v=*value_windows[h];
        int stream=2+h;
        int pos=value_width*value_enqueued[h];
        v.keys_drained=bus.consumed[0]==context_len && bus.consumed[1]==context_len;
        v.demand=demand;
        v.returned_valid=pos<context_len;
        for(int offset=0;offset<value_width && v.returned_valid;++offset)
            v.returned_valid=bus.returned[stream][pos+offset];
        if(v.returned_valid) {
            const auto *data=&att_fixture[layer][1024+(stream*context_len+pos)*128];
            std::memcpy(&v.returned_data[0],data,value_width*256);
        }
        v.eval();
        if(v.request_valid) {
            require(value_width*v.request_position==bus.issued[stream],"RTL value request order");
            for(int offset=0;offset<value_width;++offset) bus.request_kv(stream,clk);
        }
        if(v.returned_valid && v.returned_ready) ++value_enqueued[h];
        if(v.out_valid) {
            a.value_valid|=1<<h;
            std::memcpy(&a.values[h*value_width*64],&v.out_data[0],value_width*256);
        }
    }
    void advance_values() {
        for(int h=0;h<2;++h) {
            auto &v=*value_windows[h];
            v.out_ready=(a.value_ready>>h)&1;
            tick(v);
        }
    }
#endif
    void cfg(int f,int s,int val){p.cfg_we=1;p.cfg_field=f;p.cfg_seg=s;p.cfg_data=val;tick(p);p.cfg_we=0;}
    void quantize(const Words &x,const Stage &s) {
        float peak=0;for(auto w:x) peak=std::max(peak,std::abs(expand(w)));
        factor=peak ? peak/32767.f : 1.f;
        codes.resize(x.size());
        for(size_t i=0;i<x.size();i++) codes[i]=int16_t(std::nearbyint(std::clamp(expand(x[i])/factor,-32767.f,32767.f)));
        require(codes==s.act,"live activation differs from fixture");
    }
};
struct Counters {
    int clk=0, mac=0, starved=0, projection=0, gather=0, vectors=0, loading=0, attention=0;
    uint64_t rows_checked=0, attention_words=0, link_bytes=0, weight_during_att=0, weight_during_link=0;
};
enum class Phase {projection, gather, vectors, loading, attention};
struct Bench {
    VerilatedContext ctx;
    std::array<std::unique_ptr<Rank>,nr> ranks;
    std::string root,control;
    bool continuous;
    bool stream_o=false, prefetch_values=false;
    std::array<float,nr> output_peak{};
    int first_attention=-1,last_attention=-1,first_o_mac=-1;
    int window,limit=0,layer=0,seg=0;
    Counters stats;
    std::vector<float> rot;
    Words silu;
    Bench(std::string path,bool prefetch,int depth,std::string negative):
        root(path),control(negative),continuous(prefetch),window(depth),
        rot(file<float>(root+"/rot",128)),silu(file<uint16_t>(root+"/silu",65536)) {
        ctx.threads(1);
        for(int i=0;i<nr;i++)ranks[i]=std::make_unique<Rank>(ctx,root,i);
    }
    void cycle(Phase phase, bool drive_kv=false) {
        bool mac=false, starved=false;
        for(int i=0;i<nr;i++){
            auto &r=*ranks[i]; auto &p=r.p; auto &a=r.a;
            p.clk=0;p.eval();
            auto before=r.bus.weight_bytes;
            r.bus.service(p,stats.clk,continuous ? beats : limit,layer,control=="bad-weight"&&i==0);
            auto delivered=r.bus.weight_bytes-before;
            if(phase==Phase::attention) stats.weight_during_att+=delivered;
            if(phase==Phase::gather) stats.weight_during_link+=delivered;
            if(phase==Phase::attention){
                a.clk=0;a.key_valid=a.value_valid=0;a.eval();
                if(drive_kv && !r.attention_done){
                    for(int id=0;id<4;id++){
                        bool key=id<2;int h=id%2;
                        bool ready=((key?a.key_ready:a.value_ready)>>h)&1;
#ifdef VALUE_PREFETCH_RTL
                        if(!key && prefetch_values) {
                            r.offer_value(h,stats.clk,layer,ready);
                            continue;
                        }
#endif
#ifdef TWO_POSITIONS
                        require(key,"wide values must pass through the RTL prefetch adapter");
                        int oldest=r.bus.consumed[id];
                        int count=oldest!=0 && oldest+1<context_len ? 2 : 1;
                        for(int offset=0;offset<2 && (ready || r.bus.issued[id]) &&
                                r.bus.issued[id]<context_len && r.bus.issued[id]-oldest<window;++offset)
                            r.bus.request_kv(id,stats.clk);
                        if(oldest==context_len || !r.bus.returned[id][oldest] ||
                                (count==2 && !r.bus.returned[id][oldest+1])) continue;
                        for(int offset=0;offset<count;++offset) {
                            int pos=kv_position(id,oldest+offset,context_len);
                            const auto &fixture=r.att_fixture[layer];
                            std::memcpy(&a.keys[128*h+64*offset],&fixture[1024+(id*context_len+pos)*128],256);
                        }
                        a.key_valid|=1u<<h;
#else
                        // Both key streams for this rank have retired. The V
                        // address sequence is known while softmax is still busy.
                        bool early=!key && prefetch_values && r.bus.consumed[0]==context_len &&
                            r.bus.consumed[1]==context_len;
                        if(!r.bus.offer(id,stats.clk,ready || early,window)) continue;
                        auto &v=r.att_fixture[layer];
                        const uint16_t *src=&v[1024+(id*context_len+kv_position(id,r.bus.consumed[id],context_len))*128];
                        auto &port=key?a.keys:a.values;
                        std::memcpy(&port[h*64],src,256);
                        if(key) a.key_valid|=1u<<h;else a.value_valid|=1u<<h;
#endif
                    }
                    a.eval();
                    if(a.memory_abort || (a.out_valid && a.out_error)) throw std::runtime_error("attention fault");
                    if(a.out_valid){
                        if(first_attention<0)first_attention=stats.clk;
                        last_attention=stats.clk;
                        for(auto n:r.bus.consumed)require(n==context_len,"KV coverage");
#ifdef TWO_POSITIONS
                        if(std::getenv("QWEN_PROFILE_KV")){
                            std::cerr<<layer<<','<<i<<','<<r.first_k<<','<<r.last_k<<','
                                     <<r.first_v<<','<<r.last_v<<','<<stats.clk;
                            for(int peak:r.peak_credits) std::cerr<<','<<peak;
                            std::cerr<<'\n';
                        }
#endif
                        r.att_output.resize(1024);
                        std::memcpy(r.att_output.data(),&a.results[0],2048);
                        auto &expected=r.stages[layer*4+1].gather;
                        require(std::equal(r.att_output.begin(),r.att_output.end(),expected.begin()+1024*i),"attention mismatch");
                        stats.attention_words+=1024;r.attention_done=true;r.local=r.att_output;
                    }
#ifdef VALUE_PREFETCH_RTL
#ifdef TWO_POSITIONS
                    r.check_window(window,layer,stats.clk);
#endif
                    if(prefetch_values) r.advance_values();
#endif
                    for(int id=0;id<4;id++){
                        int transfer=id<2 ? (a.key_valid&a.key_ready) : (a.value_valid&a.value_ready);
                        if(transfer&(1<<(id%2))) {
#ifdef TWO_POSITIONS
                            if(id<2) r.last_k=stats.clk;
                            int pos=r.bus.consumed[id];
                            r.bus.consumed[id]+=(id>=2 || pos!=0) && pos+1<context_len ? 2 : 1;
#else
                            ++r.bus.consumed[id];
#endif
                        }
                    }
                }
                Rank::tick(a);
            }
            p.eval(); mac|=p.consuming; starved|=p.starved;
            if(seg==1 && p.consuming && first_o_mac<0) first_o_mac=stats.clk;
            p.clk=1;p.eval();
            if(p.fault)throw std::runtime_error("projection authentication fault");
            if(p.row_valid){
                auto &s=r.stages.at(layer*4+seg);
                require(p.row_layer==layer && p.row_seg==seg && p.row_index==r.next_row,"row order");
                for(int lane=0;lane<128;lane++){
                    unsigned bit=40*lane,off=bit/32;
                    uint64_t raw=(uint64_t(p.row_sums[off])|(uint64_t(p.row_sums[off+1])<<32))>>(bit%32);
                    int64_t dot=int64_t(raw&0xffffffffffull);
                    if(dot&(1ll<<39)) dot-=1ll<<40;
                    size_t row=p.row_index*128+lane;
                    require(dot==s.dots[row],"projection dot mismatch");
                    r.scaled.push_back(bf((float(dot)*s.scales[row])*r.factor));
                }
                ++r.next_row;stats.rows_checked+=128;
            }
            if(p.seg_done){require(r.next_row==rows[seg],"projection completion");r.seg_done=true;}
        }
        stats.mac+=mac;stats.starved+=starved;++stats.clk;
        switch(phase){
            case Phase::projection:++stats.projection;break;
            case Phase::attention:++stats.attention;break;
            case Phase::gather:++stats.gather;break;
            case Phase::vectors:++stats.vectors;break;
            case Phase::loading:++stats.loading;break;
        }
        require(stats.clk<500000,"time limit");
    }
    void delay(Phase phase,int n){for(int i=0;i<n;i++)cycle(phase);}
    // Four fully connected modeled endpoints. Each sender transfers up to
    // 256 B/clock to one destination. Every beat arrives after 300 clocks.
    std::array<Words,nr> exchange() {
        int n=ranks[0]->local.size(), packets=n/128;
        require(n==1024 || n==3072,"collective shard width");
        std::array<Words,nr> joined;
        // One 64-word peak-reduction port per receiver. A flit becomes
        // eligible for this port on the clock after its delivery edge.
        std::array<std::deque<int>,nr> peak_queue;
        std::array<int,nr> scanned{};
        const bool scan=stream_o && seg==1;
        output_peak.fill(0);
        for(int r=0;r<nr;r++){
            joined[r].resize(n*nr);
            std::copy(ranks[r]->local.begin(),ranks[r]->local.end(),joined[r].begin()+r*n);
            if(scan)for(int j=0;j<n;j+=64)peak_queue[r].push_back(r*n+j);
        }
        struct Flit {int src,dst,index; std::array<uint16_t,128> data;};
        std::deque<std::pair<int,Flit>> link;
        for(int t=0;t<3*packets+300 || (scan && *std::min_element(scanned.begin(),scanned.end())<n*nr);t++){
            if(scan)for(int r=0;r<nr;r++)if(!peak_queue[r].empty()){
                int j=peak_queue[r].front();peak_queue[r].pop_front();
                for(int k=j;k<j+64;k++)
                    output_peak[r]=std::max(output_peak[r],std::abs(expand(joined[r][k])));
                scanned[r]+=64;
            }
            if(t<3*packets)for(int src=0;src<nr;src++){
                Flit f{src,(src+1+t/packets)%nr,(t%packets)*128,{}};
                std::copy_n(ranks[src]->local.begin()+f.index,128,f.data.begin());
                if(control=="bad-link" && layer==0 && seg==0 && t==0 && src==0)f.data[0]^=1;
                link.emplace_back(t+300,f);stats.link_bytes+=256;
            }
            cycle(t<3*packets+300 ? Phase::gather : Phase::vectors);
            while(!link.empty() && link.front().first==t){
                const auto &f=link.front().second;
                std::copy(f.data.begin(),f.data.end(),joined[f.dst].begin()+f.src*n+f.index);
                if(scan)for(int k=0;k<128;k+=64)peak_queue[f.dst].push_back(f.src*n+f.index+k);
                link.pop_front();
            }
        }
        require(link.empty(),"collective drain");
        for(auto &r:joined)require(r==ranks[0]->stages[layer*4+seg].gather,"collective payload mismatch");
        return joined;
    }
    void attention() {
        first_attention=last_attention=first_o_mac=-1;
        auto nq=file<uint16_t>(root+"/l"+std::to_string(layer)+"norm2",128);
        auto nk=file<uint16_t>(root+"/l"+std::to_string(layer)+"norm3",128);
        delay(Phase::vectors,200); // RoPE, Q/K norm and KV write allowance
        for(auto &r:ranks){
            auto &v=r->scaled;require(v.size()==1536,"QKV width");
            r->query=norm(Words(v.begin(),v.begin()+1024),nq);rotate(r->query,rot);
            auto k=norm(Words(v.begin()+1024,v.begin()+1280),nk);rotate(k,rot);
            auto &fixture=r->att_fixture[layer];
            require(std::equal(r->query.begin(),r->query.end(),fixture.begin()),"Q rotate");
            for(int h=0;h<2;h++)for(int kind=0;kind<2;kind++){
                auto src=kind ? v.begin()+1280+h*128 : k.begin()+h*128;
                auto dst=fixture.begin()+1024+((kind*2+h+1)*context_len-1)*128;
                require(std::equal(src,src+128,dst),"current KV");
                std::copy_n(src,128,dst);
            }
            r->bus.begin_attention();r->attention_done=false;
#ifdef VALUE_PREFETCH_RTL
            if(prefetch_values) r->start_values(window);
#endif
        }
        for(int h=0;h<2;h++)for(int i=0;i<64;i++){
            for(auto &r:ranks){
                auto &a=r->a; a.query_write=1;a.query_head=h;a.query_index=i;
                a.query_low=a.query_high=0;
                for(int pair=0;pair<4;pair++){
                    int b=(2*pair+h)*128+i;
                    a.query_low|=uint64_t(r->query[b])<<(16*pair);
                    a.query_high|=uint64_t(r->query[b+64])<<(16*pair);
                }
                require(a.query_ready,"query preload");
            }
            cycle(Phase::attention);
        }
        for(auto &r:ranks){r->a.query_write=0;r->a.start=1;require(r->a.start_ready,"attention start");}
        cycle(Phase::attention);
        for(auto &r:ranks) r->a.start=0;
        while(!std::all_of(ranks.begin(),ranks.end(),[](auto &r){return r->attention_done;}))
            cycle(Phase::attention,true);
    }
    void run(){
        for(auto &r:ranks)r->p.go=1;
        for(layer=0;layer<layers;layer++){
            auto start=stats;
            for(seg=0;seg<4;seg++){
                if(seg==1)attention();
                auto joined=exchange();
                Words weights;
                if(seg==0||seg==2) weights=file<uint16_t>(root+"/l"+std::to_string(layer)+"norm"+(seg==0?"0":"1"),4096);
                // Vector-service allowances. AV retirement has
                // already been clocked, so the O stage needs quantization only.
                constexpr int vec[]={192,128,192,288};
                bool streamed=stream_o && seg==1;
                if(!streamed)delay(Phase::vectors,vec[seg]);
                for(int id=0;id<nr;id++){
                    auto &r=*ranks[id];auto operand=joined[id];
                    if(seg==0||seg==2){
                        r.residual=(layer==0 && seg==0) ? operand : add(r.residual,operand);
                        operand=norm(r.residual,weights);
                    }
                    if(streamed){
                        r.factor=output_peak[id] ? output_peak[id]/32767.f : 1.f;
                        r.codes.resize(operand.size());
                    }else r.quantize(operand,r.stages[layer*4+seg]);
                    r.next_row=0;r.seg_done=false;r.scaled.clear();
                }
                limit=layer*layer_beats+seg_end[seg];
                for(int c=0;c<chunks[seg];c++){
                    for(int id=0;id<nr;id++){
                        auto &r=ranks[id];
                        if(streamed)for(int j=c*64;j<(c+1)*64;j++){
                            r->codes[j]=int16_t(std::nearbyint(std::clamp(expand(joined[id][j])/r->factor,-32767.f,32767.f)));
                            require(r->codes[j]==r->stages[layer*4+seg].act[j],"streamed O activation mismatch");
                        }
                        auto &p=r->p;p.act_we=1;p.act_loaded=c+1==chunks[seg];p.act_bank=seg%2;p.act_addr=c;
                        std::memcpy(&p.act_wdata[0],r->codes.data()+64*c,128);
                    }
                    cycle(Phase::loading);
                }
                for(auto &r:ranks)r->p.act_we=r->p.act_loaded=0;
                while(!std::all_of(ranks.begin(),ranks.end(),[](auto &r){return r->seg_done;}))
                    cycle(Phase::projection);
                if(seg==1)std::cout<<"handoff "<<layer<<" first_rank "<<first_attention<<" last_rank "<<last_attention
                    <<" first_o_mac "<<first_o_mac<<" gap "<<first_o_mac-last_attention<<std::endl;
                for(auto &r:ranks){
                    if(seg==1||seg==3)r->local=r->scaled;
                    if(seg==2){
                        auto &v=r->scaled;require(v.size()==6144,"gate/up width");
                        r->local.resize(3072);
                        for(int i=0;i<3072;i++)r->local[i]=bf(expand(silu[v[i]])*expand(v[i+3072]));
                    }
                }
            }
            // Observe the decoded layer result at the shard boundary for the
            // oracle check. This observation adds no simulated clock.
            Words down;
            for (const auto &r:ranks) down.insert(down.end(),r->local.begin(),r->local.end());
            auto result=add(ranks[0]->residual,down);
            for (auto &r:ranks) require(add(r->residual,down)==result,"rank residual mismatch");
            unsigned char digest[SHA256_DIGEST_LENGTH];
            SHA256(reinterpret_cast<const unsigned char*>(result.data()),result.size()*2,digest);
            std::string hex;
            for (auto b:digest) {
                constexpr char digits[]="0123456789abcdef";
                hex.push_back(digits[b>>4]); hex.push_back(digits[b&15]);
            }
            std::cout<<"residual "<<layer<<" "<<hex<<std::endl;
            std::cout<<"layer "<<layer<<" clocks "<<stats.clk-start.clk<<" projection "<<stats.projection-start.projection
                     <<" mac "<<stats.mac-start.mac<<" starved "<<stats.starved-start.starved
                     <<" attention "<<stats.attention-start.attention<<" gather "<<stats.gather-start.gather
                     <<" vectors "<<stats.vectors-start.vectors<<" load "<<stats.loading-start.loading
                     <<" weight_bytes_during_attention "<<stats.weight_during_att-start.weight_during_att
                     <<" weight_bytes_during_gather "<<stats.weight_during_link-start.weight_during_link<<std::endl;
        }
        uint64_t contention=0;
        for(auto &r:ranks){
            require(r->bus.kv_bytes==uint64_t(layers)*4*context_len*320,"KV wire bytes");
            const auto local=uint64_t(layers)*channels*r->bus.resident_beats*64;
            require(r->bus.local_bytes==local,"resident weight bytes");
            require(r->bus.weight_bytes==uint64_t(channels)*(beats+beats/256)*64-local,"weight wire bytes");
            contention+=r->bus.contested;
        }
        require(stats.rows_checked==uint64_t(12+8+48+8)*128*4*layers && stats.attention_words==4*1024*layers,"row coverage");
        const auto &bus=ranks[0]->bus;
        if (bus.resident_beats) {
            std::cout<<"per_die_bytes layers "<<layers<<" resident "<<bus.local_bytes
                     <<" hbm_weight_and_tag "<<bus.weight_bytes<<" hbm_kv "<<bus.kv_bytes<<std::endl;
        }
        std::cout<<"PASS clocks "<<stats.clk<<" checked_dots "<<stats.rows_checked<<" checked_attention_words "
                 <<stats.attention_words<<" collective_bytes "<<stats.link_bytes<<" contested_arbitrations "<<contention<<std::endl;
    }
};
int main(int argc,char **argv){
    try{
        require(argc==5 || (argc>=6 && argc<=8 && std::string(argv[5])=="stream-o"),"usage: bench FIXTURE continuous|gated WINDOW none|bad-weight|bad-link [stream-o [resident-beats-per-channel-per-layer [prefetch-v]]]");
        std::string policy=argv[2],control=argv[4];int window=std::stoi(argv[3]);
        bool supported=window==64 || window==256;
#ifdef TWO_POSITIONS
        supported=supported || window==384 || window==512;
        // The paired adapter stores two positions in each physical slot.
        // Reject oversized windows before issuing any traffic, even without RTL assertions.
        using Records=decltype(Vvalue_read_window___024root::value_read_window__DOT__records);
        constexpr auto capacity=Records{}.size()*Rank::value_width;
        require(window>0 && static_cast<size_t>(window)<=capacity,"window exceeds paired RTL storage");
#endif
        require((policy=="continuous"||policy=="gated") && supported &&
                (control=="none"||control=="bad-weight"||control=="bad-link"),"invalid configuration");
        Bench b(argv[1],policy=="continuous",window,control);b.stream_o=argc>=6;
        if (argc==8) {
            require(std::string(argv[7])=="prefetch-v","invalid value prefetch mode");
            b.prefetch_values=true;
        }
        if (argc>=7) {
            std::string arg=argv[6];
            size_t end=0;
            int count=std::stoi(arg,&end);
            require(end==arg.size() && count>=0 && count<=layer_beats,"invalid resident beat count");
            for(auto &r:b.ranks) r->bus.resident_beats=count;
        }
#ifdef TWO_POSITIONS
        require(b.prefetch_values,"paired rank requires prefetch-v");
#endif
        b.run();return 0;
    }catch(const std::exception &e){std::cerr<<"FAIL "<<e.what()<<std::endl;return 1;}
}
