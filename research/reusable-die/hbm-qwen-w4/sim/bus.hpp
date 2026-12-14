// A rank has one shared set of 128 pseudo-channels. Both clients spend the same
// 37.5-byte/clock budget. A returned K/V record occupies five 64-byte beats.
#pragma once
#include "../wide/kv_position.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <deque>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

inline void require(bool ok, const std::string &why) { if (!ok) throw std::runtime_error(why); }
constexpr int channels=128, context_len=4096, layers=4;
constexpr int rows[]={12,8,48,8}, chunks[]={64,64,64,192};
constexpr int layer_beats=12*64+8*64+48*64+8*192;
constexpr int beats=layer_beats*layers;
constexpr int seg_end[]={768,1280,4352,5888};
static_assert(layer_beats == 5888);

template<class T> std::vector<T> file(const std::string &path, size_t count) {
    std::ifstream f(path,std::ios::binary);
    std::vector<T> data(count);
    require(bool(f.read(reinterpret_cast<char*>(data.data()),count*sizeof(T))) && f.peek()==EOF,
            "fixture size/read: "+path);
    return data;
}
using Beat=std::array<uint32_t,16>;
struct WeightReq { int addr, ready; bool tag; };
struct KVReq { int stream, pos, ready; };
struct PC {
    std::deque<WeightReq> weights;
    std::deque<KVReq> kv;
    std::array<int,16> row;
    int credit=128, remaining=0, service_at=0;
    bool use_kv=false, prefer_kv=true;
    PC(){ row.fill(-1); }
};
struct Bus {
    std::array<PC,channels> pc;
    std::array<std::array<bool,context_len>,4> returned{};
    std::array<int,4> issued{}, consumed{};
    int resident_beats=0;  // Prefix of ciphertext data beats per channel per layer.
    uint64_t weight_bytes=0, local_bytes=0, kv_bytes=0, contested=0;
    std::array<std::vector<Beat>,channels> data,tags;
    std::array<std::array<uint8_t,32>,3> identity{};
    explicit Bus(const std::string &path) {
        std::ifstream f(path,std::ios::binary);
        f.read(reinterpret_cast<char*>(identity.data()),96);
        for (int i=0;i<channels;i++) {
            data[i].resize(beats); tags[i].resize(beats/256);
            for (auto *v : {&data[i], &tags[i]})
                f.read(reinterpret_cast<char*>(v->data()), v->size()*sizeof(Beat));
        }
        require(f.good() && f.peek()==EOF,"ciphertext fixture size");
    }
    void begin_attention() {
        for (auto &c:pc) require(c.kv.empty(),"leftover KV requests");
        for (auto &s:returned) s.fill(false);
        issued.fill(0); consumed.fill(0);
    }
    void request_kv(int stream, int clk) {
        int sequence=issued[stream]++;
        pc[(kv_position(stream,sequence,context_len)+32*stream)%channels].kv.push_back({stream,sequence,clk+120});
    }
    bool offer(int stream, int clk, bool demand, int window) {
        int &i=issued[stream];
        if ((demand || i) && i<context_len && i-consumed[stream]<window) {
            request_kv(stream,clk);
        }
        return consumed[stream]<context_len && returned[stream][consumed[stream]];
    }
    bool resident(const WeightReq &r) const {
        return !r.tag && r.addr % layer_beats < resident_beats;
    }
    template<class Die> void respond(Die &d, int i, const WeightReq &r, bool corrupt) {
        const uint32_t mask=1u<<(i%32);
        const auto &b=(r.tag ? tags[i] : data[i]).at(r.addr);
        std::memcpy(&d.rsp_data[16*i],b.data(),64);
        if (corrupt && !r.tag && i==0 && r.addr==0) d.rsp_data[0]^=1;
        if (r.tag) d.rsp_tag[i/32]|=mask; else d.rsp_tag[i/32]&=~mask;
        d.rsp_valid[i/32]|=mask;
    }
    template<class Die> void service(Die &d, int clk, int limit, int layer, bool corrupt) {
        for (int i=0;i<channels;i++) {
            auto &c=pc[i]; const uint32_t mask=1u<<(i%32);
            d.rsp_valid[i/32]&=~mask;
            if (d.req_valid[i/32]&mask) {
                WeightReq request{int(d.req_addr[i]),clk+120,bool(d.req_tag[i/32]&mask)};
                if (resident(request)) request.ready=clk+1;
                c.weights.push_back(request);
            }
            // Merge in request order onto the original one-beat return port.
            // A local beat can retire while HBM independently serves K/V.
            bool local_return=false;
            if (!c.weights.empty() && resident(c.weights.front())) {
                const auto r=c.weights.front();
                // Leave one return slot in three idle on the local source so
                // page setup/drain in the unchanged GCM lane can keep up.
                if (clk%3!=2 && r.ready<=clk && r.addr<limit) {
                    respond(d,i,r,corrupt);
                    c.weights.pop_front();
                    local_bytes+=64;
                    local_return=true;
                }
            }
            if ((clk+31*i)%3900<117) continue;
            if (!c.remaining) {
                const bool w=!local_return && !c.weights.empty() && !resident(c.weights.front()) && c.weights.front().ready<=clk &&
                    (c.weights.front().tag ? c.weights.front().addr*256 : c.weights.front().addr)<limit;
                const bool k=!c.kv.empty() && c.kv.front().ready<=clk;
                if (!k && !w) { c.credit=std::min(128,c.credit+75); continue; }
                contested+=k&&w;
                c.use_kv=k && (!w || c.prefer_kv);
                c.prefer_kv=!c.use_kv;
                int row,bank;
                if (c.use_kv) {
                    const auto &r=c.kv.front();
                    int local=kv_position(r.stream,r.pos,context_len)/128;
                    bank=(local/6)%16;
                    row=1000000+layer*10000+r.stream*1000+local/96;
                    c.remaining=5;
                } else {
                    const auto &r=c.weights.front();
                    int physical=r.tag ? r.addr*257 : (r.addr/256)*257+1+r.addr%256;
                    bank=(physical/32)%16; row=physical/(32*16);
                    c.remaining=1;
                }
                c.service_at=clk+(c.row[bank]==row ? 0 : 18);
                c.row[bank]=row;
            }
            if (clk<c.service_at) continue;
            c.credit+=75;
            if (c.credit<128) continue;
            c.credit-=128; --c.remaining;
            if (c.use_kv) {
                kv_bytes+=64;
                if (!c.remaining) {
                    const auto r=c.kv.front(); c.kv.pop_front();
                    returned[r.stream][r.pos]=true;
                }
            } else {
                const auto r=c.weights.front(); c.weights.pop_front();
                respond(d,i,r,corrupt);
                weight_bytes+=64;
            }
        }
    }
};
