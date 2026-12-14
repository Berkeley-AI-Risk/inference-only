#include "Vq533_hbm.h"
#include "q533_hbm.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <stdexcept>

using DUT = Vq533_hbm;
constexpr unsigned lanes=128, groups=903+75968, extent=groups*256;
using Model = q533::HBM<lanes>;
static void check(bool value, const char *reason) {
    if (!value) throw std::runtime_error(reason);
}
static void tick(DUT &d) {
    d.clk=0; d.eval(); d.clk=1; d.eval(); d.clk=0; d.eval();
}
static bool bit(const VlWide<4> &x,unsigned i) { return (x[i/32]>>(i%32))&1; }
static void set(VlWide<4> &x, unsigned i,bool v) {
    const uint32_t mask=uint32_t(1)<<(i%32);
    x[i/32]=(x[i/32]&~mask)|(v ? mask : 0);
}
static bool any(const VlWide<4> &x) { return x[0]|x[1]|x[2]|x[3]; }
static void reset(DUT &d) {
    d.clk=0; d.live=0; d.rst_n=0;
    d.kv_valid=d.kv_write=d.h_kv_rsp_valid=d.h_kv_rsp_err=d.h_kv_rsp_write=0;
    d.kv_rsp_ready=d.h_kv_ready=1;
    d.kv_addr=0;
    for (unsigned i=0;i<4;++i) {
        d.req_valid[i]=d.req_tag[i]=d.h_rsp_valid[i]=d.h_rsp_tag[i]=d.h_rsp_err[i]=0;
        d.h_req_ready[i]=UINT32_MAX;
    }
    tick(d);
    d.live=d.rst_n=1; d.eval();
    check(!d.fault && d.h_live && d.idle,"reset");
}
static uint32_t image_word(unsigned l, bool tag, uint32_t addr, unsigned i) {
    return uint32_t(0x95ad6781)*addr ^ (tag ? 0x60000000u : 0) ^ (l<<16) ^ i;
}
static void image(unsigned l, bool tag, uint32_t addr, uint32_t *dst) {
    for (unsigned i=0;i<16;++i) dst[i]=image_word(l,tag,addr,i);
}
static uint32_t kv_word(unsigned addr,unsigned i) { return (addr*1234567u) ^ (i*7919u); }
struct Request { bool tag; uint32_t addr; };
constexpr unsigned payload_start=65, payload_end=payload_start+8*257;
constexpr unsigned per_lane=payload_end+70;
static Request next_weight(unsigned n, unsigned l) {
    // Embedding pre-roll, consecutive weight groups across the residency
    // boundary, last 64-beat head page, then selected boundary probes.
    if (n==0) return {true,903+l};
    if (n<65) return {false,(903+l)*256+n-1};
    n-=65;
    if (n<8*257) return n%257==0 ? Request{true,n/257} :
            Request{false,n/257*256+n%257-1};
    n-=8*257;
    if (!n) return {true,902};
    if (n<=64) return {false,902*256+n-1};
    const Request probes[]={{false,35*5888+1307},{false,35*5888+1308},
                            {false,36*5888},{true,groups-1},{false,extent-1}};
    return probes[n-65];
}
static uint32_t kv_addr(unsigned i) {
    i%=2048;
    return (i%4)*4096 + i/4;
}
static void mixed(DUT &d) {
    reset(d);
    bool filled=false;
    auto immutable=[&](unsigned l, bool tag, uint32_t addr, uint32_t *dst) {
        check(!filled || tag || addr>=36*5888 || (addr%5888)>=1308,"resident reread from HBM");
        image(l,tag,addr,dst);
    };
    Model m(immutable);
    const uint64_t boot=m.preload();
    filled=true;
    check(m.startup.weight_bytes==uint64_t(1308)*36*lanes*64 && m.empty(),"boot fill count");
    Model alias(image);
    check(alias.preload(false)==boot && alias.startup.weight_bytes==m.startup.weight_bytes,
          "timing-only boot changed clocks or traffic");
    uint64_t clock=0, wstall=0, kstall=0, got=0, expected_local=0;
    std::array<unsigned,lanes> issued{}, output{};
    unsigned sent=0, received=0;
    constexpr unsigned jobs=4096;
    for (;clock<20000;++clock) {
        for (unsigned i=0;i<lanes;++i) {
            bool active=issued[i]<per_lane;
            set(d.req_valid,i,active);
            if (active) {
                auto r=next_weight(issued[i],i);
                set(d.req_tag,i,r.tag); d.req_addr[i]=r.addr;
            }
        }
        d.kv_valid=sent<jobs;
        d.kv_write=sent<jobs/2;
        d.kv_addr=kv_addr(sent);
        d.kv_rsp_ready=(clock%11!=5) && (clock%11!=7);
        for (unsigned i=0;i<80;++i) d.kv_wdata[i]=kv_word(d.kv_addr,i);
        m.drive(d,clock); d.eval();
        check(!d.fault && d.h_live,"false adapter alarm");
        for (unsigned i=0;i<lanes;++i) {
            if (bit(d.req_valid,i)) {
                if (bit(d.req_ready,i)) {
                    auto r=next_weight(issued[i]++,i);
                    const bool local=!r.tag && (r.addr<1308 || r.addr==35*5888+1307);
                    check(local==bit(d.h_req_local,i),"local region routing");
                    check(r.tag==bit(d.h_req_tag,i) && d.h_req_addr[i]==r.addr,"request identity");
                    expected_local+=local;
                } else ++wstall;
            }
            if (bit(d.rsp_valid,i)) {
                check(output[i]<issued[i],"unsolicited weight");
                auto r=next_weight(output[i]++,i);
                check(bit(d.rsp_tag,i)==r.tag,"weight type");
                for (unsigned j=0;j<16;++j)
                    check(d.rsp_data[16*i+j]==image_word(i,r.tag,r.addr,j),"weight ordering or content");
                ++got;
            }
        }
        if (d.kv_valid && d.kv_ready) ++sent;
        else if (d.kv_valid) ++kstall;
        if (d.kv_rsp_valid) {
            check(received<sent && d.h_kv_rsp_addr==kv_addr(received),"K/V reply sequence");
            for (unsigned j=0;j<80;++j)
                check(d.kv_rdata[j]==(received<jobs/2 ? 0 : kv_word(kv_addr(received),j)),
                      "K/V write ack or readback");
            if (d.kv_rsp_ready) ++received;
        }
        m.sample(d,clock);
        tick(d);
        if (got==per_lane*lanes && received==jobs) break;
    }
    auto &s=m.stats;
    check(clock<20000 && !d.fault && d.idle && m.empty(),"drain timeout");
    check(got==s.weight_reads && got*64==s.weight_bytes+s.local_bytes,"weight accounting");
    check(expected_local*64==s.local_bytes && s.local_bytes==uint64_t(1309)*lanes*64,"local count");
    check(s.kv_reads==jobs/2 && s.kv_writes==jobs/2 && s.record_replies==jobs &&
          s.kv_read_bytes==jobs/2*320 && s.kv_write_bytes==jobs/2*320,"record accounting");
    check(wstall && kstall && s.backpressure && s.contested && s.row_misses && s.refresh_stalls &&
          s.contested==s.w_wins+s.k_wins && !s.canceled && !s.missing,"timing cases not exercised");
    std::printf("PASS boot clocks=%llu payload_bytes=%llu row_misses=%llu\n",
        (unsigned long long)boot,(unsigned long long)m.startup.weight_bytes,
        (unsigned long long)m.startup.row_misses);
    std::printf("PASS mixed clocks=%llu lanes=%u weight_replies=%llu hbm_bytes=%llu local_bytes=%llu"
                " kv_write_bytes=%llu kv_read_bytes=%llu\n",
        (unsigned long long)(clock+1),lanes,(unsigned long long)got,
        (unsigned long long)s.weight_bytes,(unsigned long long)s.local_bytes,
        (unsigned long long)s.kv_write_bytes,(unsigned long long)s.kv_read_bytes);
    std::printf("PASS stalls weight=%llu kv=%llu kv_reply=%llu refresh=%llu"
                " contested=%llu weight_wins=%llu kv_wins=%llu row_misses=%llu\n",
        (unsigned long long)wstall,(unsigned long long)kstall,(unsigned long long)s.backpressure,
        (unsigned long long)s.refresh_stalls,(unsigned long long)s.contested,
        (unsigned long long)s.w_wins,(unsigned long long)s.k_wins,(unsigned long long)s.row_misses);
}

static void bad(DUT &d) {
    d.eval();
    check(!any(d.rsp_valid) && !any(d.h_req_valid) && !d.kv_rsp_valid && !d.h_kv_valid &&
          !any(d.req_ready) && !d.kv_ready,"same-edge fault escaped");
    tick(d);
    check(d.fault && !d.h_live && d.idle,"no latched alarm");
    d.live=0; tick(d); d.live=1; tick(d);
    check(d.fault && !d.h_live,"fault lost without reset");
}
static void faults(DUT &d) {
    reset(d); d.req_valid[0]=1; d.req_addr[0]=extent; bad(d);
    reset(d); d.req_valid[0]=1; d.req_tag[0]=1; d.req_addr[0]=groups; bad(d);
    reset(d); d.kv_valid=d.kv_write=1; d.kv_addr=36*4*4096; bad(d);
    reset(d); d.h_rsp_valid[0]=1; bad(d);
    reset(d); d.h_kv_rsp_valid=1; bad(d);
    for (int arm=0;arm<4;++arm) {
        reset(d);
        d.req_valid[0]=3; d.req_addr[0]=47; d.req_addr[1]=123; tick(d);
        d.req_valid[0]=0;
        d.h_rsp_valid[0]=3; d.h_rsp_addr[0]=47; d.h_rsp_addr[1]=123;
        if (arm==0) ++d.h_rsp_addr[0];
        if (arm==1) d.h_rsp_tag[0]=1;
        if (arm==2) d.h_rsp_err[0]=1;
        if (arm==3) { tick(d); check(!d.fault && d.idle,"retire before replay"); }
        bad(d);
    }
    for (int arm=0;arm<4;++arm) {
        reset(d);
        d.kv_valid=d.kv_write=1; d.kv_addr=36*4*4096-1; tick(d);
        d.kv_valid=0;
        d.h_kv_rsp_valid=d.h_kv_rsp_write=1; d.h_kv_rsp_addr=d.kv_addr;
        if (arm==0) --d.h_kv_rsp_addr;
        if (arm==1) d.h_kv_rsp_write=0;
        if (arm==2) d.h_kv_rsp_err=1;
        if (arm==3) { tick(d); check(!d.fault && d.idle,"retire before K/V replay"); }
        bad(d);
    }
    reset(d); d.kv_valid=1; d.kv_addr=9; tick(d);
    d.live=0; d.kv_valid=0; tick(d);
    d.live=1; d.h_kv_rsp_valid=1; d.h_kv_rsp_addr=9; bad(d);

    reset(d);
    Model m(image); d.kv_valid=1; d.kv_addr=42;
    for (unsigned clk=0;clk<500;++clk) {
        m.drive(d,clk); d.eval();
        m.sample(d,clk); tick(d); d.kv_valid=0;
        if (d.fault) break;
    }
    check(d.fault && m.stats.missing==1 && !d.kv_rsp_valid,"missing record not rejected");
    reset(d);
    Model cancel(image); d.kv_valid=d.kv_write=1; d.kv_addr=1234;
    for (unsigned clk=0;clk<256;++clk) {
        d.live=clk!=1;
        cancel.drive(d,clk); d.eval();
        cancel.sample(d,clk); tick(d); d.kv_valid=0;
        check(!d.fault && !d.kv_rsp_valid,"canceled write response");
    }
    check(cancel.empty() && cancel.records.empty() && cancel.stats.canceled==1,
          "canceled write committed");
    std::puts("PASS fault_cases=15 canceled_write=1");
}
int main() {
    auto d=std::make_unique<DUT>();
    mixed(*d);
    faults(*d);
    d->final();
}
