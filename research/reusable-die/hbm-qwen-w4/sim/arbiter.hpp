#pragma once
#include <cstdlib>
#include <cstdio>

// State per pseudo-channel. The in-flight transfer is never preempted.
struct Arbiter {
    int issued = 0;
    int bypass = 0;
    int max_burst = 0, max_bypass = 0;
    uint64_t w_wins = 0, k_wins = 0, reordered = 0, misses = 0;
};

struct Policy {
    int burst = 1;     // weight beats allowed after a K/V grant
    int look = 0;      // limited row-hit bypass across K/V streams
    int drain = 0;     // higher limit while protecting a shared open weight row

    static Policy parse(std::string text) {
        Policy p;
        int used=0;
        require(std::sscanf(text.c_str(), "%d-%d-%d%n", &p.burst,&p.look,&p.drain,&used)==3 &&
                used==int(text.size()) && p.burst>=1 && p.burst<=32 && p.look>=0 && p.look<=4 &&
                p.drain>=0 && p.drain<=32, "invalid HBM arbitration parameters");
        return p;
    }
    static Policy environment() {
        const char *value = std::getenv("QWEN_ARBITER");
        return value ? parse(value) : Policy{};
    }

    static int bank_k(const KVReq &r) {
        return kv_position(r.stream,r.pos,context_len)/channels/6%16;
    }
    static int row_k(const KVReq &r,int layer) {
        return 1000000+layer*10000+r.stream*1000+
               kv_position(r.stream,r.pos,context_len)/channels/96;
    }

    // At most one pending request from each stream may compete. Give an
    // older miss priority once it has allowed 'look' younger row hits.
    template<class Channel>
    bool grant(Channel &c, bool k, bool w, int clk, int layer) const {
        auto &a=c.arb;
        bool swap=false;
        if (k && look && a.bypass<look && c.kv.size()>1) {
            const auto &first=c.kv[0], &other=c.kv[1];
            swap=other.ready<=clk && other.stream!=first.stream &&
                 c.row[bank_k(first)]!=row_k(first,layer) &&
                 c.row[bank_k(other)]==row_k(other,layer);
        }
        int limit=burst;
        if (k && w && drain>burst && !swap) {
            const auto &r=c.weights.front();
            int physical=r.tag ? r.addr*257 : (r.addr/256)*257+1+r.addr%256;
            int bank=(physical/32)%16;
            if (bank==bank_k(c.kv.front()) && c.row[bank]==physical/512)
                limit=drain;
        }
        // The first tie goes to K/V. A weight-only interval
        // counts toward the limit, and an uncontested grant never waits.
        bool kv=k && (!w || c.prefer_kv || a.issued>=limit);
        if (k && w) {
            if(kv) ++a.k_wins;
            else {
                ++a.w_wins;
                a.max_burst=std::max(a.max_burst,a.issued+1);
            }
        }
        if (kv) {
            if (swap) {
                std::swap(c.kv[0],c.kv[1]);
                ++a.reordered;
                a.max_bypass=std::max(a.max_bypass,++a.bypass);
            } else a.bypass=0;
            a.issued=0;
        } else a.issued=std::min(32,a.issued+1);
        c.prefer_kv=false;
        return kv;
    }
};
