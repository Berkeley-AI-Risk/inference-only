// Finite, single-die memory controller model for q533_hbm.sv. C++17.
// Every transaction is initiated by the adapter. There is no model-side
// token schedule, output prediction, cryptography or direct activation port.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <functional>
#include <stdexcept>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

namespace q533 {
struct Timing {
    unsigned delay = 120;       // HBM request to service eligibility
    unsigned refresh = 117;
    unsigned period = 3900;
    unsigned miss = 18;
    unsigned half_bytes = 75;   // budget in half bytes per core clock
    unsigned drain = 32;        // maximum weight burst protecting an open row
};

struct MemoryStats {
    uint64_t weight_bytes = 0, local_bytes = 0, kv_read_bytes = 0, kv_write_bytes = 0;
    uint64_t contested = 0, row_misses = 0, refresh_stalls = 0, backpressure = 0;
    uint64_t weight_reads = 0, kv_reads = 0, kv_writes = 0, record_replies = 0;
    uint64_t peak_jobs = 0, consecutive = 0, peak_run = 0, dual_reads = 0;
    uint64_t w_wins = 0, k_wins = 0, missing = 0, canceled = 0;
};

template<unsigned N = 128, unsigned K = 2>
class HBM {
    static_assert(N == 128 && K == 2, "atomic K0/K1 or V0/V1 pair");
public:
    using Beat = std::array<uint32_t,16>;
    using Record = std::array<uint32_t,80>;
    using Reader = std::function<void(unsigned,bool,uint32_t,uint32_t*)>;
    // Callbacks supply 16 little-endian words of encrypted data or tags.
    explicit HBM(Reader source, Reader local_source = {}, Timing params = {})
        : image(std::move(source)), local(std::move(local_source)), t(params) {
        if (!image || !t.period || t.refresh >= t.period || !t.delay ||
            !t.half_bytes || t.half_bytes > 128 || !t.drain || t.drain > 32)
            throw std::invalid_argument("invalid HBM image or timing");
    }
    MemoryStats stats, startup;
    std::unordered_map<uint32_t,Record> records;
    uint64_t boot_clocks = 0;

    // Independent, one-time boot fill. Clock zero of the first decode may
    // start after boot_clocks. "false" aliases local storage to an immutable
    // callback but schedules exactly the same reads over the shared bus.
    uint64_t preload(bool materialize = true, unsigned layers = 36,
                     unsigned prefix = 1308, unsigned stride = 5888) {
        if (started || boot_clocks || !layers || layers > 36 || !stride || prefix > stride)
            throw std::logic_error("preload once before the first memory cycle");
        resident = prefix;
        layer_beats = stride;
        n_layers = layers;
        if (!prefix) return 0;
        if (materialize) for (auto &l : cache) l.resize(layers*prefix);
        const unsigned total = layers * prefix;
        std::array<unsigned,N> next{};
        while (stats.weight_bytes < uint64_t(total)*N*64) {
            for (unsigned i = 0; i < N; ++i) {
                auto &c = pc[i];
                service(i,boot_clocks,[&](const Weight &r) {
                    if (materialize)
                        image(i,false,r.addr,cache[i][index(r.addr)].data());
                });
                if (next[i] < total && c.weights.size() < depth) {
                    const unsigned j = next[i]++;
                    c.weights.push_back({j / prefix * stride + j % prefix,
                                         boot_clocks + t.delay,false,false});
                    ++stats.weight_reads;
                }
            }
            ++boot_clocks;
        }
        startup = stats;
        stats = {};
        reset_queues();
        return boot_clocks;
    }

    // Once per cycle, before low-phase evaluation. 'd' can be a Verilated
    // top or a rank view exposing only the h_* memory ports.
    template<class DUT> void drive(DUT &d, uint64_t clk) {
        if (driven) throw std::logic_error("sample the previous HBM cycle first");
        driven = started = true;
        drive_clk = clk;
        for (unsigned i = 0; i < N; ++i) {
            setbit(d.h_rsp_valid,i,false);
            setbit(d.h_rsp_tag,i,false);
            setbit(d.h_rsp_err,i,false);
            service(i,clk,[&](const Weight &r) {
                uint32_t *dst = &d.h_rsp_data[16*i];
                if (r.local && !cache[i].empty()) {
                    const auto &x = cache[i].at(index(r.addr));
                    std::copy(x.begin(),x.end(),dst);
                } else {
                    (r.local && local ? local : image)(i,r.tag,r.addr,dst);
                }
                setbit(d.h_rsp_valid,i,true);
                setbit(d.h_rsp_tag,i,r.tag);
                setword(d.h_rsp_addr,i,r.addr);
            });
            setbit(d.h_req_ready,i,pc[i].weights.size() < depth);
        }
        // 256 pair identities in the RTL. Each consumes two record slots.
        d.h_kv_ready = requests.size() + 2 <= 2*depth;
        d.h_kv_rsp_valid = d.h_kv_rsp_err = d.h_kv_rsp_write = 0;
        d.h_kv_rsp_addr = 0;
        if (requests.size() >= 2 && requests[0].done && requests[1].done) {
            const auto &r = requests.front();
            d.h_kv_rsp_valid = 1;
            d.h_kv_rsp_err = r.error || requests[1].error;
            d.h_kv_rsp_write = r.write;
            d.h_kv_rsp_addr = r.addr;
            std::copy(r.data.begin(),r.data.end(),&d.h_kv_rdata[0]);
            const auto &partner = requests[1];
            if (partner.addr!=(r.addr | 4096u) || partner.write!=r.write)
                throw std::logic_error("mispaired reply");
            std::copy(partner.data.begin(),partner.data.end(),&d.h_kv_rdata[80]);
        }
    }

    // Once after low-phase evaluation, immediately before the rising edge.
    template<class DUT> void sample(const DUT &d, uint64_t clk) {
        if (!driven || drive_clk != clk) throw std::logic_error("missing or mismatched HBM drive");
        driven = false;
        if (!d.h_live) {
            if (prev_live) reset_queues();
            prev_live = false;
            return;
        }
        prev_live = true;
        if (d.h_kv_rsp_valid && d.h_kv_rsp_ready) {
            if (requests.size()<2 || !requests[0].done || !requests[1].done)
                throw std::logic_error("K/V reply accounting");
            if (!requests.front().write) {
                ++stats.dual_reads;
                ++stats.consecutive;
                stats.peak_run = std::max(stats.peak_run,stats.consecutive);
            } else stats.consecutive = 0;
            requests.pop_front();
            requests.pop_front();
            head += 2;
            stats.record_replies += 2;
        } else {
            stats.consecutive = 0;
            if (d.h_kv_rsp_valid) ++stats.backpressure;
        }

        if (d.h_kv_valid && d.h_kv_ready) {
            if ((d.h_kv_addr & 4096u) || requests.size()+2>2*depth)
                throw std::logic_error("pair base or queue fence");
            // Independently charge all five beats of each record. Only
            // the issue and retirement handshake is shared.
            for (unsigned h=0; h<2; ++h) {
                Job r{};
                r.write = d.h_kv_write;
                r.addr = d.h_kv_addr | (h<<12);
                if (r.addr >= 36*4*4096) throw std::logic_error("K/V fence");
                r.ready = clk + t.delay;
                if (r.write) {
                    std::copy_n(&d.h_kv_wdata[80*h],80,r.data.begin());
                    ++stats.kv_writes;
                } else ++stats.kv_reads;
                const unsigned channel = (position(r) + stream(r)*(N/4)) % N;
                pc[channel].records.push_back(head + requests.size());
                requests.push_back(r);
            }
            stats.peak_jobs = std::max<uint64_t>(stats.peak_jobs,requests.size());
        } else if (d.h_kv_valid) ++stats.backpressure;

        for (unsigned i = 0; i < N; ++i) {
            if (!bit(d.h_req_valid,i)) continue;
            if (!bit(d.h_req_ready,i)) { ++stats.backpressure; continue; }
            const uint32_t addr = word(d.h_req_addr,i);
            const bool tag = bit(d.h_req_tag,i), is_local = bit(d.h_req_local,i);
            if (is_local && (tag || addr/layer_beats >= n_layers || addr%layer_beats >= resident))
                throw std::logic_error("nonresident read issued to local store");
            pc[i].weights.push_back({addr,clk + (is_local ? 1 : t.delay),tag,is_local});
            ++stats.weight_reads;
        }
    }

    bool empty() const {
        if (!requests.empty()) return false;
        for (const auto &c : pc) if (!c.weights.empty() || !c.records.empty()) return false;
        return true;
    }

private:
    static constexpr unsigned depth = 256;
    struct Weight { uint32_t addr; uint64_t ready; bool tag, local; };
    struct Job {
        uint32_t addr;
        uint64_t ready;
        bool write, done, error;
        Record data;
    };
    struct Channel {
        std::deque<Weight> weights;
        std::deque<uint64_t> records;
        std::array<uint64_t,16> row;
        unsigned credit = 128, remaining = 0, burst = 0;
        bool kv = false, prefer_kv = true;
        uint64_t service_at = 0;
        Channel() { row.fill(UINT64_MAX); }
    };
    Reader image, local;
    Timing t;
    std::array<Channel,N> pc;
    std::deque<Job> requests;
    std::array<std::vector<Beat>,N> cache;
    uint64_t head = 0, drive_clk = 0;
    unsigned resident = 1308, layer_beats = 5888, n_layers = 36;
    bool started = false, driven = false, prev_live = false;
    unsigned index(uint32_t addr) const {
        return addr/layer_beats*resident + addr%layer_beats;
    }
    void reset_queues() {
        stats.canceled += requests.size();
        requests.clear();
        for (auto &c : pc) {
            stats.canceled += c.weights.size();
            c = Channel();
        }
        head = 0;
    }
    static unsigned stream(const Job &r) { return (r.addr >> 12) & 3; }
    static unsigned position(const Job &r) { return r.addr & 4095; }
    static unsigned bank_k(const Job &r) {
        return (position(r)/N/6 % 16) ^ ((stream(r)&1)<<3);
    }
    static uint64_t row_k(const Job &r) {
        // A separate row range per (layer, stream), disjoint from weights.
        return (uint64_t(1)<<32) + (r.addr >> 12)*1024 + position(r)/N/96;
    }
    static uint64_t physical(const Weight &w) {
        // One 64-byte tag beat before each group of four 4 KiB pages.
        return w.tag ? uint64_t(w.addr)*257 :
               uint64_t(w.addr/256)*257 + 1 + w.addr%256;
    }
    // Non-preemptive service. Counters charge actual 64-byte transfers.
    template<class Send> void service(unsigned i, uint64_t clk, Send send) {
        auto &c = pc[i];
        bool sent = false;
        if (!c.weights.empty()) {
            const auto &w = c.weights.front();
            if (w.local && w.ready <= clk && clk%3 != 2) {
                send(w);
                c.weights.pop_front();
                stats.local_bytes += 64;
                sent = true;
            }
        }
        if ((clk + 31*i)%t.period < t.refresh) {
            if (!c.weights.empty() || !c.records.empty()) ++stats.refresh_stalls;
            return;
        }
        if (!c.remaining) {
            const bool w = !sent && !c.weights.empty() && !c.weights.front().local &&
                           c.weights.front().ready <= clk;
            const bool k = !c.records.empty() && requests.at(c.records.front()-head).ready <= clk;
            if (!w && !k) {
                c.credit = std::min(128u,c.credit+t.half_bytes);
                return;
            }
            uint64_t row = 0;
            unsigned bank = 0;
            if (w) {
                const uint64_t p = physical(c.weights.front());
                bank = (p/32)%16;
                row = p/512;
            }
            bool protect = false;
            if (w && k) {
                const auto &r = requests.at(c.records.front()-head);
                protect = bank == bank_k(r) && row == c.row[bank];
                ++stats.contested;
            }
            c.kv = k && (!w || c.prefer_kv || c.burst >= (protect ? t.drain : 1));
            if (w && k) c.kv ? ++stats.k_wins : ++stats.w_wins;
            if (c.kv) {
                const auto &r = requests.at(c.records.front()-head);
                bank = bank_k(r);
                row = row_k(r);
                c.burst = 0;
                c.remaining = 5;
            } else {
                c.burst = std::min(32u,c.burst+1);
                c.remaining = 1;
            }
            c.prefer_kv = false;
            const bool miss = row != c.row[bank];
            stats.row_misses += miss;
            c.service_at = clk + (miss ? t.miss : 0);
            c.row[bank] = row;
        }
        if (clk < c.service_at) return;
        c.credit += t.half_bytes;
        if (c.credit < 128) return;
        c.credit -= 128;
        --c.remaining;
        if (c.kv) {
            auto &r = requests.at(c.records.front()-head);
            if (r.write) stats.kv_write_bytes += 64;
            else stats.kv_read_bytes += 64;
            if (!c.remaining) {
                if (r.write) {
                    records[r.addr] = r.data;
                    r.data.fill(0);
                } else {
                    auto it = records.find(r.addr);
                    if (it == records.end()) { r.error = true; ++stats.missing; }
                    else r.data = it->second;
                }
                r.done = true;
                c.records.pop_front();
            }
        } else {
            send(c.weights.front());
            c.weights.pop_front();
            stats.weight_bytes += 64;
        }
    }

    // Verilator emits scalars up to 64 bits and VlWide words above that.
    template<class X> static bool bit(const X &x, unsigned i) {
        if constexpr (std::is_integral_v<X>) return (x >> i)&1;
        else return (x[i/32] >> (i%32))&1;
    }
    template<class X> static void setbit(X &x, unsigned i, bool value) {
        if constexpr (std::is_integral_v<X>) {
            X mask = X(1) << i;
            x = (x & ~mask) | (value ? mask : 0);
        } else setbit(x[i/32],i%32,value);
    }
    template<class X> static uint32_t word(const X &x, unsigned i) {
        if constexpr (std::is_integral_v<X>) return uint64_t(x) >> (i*32);
        else return x[i];
    }
    template<class X> static void setword(X &x, unsigned i, uint32_t v) {
        if constexpr (std::is_integral_v<X>) {
            uint64_t mask = uint64_t(UINT32_MAX) << (i*32);
            x = (uint64_t(x) & ~mask) | (uint64_t(v) << (i*32));
        } else x[i] = v;
    }
};
} // namespace q533
