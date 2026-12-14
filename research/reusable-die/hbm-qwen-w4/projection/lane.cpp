// One vocabulary projection per job and rank.
// See ../head.py for the little-endian job format and W8 layout.
#include "Vhbm_die_stream.h"
#include "verilated.h"
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <stdexcept>
#include <vector>

static constexpr unsigned lanes = QWEN_LANES;
using Beat = std::array<uint32_t, 16>;
using Chunk = std::array<uint32_t, 32>;

static void read_exact(void* out, size_t n) {
    if (std::fread(out, 1, n, stdin) != n) throw std::runtime_error("truncated projection job");
}

template<class Port>
static void identity(Port& port) {
    std::array<uint8_t, 32> bytes;
    read_exact(bytes.data(), bytes.size());
    for (unsigned i = 0; i < 8; i++) {
        uint32_t word = 0;
        for (unsigned k = 0; k < 4; k++) word = (word << 8) | bytes[4*i+k];
        port[7-i] = word;
    }
}

static void tick(Vhbm_die_stream& die) {
    die.clk = 0; die.eval(); die.clk = 1; die.eval();
}

static void config(Vhbm_die_stream& die, unsigned field, unsigned value) {
    die.cfg_we = 1; die.cfg_seg = 0; die.cfg_field = field; die.cfg_data = value;
    tick(die); die.cfg_we = 0;
}

template<class T> static bool bit(const T& port, unsigned i) { return (port >> i) & 1; }
template<size_t W> static bool bit(const VlWide<W>& port, unsigned i) {
    return (port[i/32] >> (i%32)) & 1;
}
template<class T> static void set_bit(T& port, unsigned, bool b) { port = b; }
template<size_t W> static void set_bit(VlWide<W>& port, unsigned i, bool b) {
    uint32_t mask = 1u << (i%32);
    port[i/32] = (port[i/32] & ~mask) | (b ? mask : 0);
}
static unsigned address(const uint32_t& port, unsigned) { return port; }
template<size_t W> static unsigned address(const VlWide<W>& port, unsigned i) { return port[i]; }

struct Request { bool tag; unsigned addr; unsigned ready; };
struct Channel {
    std::vector<Beat> data, tags;
    std::deque<Request> pending;
};

static void projection(Vhbm_die_stream& die, unsigned chunks) {
    unsigned rows;
    read_exact(&rows, sizeof(rows));
    if ((chunks != 64 && chunks != 192) || rows == 0 || rows > 4096)
        throw std::runtime_error("unrecognized matrix geometry");
    unsigned beats = chunks*rows;
    identity(die.key); identity(die.model_id); identity(die.layout_id);
    std::vector<Chunk> activations(chunks);
    read_exact(activations.data(), chunks*sizeof(Chunk));
    std::vector<Channel> channels(lanes);
    for (auto& ch : channels) {
        ch.data.resize(beats);
        ch.tags.resize((beats+255)/256);
        read_exact(ch.data.data(), ch.data.size()*sizeof(Beat));
        read_exact(ch.tags.data(), ch.tags.size()*sizeof(Beat));
    }
    die.go = 0; die.cfg_we = 0; die.act_we = 0; die.act_loaded = 0; die.rst_n = 0;
    for (unsigned l = 0; l < lanes; l++) {
        set_bit(die.rsp_valid,l,false); set_bit(die.rsp_tag,l,false);
    }
    for (unsigned i = 0; i < 4; i++) tick(die);
    die.rst_n = 1;
    config(die, 0, rows); config(die, 1, chunks); config(die, 2, 0);
    config(die, 3, 1); config(die, 4, 1); config(die, 5, beats);
    config(die, 6, 1); config(die, 7, 1);
    for (unsigned i = 0; i < chunks; i++) {
        die.act_we = 1; die.act_bank = 0; die.act_addr = i;
        std::memcpy(die.act_wdata.data(), activations[i].data(), sizeof(Chunk));
        die.act_loaded = (i+1 == chunks); tick(die);
    }
    die.act_we = 0; die.act_loaded = 0; die.go = 1;
    uint64_t clocks = 0, consume = 0, wait = 0;
    std::vector<int64_t> sums;
    while (!die.fault && !die.run_done && clocks < 16*beats+2048) {
        die.clk = 0; die.eval();
        for (unsigned l = 0; l < lanes; l++) {
            auto& ch = channels[l];
            if (bit(die.req_valid,l))
                ch.pending.push_back({bit(die.req_tag,l), address(die.req_addr,l), unsigned(clocks+120)});
            // Deterministic memory model: 37.5 B/clock, 120-clock read latency,
            // and a 117-clock refresh every 3900 clocks, phased across lanes.
            bool service = (clocks*75+13*l)%128 < 75 && (clocks+31*l)%3900 >= 117;
            bool valid = service && !ch.pending.empty() && ch.pending.front().ready <= clocks;
            set_bit(die.rsp_valid,l,valid);
            if (valid) {
                auto req = ch.pending.front(); ch.pending.pop_front();
                set_bit(die.rsp_tag,l,req.tag);
                const auto& beat = (req.tag ? ch.tags : ch.data).at(req.addr);
                std::memcpy(&die.rsp_data[16*l], beat.data(), sizeof(Beat));
            }
        }
        die.eval(); consume += die.consuming; wait += die.starved;
        die.clk = 1; die.eval(); clocks++;
        if (die.row_valid) {
            if (die.row_index != sums.size()/lanes) throw std::runtime_error("row order");
            for (unsigned l = 0; l < lanes; l++) {
                int64_t n = 0;
                for (unsigned i=0; i<40; i++) n |= int64_t(bit(die.row_sums,40*l+i)) << i;
                sums.push_back(n - ((n >> 39) ? (int64_t(1)<<40) : 0));
            }
        }
    }
    if (!die.fault) {
        if (!die.run_done || sums.size() != rows*lanes || consume != beats)
            throw std::runtime_error("incomplete projection");
        for (const auto& ch : channels)
            if (!ch.pending.empty()) throw std::runtime_error("undrained read");
    }
    std::array<int64_t, 5> header{int64_t(die.fault),int64_t(sums.size()),int64_t(clocks),
                                 int64_t(consume),int64_t(wait)};
    if (std::fwrite(header.data(), sizeof(header), 1, stdout) != 1 ||
        std::fwrite(sums.data(), sizeof(int64_t), sums.size(), stdout) != sums.size() ||
        std::fflush(stdout) != 0) throw std::runtime_error("result stream");
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    Vhbm_die_stream die;
    if (std::fwrite(&lanes, sizeof(lanes), 1, stdout) != 1 || std::fflush(stdout)) return 1;
    unsigned chunks;
    while (true) {
        auto count = std::fread(&chunks, 1, sizeof(chunks), stdin);
        if (count == 0 && std::feof(stdin)) break;
        if (count != sizeof(chunks)) throw std::runtime_error("truncated job header");
        projection(die, chunks);
    }
    die.final();
}
