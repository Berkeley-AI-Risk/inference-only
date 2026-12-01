// Host relay: the per-target-edge algorithm of PLAN.md over the two wrappers' registers,
// exposed to the stimulus bench (host/gen_bench.py) as DPI functions.
//
//   host_sync(pins_in) -> pins_out, probe   write changed IN words, settle, read OUT (+PROBE)
//   host_edge(pins_in)                      write changed IN words, settle, CTRL.step both,
//                                           wait for STATUS.busy = 0 on both
//   host_report()                           final consistency checks and statistics
//
// Settle: repeat { read PEER_OUT of every side whose inputs changed since its last read;
// write every differing word to the other side's PEER_IN } until no word was written.
// More than MAX_ROUNDS writing rounds is a fail-closed error (exit 3, nothing stepped).
// A side's OUT/PEER_OUT/PROBE are read again only after a write to that side or a step:
// the halves are deterministic, so their combinational views cannot change otherwise.
#include "regs.h"
#include "pinmap.h"
#include <svdpi.h>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>

uint64_t sim_host_cycles();
int sim_target_ratio();

namespace {
constexpr int MAX_ROUNDS = 16;
constexpr int words(int bits) { return (bits + 31) / 32; }

[[noreturn]] void fail(const char* message) {
    std::fprintf(stderr, "HOST FAIL: %s\n", message);
    std::fflush(stdout);
    std::exit(3);
}

bool bit(const svBitVecVal* v, int i) { return (v[i >> 5] >> (i & 31)) & 1; }

// Register access with counters.
struct Side {
    std::unique_ptr<SideRegs> regs;
    const uint16_t *in_flat, *out_flat;
    int in_bits, out_bits, peer_in_bits, peer_out_bits, probe_bits;
    std::vector<uint32_t> in, peer_in, peer_out, out, probe;  // shadows of the hardware
    bool stale_peer = true, stale_out = true;                 // inputs changed since last read
    uint64_t reads = 0, writes = 0;
    uint32_t rd(uint32_t a) { ++reads; return regs->read32(a); }
    void wr(uint32_t a, uint32_t v) { ++writes; regs->write32(a, v); }
    void touched() { stale_peer = stale_out = true; }
};

struct Link {
    Side side[2];
    uint64_t edges = 0, settles = 0, rounds_total = 0, syncs = 0;
    int max_rounds = 0;
    std::vector<uint64_t> rounds_histogram = std::vector<uint64_t>(MAX_ROUNDS + 1, 0);
    // Per target edge: accesses since the previous edge completed, up to this one.
    uint64_t mark_r = 0, mark_w = 0, max_r = 0, max_w = 0, max_rw = 0;
    bool clock_level = false;

    Link() {
        const char* names = "AB";
        const int in_b[2] = {A_IN, B_IN}, out_b[2] = {A_OUT, B_OUT}, pi[2] = {A_PEER_IN, B_PEER_IN},
                  po[2] = {A_PEER_OUT, B_PEER_OUT}, pr[2] = {A_PROBE, B_PROBE};
        const uint16_t* inf[2] = {A_IN_FLAT, B_IN_FLAT};
        const uint16_t* outf[2] = {A_OUT_FLAT, B_OUT_FLAT};
        if (A_PEER_OUT != B_PEER_IN || B_PEER_OUT != A_PEER_IN) fail("peer widths disagree");
        for (int s = 0; s < 2; ++s) {
            Side& x = side[s];
            x.regs = open_side(s);
            x.in_flat = inf[s]; x.out_flat = outf[s];
            x.in_bits = in_b[s]; x.out_bits = out_b[s]; x.peer_in_bits = pi[s];
            x.peer_out_bits = po[s]; x.probe_bits = pr[s];
            uint32_t id = x.rd(reg::ID), info = x.rd(reg::INFO);
            if (id != reg::ID_VALUE || (info & 0xff) != uint32_t(names[s]))
                fail("wrong ID or side letter (is slot 0 side A and slot 1 side B?)");
            if (x.rd(reg::IN_BITS) != uint32_t(x.in_bits) || x.rd(reg::OUT_BITS) != uint32_t(x.out_bits) ||
                x.rd(reg::PEER_IN_BITS) != uint32_t(x.peer_in_bits) ||
                x.rd(reg::PEER_OUT_BITS) != uint32_t(x.peer_out_bits) ||
                x.rd(reg::PROBE_BITS) != uint32_t(x.probe_bits))
                fail("register widths differ from the pin map (different cut or build)");
            if (x.rd(reg::STATUS) & 1) fail("step in progress at start");
            x.in.assign(words(x.in_bits), 0);
            x.peer_in.assign(words(x.peer_in_bits), 0);
            x.peer_out.assign(words(x.peer_out_bits), 0);
            x.out.assign(words(x.out_bits), 0);
            x.probe.assign(words(x.probe_bits), 0);
            // Configuration and reset leave IN and PEER_IN at 0; confirm instead of assuming.
            for (size_t i = 0; i < x.in.size(); ++i) if (x.rd(reg::IN + 4 * i)) fail("IN not reset");
            for (size_t i = 0; i < x.peer_in.size(); ++i) if (x.rd(reg::PEER_IN + 4 * i)) fail("PEER_IN not reset");
            cycle_at_start[s] = read_cycle(x);
        }
        std::printf("HOST backend=%s cut=%s A: in=%d out=%d peer_in=%d peer_out=%d  B: in=%d out=%d peer_in=%d peer_out=%d probe=%d\n",
                    backend_name(), CUT_SHA256, A_IN, A_OUT, A_PEER_IN, A_PEER_OUT, B_IN, B_OUT, B_PEER_IN, B_PEER_OUT, B_PROBE);
        mark_r = side[0].reads + side[1].reads;
        mark_w = side[0].writes + side[1].writes;
    }
    uint64_t cycle_at_start[2] = {0, 0};

    static uint64_t read_cycle(Side& x) {
        uint32_t lo = x.rd(reg::CYCLE_LO), hi = x.rd(reg::CYCLE_HI);
        return uint64_t(hi) << 32 | lo;
    }

    void write_inputs(const svBitVecVal* pins) {
        for (Side& x : side) {
            for (int w = 0; w < int(x.in.size()); ++w) {
                uint32_t v = 0;
                for (int b = 0; b < 32 && 32 * w + b < x.in_bits; ++b)
                    v |= uint32_t(bit(pins, x.in_flat[32 * w + b])) << b;
                if (v != x.in[w]) { x.wr(reg::IN + 4 * w, v); x.in[w] = v; x.touched(); }
            }
        }
    }

    void settle() {
        ++settles;
        int rounds = 0;
        for (;;) {
            for (Side& x : side) {
                if (!x.stale_peer) continue;
                for (size_t i = 0; i < x.peer_out.size(); ++i) x.peer_out[i] = x.rd(reg::PEER_OUT + 4 * i);
                x.stale_peer = false;
            }
            bool wrote = false;
            for (int s = 0; s < 2; ++s) {
                Side &from = side[s], &to = side[1 - s];
                for (size_t i = 0; i < from.peer_out.size(); ++i) {
                    if (from.peer_out[i] == to.peer_in[i]) continue;
                    if (!wrote && rounds == MAX_ROUNDS) fail("peer vectors did not settle within 16 rounds");
                    to.wr(reg::PEER_IN + 4 * i, from.peer_out[i]);
                    to.peer_in[i] = from.peer_out[i];
                    to.touched();
                    wrote = true;
                }
            }
            if (!wrote) break;
            ++rounds;
        }
        rounds_total += rounds;
        ++rounds_histogram[rounds];
        max_rounds = std::max(max_rounds, rounds);
    }

    void sync(const svBitVecVal* pins) {
        if (bit(pins, FLAT_CLOCK) != clock_level) {
            // The only permitted clock change seen here is the fall after host_edge's rise.
            if (!clock_level) fail("rank_clk rose without host_edge");
            clock_level = false;
        }
        ++syncs;
        write_inputs(pins);
        if (side[0].stale_peer || side[1].stale_peer) settle();
    }

    void read_outputs(svBitVecVal* out, svBitVecVal* probe) {
        for (Side& x : side) {
            if (!x.stale_out) continue;
            for (size_t i = 0; i < x.out.size(); ++i) x.out[i] = x.rd(reg::OUT + 4 * i);
            for (size_t i = 0; i < x.probe.size(); ++i) x.probe[i] = x.rd(reg::PROBE + 4 * i);
            x.stale_out = false;
        }
        static int debug = std::getenv("RANK_HOST_DEBUG") ? std::atoi(std::getenv("RANK_HOST_DEBUG")) : 0;
        if (debug > 0) {
            --debug;
            for (int s = 0; s < 2; ++s) {
                std::printf("DEBUG side %c IN:", "AB"[s]);
                for (uint32_t v : side[s].in) std::printf(" %08x", v);
                std::printf("\nDEBUG side %c OUT:", "AB"[s]);
                for (uint32_t v : side[s].out) std::printf(" %08x", v);
                std::printf("\n");
            }
        }
        std::fill(out, out + words(FLAT_OUT), 0u);
        for (Side& x : side)
            for (int b = 0; b < x.out_bits; ++b)
                if ((x.out[b >> 5] >> (b & 31)) & 1) out[x.out_flat[b] >> 5] |= 1u << (x.out_flat[b] & 31);
        for (int i = 0; i < words(PROBE_BITS); ++i) probe[i] = side[1].probe[i];
    }

    void step() {
        for (Side& x : side) x.wr(reg::CTRL, 1);
        for (Side& x : side) {
            for (int polls = 0; x.rd(reg::STATUS) & 1; ++polls)
                if (polls > 1000000) fail("STATUS.busy did not clear");
            x.touched();
        }
        ++edges;
        clock_level = true;
        uint64_t r = side[0].reads + side[1].reads, w = side[0].writes + side[1].writes;
        max_r = std::max(max_r, r - mark_r);
        max_w = std::max(max_w, w - mark_w);
        max_rw = std::max(max_rw, r - mark_r + w - mark_w);
        mark_r = r; mark_w = w;
    }
};

Link& link() { static Link l; return l; }
}

extern "C" void host_sync(const svBitVecVal* pins_in, svBitVecVal* pins_out, svBitVecVal* probe) {
    Link& l = link();
    l.sync(pins_in);
    l.read_outputs(pins_out, probe);
}

extern "C" void host_edge(const svBitVecVal* pins_in) {
    Link& l = link();
    if (bit(pins_in, FLAT_CLOCK)) fail("host_edge with rank_clk already high");
    l.sync(pins_in);
    l.step();
}

extern "C" void host_report() {
    Link& l = link();
    uint64_t cyc[2];
    for (int s = 0; s < 2; ++s) {
        cyc[s] = Link::read_cycle(l.side[s]) - l.cycle_at_start[s];
        if (cyc[s] != l.edges) fail("CYCLE register disagrees with the number of steps");
    }
    uint64_t r = l.side[0].reads + l.side[1].reads, w = l.side[0].writes + l.side[1].writes;
    std::printf("HOST edges=%llu cycle_A=%llu cycle_B=%llu syncs=%llu settles=%llu settle_rounds=%llu max_settle_rounds=%d"
                " reads=%llu writes=%llu reads_per_edge=%.2f writes_per_edge=%.2f max_reads_edge=%llu max_writes_edge=%llu"
                " max_access_edge=%llu A_reads=%llu A_writes=%llu B_reads=%llu B_writes=%llu backend=%s host_cycles=%llu target_ratio=%d\n",
                (unsigned long long)l.edges, (unsigned long long)cyc[0], (unsigned long long)cyc[1],
                (unsigned long long)l.syncs, (unsigned long long)l.settles, (unsigned long long)l.rounds_total, l.max_rounds,
                (unsigned long long)r, (unsigned long long)w, double(r) / std::max<uint64_t>(l.edges, 1),
                double(w) / std::max<uint64_t>(l.edges, 1), (unsigned long long)l.max_r, (unsigned long long)l.max_w,
                (unsigned long long)l.max_rw,
                (unsigned long long)l.side[0].reads, (unsigned long long)l.side[0].writes,
                (unsigned long long)l.side[1].reads, (unsigned long long)l.side[1].writes, backend_name(),
                (unsigned long long)sim_host_cycles(), sim_target_ratio());
    std::printf("HOST settle_round_histogram");
    for (int i = 0; i <= MAX_ROUNDS; ++i) if (l.rounds_histogram[i]) std::printf(" %d:%llu", i, (unsigned long long)l.rounds_histogram[i]);
    std::printf("\n");
    std::fflush(stdout);
}
