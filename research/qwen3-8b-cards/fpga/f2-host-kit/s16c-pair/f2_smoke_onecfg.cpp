// f2_smoke: first contact with the two die-half wrappers on an f2.12xlarge, and a per-access
// timing sample. Uses only the aws-fpga SDK calls rank_host uses (fpga_mgmt_init,
// fpga_pci_attach/peek/poke/detach on AppPF BAR0 = OCL). Untested on hardware.
//
//   f2_smoke info              read ID, INFO, widths, STATUS, CYCLE on slots 0 and 1; check them
//   f2_smoke step              info, then one CTRL.step on each slot; CYCLE must advance by 1
//   f2_smoke time [N]          info, then N timed accesses of each kind per slot (default 20000)
//   f2_smoke canary [N]        ONE slot (RANK_SLOT_C, default 0) holding the clocking canary
//                              image (side 'C', build/CANARY.md): ID/INFO/widths, then N steps
//                              (default 1000) with IN/PEER_IN changed every 100 steps; OUT,
//                              PEER_OUT and CYCLE are checked against CanaryModel (the RTL
//                              of build/canary/rank_side_C_canary.sv) every 250 steps, then a
//                              short access-timing sample. Needs a freshly loaded image
//                              (CYCLE = 0). Prints the expected values first.
//
// "time" writes only CTRL with value 0, which the wrapper ignores (a step needs bit 0 = 1),
// and reads only ID and OUT[0]; it does not change the halves. "step" DOES change the halves'
// state: clear and reload both AFIs before any replay.
// Slots: RANK_SLOT_A (default 0), RANK_SLOT_B (default 1). Exit 0 only if every check passes.
#include <fpga_mgmt.h>
#include <fpga_pci.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>

namespace {
constexpr uint32_t ID = 0x000, INFO = 0x004, CTRL = 0x008, STATUS = 0x00C, CYCLE_LO = 0x010,
                   CYCLE_HI = 0x014, IN_BITS = 0x018, OUT_BITS = 0x01C, PEER_IN_BITS = 0x020,
                   PEER_OUT_BITS = 0x024, PROBE_BITS = 0x028, OUT = 0x4000;
constexpr uint32_t ID_VALUE = 0x52414E4B;
constexpr uint32_t IN = 0x1000, PEER_IN = 0x6000, PEER_OUT = 0x7000;
struct Expect { char side; uint32_t in, out, peer_in, peer_out, probe; };
// hw/README.md "Pin maps" (earlier cut, --move 1 7); rank_host checks the same against gen/pinmap.h.
constexpr Expect EXPECT[2] = {{'A', 2123, 60, 905, 2251, 0}, {'B', 1877, 1050, 2251, 905, 0}};  // 16x4 release die k3-lka1-z2s16 as a pair (s16c-cut-m12, ctlA2 cut, banks 1 and 2 on B, pinmap.h cba568ba), probe-free (s16c kit)

int failures = 0;
void check(bool ok, const char* what, int s) {
    if (!ok) { std::printf("FAIL side %c: %s\n", EXPECT[s].side, what); ++failures; }
}
[[noreturn]] void die(const char* what, int slot, uint64_t off, int rc) {
    std::fprintf(stderr, "SMOKE FAIL: %s slot %d offset 0x%llx rc %d\n", what, slot,
                 (unsigned long long)off, rc);
    std::exit(5);
}
struct Slot {
    int slot = -1;
    pci_bar_handle_t bar = PCI_BAR_HANDLE_INIT;
    uint32_t rd(uint32_t a) const {
        uint32_t v = 0; int rc = fpga_pci_peek(bar, a, &v);
        if (rc) die("fpga_pci_peek", slot, a, rc);
        return v;
    }
    void wr(uint32_t a, uint32_t v) const {
        int rc = fpga_pci_poke(bar, a, v);
        if (rc) die("fpga_pci_poke", slot, a, rc);
    }
    uint64_t cycle() const { uint32_t lo = rd(CYCLE_LO), hi = rd(CYCLE_HI); return (uint64_t(hi) << 32) | lo; }
};
// Reference model of build/canary/rank_side_C_canary.sv (one call = one target edge).
struct CanaryModel {
    uint64_t lfsr = 1, acc = 0, count = 0;
    void step(uint64_t in, uint64_t peer) {
        uint64_t next = (lfsr << 1) ^ ((lfsr >> 63) ? 0x1Bull : 0) ^ in ^ ((peer << 32) | (peer >> 32));
        acc += lfsr ^ in;
        count += 1;
        lfsr = next;
    }
    uint64_t out() const { return lfsr ^ acc; }
    uint64_t peer_out(uint64_t peer) const { return count ^ peer; }
};
uint64_t splitmix64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ull;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ull;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBull;
    return x ^ (x >> 31);
}
// Canary stimulus: IN and PEER_IN for steps [100k, 100k+99].
uint64_t canary_in(long i) { return splitmix64(uint64_t(i / 100) * 2 + 1); }
uint64_t canary_peer(long i) { return splitmix64(uint64_t(i / 100) * 2 + 2); }
uint64_t now_ns();
void summary(const char* kind, char side, std::vector<uint64_t>& v);
int canary(long n);
uint64_t now_ns() {
    timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return uint64_t(t.tv_sec) * 1000000000ull + uint64_t(t.tv_nsec);
}
void summary(const char* kind, char side, std::vector<uint64_t>& v) {
    std::sort(v.begin(), v.end());
    double sum = 0; for (uint64_t x : v) sum += double(x);
    auto q = [&](double p) { return v[std::min(v.size() - 1, size_t(p * double(v.size())))]; };
    std::printf("TIME side=%c kind=%s n=%zu min_ns=%llu p50_ns=%llu p90_ns=%llu p99_ns=%llu max_ns=%llu mean_ns=%.0f\n",
                side, kind, v.size(), (unsigned long long)v.front(), (unsigned long long)q(0.5),
                (unsigned long long)q(0.9), (unsigned long long)q(0.99), (unsigned long long)v.back(), sum / double(v.size()));
}
}

int main(int argc, char** argv) {
    std::string mode = argc > 1 ? argv[1] : "info";
    if (mode != "info" && mode != "step" && mode != "time" && mode != "canary") {
        std::fprintf(stderr, "usage: f2_smoke info|step|time [N] | canary [N]\n"); return 2;
    }
    if (mode == "canary") return canary(argc > 2 ? std::atol(argv[2]) : 1000);
    long n = argc > 2 ? std::atol(argv[2]) : 20000;
    if (n < 100) n = 100;
    int rc = fpga_mgmt_init();
    if (rc) die("fpga_mgmt_init", -1, 0, rc);
    Slot side[2];
    for (int s = 0; s < 2; ++s) {
        const char* env = std::getenv(s ? "RANK_SLOT_B" : "RANK_SLOT_A");
        side[s].slot = env ? std::atoi(env) : s;
        rc = fpga_pci_attach(side[s].slot, FPGA_APP_PF, APP_PF_BAR0, 0, &side[s].bar);
        if (rc) die("fpga_pci_attach", side[s].slot, 0, rc);
    }
    uint64_t c0[2];
    for (int s = 0; s < 2; ++s) {
        const Slot& x = side[s]; const Expect& e = EXPECT[s];
        uint32_t id = x.rd(ID), info = x.rd(INFO), in = x.rd(IN_BITS), out = x.rd(OUT_BITS),
                 pin = x.rd(PEER_IN_BITS), pout = x.rd(PEER_OUT_BITS), probe = x.rd(PROBE_BITS),
                 st = x.rd(STATUS);
        c0[s] = x.cycle();
        std::printf("SLOT %d ID=0x%08x INFO=0x%08x (side '%c', tag 0x%06x) IN_BITS=%u OUT_BITS=%u PEER_IN_BITS=%u "
                    "PEER_OUT_BITS=%u PROBE_BITS=%u STATUS=0x%08x CYCLE=%llu\n",
                    x.slot, id, info, (info & 0xff) >= 0x20 && (info & 0xff) < 0x7f ? char(info & 0xff) : '?',
                    info >> 8, in, out, pin, pout, probe, st, (unsigned long long)c0[s]);
        check(id == ID_VALUE, "ID != 0x52414E4B", s);
        check((info & 0xff) == uint32_t(e.side), "INFO side letter", s);
        check((info >> 8) == 0x16042cu, "INFO build tag != 0x16042c (16x4 k3-lka1-z2s16 pair s16c)", s);  // s16c pair: 0x16042c on both sides
        check(in == e.in && out == e.out && pin == e.peer_in && pout == e.peer_out && probe == e.probe, "widths", s);
        check((st & 1) == 0, "STATUS.busy set while idle", s);
    }
    if (mode == "step" && !failures) {
        for (int s = 0; s < 2; ++s) {
            side[s].wr(CTRL, 1);
            long polls = 0;
            while (side[s].rd(STATUS) & 1) if (++polls > 1000000) die("STATUS.busy did not clear", side[s].slot, STATUS, 0);
            uint64_t c1 = side[s].cycle();
            std::printf("STEP side=%c polls=%ld CYCLE %llu -> %llu\n", EXPECT[s].side, polls,
                        (unsigned long long)c0[s], (unsigned long long)c1);
            check(c1 == c0[s] + 1, "CYCLE did not advance by exactly 1", s);
        }
        // The other side must not have moved twice: read both again.
        for (int s = 0; s < 2; ++s) check(side[s].cycle() == c0[s] + 1, "CYCLE changed after its step", s);
    }
    if (mode == "time" && !failures) {
        for (int s = 0; s < 2; ++s) {
            const Slot& x = side[s];
            std::vector<uint64_t> rid, rout, w, wr;
            rid.reserve(n); rout.reserve(n); w.reserve(n); wr.reserve(n);
            for (long i = 0; i < n; ++i) { uint64_t t = now_ns(); (void)x.rd(ID); rid.push_back(now_ns() - t); }
            for (long i = 0; i < n; ++i) { uint64_t t = now_ns(); (void)x.rd(OUT); rout.push_back(now_ns() - t); }
            // Posted write alone (returns when the CPU store retires, not when the CL sees it).
            for (long i = 0; i < n; ++i) { uint64_t t = now_ns(); x.wr(CTRL, 0); w.push_back(now_ns() - t); }
            // Write followed by a read of the same card: the read cannot pass the write (PCIe
            // ordering), so this is the completed cost of one write in rank_host's pattern.
            for (long i = 0; i < n; ++i) { uint64_t t = now_ns(); x.wr(CTRL, 0); (void)x.rd(STATUS); wr.push_back(now_ns() - t); }
            summary("read_ID", EXPECT[s].side, rid);
            summary("read_OUT0", EXPECT[s].side, rout);
            summary("write_CTRL0", EXPECT[s].side, w);
            summary("write_then_read", EXPECT[s].side, wr);
            check(x.cycle() == c0[s], "CYCLE moved during the timing sample", s);
        }
    }
    for (int s = 0; s < 2; ++s) fpga_pci_detach(side[s].bar);
    if (failures) std::printf("SMOKE FAIL %d check(s)\n", failures);
    else std::printf("SMOKE PASS mode=%s\n", mode.c_str());
    return failures ? 1 : 0;
}

namespace {
int canary(long n) {
    if (n < 1) n = 1;
    const char* env = std::getenv("RANK_SLOT_C");
    Slot x; x.slot = env ? std::atoi(env) : 0;
    // Expected values first, from the model alone (usable even if the hardware run aborts).
    {
        CanaryModel m;
        std::printf("CANARY_EXPECT step=0 CYCLE=0 OUT=0x%016llx PEER_OUT(PEER_IN=0)=0x%016llx\n",
                    (unsigned long long)m.out(), (unsigned long long)m.peer_out(0));
        for (long i = 0; i < n; ++i) {
            m.step(canary_in(i), canary_peer(i));
            if ((i + 1) % 250 == 0 || i + 1 == n)
                std::printf("CANARY_EXPECT step=%ld CYCLE=%ld IN=0x%016llx PEER_IN=0x%016llx OUT=0x%016llx PEER_OUT=0x%016llx\n",
                            i + 1, i + 1, (unsigned long long)canary_in(i), (unsigned long long)canary_peer(i),
                            (unsigned long long)m.out(), (unsigned long long)m.peer_out(canary_peer(i)));
        }
    }
    int fails = 0;
    auto chk = [&](bool ok, const char* what) { if (!ok) { std::printf("FAIL canary: %s\n", what); ++fails; } };
    int rc = fpga_mgmt_init();
    if (rc) die("fpga_mgmt_init", -1, 0, rc);
    rc = fpga_pci_attach(x.slot, FPGA_APP_PF, APP_PF_BAR0, 0, &x.bar);
    if (rc) die("fpga_pci_attach", x.slot, 0, rc);
    auto rd64 = [&](uint32_t a) { uint32_t lo = x.rd(a), hi = x.rd(a + 4); return (uint64_t(hi) << 32) | lo; };
    auto wr64 = [&](uint32_t a, uint64_t v) { x.wr(a, uint32_t(v)); x.wr(a + 4, uint32_t(v >> 32)); };
    uint32_t id = x.rd(ID), info = x.rd(INFO), in = x.rd(IN_BITS), out = x.rd(OUT_BITS), pin = x.rd(PEER_IN_BITS),
             pout = x.rd(PEER_OUT_BITS), probe = x.rd(PROBE_BITS), st = x.rd(STATUS);
    uint64_t c0 = x.cycle();
    std::printf("CANARY slot %d ID=0x%08x INFO=0x%08x IN_BITS=%u OUT_BITS=%u PEER_IN_BITS=%u PEER_OUT_BITS=%u PROBE_BITS=%u STATUS=0x%08x CYCLE=%llu\n",
                x.slot, id, info, in, out, pin, pout, probe, st, (unsigned long long)c0);
    chk(id == ID_VALUE, "ID != 0x52414E4B");
    chk(info == 0x0C000143, "INFO != 0x0C000143 (tag 0x0C0001, side 'C')");
    chk(in == 64 && out == 64 && pin == 64 && pout == 64 && probe == 0, "widths != 64/64/64/64/0");
    chk((st & 1) == 0, "STATUS.busy set while idle");
    chk(c0 == 0, "CYCLE != 0: load the image again (fpga-load-local-image) before this test");
    if (fails) { fpga_pci_detach(x.bar); std::printf("SMOKE FAIL %d check(s)\n", fails); return 1; }
    CanaryModel m;
    chk(rd64(IN) == 0 && rd64(PEER_IN) == 0, "IN/PEER_IN not 0 after load");
    chk(rd64(OUT) == m.out(), "OUT after load");
    chk(rd64(PEER_OUT) == m.peer_out(0), "PEER_OUT after load");
    uint64_t cur_in = 0, cur_peer = 0, polls_max = 0;
    for (long i = 0; i < n && !fails; ++i) {
        if (canary_in(i) != cur_in) {
            cur_in = canary_in(i); cur_peer = canary_peer(i);
            wr64(IN, cur_in); wr64(PEER_IN, cur_peer);
            chk(rd64(IN) == cur_in && rd64(PEER_IN) == cur_peer, "IN/PEER_IN read-back");
            chk(rd64(PEER_OUT) == m.peer_out(cur_peer), "PEER_OUT (combinational) after a PEER_IN write");
        }
        x.wr(CTRL, 1);
        uint64_t polls = 0;
        while (x.rd(STATUS) & 1) if (++polls > 1000000) die("STATUS.busy did not clear", x.slot, STATUS, 0);
        polls_max = std::max(polls_max, polls);
        m.step(cur_in, cur_peer);
        if ((i + 1) % 250 == 0 || i + 1 == n) {
            uint64_t c = x.cycle(), o = rd64(OUT), po = rd64(PEER_OUT);
            std::printf("CANARY_SEEN step=%ld CYCLE=%llu OUT=0x%016llx PEER_OUT=0x%016llx\n", i + 1,
                        (unsigned long long)c, (unsigned long long)o, (unsigned long long)po);
            chk(c == uint64_t(i + 1), "CYCLE != number of steps");
            chk(o == m.out(), "OUT differs from the model");
            chk(po == m.peer_out(cur_peer), "PEER_OUT differs from the model");
        }
    }
    std::printf("CANARY steps=%ld max_busy_polls=%llu\n", n, (unsigned long long)polls_max);
    if (!fails) {  // short timing sample; changes nothing (CTRL=0 is ignored)
        std::vector<uint64_t> rid, wrd;
        for (int i = 0; i < 2000; ++i) { uint64_t t = now_ns(); (void)x.rd(ID); rid.push_back(now_ns() - t); }
        for (int i = 0; i < 2000; ++i) { uint64_t t = now_ns(); x.wr(CTRL, 0); (void)x.rd(STATUS); wrd.push_back(now_ns() - t); }
        summary("read_ID", 'C', rid);
        summary("write_then_read", 'C', wrd);
        chk(x.cycle() == uint64_t(n), "CYCLE moved during the timing sample");
    }
    fpga_pci_detach(x.bar);
    if (fails) std::printf("SMOKE FAIL %d check(s)\n", fails);
    else std::printf("SMOKE PASS mode=canary\n");
    return fails ? 1 : 0;
}
}
