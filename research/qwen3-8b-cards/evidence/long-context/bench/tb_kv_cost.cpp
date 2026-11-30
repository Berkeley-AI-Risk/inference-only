// rc2-long-context (worker project worker): a copy of analysis/long-context-gcm/tests/tb_kv.cpp
// (sha256 a501143c...cfeb) with two additions for the RC2 per-position cost: phase timestamps on every
// job (PHASES line) and the scenario sweep:M, which binds once and appends positions 0..M-1 of one
// layer from an empty history (only legal traffic: the unit writes every record it later reads), and
// prints one JOB line per position. Nothing else is changed.
//
// Bench for one rank's K/V record history (rank_kv_history), any arm: the line-rate GCM opener
// (src/rtl), the serial GCM arm (src/base-gcm) or the HMAC control (src/base-hmac). The record memory is
// untrusted and modelled here: in-order returns, LAT clocks from command to first beat, up to MQ commands
// queued, a read-beat pattern, write acks after LAT clocks. Records are sealed by pyca/cryptography
// (tests/gen_image.py); records the RTL writes are dumped for tests/check_writes.py.
//
// Usage: tb_kv IMAGE OUTPREFIX [key=value ...] SCENARIO...
//   options: lat=12 mq=8 rate=full|harness row=1 (row_ready every k clocks) seed=1 fub=64
//   scenarios: preset sweep:M honest:M attack:KIND:T clear:T:BEAT reset:T:BEAT ackerror
#include <verilated.h>
#include "Vtop.h"
#include "Vtop___024root.h"
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <map>
#include <random>
#include <string>
#include <vector>

using Rec = std::array<uint8_t, 576>;
using Plain = std::array<uint8_t, 512>;
static int failures = 0;
#define CHECK(c, ...) do { if (!(c)) { ++failures; std::printf("FAIL %s:%d ", __FILE__, __LINE__); std::printf(__VA_ARGS__); std::printf("\n"); } } while (0)

template <class W> uint8_t get_byte(const W& w, int nbits, int j) {
    int low = nbits - 8 - 8 * j; return uint8_t(w[low / 32] >> (low % 32));
}
template <class W> void set_byte(W& w, int nbits, int j, uint8_t v) {
    int low = nbits - 8 - 8 * j; w[low / 32] = (w[low / 32] & ~(0xffu << (low % 32))) | (uint32_t(v) << (low % 32));
}

struct Image {
    uint32_t n, layer, tape_rank, generation, arm; uint8_t key[32];
    std::vector<Plain> plain, other_plain; std::vector<Rec> rec, stale, other;
    void load(const char* path) {
        std::ifstream f(path, std::ios::binary); char magic[4]; f.read(magic, 4);
        if (std::memcmp(magic, "KVIM", 4)) { std::printf("bad image\n"); std::exit(2); }
        uint32_t h[5]; f.read((char*)h, 20); n = h[0]; layer = h[1]; tape_rank = h[2]; generation = h[3]; arm = h[4];
        f.read((char*)key, 32);
        plain.resize(n); rec.resize(n); stale.resize(n); other.resize(n); other_plain.resize(n);
        for (auto& p : plain) f.read((char*)p.data(), 512);
        for (auto& r : rec) f.read((char*)r.data(), 576);
        for (auto& r : stale) f.read((char*)r.data(), 576);
        for (auto& r : other) f.read((char*)r.data(), 576);
        for (auto& p : other_plain) f.read((char*)p.data(), 512);
    }
};

struct Bench {
    Vtop* d; Image& im; FILE* writes; uint64_t clock = 0;
    unsigned lat = 12, mq = 8, row_every = 1, fub = 64; bool harness_rate = false; std::mt19937 rng{1};
    unsigned rank, layer;
    // memory model
    std::map<uint64_t, Rec> mem;
    struct Cmd { uint64_t addr; uint64_t ready; unsigned index; };
    std::deque<Cmd> q; unsigned beat = 0, reads_issued = 0;
    bool wphase = false, ackp = false; uint64_t waddr = 0, ack_time = 0; Rec wbuf{}; unsigned wbeat = 0;
    bool ack_error = false; bool trace = std::getenv("TRACE") != nullptr;
    // attack hook
    std::string attack; unsigned attack_index = ~0u; bool attacked = false; uint64_t attack_clock = 0;
    // job tracking
    std::vector<std::pair<unsigned, bool>> sched; unsigned released = 0, delivered = 0; unsigned job_pos = 0, job_layer = 0;
    bool job_other = false; uint64_t read_beats = 0, first_read = 0, last_read = 0;
    uint64_t t_wcmd = 0, t_ack = 0, t_first_row = 0, t_last_row = 0;  // rc2-long-context phase stamps

    unsigned slot = 0; uint32_t bound_gen = 0;
    Bench(Vtop* d, Image& im, FILE* w) : d(d), im(im), writes(w) { rank = im.tape_rank & 7; slot = im.tape_rank >> 3; layer = im.layer; }
    uint64_t address(unsigned lay, unsigned pos) { return ((uint64_t(im.tape_rank) * 64 + lay) * 32768 + pos) * 1024; }
    bool rate_ok() { return !harness_rate || (clock % 6) != 2; }

    bool residue() {
#ifdef PIPE
        return d->rootp->rank_kv_history__DOT__residue_probe;
#else
        return false;
#endif
    }
    void drive() {
        d->cmd_ready = q.size() < mq && !wphase && !ackp && (!harness_rate || clock % 7 != 1);
        d->write_ready = wphase && (!harness_rate || clock % 5 != 1);
        d->ack_valid = ackp && clock >= ack_time; d->ack_error = ack_error;
        d->read_valid = 0; d->read_last = 0; d->read_error = 0;
        for (int i = 0; i < 8; i++) d->read_data[i] = 0;
        if (!q.empty() && !wphase && q.front().ready <= clock && rate_ok()) {
            auto& c = q.front();
            Rec r = mem.count(c.addr) ? mem[c.addr] : Rec{};
            unsigned b = beat; bool last = b == 17, err = false;
            if (c.index == attack_index) apply_attack(r, b, last, err, c);
            d->read_valid = 1; d->read_last = last; d->read_error = err;
            for (int j = 0; j < 32; j++) set_byte(d->read_data, 256, j, r[32 * b + j]);
        }
        d->memory_idle = q.empty() && !wphase && !ackp;
        d->row_ready = (clock % row_every) == 0;
    }
    void apply_attack(Rec& r, unsigned& b, bool& last, bool& err, const Cmd& c) {
        unsigned pos = unsigned((c.addr / 1024) % 32768);
        auto rewrite_header = [&](Rec& x) { std::copy_n(r.begin(), 16, x.begin()); };
        if (attack == "ct") { if (b == 5) r[32 * 5 + 7] ^= 0x10; }
        else if (attack == "tag") { if (b == 17) r[32 * 17 + 3] ^= 0x01; }
        else if (attack == "hdr") { if (b == 0) r[2] ^= 0x80; }
        else if (attack == "pad") { if (b == 0) r[20] ^= 0x01; }
        else if (attack == "tagpad") { if (b == 17) r[32 * 17 + 31] ^= 0x01; }
        else if (attack == "stale") r = im.stale[pos];
        else if (attack == "stale_splice") { Rec x = im.stale[pos]; rewrite_header(x); r = x; }
        else if (attack == "reorder") r = mem[address(layer, pos ^ 1)];
        else if (attack == "reorder_splice") { Rec x = mem[address(layer, pos ^ 1)]; rewrite_header(x); r = x; }
        else if (attack == "layer_splice") { Rec x = im.other[pos]; rewrite_header(x); r = x; }
        else if (attack == "early_last") { if (b == 16) last = true; }
        else if (attack == "error") { if (b == 3) err = true; }
        else if (attack == "truncate") { if (b == 16) { b = 17; last = true; } }
        else if (attack == "zero_record") r = Rec{};
        if (!attacked) { attacked = true; attack_clock = clock; }
    }
    // One clock. Returns after the falling edge; handshakes sampled before the rising edge.
    void tick() {
        drive(); d->clk = 0; d->eval();
        bool cmd = d->cmd_valid && d->cmd_ready, wr = d->write_valid && d->write_ready;
        bool ack = d->ack_valid && d->ack_ready, rd = d->read_valid && d->read_ready;
        bool row = d->row_valid && d->row_ready, abort = d->abort_memory;
        // Release rule: a row may be presented only after its record was delivered in full.
        if (d->row_valid) {
            CHECK(released < delivered, "row presented before its record was delivered (released %u delivered %u)", released, delivered);
            CHECK(!d->fault, "row valid during fault");
        }
        if (d->fault) CHECK(d->abort_memory, "fault without abort");
        if (row) { if (!t_first_row) t_first_row = clock; t_last_row = clock; check_row(); }
        if (cmd && d->cmd_write) t_wcmd = clock;
        if (ack) t_ack = clock;
        uint64_t caddr = d->cmd_address; bool cwrite = d->cmd_write;
        Rec wb = wbuf; unsigned wbt = wbeat;
        if (wr) { for (int j = 0; j < 32; j++) wb[32 * wbt + j] = get_byte(d->write_data, 256, j);
                  CHECK(bool(d->write_last) == (wbt == 17), "write_last"); }
        if (trace && (cmd || ack || row || d->fault || d->done || (rd && beat == 0) || (wr && wbt == 0)))
            std::printf("T %llu cmd=%d w=%d addr=%llx ack=%d rd0=%d wr0=%d row=%d pos=%u fault=%d done=%d q=%zu\n", (unsigned long long)clock,
                cmd, cwrite, (unsigned long long)caddr, ack, rd && beat == 0, wr && wbt == 0, row, unsigned(d->row_position), int(d->fault), int(d->done), q.size());
        d->clk = 1; d->eval();
        // model update
        if (abort) { q.clear(); beat = 0; wphase = false; ackp = false; }
        else {
            if (cmd) {
                if (cwrite) { wphase = true; waddr = caddr; wbeat = 0; wbuf = Rec{}; }
                else q.push_back({caddr, clock + lat, reads_issued++});
            }
            if (wr) { wbuf = wb; if (++wbeat == 18) { mem[waddr] = wbuf; wphase = false; ackp = true; ack_time = clock + lat;
                      if (writes) dump_write(); } }
            if (ack) ackp = false;
            if (rd) {
                if (!first_read) first_read = clock;
                last_read = clock; ++read_beats;
                if (++beat == 18 || (attack == "truncate" && q.front().index == attack_index && beat == 17)) { beat = 0; q.pop_front(); ++delivered; }
            }
        }
        d->clk = 0; d->eval(); ++clock;
    }
    void dump_write() {
        std::fprintf(writes, "%llu %u %u %u %u ", (unsigned long long)waddr, bound_gen, job_layer, im.tape_rank, job_pos);
        for (auto b : wbuf) std::fprintf(writes, "%02x", b);
        std::fprintf(writes, " %d\n", job_other ? 1 : 0);
    }
    void check_row() {
        if (released >= sched.size()) { CHECK(false, "extra row"); return; }
        auto [pos, pass] = sched[released];
        CHECK(d->row_position == pos && bool(d->row_value_pass) == pass, "row order: got %u/%d want %u/%d", unsigned(d->row_position), int(d->row_value_pass), pos, pass);
        const Plain& p = job_other ? im.other_plain[pos] : im.plain[pos];
        bool ok = true;
        for (int j = 0; j < 256; j++) {
            ok &= get_byte(d->row_key, 2048, j) == p[j];
            ok &= get_byte(d->row_value, 2048, j) == p[256 + j];
        }
        CHECK(ok, "row plaintext mismatch at position %u pass %d", pos, pass);
        ++released;
    }
    void reset() {
        d->rst_n = 0; d->clear = 0; d->permit = 1; d->bind_valid = 0; d->append_valid = 0; d->drain_context = 0;
        d->clear_tapes = 0; d->bind_tape = 0; d->append_tape = 0;
        for (int i = 0; i < 5; i++) tick();
        d->rst_n = 1; tick();
        q.clear(); wphase = ackp = false; beat = 0;
    }
    bool bind(uint32_t generation) {
        d->bind_valid = 1; d->bind_tape = slot; d->bind_rank = rank; d->bind_generation = generation; bound_gen = generation;
        for (int j = 0; j < 32; j++) set_byte(d->bind_key, 256, j, im.key[j]);
        for (int i = 0; i < 100; i++) {
            drive(); d->eval();
            if (d->bind_ready) { tick(); d->bind_valid = 0; return !d->fault; }
            tick();
        }
        d->bind_valid = 0; return false;
    }
    void preset(unsigned lay, unsigned pos) { d->rootp->rank_kv_history__DOT__next_position[slot][lay] = pos; }
    void load_memory(bool other_layer) {
        for (unsigned p = 0; p < im.n; p++) mem[address(layer, p)] = im.rec[p];
        if (other_layer) for (unsigned p = 0; p < im.n; p++) mem[address(layer + 1, p)] = im.other[p];
    }
    // Append one row at (lay, pos) and run until done, fault or timeout. Returns clocks append->done.
    struct Result { bool done, fault; uint64_t clocks, read_beats, scan_clocks; };
    uint64_t job_start = 0, job_done = 0;
    // rc2-long-context: phase stamps of the last completed job, relative to the append handshake edge.
    void print_phases(const char* tag, unsigned pos) {
        auto rel = [&](uint64_t t) { return (long long)(t ? t - job_start : 0); };
        std::printf("PHASES %s pos=%u write_cmd=%lld write_ack=%lld first_read_beat=%lld first_row=%lld last_read_beat=%lld last_row=%lld done=%lld\n",
            tag, pos, rel(t_wcmd), rel(t_ack), rel(first_read), rel(t_first_row), rel(last_read), rel(t_last_row), rel(job_done));
    }
    Result job(unsigned lay, unsigned pos, bool other, uint64_t limit) {
        job_pos = pos; job_layer = lay; job_other = other;
        sched.clear(); released = 0; delivered = 0; reads_issued = 0; read_beats = 0; first_read = last_read = 0;
        t_wcmd = t_ack = t_first_row = t_last_row = 0;
        for (unsigned p = 0; p <= pos; p++) sched.push_back({p, false});
        if (pos >= fub) for (unsigned p = fub; p <= pos; p++) sched.push_back({p, true});
        const Plain& pl = other ? im.other_plain[pos] : im.plain[pos];
        d->append_valid = 1; d->append_tape = slot; d->append_layer = lay; d->append_position = pos;
        for (int j = 0; j < 256; j++) { set_byte(d->append_key, 2048, j, pl[j]); set_byte(d->append_value, 2048, j, pl[256 + j]); }
        uint64_t start = 0; bool accepted = false;
        for (uint64_t i = 0; i < limit; i++) {
            drive(); d->eval();
            bool take = d->append_valid && d->append_ready;
            if (d->done && accepted) {
                d->append_valid = 0;
                job_start = start; job_done = clock;
                return {true, false, clock - start, read_beats, last_read - first_read + 1};
            }
            if (d->fault) { d->append_valid = 0; return {false, true, clock - start, read_beats, 0}; }
            tick();
            if (take) { d->append_valid = 0; start = clock - 1; accepted = true; }
        }
        d->append_valid = 0; CHECK(accepted, "append not accepted");
        return {false, false, limit, read_beats, 0};
    }
};

static unsigned uarg(const std::string& s, const char* k, unsigned dflt) {
    std::string p = std::string(k) + "=";
    return s.rfind(p, 0) == 0 ? unsigned(std::stoul(s.substr(p.size()))) : dflt;
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    if (argc < 4) { std::printf("usage: tb_kv IMAGE OUTPREFIX [opts] SCENARIO...\n"); return 2; }
    Image im; im.load(argv[1]);
    std::string prefix = argv[2];
    FILE* writes = std::fopen((prefix + ".writes").c_str(), "w");
    auto* d = new Vtop;
    Bench b(d, im, writes);
    std::vector<std::string> scen;
    for (int i = 3; i < argc; i++) {
        std::string s = argv[i];
        if (s.find('=') != std::string::npos) {
            b.lat = uarg(s, "lat", b.lat); b.mq = uarg(s, "mq", b.mq); b.row_every = uarg(s, "row", b.row_every);
            b.fub = uarg(s, "fub", b.fub);
            if (s == "rate=harness") b.harness_rate = true;
            if (s.rfind("seed=", 0) == 0) b.rng.seed(uarg(s, "seed", 1));
        } else scen.push_back(s);
    }
    const uint32_t G = im.generation;
    for (auto& s : scen) {
        b.reset(); b.mem.clear(); b.attack.clear(); b.attack_index = ~0u; b.attacked = false; b.ack_error = false;
        int before = failures;
        if (s == "preset") {
            b.load_memory(false);
            CHECK(b.bind(G), "bind");
            b.preset(im.layer, im.n - 1);
            auto r = b.job(im.layer, im.n - 1, false, 400000000ull);
            CHECK(r.done && !r.fault, "preset job did not complete");
            CHECK(b.released == b.sched.size(), "rows released %u of %zu", b.released, b.sched.size());
            CHECK(!b.residue(), "residue after completion");
            for (int i = 0; i < 3; i++) b.tick();
            CHECK(!b.residue(), "residue after completion (+3)");
            std::printf("RESULT preset N=%u records=%zu clocks=%llu read_beats=%llu scan_clocks=%llu beats_per_clock=%.4f clocks_per_record=%.2f\n",
                im.n, b.sched.size(), (unsigned long long)r.clocks, (unsigned long long)r.read_beats,
                (unsigned long long)r.scan_clocks, double(r.read_beats) / double(r.scan_clocks ? r.scan_clocks : 1),
                double(r.clocks) / double(b.sched.size()));
            b.print_phases("preset", im.n - 1);
        } else if (s.rfind("sweep:", 0) == 0) {
            // rc2-long-context: honest appends at positions 0..M-1 of one layer from an empty history.
            unsigned m = std::stoul(s.substr(6));
            CHECK(m <= im.n, "sweep longer than the image");
            CHECK(b.bind(G), "bind");
            uint64_t total = 0;
            for (unsigned p = 0; p < m && p < im.n; p++) {
                auto r = b.job(im.layer, p, false, 400000000ull);
                CHECK(r.done && !r.fault, "sweep job %u did not complete", p);
                CHECK(b.released == b.sched.size(), "sweep rows %u of %zu", b.released, b.sched.size());
                CHECK(!b.residue(), "residue after sweep job %u", p);
                total += r.clocks;
                std::printf("JOB pos=%u records=%zu clocks=%llu read_beats=%llu\n", p, b.sched.size(),
                    (unsigned long long)r.clocks, (unsigned long long)r.read_beats);
                if (p + 1 == m || (p & (p + 1)) == 0) b.print_phases("sweep", p);
            }
            std::printf("RESULT sweep M=%u clocks=%llu\n", m, (unsigned long long)total);
        } else if (s.rfind("honest:", 0) == 0) {
            unsigned m = std::stoul(s.substr(7));
            CHECK(b.bind(G), "bind");
            uint64_t total = 0;
            for (unsigned p = 0; p < m && p < im.n; p++)
                for (int other = 0; other < 2; other++) {
                    auto r = b.job(im.layer + other, p, other, 10000000ull);
                    CHECK(r.done, "honest job %u/%d did not complete", p, other);
                    CHECK(b.released == b.sched.size(), "honest rows %u of %zu", b.released, b.sched.size());
                    CHECK(!b.residue(), "residue after honest job");
                    total += r.clocks;
                }
            std::printf("RESULT honest M=%u jobs=%u clocks=%llu\n", m, 2 * m, (unsigned long long)total);
        } else if (s.rfind("attack:", 0) == 0) {
            auto c2 = s.find(':', 7);
            b.attack = s.substr(7, c2 - 7); b.attack_index = std::stoul(s.substr(c2 + 1));
            b.load_memory(false);
            CHECK(b.bind(G), "bind");
            b.preset(im.layer, im.n - 1);
            auto r = b.job(im.layer, im.n - 1, false, 400000000ull);
            CHECK(r.fault && !r.done, "attack %s at %u did not fault", b.attack.c_str(), b.attack_index);
            CHECK(b.attacked, "attack never applied");
            CHECK(b.released <= b.attack_index, "row released at or after the attacked record (%u > %u)", b.released, b.attack_index);
            uint64_t latency = b.clock - b.attack_clock;
            for (int i = 0; i < 2; i++) { b.tick(); CHECK(!b.residue(), "residue after fault"); CHECK(!d->row_valid, "row after fault"); }
            // The slot is unbound by the fault: a further append is refused.
            b.drive(); d->eval();
            CHECK(!d->append_ready, "append ready after fault");
            std::printf("RESULT attack %s index=%u fault after %llu clocks from first tampered beat; rows released %u\n",
                b.attack.c_str(), b.attack_index, (unsigned long long)latency, b.released);
        } else if (s.rfind("clear:", 0) == 0 || s.rfind("reset:", 0) == 0) {
            bool use_reset = s[0] == 'r';
            auto c2 = s.find(':', 6);
            unsigned t = std::stoul(s.substr(6, c2 - 6)), beat = std::stoul(s.substr(c2 + 1));
            b.load_memory(false);
            CHECK(b.bind(G), "bind");
            b.preset(im.layer, im.n - 1);
            // Run the job manually until the read of index t reaches the beat, then CLEAR or reset.
            b.job_pos = im.n - 1; b.job_layer = im.layer; b.job_other = false; b.sched.clear(); b.released = b.delivered = b.reads_issued = 0;
            for (unsigned p = 0; p < im.n; p++) b.sched.push_back({p, false});
            if (im.n - 1 >= b.fub) for (unsigned p = b.fub; p < im.n; p++) b.sched.push_back({p, true});
            const Plain& pl = im.plain[im.n - 1];
            d->append_valid = 1; d->append_tape = b.slot; d->append_layer = im.layer; d->append_position = im.n - 1;
            for (int j = 0; j < 256; j++) { set_byte(d->append_key, 2048, j, pl[j]); set_byte(d->append_value, 2048, j, pl[256 + j]); }
            bool hit = false;
            for (uint64_t i = 0; i < 100000000ull && !hit; i++) {
                b.drive(); d->eval();
                if (d->append_ready) { b.tick(); d->append_valid = 0; continue; }
                hit = !b.q.empty() && b.q.front().index == t && b.beat == beat && d->read_valid && d->read_ready;
                CHECK(!d->fault, "fault before CLEAR"); if (d->fault || d->done) break;
                b.tick();
            }
            CHECK(hit, "CLEAR point not reached");
            if (use_reset) d->rst_n = 0; else d->clear = 1;
            for (int i = 0; i < 4; i++) {
                b.tick();
                CHECK(!b.residue(), "residue during %s (clock %d)", use_reset ? "reset" : "CLEAR", i);
                CHECK(!d->row_valid && !d->read_ready && !d->cmd_valid && !d->write_valid, "bus or row active during CLEAR");
            }
            d->rst_n = 1; d->clear = 0; b.tick(); b.tick();
            CHECK(!b.residue(), "residue after %s", use_reset ? "reset" : "CLEAR");
            unsigned rel = b.released;
            // The slot was dropped. Rebinding with the same generation must fail after CLEAR.
            if (!use_reset) {
                CHECK(!b.bind(G), "rebind at the same generation accepted after CLEAR");
                b.reset();
            }
            // Fresh bind with a larger generation; the old records are now stale and must fault.
            b.q.clear(); b.wphase = b.ackp = false;
            CHECK(b.bind(G + 1), "rebind at a larger generation");
            b.preset(im.layer, im.n - 1);
            auto r = b.job(im.layer, im.n - 1, false, 400000000ull);
            CHECK(r.fault && b.released == 0, "stale records after rebind were not rejected (released %u)", b.released);
            std::printf("RESULT %s at read %u beat %u: rows released before %u; stale-after-rebind fault %d\n",
                use_reset ? "reset" : "clear", t, beat, rel, int(r.fault));
        } else if (s == "ackerror") {
            b.load_memory(false); b.ack_error = true;
            CHECK(b.bind(G), "bind");
            b.preset(im.layer, im.n - 1);
            auto r = b.job(im.layer, im.n - 1, false, 1000000ull);
            CHECK(r.fault && b.released == 0, "ack error did not fault");
            b.tick(); CHECK(!b.residue(), "residue after ack fault");
            std::printf("RESULT ackerror fault %d\n", int(r.fault));
        } else { std::printf("unknown scenario %s\n", s.c_str()); ++failures; }
        std::printf("SCENARIO %s %s\n", s.c_str(), failures == before ? "PASS" : "FAIL");
    }
    std::fclose(writes);
    d->final(); delete d;
    std::printf("FAILURES %d\n", failures);
    return failures ? 1 : 0;
}
