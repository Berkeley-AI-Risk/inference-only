// tb_link_session_gen: rtl/link_session_gen.sv alone.
//   Vlink_session_gen [takes] [seed]
// Random requests: mostly forward in `order` ({position, layer}), sometimes back to an earlier one (a new session
// under the same link masters), sometimes the same again; `linked` falls now and then. Checked in every clock:
//   M  `generation` equals a model written from the module's header;
//   P  under one set of masters the pair {generation, order} of an accepted request is never below the pair of the
//      accepted request before it, until the generation is at its top value (there the pair may fall, and the
//      sequencer refuses the request: the bench counts these);
//   Z  the first request after `linked` rose has generation 0.
// GW is built small (build_link.sh target sgen: GW = 6) so that the top value is reached.
// Control: mutant gen_nostep (the generation does not step when the order goes back): P must fail.
#include "Vlink_session_gen.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <random>
int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    long want = argc > 1 ? atol(argv[1]) : 1000000;
    std::mt19937_64 rng(argc > 2 ? strtoull(argv[2], nullptr, 0) : 1);
    Vlink_session_gen* t = new Vlink_session_gen;
    const uint32_t TOP = (1u << GW_DEF) - 1;
    long fails = 0, takes = 0, backs = 0, at_top = 0, relinks = 0, clk = 0;
    uint32_t m_gen = 0, m_last = 0; bool m_have = false;      // the model
    uint64_t prev_pair = 0; bool prev_have = false;
    uint32_t order = 0;
    t->rst_n = 0; t->linked = 0; t->take = 0; t->order = 0; t->clk = 0; t->eval(); t->clk = 1; t->eval(); t->rst_n = 1;
    bool linked = true;
    while (takes < want && fails < 20) {
        if (rng() % 5000 == 0) linked = false; else if (!linked && rng() % 4 == 0) { linked = true; relinks++; }
        int k = int(rng() % 100);
        if (k < 80) order += uint32_t(rng() % 5);                                   // forward (or the same again)
        else if (k < 97) order = uint32_t(rng() % (order + 1));                     // back: a new session
        else order = uint32_t(rng() & 0xfffffff);
        order &= 0xfffffff;
        bool take = linked && (rng() % 3) != 0;
        t->linked = linked; t->take = take; t->order = order; t->clk = 0; t->eval();
        bool back = m_have && order < m_last;
        uint32_t expect = back && m_gen != TOP ? m_gen + 1 : m_gen;
        if (!linked) expect = t->generation;                                        // not sampled while unlinked
        if (uint32_t(t->generation) != expect) { fails++; printf("CHECK FAIL clock %ld: M generation %u, model %u\n", clk, unsigned(t->generation), expect); }
        if (take) {
            takes++; if (back) backs++;
            uint64_t pair = (uint64_t(t->generation) << 28) | order;
            if (prev_have && pair < prev_pair) {
                if (uint32_t(t->generation) == TOP) at_top++;
                else { fails++; printf("CHECK FAIL clock %ld: P {generation, order} fell from %llx to %llx\n", clk, (unsigned long long)prev_pair, (unsigned long long)pair); }
            }
            if (!prev_have && t->generation != 0) { fails++; printf("CHECK FAIL clock %ld: Z first generation %u\n", clk, unsigned(t->generation)); }
            prev_pair = pair; prev_have = true;
            m_gen = expect; m_last = order; m_have = true;
        }
        if (!linked) { m_gen = 0; m_last = 0; m_have = false; prev_have = false; }
        t->clk = 1; t->eval(); clk++;
    }
    printf("%ld requests accepted, %ld of them back to an earlier order, %ld below the last at the top generation (the sequencer refuses these), %ld new links; %ld clocks; %s: %ld check(s) failed\n",
           takes, backs, at_top, relinks, clk, fails || !backs || !at_top ? "FAIL" : "PASS", fails);
    delete t;
    return fails || !backs || !at_top ? 1 : 0;
}
