// Command-level test. Only the grant and service controller are real RTL.
// Four bounded responders stand in for the compute dies and memory system.
#include "Vq533_service.h"
#include "oracle.hpp"
#include <fstream>
#include <iostream>
#include <stdexcept>

struct Fixture {
    uint32_t session, device_id[4] = {0x7118912a, 0xa008163e, 0xcf104155, 0xf10fe894};
    uint32_t grant_data[80], authority[8];
    Fixture() {
        for (int i = 0; i < 8; ++i) authority[i] = 0xaf170401 + i;
    }
};

struct Trial {
    Vq533_service d;
    Fixture fixture;
    unsigned generation = 0, age = 0, budget = 0, delivered = 0, completed = 0;

    Trial() {
        d.por_n = d.clear = d.revoke = d.grant_valid = d.cmd_valid = d.out_ready = 0;
        d.die_complete = d.link_fault = d.key_fault = d.die_fault = 0;
        d.keys_ready = 1;
        d.boot_epoch = 0x8865;
        d.die_ready = 15;
        std::copy_n(fixture.authority, 8, &d.grant_key[0]);
        std::copy_n(fixture.device_id, 4, &d.card_id[0]);
        edge();
        d.por_n = 1;
    }

    void low() { d.clk = 0; d.eval(); }
    void edge() { low(); d.clk = 1; d.eval(); }
    void require(bool ok, const char* reason) const {
        if (!ok) throw std::runtime_error("generation " + std::to_string(generation) +
            " age " + std::to_string(age) + ": " + reason);
    }

    void admit(unsigned lifetime) {
        ++generation;
        for (unsigned i = 0; i < 4096; ++i) {
            low();
            require(!d.permit && !d.grant_ready && !d.cmd_ready && !d.out_valid
                    && !d.out_token && !d.start && !d.retire, "access during scrub");
            require(d.erase_idx == i, "skipped scrub address");
            if (i) require(!d.position && !d.token, "context survived scrub");
            edge();
        }
        low();
        require(d.grant_ready && d.session == 0x88650000u + generation, "fresh session");
        fixture.session = d.session;
        frame(fixture, lifetime);
        if (generation == 1) {
            // Compare with the actual output of the unmodified fixture generator.
            std::ifstream input("short.bin", std::ios::binary);
            input.read(reinterpret_cast<char*>(&d.grant_data[0]), 320);
            require(input.good() && std::equal(fixture.grant_data, fixture.grant_data + 80,
                                              &d.grant_data[0]), "fixture grant differs");
        } else {
            std::copy_n(fixture.grant_data, 80, &d.grant_data[0]);
        }
        unsigned admission = 0;
        d.grant_valid = 1;
        do {
            require(!d.fault && !d.cmd_ready && !d.out_valid && admission < 100, "admission");
            edge();
            ++admission;
            d.grant_valid = 0;
        } while (!d.permit);
        require(admission == 27 && d.cmd_ready && !d.position && !d.token && !d.out_valid,
                "admission delay or stale context");
        age = delivered = completed = 0;
        budget = lifetime;
        std::cout << "generation=" << generation << " scrub=4096 admission=" << admission
                  << " budget=" << budget << std::endl;
    }

    void active() {
        low();
        require(d.permit && !d.fault && age < budget, "premature expiry");
        require(bool(d.purge) == (age + 1 == budget), "purge boundary");
        if (d.out_ready && d.out_valid) ++delivered;
        if (d.retire) ++completed;
        edge();
        ++age;
        require(bool(d.permit) == (age < budget), "grant duration");
        if (age == budget) {
            require(d.fault && !d.out_valid && !d.out_token && !d.cmd_ready &&
                    !d.retire && !d.start, "publication after expiry");
        }
    }

    void append_first(unsigned prompt) {
        d.cmd_valid = 1;
        d.cmd = 0;
        d.cmd_token = prompt;
        low();
        require(d.cmd_ready && !d.start && !d.position, "APPEND inherited a pending token");
        active();
        d.cmd_valid = 0;
        require(d.token == prompt && !d.position, "first token not queued");
    }

    // Count command handshake through retirement, matching sim/card.cpp.
    // STEP publishes a prediction. A second APPEND only queues its new token.
    void process(bool step, unsigned input, unsigned next, unsigned clocks) {
        d.cmd_valid = 1;
        d.cmd = step ? 1 : 0;
        d.cmd_token = step ? 0 : next;
        low();
        require(d.cmd_ready && d.start && d.token == input && d.position == completed,
                "command or dependent input");
        active();
        d.cmd_valid = 0;
        d.predictions[0] = d.predictions[1] = d.predictions[2] = 0;
        for (int rank = 0; rank < 4; ++rank)
            for (int bit = 0; bit < 18; ++bit) {
                int at = 18 * rank + bit;
                d.predictions[at / 32] |= ((next >> bit) & 1u) << (at % 32);
            }
        for (unsigned elapsed = 1; elapsed < clocks && d.permit; ++elapsed) {
            bool done = elapsed + 1 == clocks;
            d.die_complete = done ? 15 : 0;
            low();
            require(!d.cmd_ready && !d.out_valid && bool(d.retire) == done,
                    "unexpected retirement");
            active();
        }
        d.die_complete = 0;
        low();
        if (d.permit)
            require(d.position == completed && d.token == next && bool(d.out_valid) == step
                    && d.out_token == (step ? next : 0), "wrong publication");
    }

    void consume(unsigned token, unsigned stall, bool take = true) {
        for (unsigned i = 0; i < stall + unsigned(take); ++i) {
            d.out_ready = i == stall;
            low();
            require(d.out_valid && d.out_token == token && !d.cmd_ready, "stalled output");
            active();
        }
        d.out_ready = 0;
        require(!d.out_valid && !d.out_token, "reply survived transfer or expiry");
    }

    void idle(unsigned clocks) {
        while (clocks--) {
            require(d.cmd_ready && !d.out_valid, "unexpected idle state");
            active();
        }
    }
};

int main(int argc, char** argv) try {
    if (argc != 7) throw std::runtime_error("use session/check.py");
    unsigned first = std::stoul(argv[1]), second = std::stoul(argv[2]), floor = std::stoul(argv[3]);
    unsigned prompt = std::stoul(argv[4]), a = std::stoul(argv[5]), b = std::stoul(argv[6]);
    Trial t;
    for (unsigned life : {2000000u, 2100000u}) {
        t.admit(life);
        t.append_first(prompt);
        t.process(true, prompt, a, first);
        t.consume(a, 8);
        t.idle(32);
        t.process(true, a, b, second);
        t.consume(b, 0);
        // Synthetic token IDs and optimistic minimum service times only.
        t.process(true, b, 100, floor);
        t.consume(100, 0);
        unsigned before = t.age;
        t.process(true, 100, 101, floor);
        if (life == 2000000) {
            t.require(!t.d.permit && t.completed == 3 && t.delivered == 3 &&
                      t.age - before == 475244 && t.age - before < floor,
                      "fourth STEP should be interrupted");
            std::cout << "  delivered=3 elapsed=" << t.age
                      << " discarded STEP clocks=" << t.age - before << std::endl;
        } else {
            t.consume(101, 0);
            t.require(t.completed == 4 && t.delivered == 4 &&
                      t.age == first + second + 2 * floor + 45, "longer grant");
            std::cout << "  delivered=4 elapsed=" << t.age
                      << " discarded=0 trailing idle=" << life - t.age << std::endl;
            t.idle(life - t.age);
        }
    }
    // Same two-token prompt, same delay to first valid reply. Withhold or
    // accept the output on the last eligible edge, immediately before scrub.
    for (bool take : {false, true}) {
        t.admit(1 + first + second + 3);
        t.append_first(prompt);
        t.process(false, prompt, a, first);
        t.process(true, a, b, second);
        t.consume(b, take ? 2 : 3, take);
        t.require(!t.d.permit && t.completed == 2 && t.delivered == unsigned(take),
                  "final-edge transfer");
        std::cout << "  prefill=1 STEP=1 delivered=" << t.delivered
                  << " elapsed=" << t.age << " discarded replies=" << !take << std::endl;
    }
    t.d.final();
    std::cout << "PASS controller sessions (modeled compute)" << std::endl;
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
