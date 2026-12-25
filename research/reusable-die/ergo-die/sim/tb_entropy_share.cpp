// a simulation of ergo_entropy_share, the hardened
// link_entropy_die (emulation) shared by two users behind an arbiter in ergo_controls.
//   ./Vergo_entropy_share [SEED] [CLOCKS] [CLEAR_A_RATE] [CLEAR_B_RATE] [GAP]
// Two random users (A = the link, B = the lease) issue commands as the die's users do: a command is held valid until
// ready, then the user waits for done; the first command of the run is a SEED, the rest GEN or (rarely) a reseed.
// An idle user asks again with probability 1/GAP per clock (default 64; 1: both users ask at once, every time).
// Random clear pulses, each with probability 1/RATE per clock (defaults 20000 and 5000): clear_a (the die's flush)
// aborts both users' commands; a clear_b alone (the lease's wipe without a flush) aborts only B's.
// Each user sees its own clear (B's is clear_a or clear_b), as in ergo_controls. Checks, every clock:
//   C1 a user's word is non-zero only in its own done clock, and a done comes only to a user with a command accepted
//      and not yet done (every word goes to exactly one user, once);
//   C2 every GEN word delivered is non-zero and differs from every word delivered before, to either user;
//   C3 no fault in the honest run;
//   C4 each user completes at least MIN commands (no user is starved);
//   C5 a request is accepted within WAIT clocks and an accepted command is done within CMD clocks, unless a clear
//      that reaches the user comes first (no user waits forever; CMD is the longest command, 684 clocks, plus margin;
//      WAIT is the user's own dropped command and one command of the other, plus margin: the arbiter alternates
//      when both ask);
//   C6 no user sees a done in a clock where its own clear is high (A: clear_a; B: clear_a or clear_b).
// Prints PASS or FAIL (with the first few failed checks) and exits 0 or 1.
#include "Vergo_entropy_share.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <random>
#include <set>
#include <string>
#include <vector>

static Vergo_entropy_share* t;
static int fails = 0;
static void fail(unsigned long long clk, const std::string& m) {
    if (fails < 8) printf("CHECK FAIL clock %llu: %s\n", clk, m.c_str());
    fails++;
}
static bool nz(const VlWide<8>& w) { for (int i = 0; i < 8; i++) if (w[i]) return true; return false; }
static std::string hex(const VlWide<8>& w) { char b[80]; std::string s; for (int i = 7; i >= 0; i--) { snprintf(b, sizeof b, "%08x", w[i]); s += b; } return s; }

struct User {
    bool want = false, gen = false, pending = false; // a command held valid; GEN; accepted and awaiting done
    long done_n = 0, gens = 0;
    long since = 0, max_wait = 0, max_cmd = 0;       // clocks since the request or the accept; the largest seen
};
static const long CMD = 1024, WAIT = 2 * CMD + 64;

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    unsigned seed = argc > 1 ? unsigned(strtoul(argv[1], nullptr, 0)) : 1u;
    long clocks = argc > 2 ? strtol(argv[2], nullptr, 0) : 200000;
    long rate_a = argc > 3 ? strtol(argv[3], nullptr, 0) : 20000, rate_b = argc > 4 ? strtol(argv[4], nullptr, 0) : 5000;
    long gap = argc > 5 ? strtol(argv[5], nullptr, 0) : 64;
    std::mt19937 rng(seed);
    t = new Vergo_entropy_share;
    for (int i = 0; i < 8; i++) { t->a_material[i] = 0x11110000u + i; t->a_label[i] = 0xa0a00000u + i; t->b_material[i] = 0x22220000u + i; t->b_label[i] = 0xb0b00000u + i; }
    t->clk = 0; t->rst_n = 0; t->clear_a = 0; t->clear_b = 0; t->a_valid = t->b_valid = 0; t->a_gen = t->b_gen = 0;
    for (int i = 0; i < 4; i++) { t->clk = 0; t->eval(); t->clk = 1; t->eval(); }
    t->rst_n = 1;
    User u[2];
    bool seeded_any = false;
    std::set<std::string> seen;
    unsigned long long clk = 0;
    long clears = 0, clears_b = 0, words = 0;
    for (long c = 0; c < clocks; c++, clk++) {
        bool clr = (rng() % rate_a) == 0, clr_b = (rng() % rate_b) == 0;
        for (int k = 0; k < 2; k++) if (!u[k].want && !u[k].pending && (rng() % gap) == 0) {
            u[k].want = true; u[k].since = 0;
            u[k].gen = seeded_any && (rng() % 16) != 0;
        }
        t->clear_a = clr; t->clear_b = clr_b;
        t->a_valid = u[0].want; t->a_gen = u[0].gen; t->b_valid = u[1].want; t->b_gen = u[1].gen;
        t->clk = 0; t->eval();
        bool ready[2] = {bool(t->a_ready), bool(t->b_ready)}, done[2] = {bool(t->a_done), bool(t->b_done)};
        const VlWide<8>* word[2] = {&t->a_word, &t->b_word};
        if (t->fault) fail(clk, "C3 fault in the honest run");
        if (done[0] && clr) fail(clk, "C6 user A sees a done in its clear clock");
        if (done[1] && (clr || clr_b)) fail(clk, "C6 user B sees a done in its clear clock");
        for (int k = 0; k < 2; k++) {
            const char* n = k ? "B" : "A";
            if (nz(*word[k]) && !done[k]) fail(clk, std::string("C1 user ") + n + " sees a word outside its done clock");
            if (done[k] && !u[k].pending) fail(clk, std::string("C1 user ") + n + " gets a done with no command of its own in progress");
            if (done[k] && u[k].pending) {
                if (u[k].gen) {
                    std::string h = hex(*word[k]);
                    if (!nz(*word[k])) fail(clk, std::string("C2 user ") + n + " gets a zero GEN word");
                    else if (!seen.insert(h).second) fail(clk, std::string("C2 user ") + n + " gets a word delivered before: " + h.substr(0, 16));
                    u[k].gens++; words++;
                } else seeded_any = true;
                u[k].pending = false; u[k].done_n++;
                if (u[k].since > u[k].max_cmd) u[k].max_cmd = u[k].since;
            }
        }
        if (ready[0] && ready[1]) fail(clk, "C1 both users see ready in one clock");
        for (int k = 0; k < 2; k++) if (u[k].want && ready[k]) {
            u[k].want = false; u[k].pending = true;
            if (u[k].since > u[k].max_wait) u[k].max_wait = u[k].since;
            u[k].since = 0;
        }
        for (int k = 0; k < 2; k++) if (u[k].want || u[k].pending) {
            const char* n = k ? "B" : "A";
            u[k].since++;
            if (u[k].want && u[k].since == WAIT) fail(clk, std::string("C5 user ") + n + " request not accepted in " + std::to_string(WAIT) + " clocks");
            if (u[k].pending && u[k].since == CMD) fail(clk, std::string("C5 user ") + n + " command not done in " + std::to_string(CMD) + " clocks");
        }
        t->clk = 1; t->eval();
        if (clr) {                                  // clear_a aborts both users' commands (the die's flush)
            clears++;
            for (int k = 0; k < 2; k++) { u[k].want = false; u[k].pending = false; }
        } else if (clr_b) {                         // clear_b alone aborts only B's (the lease's wipe)
            clears_b++;
            u[1].want = false; u[1].pending = false;
        }
    }
    const long MIN = clocks / 20000;
    for (int k = 0; k < 2; k++) if (u[k].done_n < MIN) fail(clk, std::string("C4 user ") + (k ? "B" : "A") + " completed only " + std::to_string(u[k].done_n) + " commands");
    printf("entropy share: seed %u, %llu clocks, %ld clears (both), %ld clears of B alone; user A %ld commands (%ld GEN), user B %ld commands (%ld GEN); %ld distinct words\n",
           seed, clk, clears, clears_b, u[0].done_n, u[0].gens, u[1].done_n, u[1].gens, words);
    printf("longest wait for accept: A %ld, B %ld clocks (bound %ld); longest command: A %ld, B %ld clocks (bound %ld)\n",
           u[0].max_wait, u[1].max_wait, WAIT, u[0].max_cmd, u[1].max_cmd, CMD);
    printf("%s (%d check(s) failed)\n", fails ? "FAIL" : "PASS", fails);
    delete t;
    return fails ? 1 : 0;
}
