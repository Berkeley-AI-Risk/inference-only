// tb_layout_bind: reset, run until ok or bad, print the verdict and the clock count.
//   tb ok | tb bad        exit 0 when the result is the one named; a second reset must give the same verdict, and
//                         with `ok` two more passes must stay ok (the die repeats the check while it runs)
//   tb poke | tb vpoke    ok first; then one register changed (poke: ROM word POKE_IDX's register; vpoke: the vector
//                         path's copy of field 12): exit 0 when a later pass ends `bad` (and `ok` falls)
#include "Vlayout_bind_top.h"
#include "verilated.h"
#include <cstdio>
#include <cstring>
static Vlayout_bind_top* t;
static void tick() { t->clk = 0; t->eval(); t->clk = 1; t->eval(); }
int main(int argc, char** argv) {
    t = new Vlayout_bind_top;
    const char* want = argc > 1 ? argv[1] : "ok";
    const bool pk = !strcmp(want, "poke") || !strcmp(want, "vpoke");
    t->poke = 0; t->vpoke = 0;
    int verdict[2] = {0, 0}, clocks[2] = {0, 0}; bool both = false;
    for (int pass = 0; pass < 2; pass++) {
        t->rst_n = 0; for (int i = 0; i < 4; i++) tick();
        t->rst_n = 1;
        int c = 0;
        while (c < 100000 && !t->ok && !t->bad) { tick(); c++; }
        for (int i = 0; i < 200; i++) { tick(); if (t->ok && t->bad) both = true; }
        verdict[pass] = t->ok ? 1 : t->bad ? 2 : 0; clocks[pass] = c;
    }
    printf("layout bind: verdict %s after %d clocks; after a second reset %s after %d clocks\n",
           verdict[0] == 1 ? "ok" : verdict[0] == 2 ? "bad" : "none", clocks[0], verdict[1] == 1 ? "ok" : verdict[1] == 2 ? "bad" : "none", clocks[1]);
    bool pass;
    if (!pk) {
        int w = !strcmp(want, "ok") ? 1 : 2;
        pass = verdict[0] == w && verdict[1] == w && !both;
        if (w == 1) {          // two more passes (about 1,570 clocks each) stay ok
            for (int i = 0; i < 3400; i++) { tick(); if (!t->ok || t->bad) pass = false; }
            printf("two more passes: %s\n", t->ok && !t->bad ? "still ok" : "NOT ok");
        }
    } else {
        pass = verdict[0] == 1 && verdict[1] == 1;
        if (!strcmp(want, "poke")) { t->poke = 1; tick(); t->poke = 0; } else { t->vpoke = 1; tick(); t->vpoke = 0; }
        int c = 0;
        while (c < 4000 && !t->bad) { tick(); c++; }
        printf("after %s: %s %d clocks later (ok %d)\n", want, t->bad ? "bad" : "still not bad", c, int(t->ok));
        pass = pass && t->bad && !t->ok;
    }
    printf("%s\n", pass ? "PASS" : "FAIL");
    return pass ? 0 : 1;
}
