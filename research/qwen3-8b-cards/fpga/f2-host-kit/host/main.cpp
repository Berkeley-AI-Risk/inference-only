// rank_host: runs the Verilated stimulus bench (cut_pin_tb from host/gen_bench.py) whose
// pins are served by the two wrappers through rank_link.cpp. Standard Verilator timing loop.
#include "Vbench.h"
#include <verilated.h>
#include <memory>

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> context{new VerilatedContext};
    context->commandArgs(argc, argv);
    const std::unique_ptr<Vbench> bench{new Vbench{context.get(), "TOP"}};
    auto finished = [&] { return context->gotFinish(); };
    while (!finished()) {
        bench->eval();
        if (!bench->eventsPending()) break;
        context->time(bench->nextTimeSlot());
    }
    if (!finished()) {
        VL_PRINTF("HOST FAIL: bench stopped without $finish\n");
        return 1;
    }
    bench->final();
    return 0;
}
