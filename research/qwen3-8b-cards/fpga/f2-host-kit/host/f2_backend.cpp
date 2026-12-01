// F2 backend: OCL AXI4-Lite of each card's CL through the AWS FPGA management library
// (aws-fpga sdk/userspace: fpga_mgmt.h, fpga_pci.h). Slot 0 = side A, slot 1 = side B.
// Not compiled on the Mac; written against the documented API:
//   int fpga_mgmt_init(void);
//   int fpga_pci_attach(int slot_id, int pf_id, int bar_id, uint32_t flags, pci_bar_handle_t *handle);
//   int fpga_pci_peek(pci_bar_handle_t handle, uint64_t offset, uint32_t *value);
//   int fpga_pci_poke(pci_bar_handle_t handle, uint64_t offset, uint32_t value);
//   int fpga_pci_detach(pci_bar_handle_t handle);
// OCL is the CL's AXI-Lite slave on the application PF, BAR0 (FPGA_APP_PF, APP_PF_BAR0).
#include "regs.h"
#include <fpga_mgmt.h>
#include <fpga_pci.h>
#include <cstdio>
#include <cstdlib>

namespace {
[[noreturn]] void fail(const char* what, int slot, uint64_t offset, int rc) {
    std::fprintf(stderr, "HOST FAIL: %s slot %d offset 0x%llx rc %d\n", what, slot,
                 static_cast<unsigned long long>(offset), rc);
    std::exit(5);
}

void init_once() {
    static bool done = false;
    if (done) return;
    int rc = fpga_mgmt_init();
    if (rc) fail("fpga_mgmt_init", -1, 0, rc);
    done = true;
}

class F2Side : public SideRegs {
public:
    explicit F2Side(int slot) : slot(slot) {
        init_once();
        int rc = fpga_pci_attach(slot, FPGA_APP_PF, APP_PF_BAR0, 0, &bar);
        if (rc) fail("fpga_pci_attach", slot, 0, rc);
    }
    ~F2Side() override { fpga_pci_detach(bar); }
    uint32_t read32(uint32_t a) override {
        uint32_t v = 0;
        int rc = fpga_pci_peek(bar, a, &v);
        if (rc) fail("fpga_pci_peek", slot, a, rc);
        return v;
    }
    void write32(uint32_t a, uint32_t v) override {
        int rc = fpga_pci_poke(bar, a, v);
        if (rc) fail("fpga_pci_poke", slot, a, rc);
    }
private:
    int slot;
    pci_bar_handle_t bar = PCI_BAR_HANDLE_INIT;
};
}

// Side A on slot 0 and side B on slot 1; RANK_SLOT_A / RANK_SLOT_B override.
std::unique_ptr<SideRegs> open_side(int side) {
    const char* env = std::getenv(side ? "RANK_SLOT_B" : "RANK_SLOT_A");
    return std::make_unique<F2Side>(env ? std::atoi(env) : side);
}
const char* backend_name() { return "F2"; }
uint64_t sim_host_cycles() { return 0; }
int sim_target_ratio() { return 0; }
