// Register access to one wrapper (one side of the split rank). Addresses are byte offsets
// into the wrapper's AXI4-Lite space (hw/README.md, PLAN.md register table).
#pragma once
#include <cstdint>
#include <memory>

struct SideRegs {
    virtual ~SideRegs() = default;
    virtual uint32_t read32(uint32_t address) = 0;
    virtual void write32(uint32_t address, uint32_t value) = 0;
};

// Backend factory: side 0 = A, 1 = B. SIM: both wrappers Verilated in this process.
// F2: slot 0 = A, slot 1 = B through the AWS FPGA management library.
std::unique_ptr<SideRegs> open_side(int side);
const char* backend_name();

namespace reg {
constexpr uint32_t ID = 0x000, INFO = 0x004, CTRL = 0x008, STATUS = 0x00C, CYCLE_LO = 0x010,
                   CYCLE_HI = 0x014, IN_BITS = 0x018, OUT_BITS = 0x01C, PEER_IN_BITS = 0x020,
                   PEER_OUT_BITS = 0x024, PROBE_BITS = 0x028, IN = 0x1000, OUT = 0x4000,
                   PEER_IN = 0x6000, PEER_OUT = 0x7000, PROBE = 0x8000;
constexpr uint32_t ID_VALUE = 0x52414E4B;
}
