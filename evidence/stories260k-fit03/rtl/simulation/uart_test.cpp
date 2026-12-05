#include "Vstories260k_service.h"
#include <cstdint>
#include <deque>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// Byte-level stimuli enter and leave through the two serial pins. The test
// format is "send HEX", "expect HEX CLOCK_BUDGET", "idle CLOCKS", or "reset".
class UartBench {
    static constexpr int period = 234;
    Vstories260k_service chip;
    int bit_age = -1;
    unsigned byte = 0;
    std::deque<unsigned> received;
public:
    uint64_t clocks = 0;
    void tick(bool pin = true) {
        chip.uart_rx = pin;
        chip.clk = 0; chip.eval();
        chip.clk = 1; chip.eval(); ++clocks;
        if (bit_age < 0 && !chip.uart_tx) { bit_age = 0; byte = 0; }
        if (bit_age < 0) return;
        if (bit_age % period == period/2) {
            int bit = bit_age / period;
            if (bit == 0 && chip.uart_tx) throw std::runtime_error("bad start");
            if (bit >= 1 && bit <= 8) byte |= unsigned(chip.uart_tx) << (bit-1);
            if (bit == 9) {
                if (!chip.uart_tx) throw std::runtime_error("bad stop");
                received.push_back(byte);
            }
        }
        if (++bit_age == 10*period) bit_age = -1;
    }
    void idle(uint64_t count) { while (count--) tick(); }
    void reset() {
        chip.rst_n = 0; idle(4); chip.rst_n = 1; idle(8);
        received.clear(); bit_age = -1;
    }
    void send(const std::vector<unsigned>& frame) {
        for (auto value : frame) {
            for (int bit = 0; bit < 10; bit++) {
                bool pin = bit == 9 || (bit > 0 && ((value >> (bit-1)) & 1));
                for (int i = 0; i < period; i++) tick(pin);
            }
        }
    }
    void expect(const std::vector<unsigned>& frame, uint64_t budget) {
        uint64_t deadline = clocks + budget;
        while (received.size() < frame.size() && clocks < deadline) tick();
        for (auto wanted : frame) {
            if (received.empty()) throw std::runtime_error("UART timeout");
            unsigned got = received.front(); received.pop_front();
            if (got != wanted) throw std::runtime_error("wrong byte: expected " +
                std::to_string(wanted) + ", received " + std::to_string(got));
        }
        idle(2*period);
        if (!received.empty()) throw std::runtime_error("unexpected extra UART byte");
    }
};

static std::vector<unsigned> bytes(const std::string& hex) {
    if (hex.empty() || hex.size()%2) throw std::runtime_error("malformed hex");
    std::vector<unsigned> result;
    for (size_t i = 0; i < hex.size(); i += 2)
        result.push_back(std::stoul(hex.substr(i, 2), nullptr, 16));
    return result;
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    UartBench bench;
    std::string line;
    try {
        bench.reset();
        while (std::getline(std::cin, line)) {
            std::istringstream in(line);
            std::string op, hex; uint64_t count;
            in >> op;
            if (op == "reset") bench.reset();
            else if (op == "send" && in >> hex) bench.send(bytes(hex));
            else if (op == "idle" && in >> count) bench.idle(count);
            else if (op == "expect" && in >> hex >> count) bench.expect(bytes(hex), count);
            else throw std::runtime_error("unknown workload line");
        }
        std::cout << "PASS sampled UART workload, " << bench.clocks << " clocks\n";
    } catch (const std::exception& ex) {
        std::cerr << "at clock " << bench.clocks << ", " << line << ": " << ex.what() << "\n";
        return 1;
    }
}
