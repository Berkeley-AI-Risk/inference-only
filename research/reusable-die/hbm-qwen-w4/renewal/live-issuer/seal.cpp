// Trusted child of the synthetic issuer. Input is one internal 72-byte packet.
// Use the same OpenSSL wire-format routine as the existing simulation.
#include <string>
#include "issuer.hpp"

int main() {
    Byte request[72];
    if (std::fread(request, 1, sizeof request, stdin) != sizeof request ||
        std::fgetc(stdin) != EOF || std::ferror(stdin)) return 1;
    auto read_le = [&](int offset, int length) {
        uint64_t x = 0;
        for (int i = 0; i < length; ++i)
            x |= uint64_t(request[offset + i]) << (8 * i);
        return x;
    };
    Issuer card;
    for (int i = 0; i < 8; ++i) card.authority[i] = uint32_t(read_le(i * 4, 4));
    for (int i = 0; i < 4; ++i) card.device_id[i] = uint32_t(read_le(32 + i * 4, 4));
    Grant grant{uint32_t(read_le(48, 4)), uint32_t(read_le(52, 4)),
                read_le(56, 8), read_le(64, 8)};
    // The durable ledger has already checked the chain and reserved this tuple.
    auto wire = renewal_fixture::seal(card, grant, -1);
    return std::fwrite(wire.data(), 1, wire.size(), stdout) == wire.size() &&
           std::fflush(stdout) == 0 ? 0 : 1;
}
