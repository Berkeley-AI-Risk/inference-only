// Disposable simulator credentials from protected/sim/vault.sv.
// Use separate simulated boots so two admissions never share a nonce.
#include "issuer.hpp"
#include <fstream>

static void fixture(bool renew) {
    Issuer i;
    for (int j = 0; j < 8; ++j) i.authority[j] = 0xaf170401u + j;
    uint32_t id[] = {0x7118912a, 0xa008163e, 0xcf104155, 0xf10fe894};
    std::copy_n(id, 4, i.device_id);
    const uint32_t sid = renew ? 0x88720001 : 0x88710001;
    std::ofstream file(renew ? "renew.bin" : "continuous.bin", std::ios::binary);
    auto write = [&](const Frame &f) {
        check(bool(file.write(reinterpret_cast<const char*>(f.data()), f.size())), "write");
    };
    write(i.issue({sid, 0, 0, renew ? 800000u : 2000000u}));
    if (renew) write(i.issue({sid, 1, 800000, 2000000}, 750000));
    file.close();
    check(bool(file), "close");
}
int main() { fixture(false); fixture(true); }
