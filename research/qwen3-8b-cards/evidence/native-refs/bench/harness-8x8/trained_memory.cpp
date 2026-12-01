// Simulation-only access to the sealed fixture and independent plaintext reference.
#include <svdpi.h>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

static_assert(sizeof(svBitVecVal) == 4, "DPI word width");

namespace {
class Image {
public:
    explicit Image(const char *name) {
        const char *path = std::getenv(name);
        fd = path ? open(path, O_RDONLY) : -1;
        struct stat st{};
        if (fd < 0 || fstat(fd, &st)) {
            std::fprintf(stderr, "Cannot open fixture named by %s\n", name);
            std::abort();
        }
        size = static_cast<uint64_t>(st.st_size);
    }
    ~Image() { close(fd); }
    void read(uint64_t address, uint8_t *out, size_t count) const {
        if (address > size || count > size - address ||
            pread(fd, out, count, static_cast<off_t>(address)) != static_cast<ssize_t>(count)) {
            std::fprintf(stderr, "Fixture read failed at %llu for %zu bytes\n",
                         static_cast<unsigned long long>(address), count);
            std::abort();
        }
    }
    uint64_t size;
private:
    int fd;
};

template<size_t N>
void pack_le(const std::array<uint8_t, N>& input, svBitVecVal *out) {
    for (size_t i = 0; i < N; i += 4) {
        out[i / 4] = uint32_t(input[i]) | uint32_t(input[i + 1]) << 8 |
                     uint32_t(input[i + 2]) << 16 | uint32_t(input[i + 3]) << 24;
    }
}
}

extern "C" void rank_lab_key(svBitVecVal *key) {
    static Image file("RANK_LAB_KEY");
    if (file.size != 32) std::abort();
    std::array<uint8_t, 32> bytes{}, reversed{};
    file.read(0, bytes.data(), bytes.size());
    for (size_t i = 0; i < bytes.size(); ++i) reversed[i] = bytes[31 - i];
    pack_le(reversed, key);
}

extern "C" void rank_memory_beat(svBit metadata, unsigned long long address, svBitVecVal *beat) {
    static Image weights("RANK_CIPHERTEXT"), roots("RANK_TAGGED_ROOTS");
    std::array<uint8_t, 64> bytes{};
    (metadata ? roots : weights).read(address, bytes.data(), bytes.size());
    pack_le(bytes, beat);
}

extern "C" void rank_reference_operand(unsigned token, unsigned index, svBitVecVal *operand) {
    static Image model("RANK_PLAINTEXT");
    constexpr uint64_t embedding_base = 7574978560ULL;
    if (token >= 151936 || index >= 512) std::abort();
    std::array<uint8_t, 16> bytes{};
    model.read(embedding_base + uint64_t(token) * 8192 + index * bytes.size(), bytes.data(), bytes.size());
    pack_le(bytes, operand);
}
