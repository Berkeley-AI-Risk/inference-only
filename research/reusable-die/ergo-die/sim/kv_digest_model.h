// kv_digest_model.h: bench-side model of rtl/ergo_kv_digest.sv.
// C++17 and OpenSSL only (EVP SHA3-256 is the independent reference for the RTL's Keccak). A TEST AID: nothing
// here is on the die. KV.md describes the tree.
//   leaf  = SHA3-256(0x00 | user | layer | kind | position (3 bytes, little-endian) | row (256 bytes))
//   node  = SHA3-256(0x01 | level | child0 | child1 | child2 | child3)
//   a leaf with no record is 32 zero bytes; a node whose four children are all zero is 32 zero bytes.
#ifndef KV_DIGEST_MODEL_H
#define KV_DIGEST_MODEL_H
#include <openssl/evp.h>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

namespace kvd {

typedef std::array<uint8_t, 32> Dig;
inline bool is_zero(const Dig& d) { for (uint8_t b : d) if (b) return false; return true; }

inline Dig sha3_256(const uint8_t* m, size_t n) {
    Dig d; unsigned int len = 0;
    EVP_MD_CTX* c = EVP_MD_CTX_new();
    EVP_DigestInit_ex(c, EVP_sha3_256(), nullptr);
    EVP_DigestUpdate(c, m, n);
    EVP_DigestFinal_ex(c, d.data(), &len);
    EVP_MD_CTX_free(c);
    return d;
}
// row: 256 bytes, byte k = bits [8k +: 8] of the 2,048-bit row
inline Dig leaf(int user, int layer, int kind, uint32_t pos, const uint8_t* row) {
    uint8_t m[263];
    m[0] = 0x00; m[1] = uint8_t(user); m[2] = uint8_t(layer); m[3] = uint8_t(kind);
    m[4] = uint8_t(pos); m[5] = uint8_t(pos >> 8); m[6] = uint8_t(pos >> 16);
    memcpy(m + 7, row, 256);
    return sha3_256(m, sizeof m);
}
inline Dig node(int level, const Dig c[4]) {
    if (is_zero(c[0]) && is_zero(c[1]) && is_zero(c[2]) && is_zero(c[3])) return Dig{};
    uint8_t m[130];
    m[0] = 0x01; m[1] = uint8_t(level);
    for (int i = 0; i < 4; i++) memcpy(m + 2 + 32 * i, c[i].data(), 32);
    return sha3_256(m, sizeof m);
}
inline int clog4(long n) { int d = 0; long c = 1; while (c < n) { c *= 4; d++; } return d; }

// A fixed-depth 4-ary tree over 4^depth leaves, kept level by level so that one leaf change costs `depth` hashes.
struct Tree {
    int depth = 0;
    std::vector<std::vector<Dig>> lv;                 // lv[0] = leaves, lv[depth] = {root}
    explicit Tree(int d = 0) { reset(d); }
    void reset(int d) {
        depth = d; lv.assign(d + 1, {});
        size_t n = size_t(1) << (2 * d);
        for (int l = 0; l <= d; l++) { lv[l].assign(n, Dig{}); n >>= 2; }
    }
    void set(size_t j, const Dig& x) {
        lv[0][j] = x;
        for (int l = 1; l <= depth; l++) { j >>= 2; lv[l][j] = node(l, &lv[l - 1][4 * j]); }
    }
    const Dig& get(size_t j) const { return lv[0][j]; }
    Dig root() const { return lv[depth][0]; }
};

// The scan of one stream at one position, as ergo_kv_path lays it out.
struct Scan {
    bool glob; uint32_t pos, win;
    uint32_t len() const { return glob ? pos + 1 : (pos + 1 < win ? pos + 1 : win); }
    uint32_t jn() const { return glob ? pos : (pos & (win - 1)); }                  // the newest record's index
    bool full() const { return !glob && pos + 1 >= win; }
    uint32_t vic() const { return (pos + 1) & (win - 1); }                           // the index written next
    uint32_t pos_of(uint32_t j) const {                                              // the position of record j
        if (glob) return j;
        uint32_t base = pos & ~(win - 1);
        return j <= jn() ? base + j : base + j - win;
    }
};

}  // namespace kvd
#endif
