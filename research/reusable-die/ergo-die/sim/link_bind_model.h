// link_bind_model.h: C++ copy of sim/link_bind_model.py, for the test benches. The hash of the die-link
// share binding (rtl/link_bind_hash.sv) and the binding's messages (rtl/link_share_bind.sv). A 256-bit word is eight
// uint32_t, [0] least significant (as Verilator's wide signals). `--model-kat FILE` of tb_link_bind_hash.cpp checks
// this copy against the Python model's vectors, so the three (Python, C++, RTL) are tied together by one file.
#pragma once
#include <array>
#include <cstdint>
#include <vector>
namespace lbm {
typedef std::array<uint32_t, 8> W;
static const uint64_t RC12[12] = {0x000000008000808Bull, 0x800000000000008Bull, 0x8000000000008089ull, 0x8000000000008003ull,
                                  0x8000000000008002ull, 0x8000000000000080ull, 0x000000000000800Aull, 0x800000008000000Aull,
                                  0x8000000080008081ull, 0x8000000000008080ull, 0x0000000080000001ull, 0x8000000080008008ull};
static const int ROT[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
static inline uint64_t rol(uint64_t v, int n) { return n ? (v << n) | (v >> (64 - n)) : v; }
static inline void keccak_p12(uint64_t a[25]) {
    for (int r = 0; r < 12; r++) {
        uint64_t c[5], d[5], b[25];
        for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        for (int x = 0; x < 5; x++) d[x] = c[(x + 4) % 5] ^ rol(c[(x + 1) % 5], 1);
        for (int i = 0; i < 25; i++) a[i] ^= d[i % 5];
        for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[x + 5 * y], ROT[x + 5 * y]);
        for (int i = 0; i < 25; i++) a[i] = b[i] ^ (~b[(i % 5 + 1) % 5 + 5 * (i / 5)] & b[(i % 5 + 2) % 5 + 5 * (i / 5)]);
        a[0] ^= RC12[r];
    }
}
// the sponge: kind 0..255, at least one word; zero words fill the last block
static inline W bind_hash(int kind, std::vector<W> w) {
    while (w.size() % 4) w.push_back(W{});
    uint64_t a[25] = {0};
    for (size_t off = 0; off < w.size(); off += 4) {
        bool last = off + 4 == w.size();
        for (int k = 0; k < 4; k++) for (int j = 0; j < 4; j++)
            a[4 * k + j] ^= uint64_t(w[off + k][2 * j]) | (uint64_t(w[off + k][2 * j + 1]) << 32);
        a[16] ^= (uint64_t(kind) << 8) | (uint64_t(last) << 3) | 4;
        keccak_p12(a);
    }
    W d;
    for (int j = 0; j < 4; j++) { d[2 * j] = uint32_t(a[j]); d[2 * j + 1] = uint32_t(a[j] >> 32); }
    return d;
}
enum { K_LEAF = 1, K_ROOT = 2, K_CHAIN = 3, K_TOKEN = 5 };
struct Ctx { uint32_t generation; int position, layer, stage, words; };
// {"LINK-SHARE-BIND1", 32'b0, kind, lane, origin, words, stage, layer, position[15:0], generation[31:0]}
static inline W header(int kind, int lane, int origin, const Ctx& c) {
    W h;
    h[0] = c.generation;
    h[1] = uint32_t(c.position & 0xffff) | (uint32_t(c.layer & 0xff) << 16) | (uint32_t(c.stage & 0xff) << 24);
    h[2] = uint32_t(c.words & 0xff) | (uint32_t(origin & 0xff) << 8) | (uint32_t(lane & 0xff) << 16) | (uint32_t(kind & 0xff) << 24);
    h[3] = 0;
    h[4] = 0x494e4431; h[5] = 0x52452d42; h[6] = 0x2d534841; h[7] = 0x4c494e4b;   // "LINK-SHARE-BIND1", first byte highest
    return h;
}
// share: the origin's `words` words in index order
static inline W leaf(int lane, int origin, const Ctx& c, const std::vector<W>& share) {
    int half = (c.words + 1) / 2;
    std::vector<W> m; m.push_back(header(K_LEAF, lane, origin, c));
    for (int i = 0; i < half; i++) { int k = lane * half + i; m.push_back(k < c.words ? share[k] : W{}); }
    return bind_hash(K_LEAF, m);
}
static inline W root(int origin, const Ctx& c, const W& chain, const std::vector<W>& share) {
    return bind_hash(K_ROOT, {header(K_ROOT, 0, origin, c), chain, leaf(0, origin, c, share), leaf(1, origin, c, share)});
}
static inline W chain_next(const std::vector<W>& roots) { return bind_hash(K_CHAIN, roots); }
static inline W chain_token(const W& chain, uint32_t token) { W t{}; t[0] = token; return bind_hash(K_TOKEN, {chain, t}); }
}
