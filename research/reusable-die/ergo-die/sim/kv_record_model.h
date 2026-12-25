// kv_record_model.h: bench-side model of the die's K/V records.
// C++17 and OpenSSL only; no Verilator types. It is a TEST AID: it makes the records a die would have written,
// so a bench can PREFILL a context and start a run at position N. Nothing here is on the die.
//
// What it models (rtl/ergo_kv_record.sv, 20-bit positions, and the unchanged hardened kv_record_kdf):
//   record_key   the KDF key that kv_record_kdf derives from kv_entropy_seed_emulation and the rank
//   work_key the key the records are sealed under: ergo_kv_ctx derives it from the KDF key, the rank
//                and the always-on epoch (the count of key setups since power-on) at every key setup
//   seal         one record: 5 beats of 64 bytes, byte for byte what ergo_kv_seal writes
//   open         the opener's decision on a record (AES-256-GCM tag, clear header, zero tail, check block)
//   place        where a position's record lies in its region (ring on a sliding layer)
// Checked against the RTL by sim/tb_kv_path.cpp: every record the die wrote
// equals seal() byte for byte, the key equals the die's, and a context made of seal()'s records decodes on.
//
// RULES A PREFILL MUST KEEP
//  0 Working key. Records are sealed under work_key(record_key(seed, rank, draw), rank, epoch). epoch is
//    the number of key setups since POWER-ON (the model's construction), not since reset: a setup is a bind while no
//    slot is bound (the first bind after reset, after a wipe, after permit loss, after a fault, or after the last slot
//    was released). The test tops show the die's epoch as tb_key_epoch.
//  1 Key. record_key(seed, rank, draw): draw 0 is the key after reset. Every revocation episode (wipe rising,
//    permit falling, a K/V fault) draws again: draw 1, 2, ... (one more if the episode begins in the single clock
//    in which the KDF is requesting, two clocks after reset release or after an earlier episode began; a bench that
//    wipes there should compare with the die's key). Prefill AFTER the last wipe of the bench's start-up, or
//    count the draws. The emulation seed is not entropy: this works only because the bench knows the seed.
//  2 Generation. Records carry the generation of the bind UNDER WHICH THE RUN THEN READS THEM: the k-th accepted
//    bind since reset (any user slot) gets generation k (bind_generation(k - 1)); it survives wipe and permit
//    loss and returns to 0 only at reset. A record with any other generation fails its header check: kv_fault.
//  3 Rank, slot, layer, kind, position are in the nonce and the header: a record is valid only at the die
//    (rank), user slot, layer, kind (0 = K, 1 = V) and position it was sealed for, and only at that position's
//    place in the region (the opener checks each record against the place it was read from).
//  4 Order does not matter. Each record is a function of (key, generation, rank, slot, layer, kind, position,
//    row) only. K and V of a position may be sealed in either order and positions in any order; the die itself
//    always writes K then V. What must hold is that EVERY record the run will read is there: on a sliding layer
//    the last min(N, WIN) positions, on a global layer positions 0 .. N - 1.
//  5 The sealer's position counters. ergo_kv_seal admits a position only if it equals next_position[slot][layer]
//    (0 after a bind, +1 per sealed position); anything else is kv_fault. A die therefore reaches position N only
//    by decoding 0 .. N - 1. A bench that starts at N must, after the bind, set next_position[slot][layer] = N
//    for every layer by a simulator backdoor (sim/kv_prefill.vlt makes the variable writable in Verilator;
//    write it while the path is idle). The RTL has no port for this and must not get one.
//  6 Never prefill a position the run will then write: the die would seal it again under the same nonce.
#ifndef KV_RECORD_MODEL_H
#define KV_RECORD_MODEL_H
#include <openssl/evp.h>
#include <array>
#include <cstdint>
#include <cstring>

namespace kvrec {

constexpr int ROW_WORDS = 128, ROW_BYTES = 256, BEATS = 5, BEAT_BYTES = 64, RECORD_BYTES = 320;
constexpr uint32_t POSITIONS = 1u << 20;          // ergo_kv_pkg::POSW = 20
typedef std::array<uint8_t, 32> Key;
typedef std::array<uint8_t, RECORD_BYTES> Record; // beat b = bytes 64 b .. 64 b + 63; byte j of a beat = bits [8j +: 8]

// The 256-bit seed is given as 32 bytes, byte 0 = bits [255:248] of kv_entropy_seed_emulation.
// seed_words gives the same value as 8 words, word 0 = bits [31:0] (the order of a Verilator wide port).
inline void seed_words(const uint8_t seed[32], uint32_t w[8]) {
    for (int i = 0; i < 8; i++)
        w[i] = uint32_t(seed[28 - 4 * i]) << 24 | uint32_t(seed[29 - 4 * i]) << 16 | uint32_t(seed[30 - 4 * i]) << 8 | seed[31 - 4 * i];
}
inline void aes256_block(const uint8_t key[32], const uint8_t in[16], uint8_t out[16]) {
    EVP_CIPHER_CTX* c = EVP_CIPHER_CTX_new(); int n = 0;
    EVP_EncryptInit_ex(c, EVP_aes_256_ecb(), nullptr, key, nullptr);
    EVP_CIPHER_CTX_set_padding(c, 0);
    EVP_EncryptUpdate(c, out, &n, in, 16);
    EVP_CIPHER_CTX_free(c);
}
// kv_record_kdf with the emulated entropy source: E = seed XOR draw (in the low 64 bits),
// key = AES-256_E("KVRK" 01 rank 00 0^72) || AES-256_E("KVRK" 01 rank 01 0^72).
inline Key record_key(const uint8_t seed[32], int rank, uint64_t draw = 0) {
    uint8_t e[32], b[16] = {0x4b, 0x56, 0x52, 0x4b, 0x01, uint8_t(rank & 7)};
    memcpy(e, seed, 32);
    for (int k = 0; k < 8; k++) e[31 - k] ^= uint8_t(draw >> (8 * k));
    Key key;
    b[6] = 0; aes256_block(e, b, key.data());
    b[6] = 1; aes256_block(e, b, key.data() + 16);
    return key;
}
// the working key of one key setup. KW = AES-256_KK(B0) || AES-256_KK(B1),
// Bi = "KVWK" 01 rank i epoch(big-endian u32) 0^40 (ergo_kv_pkg::work_blocks): bytes 0-3, 4, 5, 6, 7-10, 11-15.
inline Key work_key(const Key& kdf_key, int rank, uint32_t epoch) {
    uint8_t b[16] = {0x4b, 0x56, 0x57, 0x4b, 0x01, uint8_t(rank & 7)};
    for (int k = 0; k < 4; k++) b[7 + k] = uint8_t(epoch >> (24 - 8 * k));   // bytes 7..10, as the RTL's work_blocks
    Key key;
    b[6] = 0; aes256_block(kdf_key.data(), b, key.data());
    b[6] = 1; aes256_block(kdf_key.data(), b, key.data() + 16);
    return key;
}
// the key check value of a KDF key (ergo_kv_ctx G2): the first 8 bytes of AES-256_KK("KVCK" 0^96).
inline uint64_t key_check(const Key& kdf_key) {
    uint8_t b[16] = {0x4b, 0x56, 0x43, 0x4b}, o[16]; aes256_block(kdf_key.data(), b, o);
    uint64_t v = 0; for (int k = 0; k < 8; k++) v = v << 8 | o[k];
    return v;
}
// The generation of the next bind when `binds_before` binds were accepted since reset (all user slots together).
inline uint32_t bind_generation(uint32_t binds_before) { return binds_before + 1; }

// Row words to bytes: word i is bytes 2i (low) and 2i + 1, i.e. bits [16i +: 16] of the 2048-bit row.
inline void row_bytes(const uint16_t row[ROW_WORDS], uint8_t out[ROW_BYTES]) {
    for (int i = 0; i < ROW_WORDS; i++) { out[2 * i] = uint8_t(row[i]); out[2 * i + 1] = uint8_t(row[i] >> 8); }
}
inline void header(uint32_t generation, int rank, int slot, int layer, int kind, uint32_t position, uint8_t h[16]) {
    memset(h, 0, 16);
    for (int k = 0; k < 4; k++) h[k] = uint8_t(generation >> (8 * k));
    h[4] = uint8_t(layer); h[6] = uint8_t(kind & 1);
    h[8] = uint8_t(rank & 7); h[9] = uint8_t(slot);
    h[12] = uint8_t(position); h[13] = uint8_t(position >> 8); h[14] = uint8_t((position >> 16) & 0xf);
}
// "KV" || generation (big-endian) || {0, position[19:16], rank[2:0]} || layer || position[15:0] || slot || kind
inline void nonce(uint32_t generation, int rank, int slot, int layer, int kind, uint32_t position, uint8_t n[12]) {
    n[0] = 0x4b; n[1] = 0x56;
    for (int k = 0; k < 4; k++) n[2 + k] = uint8_t(generation >> (24 - 8 * k));
    n[6] = uint8_t((rank & 7) | (((position >> 16) & 0xf) << 3)); n[7] = uint8_t(layer);
    n[8] = uint8_t(position >> 8); n[9] = uint8_t(position);
    n[10] = uint8_t(slot); n[11] = uint8_t(kind & 1);
}
inline void gf_mul(const uint8_t* X, const uint8_t* Y, uint8_t* Z) {     // GCM's field, Z may be X or Y
    uint8_t z[16] = {0}, v[16]; memcpy(v, Y, 16);
    for (int i = 0; i < 128; i++) {
        if ((X[i / 8] >> (7 - i % 8)) & 1) for (int k = 0; k < 16; k++) z[k] ^= v[k];
        int lsb = v[15] & 1;
        for (int k = 15; k > 0; k--) v[k] = uint8_t((v[k] >> 1) | (v[k - 1] << 7));
        v[0] >>= 1;
        if (lsb) v[0] ^= 0xe1;
    }
    memcpy(Z, z, 16);
}
// The K14 check block (the 17th plaintext block): a keyed polynomial of the row under M = AES_key(0^127 1),
// started at the position, then multiplied by the record's own MAC key Mn = AES_key(nonce || 19) and
// passed through AES_key with its first two bytes set to FF (not affine in the row), upper 8 bytes
// kept; and the public fold of the row with the position (lower 8 bytes).
inline void check_block(const uint8_t key[32], const uint8_t row[ROW_BYTES], uint32_t position, const uint8_t iv[12],
                        uint8_t chk[16]) {
    uint8_t one[16] = {0}, M[16], Y[16] = {0}, ctr[16], Mn[16];
    one[15] = 1; aes256_block(key, one, M);
    memcpy(ctr, iv, 12); ctr[12] = 0; ctr[13] = 0; ctr[14] = 0; ctr[15] = 19; aes256_block(key, ctr, Mn);
    Y[13] = uint8_t((position >> 16) & 0xf); Y[14] = uint8_t(position >> 8); Y[15] = uint8_t(position);
    for (int i = 0; i < 16; i++) { for (int k = 0; k < 16; k++) Y[k] ^= row[16 * i + k]; gf_mul(Y, M, Y); }
    gf_mul(Y, Mn, Y);
    // mac = the first 8 bytes of AES-256_key(FF FF || bytes 2..15 of Y16 . Mn).
    uint8_t mo[16]; Y[0] = 0xff; Y[1] = 0xff; aes256_block(key, Y, mo);
    memcpy(chk, mo, 8);
    uint64_t a = position;
    for (int j = 0; j < 32; j++) {
        uint64_t c = 0; for (int k = 0; k < 8; k++) c |= uint64_t(row[8 * j + k]) << (8 * k);
        a ^= j == 0 ? c : ((c << j) | (c >> (64 - j)));
    }
    for (int k = 0; k < 8; k++) chk[8 + k] = uint8_t(a >> (56 - 8 * k));
}
// One record as ergo_kv_seal writes it. Layout: bytes 0..255 the encrypted row (beats 0..3), 256..271 the GCM tag,
// 272..287 the encrypted check block, 288..303 the clear header (the AAD), 304..319 zero (beat 4).
inline Record seal(const Key& key, uint32_t generation, int rank, int slot, int layer, int kind, uint32_t position,
                   const uint16_t row[ROW_WORDS]) {
    uint8_t pt[272], ct[272], hdr[16], iv[12]; int n = 0;
    header(generation, rank, slot, layer, kind, position, hdr); nonce(generation, rank, slot, layer, kind, position, iv);
    row_bytes(row, pt); check_block(key.data(), pt, position, iv, pt + 256);
    Record r{};
    EVP_CIPHER_CTX* c = EVP_CIPHER_CTX_new();
    EVP_EncryptInit_ex(c, EVP_aes_256_gcm(), nullptr, key.data(), iv);
    EVP_EncryptUpdate(c, nullptr, &n, hdr, 16);
    EVP_EncryptUpdate(c, ct, &n, pt, 272);
    EVP_EncryptFinal_ex(c, ct + n, &n);
    EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_GCM_GET_TAG, 16, r.data() + 256);
    EVP_CIPHER_CTX_free(c);
    memcpy(r.data(), ct, 256); memcpy(r.data() + 272, ct + 256, 16); memcpy(r.data() + 288, hdr, 16);
    return r;
}
// The opener's decision for a record read as (generation, rank, slot, layer, kind, position).
// 0 = accepted, row filled. 1 = clear header differs, 2 = tail not zero, 3 = GCM tag, 4 = check block.
inline int open(const Key& key, uint32_t generation, int rank, int slot, int layer, int kind, uint32_t position,
                const Record& r, uint16_t row[ROW_WORDS]) {
    uint8_t ct[272], pt[272], hdr[16], iv[12], chk[16]; int n = 0;
    header(generation, rank, slot, layer, kind, position, hdr); nonce(generation, rank, slot, layer, kind, position, iv);
    if (memcmp(r.data() + 288, hdr, 16)) return 1;
    for (int k = 304; k < 320; k++) if (r[k]) return 2;
    memcpy(ct, r.data(), 256); memcpy(ct + 256, r.data() + 272, 16);
    EVP_CIPHER_CTX* c = EVP_CIPHER_CTX_new();
    EVP_DecryptInit_ex(c, EVP_aes_256_gcm(), nullptr, key.data(), iv);
    EVP_DecryptUpdate(c, nullptr, &n, hdr, 16);
    EVP_DecryptUpdate(c, pt, &n, ct, 272);
    EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_GCM_SET_TAG, 16, (void*)(r.data() + 256));
    int ok = EVP_DecryptFinal_ex(c, pt + n, &n);
    EVP_CIPHER_CTX_free(c);
    if (ok <= 0) return 3;
    check_block(key.data(), pt, position, iv, chk);
    if (memcmp(chk, pt + 256, 16)) return 4;
    for (int i = 0; i < ROW_WORDS; i++) row[i] = uint16_t(pt[2 * i] | (pt[2 * i + 1] << 8));
    return 0;
}
// The fields a record's clear header names (what a bench reads off a written record).
struct Fields { uint32_t generation; int rank, slot, layer, kind; uint32_t position; };
inline Fields header_fields(const Record& r) {
    const uint8_t* h = r.data() + 288;
    return Fields{uint32_t(h[0]) | uint32_t(h[1]) << 8 | uint32_t(h[2]) << 16 | uint32_t(h[3]) << 24, h[8], h[9], h[4], h[6],
                  uint32_t(h[12]) | uint32_t(h[13]) << 8 | uint32_t(h[14]) << 16 | uint32_t(h[15]) << 24};
}

// ---- Where records lie (rtl/ergo_kv_path.sv). A region is the records of one (layer, kind, user), `base` its
// first beat address, the same on every lane. Record index j: the position on a global layer, position mod WIN
// on a sliding layer (a ring: position p overwrites p - WIN). Record j is on lane j mod N_LANES, its 5 beats at
// addresses base + 5 * (j / N_LANES) + 0 .. 4.
struct Place { int lane; uint32_t addr; };        // addr = the address of beat 0
inline uint32_t record_index(bool global, uint32_t position, uint32_t win) { return global ? position : position % win; }
inline Place place(uint32_t base, bool global, uint32_t position, uint32_t win, int n_lanes) {
    uint32_t j = record_index(global, position, win);
    return Place{int(j % uint32_t(n_lanes)), base + 5 * (j / uint32_t(n_lanes))};
}
// The records of the region the die reads for the token at `position` (reg_len): position + 1 on a global layer,
// min(position + 1, WIN) on a sliding layer. The newest one (the token's own) is not read from memory.
inline uint32_t region_records(bool global, uint32_t position, uint32_t win) {
    return global || position + 1 < win ? position + 1 : win;
}
// Beat b of a record as 16 words, word 0 = bits [31:0] of the 512-bit beat.
inline void beat_words(const Record& r, int b, uint32_t w[16]) {
    for (int j = 0; j < 16; j++) {
        const uint8_t* p = r.data() + 64 * b + 4 * j;
        w[j] = uint32_t(p[0]) | uint32_t(p[1]) << 8 | uint32_t(p[2]) << 16 | uint32_t(p[3]) << 24;
    }
}
}  // namespace kvrec
#endif
