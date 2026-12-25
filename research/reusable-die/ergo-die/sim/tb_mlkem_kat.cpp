// tb_mlkem_kat: the die's ML-KEM-1024 engine (rtl/ergo_mlkem1024_seq.sv,
// with ergo_mlkem_ntt and ergo_mlkem_keccak1600) against OpenSSL 3 and the NIST ACVP-Server ML-KEM-1024 vectors.
//   Vergo_mlkem1024_seq ACVP_TXT [N_RANDOM]
// 1. N_RANDOM (default 20) OpenSSL round trips on fresh random inputs: RTL KeyGen(d, z) ek == OpenSSL ek
//    (OSSL_PKEY_PARAM_ML_KEM_SEED = d || z), RTL Encaps(ek, m) ct and K == OpenSSL (OSSL_KEM_PARAM_IKME = m),
//    RTL Decaps of that ct == K, RTL Decaps of ct with one random byte changed == OpenSSL's implicit rejection,
//    the two Decaps in the same number of clocks.
// 2. ACVP keyGen (25): ek from KeyGen(d, z) equals the vector's ek; the resident dk (vec_s encoded with
//    ByteEncode_12, H(ek), z, read through Verilator's public access) equals the vector's dk.
// 3. ACVP encapsulation (25): Encaps(ek, m) gives the vector's c and k.
// 4. ACVP decapsulation (10, five "modified ciphertext"): the engine decapsulates only under its own resident dk, so
//    the test loads the vector's ek (Encaps with a throwaway m sets t_hat, rho and H(ek) as a KeyGen would), then
//    writes s_hat and z of the vector's dk into the engine through the public access (TEST BACKDOOR, not a port of
//    the RTL), then Decaps(c): K must equal the vector's k (valid and rejected alike).
// 5. ACVP encapsulationKeyCheck (10): Encaps faults (FIPS 203 7.2 modulus check) exactly on the invalid ek.
//    decapsulationKeyCheck (10) is not applicable (the engine never imports a dk) and is counted as skipped.
#include "Vergo_mlkem1024_seq.h"
#include "Vergo_mlkem1024_seq___024root.h"
#include "verilated.h"
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>
#include <openssl/rand.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

static int g_pass = 0, g_fail = 0;
#define CHECK(cond, ...) do { if (cond) { g_pass++; std::printf("[PASS] " __VA_ARGS__); } \
    else { g_fail++; std::printf("[FAIL] " __VA_ARGS__); } std::printf("\n"); } while (0)

typedef std::vector<uint8_t> bytes;
static bytes hx(const std::string &h) { bytes o; for (size_t i = 0; i + 1 < h.size(); i += 2) o.push_back(uint8_t(std::stoul(h.substr(i, 2), nullptr, 16))); return o; }
static void to_wide(const uint8_t *b, uint32_t *w) {   // byte 0 -> bits [255:248]
    for (int i = 0; i < 8; i++) { int off = (7 - i) * 4; w[i] = (uint32_t(b[off]) << 24) | (uint32_t(b[off+1]) << 16) | (uint32_t(b[off+2]) << 8) | b[off+3]; }
}
static void from_wide(const uint32_t *w, uint8_t *b) {
    for (int i = 0; i < 8; i++) { uint32_t v = w[7 - i]; b[4*i] = v >> 24; b[4*i+1] = v >> 16; b[4*i+2] = v >> 8; b[4*i+3] = v; }
}

static Vergo_mlkem1024_seq *d;
static uint64_t clk = 0;
static Vergo_mlkem1024_seq___024root *R() { return d->rootp; }
static void tick() { d->clk = 0; d->eval(); d->clk = 1; d->eval(); clk++; }
static void reset() {
    d->rst_n = 0; d->clear = 0; d->start = 0; d->flit_wr_en = 0; d->flit_rd_en = 0; tick(); tick(); d->rst_n = 1;
    for (int i = 0; i < 4000 && !d->wiped; i++) tick();
}
static void wr(const uint8_t *buf) {           // 1,568 bytes into io_buf
    for (int f = 0; f < 49; f++) {
        d->flit_addr = f; to_wide(buf + 32 * f, d->flit_wdata.data()); d->flit_wr_en = 1; tick(); d->flit_wr_en = 0;
        for (int w = 0; w < 200 && d->busy; w++) tick();
    }
}
static void rd(uint8_t *buf) {
    for (int f = 0; f < 49; f++) {
        d->flit_addr = f; d->flit_rd_en = 1; tick(); d->flit_rd_en = 0;
        for (int w = 0; w < 200 && !d->flit_rd_done; w++) tick();
        from_wide(d->flit_rdata.data(), buf + 32 * f);
    }
}
// run one operation; returns clocks from start to done (or -1 on fault / time-out)
static long op(int code, const uint8_t *dd, const uint8_t *zz, const uint8_t *mm) {
    if (dd) to_wide(dd, d->seed_d.data());
    if (zz) to_wide(zz, d->seed_z.data());
    if (mm) to_wide(mm, d->encap_m.data());
    d->op = code; d->start = 1; tick(); d->start = 0;
    long n = 1;
    for (; n < 600000 && !d->done && !d->fault; n++) tick();
    if (!(d->done && !d->fault) && getenv("KAT_DEBUG"))
        std::printf("  op %d: fault %d after %ld clocks, pc %d state %d\n", code, d->fault, n,
                    int(R()->ergo_mlkem1024_seq__DOT__pc), int(R()->ergo_mlkem1024_seq__DOT__state));
    return d->done && !d->fault ? n : -1;
}
static void ss(uint8_t k[32]) { from_wide(d->ss_out.data(), k); }

// resident dk through the public access: ByteEncode_12(s_hat) || ek (given) || H(ek) || z
static bytes dk_pke() {
    bytes o(1536);
    for (int p = 0; p < 4; p++) for (int i = 0; i < 128; i++) {
        uint16_t a = R()->ergo_mlkem1024_seq__DOT__vec_s[p * 256 + 2 * i], b = R()->ergo_mlkem1024_seq__DOT__vec_s[p * 256 + 2 * i + 1];
        o[p * 384 + 3 * i] = a & 0xff; o[p * 384 + 3 * i + 1] = (a >> 8) | ((b & 0xf) << 4); o[p * 384 + 3 * i + 2] = b >> 4;
    }
    return o;
}
static void load_s_z(const bytes &dk) {          // TEST BACKDOOR: s_hat and z of a given dk
    for (int p = 0; p < 4; p++) for (int i = 0; i < 128; i++) {
        const uint8_t *q = &dk[p * 384 + 3 * i];
        R()->ergo_mlkem1024_seq__DOT__vec_s[p * 256 + 2 * i] = q[0] | ((q[1] & 0xf) << 8);
        R()->ergo_mlkem1024_seq__DOT__vec_s[p * 256 + 2 * i + 1] = (q[1] >> 4) | (q[2] << 4);
    }
    to_wide(&dk[3136], R()->ergo_mlkem1024_seq__DOT__z_q.data());
}

static EVP_PKEY *ossl_keygen(const uint8_t d32[32], const uint8_t z32[32], uint8_t ek[1568]) {
    uint8_t seed[64]; std::memcpy(seed, d32, 32); std::memcpy(seed + 32, z32, 32);
    EVP_PKEY_CTX *c = EVP_PKEY_CTX_new_from_name(nullptr, "ML-KEM-1024", nullptr); EVP_PKEY_keygen_init(c);
    OSSL_PARAM p[2] = {OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_ML_KEM_SEED, seed, 64), OSSL_PARAM_construct_end()};
    EVP_PKEY_CTX_set_params(c, p); EVP_PKEY *k = nullptr; EVP_PKEY_generate(c, &k); EVP_PKEY_CTX_free(c);
    size_t l = 1568; EVP_PKEY_get_octet_string_param(k, OSSL_PKEY_PARAM_PUB_KEY, ek, l, &l);
    return k;
}

int main(int argc, char **argv) {
    Verilated::commandArgs(argc, argv);
    if (argc < 2) { std::fprintf(stderr, "usage: %s ACVP_TXT [N_RANDOM]\n", argv[0]); return 2; }
    int nrand = argc > 2 ? std::atoi(argv[2]) : 20;
    d = new Vergo_mlkem1024_seq;
    std::printf("=== ML-KEM-1024 engine (ergo_mlkem1024_seq) KATs, %s ===\n", OpenSSL_version(OPENSSL_VERSION));
    reset();
    long kg_min = 1L << 40, kg_max = 0, en_min = 1L << 40, en_max = 0, de_min = 1L << 40, de_max = 0;
    auto mm = [](long v, long &lo, long &hi) { if (v < lo) lo = v; if (v > hi) hi = v; };

    // ---- 1. OpenSSL round trips ----
    int rt_ok = 0, ct_equal_ok = 0;
    for (int it = 0; it < nrand; it++) {
        uint8_t dd[32], zz[32], m[32]; RAND_bytes(dd, 32); RAND_bytes(zz, 32); RAND_bytes(m, 32);
        uint8_t oek[1568], oct[1568], ok_[32], okrej[32], rek[1568], rct[1568], rk[32], rk2[32], rkrej[32];
        EVP_PKEY *pk = ossl_keygen(dd, zz, oek);
        EVP_PKEY_CTX *e = EVP_PKEY_CTX_new_from_pkey(nullptr, pk, nullptr); EVP_PKEY_encapsulate_init(e, nullptr);
        OSSL_PARAM ep[2] = {OSSL_PARAM_construct_octet_string(OSSL_KEM_PARAM_IKME, m, 32), OSSL_PARAM_construct_end()};
        EVP_PKEY_CTX_set_params(e, ep); size_t cl = 1568, kl = 32; EVP_PKEY_encapsulate(e, oct, &cl, ok_, &kl); EVP_PKEY_CTX_free(e);
        uint8_t bad[1568]; std::memcpy(bad, oct, 1568); uint8_t pos[3]; RAND_bytes(pos, 3);
        int at = (pos[0] | (pos[1] << 8)) % 1568; bad[at] ^= uint8_t(pos[2] | 1);
        EVP_PKEY_CTX *dc = EVP_PKEY_CTX_new_from_pkey(nullptr, pk, nullptr); EVP_PKEY_decapsulate_init(dc, nullptr);
        kl = 32; EVP_PKEY_decapsulate(dc, okrej, &kl, bad, 1568); EVP_PKEY_CTX_free(dc); EVP_PKEY_free(pk);
        long t1 = op(0, dd, zz, nullptr); rd(rek);
        long t2 = op(1, nullptr, nullptr, m); ss(rk); rd(rct);
        long t3 = op(2, nullptr, nullptr, nullptr); ss(rk2);
        wr(bad); long t4 = op(2, nullptr, nullptr, nullptr); ss(rkrej);
        bool ok = t1 > 0 && t2 > 0 && t3 > 0 && t4 > 0 && !std::memcmp(rek, oek, 1568) && !std::memcmp(rct, oct, 1568) &&
                  !std::memcmp(rk, ok_, 32) && !std::memcmp(rk2, ok_, 32) && !std::memcmp(rkrej, okrej, 32);
        rt_ok += ok; ct_equal_ok += (t3 == t4);
        if (!ok) std::printf("  round trip %d differs (clocks %ld %ld %ld %ld)\n", it, t1, t2, t3, t4);
        mm(t1, kg_min, kg_max); mm(t2, en_min, en_max); mm(t3, de_min, de_max); mm(t4, de_min, de_max);
    }
    CHECK(rt_ok == nrand, "OpenSSL round trips: %d of %d (KeyGen ek, Encaps ct and K, Decaps K, Decaps of a ct with one changed byte = OpenSSL's implicit rejection)", rt_ok, nrand);
    CHECK(ct_equal_ok == nrand, "Decaps of the valid and the changed ct take the same clocks in %d of %d round trips", ct_equal_ok, nrand);

    // ---- 2-5. ACVP ----
    std::ifstream in(argv[1]); std::string line;
    int kg_n = 0, kg_ok = 0, en_n = 0, en_ok = 0, de_n = 0, de_ok = 0, de_rej = 0, ek_n = 0, ek_ok = 0, dk_skip = 0;
    std::vector<long> de_valid_clk, de_rej_clk;
    while (std::getline(in, line)) {
        std::istringstream s(line); std::string kind; long tc; s >> kind >> tc;
        if (kind == "KG") {
            std::string a, b, c, e; s >> a >> b >> c >> e; bytes dd = hx(a), zz = hx(b), ek = hx(c), dk = hx(e);
            reset(); long t = op(0, dd.data(), zz.data(), nullptr); uint8_t rek[1568]; rd(rek);
            bytes dkr = dk_pke(); uint8_t h[32], z[32];
            from_wide(R()->ergo_mlkem1024_seq__DOT__h_ek_q.data(), h); from_wide(R()->ergo_mlkem1024_seq__DOT__z_q.data(), z);
            bool ok = t > 0 && !std::memcmp(rek, ek.data(), 1568) && dk.size() == 3168 && !std::memcmp(dkr.data(), dk.data(), 1536) &&
                      !std::memcmp(dk.data() + 1536, ek.data(), 1568) && !std::memcmp(h, dk.data() + 3104, 32) && !std::memcmp(z, dk.data() + 3136, 32);
            kg_n++; kg_ok += ok; if (!ok) std::printf("  ACVP keyGen tc %ld differs\n", tc); if (t > 0) mm(t, kg_min, kg_max);
        } else if (kind == "EN") {
            std::string a, b, c, e, f; s >> a >> b >> c >> e >> f; bytes ek = hx(a), m = hx(c), ct = hx(e), k = hx(f);
            reset(); wr(ek.data()); long t = op(1, nullptr, nullptr, m.data()); uint8_t rk[32], rct[1568]; ss(rk); rd(rct);
            bool ok = t > 0 && !std::memcmp(rct, ct.data(), 1568) && !std::memcmp(rk, k.data(), 32);
            en_n++; en_ok += ok; if (!ok) std::printf("  ACVP encapsulation tc %ld differs\n", tc); if (t > 0) mm(t, en_min, en_max);
        } else if (kind == "DE") {
            int passed; std::string a, b, c, e; s >> passed >> a >> b >> c >> e; bytes ek = hx(a), dk = hx(b), ct = hx(c), k = hx(e);
            reset(); wr(ek.data()); uint8_t m0[32]; RAND_bytes(m0, 32); m0[0] |= 1;
            long t0 = op(1, nullptr, nullptr, m0);                    // loads t_hat, rho, H(ek) of the vector's ek
            uint8_t h[32]; from_wide(R()->ergo_mlkem1024_seq__DOT__h_ek_q.data(), h);
            load_s_z(dk); wr(ct.data()); long t = op(2, nullptr, nullptr, nullptr); uint8_t rk[32]; ss(rk);
            bool ok = t0 > 0 && t > 0 && !std::memcmp(h, dk.data() + 3104, 32) && !std::memcmp(rk, k.data(), 32);
            de_n++; de_ok += ok; de_rej += !passed; if (!ok) std::printf("  ACVP decapsulation tc %ld differs\n", tc);
            (passed ? de_valid_clk : de_rej_clk).push_back(t);
            if (t > 0) mm(t, de_min, de_max);
        } else if (kind == "EK") {
            int passed; std::string a; s >> passed >> a; bytes ek = hx(a);
            reset(); wr(ek.data()); uint8_t m0[32]; RAND_bytes(m0, 32); m0[0] |= 1;
            long t = op(1, nullptr, nullptr, m0); bool faulted = t < 0 && d->fault;
            bool ok = passed ? (t > 0) : faulted;
            ek_n++; ek_ok += ok; if (!ok) std::printf("  ACVP encapsulationKeyCheck tc %ld: expected %s\n", tc, passed ? "accept" : "fault");
            if (faulted) { d->clear = 1; for (int w = 0; w < 4000 && !d->wiped; w++) tick(); d->clear = 0; tick(); }
        } else if (kind == "DK") dk_skip++;
    }
    CHECK(kg_n == 25 && kg_ok == kg_n, "ACVP ML-KEM-1024 keyGen: %d of %d (ek and the resident dk = ByteEncode12(s_hat) || ek || H(ek) || z)", kg_ok, kg_n);
    CHECK(en_n == 25 && en_ok == en_n, "ACVP ML-KEM-1024 encapsulation: %d of %d (c and k)", en_ok, en_n);
    CHECK(de_n == 10 && de_ok == de_n, "ACVP ML-KEM-1024 decapsulation (dk loaded through the test backdoor): %d of %d, %d of them modified ciphertexts (implicit rejection)", de_ok, de_n, de_rej);
    // (Decaps clocks differ between the ACVP keys: SampleNTT's rejection count depends on the public rho. The
    // same-key comparison of valid and rejected ct is the round-trip check above.)
    std::printf("ACVP decapsulation clocks: valid");
    for (long a : de_valid_clk) std::printf(" %ld", a);
    std::printf("; modified");
    for (long a : de_rej_clk) std::printf(" %ld", a);
    std::printf("\n");
    CHECK(ek_n == 10 && ek_ok == ek_n, "ACVP ML-KEM-1024 encapsulationKeyCheck: %d of %d (Encaps faults exactly on the invalid ek)", ek_ok, ek_n);
    std::printf("[SKIP] ACVP ML-KEM-1024 decapsulationKeyCheck: %d cases not applicable (the engine never imports a dk)\n", dk_skip);
    std::printf("clocks: KeyGen %ld..%ld, Encaps %ld..%ld, Decaps %ld..%ld (all runs above)\n", kg_min, kg_max, en_min, en_max, de_min, de_max);
    std::printf("=== ML-KEM-1024 engine KATs: %d PASSED, %d FAILED ===\n", g_pass, g_fail);
    delete d;
    return g_fail ? 1 : 0;
}
