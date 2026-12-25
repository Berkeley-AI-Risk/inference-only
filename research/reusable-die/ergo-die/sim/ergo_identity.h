#pragma once
// Fixture preflight. Run in the build directory with immutable local inputs.
#include <fstream>
#include <string>
#include <openssl/evp.h>
#include "ergo_identity_values.h"

namespace ergo_identity {
inline bool matches(const std::string& path, const char* expected) {
    if (!expected[0]) return false;
    std::ifstream input(path, std::ios::binary);
    if (!input) return false;
    EVP_MD_CTX* ctx = EVP_MD_CTX_new();
    if (!ctx) return false;
    bool ok = EVP_DigestInit_ex(ctx, EVP_sha256(), nullptr) == 1;
    char buffer[65536];
    while (ok && input) {
        input.read(buffer, sizeof(buffer));
        if (input.gcount() > 0)
            ok = EVP_DigestUpdate(ctx, buffer, static_cast<size_t>(input.gcount())) == 1;
    }
    unsigned char digest[EVP_MAX_MD_SIZE];
    unsigned int size = 0;
    ok = ok && input.eof() && !input.bad() && EVP_DigestFinal_ex(ctx, digest, &size) == 1;
    EVP_MD_CTX_free(ctx);
    if (!ok || size != 32) return false;
    const char hex[] = "0123456789abcdef";
    for (unsigned int i = 0; i < size; ++i) {
        if (hex[digest[i] >> 4] != expected[2*i] ||
            hex[digest[i] & 15] != expected[2*i+1]) return false;
    }
    return expected[64] == '\0';
}
}

inline bool verify_ergo_input(int rank, const std::string& img, const std::string& idx) {
    if (rank < 0 || rank >= 8) return false;
// without MODEL_HEX the check fails too; it is not skipped.
#ifdef MODEL_HEX
    if (std::string(MODEL_HEX) != ergo_identity::model_sha256) return false;
#else
    return false;
#endif
// the RTL's LAYOUT (LAYOUT_HEX) is the page check's layout_id when the layout binding is on, so the fixture's layout
// commitment comes as FIXTURE_LAYOUT_HEX (sim/build_top3.sh); without it the check is not skipped: it fails.
#ifdef FIXTURE_LAYOUT_HEX
    if (std::string(FIXTURE_LAYOUT_HEX) != ergo_identity::layout_sha256) return false;
#else
    return false;
#endif
    for (const auto& file : ergo_identity::files)
        if (!ergo_identity::matches(file[0], file[1])) return false;
    return ergo_identity::matches(idx, ergo_identity::indices[rank]) &&
           ergo_identity::matches(img, ergo_identity::images[rank]);
}
