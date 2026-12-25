"""The Ergo die's weight-key derivation (rtl/ergo_wkey_kdf.sv), in Python, for the sealing tool and the
unit test vectors.

  lane_key = KBKDF-HMAC-SHA256 counter mode (NIST SP 800-108r1 section 4.1, r = 32, one block, L = 256):
             HMAC(master, [1]_4 || Label || 0x00 || Context || [256]_4)
  Label    = "ERGO-WKEY-v2"
  Context  = 0^15 || MODEL || LAYOUT || admit_digest || salt || BUILD_4 || 0^24   (the RTL's six 256-bit HMAC words)
  BUILD    = the die build's weakening word (bit 0 ROOT_CHECK off, bit 1 LAYOUT_BIND off; 0 on the
             protective build)
  salt     = the image's 256-bit salt (wkey_salt), drawn fresh at random for every sealing (sim/seal_image.py); MODEL,
             LAYOUT and admit_digest are fixed per die build, so the salt is what separates two images of one build
  admit_digest = SHA-256("ERGO-ADMIT-v1" || 0^3 || MODEL_TAG || [ROOT_PAGES]_4 || [ROOTS_PER_BLOCK]_4
                         || [ROOT_BLOCKS]_4 || 0^4 || D_0 || ... || D_{B-1})   (D_k: the die's digest-ROM entries)

Three implementations are kept side by side and must agree (kat): hmac (standard library), the cryptography package's
KBKDFHMAC, and the OpenSSL 3 command line (openssl kdf ... KBKDF).

  python3 wkey_kdf.py kat OUT N            write OUT (N vectors: master model layout digest salt key build, hex), all three
                                           agree; vectors N/2 and above have a nonzero build word
  python3 wkey_kdf.py rom OUT B SEED       write OUT.hex (B random digests, $readmemh) and print the fold digest
  python3 wkey_kdf.py derive MASTER MODEL LAYOUT DIGEST_FILE MODEL_TAG ROOT_PAGES ROOTS_PER_BLOCK SALT [BUILD]
                                           print admit_digest and lane_key (hex); BUILD (default 0) as a number
"""
import hashlib, hmac, os, random, shutil, subprocess, sys

LABEL = b"ERGO-WKEY-v2"
# the benches' demo salt (test images only; a real sealing draws os.urandom(32))
DEMO_SALT = bytes.fromhex("5a17" * 16)
ADMIT_LABEL = b"ERGO-ADMIT-v1" + b"\0" * 3


def context(model, layout, digest, salt, build=0):
    assert len(model) == len(layout) == len(digest) == len(salt) == 32 and 0 <= build < 1 << 32
    return b"\0" * 15 + model + layout + digest + salt + build.to_bytes(4, "big") + b"\0" * 24


def kdf_input(model, layout, digest, salt, build=0):
    return (1).to_bytes(4, "big") + LABEL + b"\0" + context(model, layout, digest, salt, build) + (256).to_bytes(4, "big")


def lane_key(master, model, layout, digest, salt, build=0):
    m = kdf_input(model, layout, digest, salt, build)
    assert len(m) == 192
    return hmac.new(master, m, hashlib.sha256).digest()


def lane_key_cryptography(master, model, layout, digest, salt, build=0):
    from cryptography.hazmat.primitives import hashes
    from cryptography.hazmat.primitives.kdf.kbkdf import KBKDFHMAC, CounterLocation, Mode
    k = KBKDFHMAC(algorithm=hashes.SHA256(), mode=Mode.CounterMode, length=32, rlen=4, llen=4,
                  location=CounterLocation.BeforeFixed, label=LABEL, context=context(model, layout, digest, salt, build), fixed=None)
    return k.derive(master)


def openssl_bin():
    for p in (os.environ.get("OPENSSL"), "/opt/homebrew/opt/openssl@3/bin/openssl", shutil.which("openssl")):
        if p and os.path.exists(p):
            return p
    raise SystemExit("no openssl")


def lane_key_openssl(master, model, layout, digest, salt, build=0):
    out = subprocess.run([openssl_bin(), "kdf", "-keylen", "32", "-kdfopt", "mac:HMAC", "-kdfopt", "digest:SHA256",
                          "-kdfopt", "hexkey:" + master.hex(), "-kdfopt", "hexsalt:" + LABEL.hex(),
                          "-kdfopt", "hexinfo:" + context(model, layout, digest, salt, build).hex(), "KBKDF"],
                         capture_output=True, text=True, check=True).stdout
    return bytes.fromhex(out.strip().replace(":", ""))


def admit_digest(model_tag, root_pages, rpb, digests):
    blocks = (root_pages + rpb - 1) // rpb
    assert len(digests) == blocks, (len(digests), blocks)
    hdr = ADMIT_LABEL + model_tag + root_pages.to_bytes(4, "big") + rpb.to_bytes(4, "big") + \
        blocks.to_bytes(4, "big") + b"\0" * 4
    assert len(hdr) == 64
    return hashlib.sha256(hdr + b"".join(digests)).digest()


def read_rom(path):
    return [bytes.fromhex(l.strip()) for l in open(path) if l.strip() and not l.startswith("//")]


def main():
    a = sys.argv[1:]
    if a and a[0] == "kat":
        out, n = a[1], int(a[2])
        rnd = random.Random(529)
        rows = []
        for i in range(n):
            v = [bytes(rnd.getrandbits(8) for _ in range(32)) for _ in range(5)]
            if i == 0:   # the die-top bench's demo master and its MODEL / LAYOUT, a zero digest, the demo salt
                v = [bytes(range(0xa0, 0xc0)), bytes.fromhex("611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df"),
                     bytes.fromhex("47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a"), b"\0" * 32, DEMO_SALT]
            bw = rnd.getrandbits(32) | 1 if i >= n // 2 else 0     # the build word (0 = the protective build)
            k1, k2, k3 = lane_key(*v, bw), lane_key_cryptography(*v, bw), lane_key_openssl(*v, bw)
            if not (k1 == k2 == k3):
                raise SystemExit("implementations disagree on vector %d: %s %s %s" % (i, k1.hex(), k2.hex(), k3.hex()))
            rows.append(" ".join(x.hex() for x in v + [k3]) + " %08x" % bw)
        open(out, "w").write("\n".join(rows) + "\n")
        print("kat: %d vectors, hmac == cryptography KBKDFHMAC == %s KBKDF" % (n, subprocess.run(
            [openssl_bin(), "version"], capture_output=True, text=True).stdout.strip()))
    elif a and a[0] == "rom":
        out, b, seed = a[1], int(a[2]), int(a[3])
        rnd = random.Random(seed)
        d = [bytes(rnd.getrandbits(8) for _ in range(32)) for _ in range(b)]
        open(out, "w").write("\n".join(x.hex() for x in d) + "\n")
    elif a and a[0] == "derive":
        master, model, layout = (bytes.fromhex(x) for x in a[1:4])
        dig = admit_digest(bytes.fromhex(a[5]), int(a[6]), int(a[7]), read_rom(a[4]))
        salt = bytes.fromhex(a[8])
        bw = int(a[9], 0) if len(a) > 9 else 0
        k = lane_key(master, model, layout, dig, salt, bw)
        assert k == lane_key_openssl(master, model, layout, dig, salt, bw)
        print(dig.hex(), k.hex())
    else:
        print(__doc__)
        sys.exit(2)


if __name__ == "__main__":
    main()
