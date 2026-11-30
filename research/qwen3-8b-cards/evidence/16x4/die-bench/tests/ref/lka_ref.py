"""Independent reference model of the LKA1 die-link key agreement (internal review).

Everything here is written from the protocol text in ../DESIGN.md, not from the RTL.
Words are 256-bit integers; a word enters SHA-256 as 32 big-endian bytes. Field elements
travel on the wire as the 256-bit integer value (no RFC 7748 byte reversal on the wire);
x25519_int() is checked against pyca/cryptography's RFC 7748 X25519 in selftest().
"""
import hashlib
import hmac

P = 2**255 - 19
A24 = 121665
MAGIC = 0x4C4B4131          # "LKA1"
HELLO = 1
ROLE_F, ROLE_R = 0x46, 0x52  # 'F' (the UP port side of a link), 'R' (the DOWN port side)
M256 = (1 << 256) - 1


def label(text):
    raw = text.encode()
    assert len(raw) <= 32
    return int.from_bytes(raw.ljust(32, b"\0"), "big")


L_EXTRACT = label("LKA1 extract")
L_F2R = label("LKA1 F2R")
L_R2F = label("LKA1 R2F")
L_CONFIRM = label("LKA1 confirm")
L_CONF_F = label("LKA1 confirm F")
L_CONF_R = label("LKA1 confirm R")
L_SEED = label("LKA1 seed")
L_OUT = label("LKA1 out")
L_RATCHET = label("LKA1 ratchet")


def wbytes(words):
    return b"".join((w & M256).to_bytes(32, "big") for w in words)


def hmac_words(key, words):
    return int.from_bytes(hmac.new(key.to_bytes(32, "big"), wbytes(words), hashlib.sha256).digest(), "big")


def clamp(k):
    k &= ~7
    k &= ~(1 << 255)
    k |= 1 << 254
    return k


def x25519_int(k, u):
    """RFC 7748 section 5 ladder on integers (scalar and u already decoded)."""
    k = clamp(k)
    x1 = u & ~(1 << 255)
    x2, z2, x3, z3, swap = 1, 0, x1, 1, 0
    for t in range(254, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3, z2, z3 = x3, x2, z3, z2
        swap = kt
        a = (x2 + z2) % P; aa = a * a % P
        b = (x2 - z2) % P; bb = b * b % P
        e = (aa - bb) % P
        c = (x3 + z3) % P; d = (x3 - z3) % P
        da = d * a % P; cb = c * b % P
        x3 = (da + cb) ** 2 % P
        z3 = x1 * (da - cb) ** 2 % P
        x2 = aa * bb % P
        z2 = e * (aa + A24 * e) % P
    if swap:
        x2, x3, z2, z3 = x3, x2, z3, z2
    return x2 * pow(z2, P - 2, P) % P


def public(sk):
    return x25519_int(sk, 9)


def header(role, rank, card_ranks, die_id):
    raw = MAGIC.to_bytes(4, "big") + bytes([HELLO, role, rank, card_ranks]) + die_id.to_bytes(8, "big") + bytes(16)
    return int.from_bytes(raw, "big")


class Drbg:
    """link_entropy_source: HMAC-SHA256 ratchet generator (seed, then out/ratchet per word)."""

    def __init__(self):
        self.k = 0
        self.ctr = 0

    def seed(self, material):
        self.k = hmac_words(self.k, [L_SEED, *material])

    def gen(self):
        out = hmac_words(self.k, [L_OUT, self.ctr])
        self.k = hmac_words(self.k, [L_RATCHET, self.ctr])
        self.ctr += 1
        return out


def trng_material(words32):
    """ASIC mode: 16 raw 32-bit TRNG samples, first sample in the top bits of word 0."""
    assert len(words32) == 16
    w0 = w1 = 0
    for i, s in enumerate(words32):
        if i < 8:
            w0 = (w0 << 32) | s
        else:
            w1 = (w1 << 32) | s
    return [w0, w1]


def derive(role, own, peer, own_static_sk, own_static_pk, peer_pk, psk):
    """own/peer = dict(hdr, n, e (own only), E). Returns the link's keys from this side's view."""
    zee = x25519_int(own["e"], peer["E"])
    z1 = x25519_int(own["e"], peer_pk)          # own ephemeral x peer static
    z2 = x25519_int(own_static_sk, peer["E"])   # own static x peer ephemeral
    if 0 in (zee, z1, z2):
        raise ValueError("low-order point")
    if role == ROLE_F:
        f, r, sf, sr, zes, zse = own, peer, own_static_pk, peer_pk, z1, z2
    else:
        f, r, sf, sr, zes, zse = peer, own, peer_pk, own_static_pk, z2, z1
    transcript = [f["hdr"], f["n"], f["E"], r["hdr"], r["n"], r["E"], sf, sr]
    prk = hmac_words(psk, [L_EXTRACT, zee, zes, zse, *transcript])
    kc = hmac_words(prk, [L_CONFIRM])
    return dict(f2r=hmac_words(prk, [L_F2R]), r2f=hmac_words(prk, [L_R2F]),
                conf_f=hmac_words(kc, [L_CONF_F]), conf_r=hmac_words(kc, [L_CONF_R]),
                transcript=transcript)


class Die:
    """One die's handshake as the RTL sequences it: seed, draw nU eU nD eD, then both ports."""

    def __init__(self, die_id, static_sk, peer_ids, peer_pks, psks, card_ranks=8):
        self.die_id, self.sk = die_id, static_sk
        self.pk = public(static_sk)
        self.peer_ids, self.peer_pks, self.psks = peer_ids, peer_pks, psks
        self.card_ranks = card_ranks
        self.drbg = Drbg()

    def begin(self, rank, material):
        self.rank = rank
        self.drbg.seed(material)
        draws = [self.drbg.gen() for _ in range(4)]
        self.own = []
        for p in range(2):
            role = ROLE_F if p == 0 else ROLE_R
            n, e = draws[2 * p], draws[2 * p + 1]
            self.own.append(dict(hdr=header(role, rank, self.card_ranks, self.die_id), n=n, e=e, E=public(e)))
        return [[o["hdr"], o["n"], o["E"]] for o in self.own]   # HELLO flits, port 0 (UP), port 1 (DOWN)

    def peer_hello_expected(self, p):
        rank = (self.rank + (1 if p == 0 else -1)) % self.card_ranks
        role = ROLE_R if p == 0 else ROLE_F
        return header(role, rank, self.card_ranks, self.peer_ids[p])

    def finish(self, peer_flits):
        """peer_flits[p] = the three HELLO flits received on port p. Returns per-port results."""
        self.links = []
        for p in range(2):
            hdr, n, E = peer_flits[p]
            if hdr != self.peer_hello_expected(p):
                raise ValueError("bad hello header on port %d" % p)
            role = ROLE_F if p == 0 else ROLE_R
            k = derive(role, self.own[p], dict(hdr=hdr, n=n, E=E), self.sk, self.pk, self.peer_pks[p], self.psks[p])
            k["confirm_out"] = k["conf_f"] if role == ROLE_F else k["conf_r"]
            k["confirm_in"] = k["conf_r"] if role == ROLE_F else k["conf_f"]
            self.links.append(k)
        return self.links

    def masters(self):
        """Per gather lane: (tx_master, rx_master). Lane 0 sends UP, receives from DOWN."""
        up, dn = self.links
        return [(up["f2r"], dn["f2r"]), (dn["r2f"], up["r2f"])]


def emulation_identity(card_ranks, die):
    """Deterministic, published test identities for FPGA emulation and the benches.
    Die d sits at physical position d; its UP port faces die d+1."""
    def h(text):
        return int.from_bytes(hashlib.sha256(text.encode()).digest(), "big")
    def sk(d):
        return h("LKA1 emulation static %d/%d" % (d, card_ranks))
    def did(d):
        return h("LKA1 emulation id %d/%d" % (d, card_ranks)) >> 192
    def psk(a):   # link between a (F side) and a+1 (R side)
        return h("LKA1 emulation psk %d-%d/%d" % (a, (a + 1) % card_ranks, card_ranks))
    def seed_label(d):   # mixed into the emulation entropy seed with the host word (link_entropy_source)
        return h("LKA1 emulation entropy seed %d/%d" % (d, card_ranks))
    up, dn = (die + 1) % card_ranks, (die - 1) % card_ranks
    return dict(die_id=did(die), static_sk=sk(die), static_pk=public(sk(die)),
                peer_ids=[did(up), did(dn)], peer_pks=[public(sk(up)), public(sk(dn))],
                psks=[psk(die), psk(dn)], entropy_label=seed_label(die))


def selftest():
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
    # RFC 7748 section 5.2 first test vector (byte strings are little-endian encodings).
    k = int.from_bytes(bytes.fromhex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"), "little")
    u = int.from_bytes(bytes.fromhex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"), "little")
    want = int.from_bytes(bytes.fromhex("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"), "little")
    assert x25519_int(k, u) == want
    for i in range(20):
        k = int.from_bytes(hashlib.sha256(b"k%d" % i).digest(), "big")
        u = int.from_bytes(hashlib.sha256(b"u%d" % i).digest(), "big")
        lib = X25519PrivateKey.from_private_bytes(k.to_bytes(32, "little")).exchange(
            X25519PublicKey.from_public_bytes(u.to_bytes(32, "little")))
        assert x25519_int(k, u).to_bytes(32, "little") == lib, i
    # A full two-die handshake agrees.
    ids = [emulation_identity(8, d) for d in (0, 1)]
    a, b = (Die(**{k: v for k, v in i.items() if k not in ("static_pk", "entropy_label")}) for i in ids)
    ha, hb = a.begin(0, [1]), b.begin(1, [2])
    # a's UP port faces b's DOWN port. Ports facing absent dies get b's/a's flits in this toy check only.
    la = derive(ROLE_F, a.own[0], dict(hdr=hb[1][0], n=hb[1][1], E=hb[1][2]), a.sk, a.pk, a.peer_pks[0], a.psks[0])
    lb = derive(ROLE_R, b.own[1], dict(hdr=ha[0][0], n=ha[0][1], E=ha[0][2]), b.sk, b.pk, b.peer_pks[1], b.psks[1])
    assert la == lb
    print("selftest ok")


if __name__ == "__main__":
    selftest()
