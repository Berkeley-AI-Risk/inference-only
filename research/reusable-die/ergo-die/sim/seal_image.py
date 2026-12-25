"""Seal a die's plaintext weight image for ergo_page_open.

The openers hold lane_key = KDF(master; MODEL, LAYOUT, admit_digest, salt)
(rtl/ergo_wkey_kdf.sv, sim/wkey_kdf.py), so a sealer that holds the master key derives the same lane key and seals
under it. This tool writes the sealed image once, to a new directory, and tb_top3 --sealed serves it to the die.

  python3 seal_image.py IMAGE OUT_DIR --rank R --master HEX --salt HEX|new --model HEX --layout HEX|auto:... \
      --tag HEX --roots-per-block N [--root-pages P | --pad-to-block] [--digests ROM.hex] --ledger FILE [--new-ledger]
      [--scheme kdf|master] [--page 68] [--build-word 0]

LAYOUT. --layout auto:SCHED_HEX:KV_LO:KV_HI:CTX_MAX:EXPERT_HIDE:HASH_SHARE:HIDE_GAP[:VERIFY_BUFFER (default 1)]
computes LAYOUT with sim/layout_id.py once the root table is known: the table's ROOT_PAGES, ROOT_SPLIT and
ROOT_HI_BASE, --roots-per-block, ROOT_CHECK = 1 and the given switches are in LAYOUT's header, as the die build
with those parameters recomputes it. --build-word is the die build's weakening word in the key derivation (0 =
the protective build; sim/wkey_kdf.py).

THE ROOT TABLE COMES FROM THE IMAGE. Without --digests the tool derives the admitted root table from
IMAGE itself (sim/page_roots.py: one slice root per page index, over the plaintext of all 128 lanes' pages of that
index) and writes OUT_DIR/roots.hex (the root blocks the board feeds at admission), OUT_DIR/root-block-digests.hex
(the die's digest ROM), OUT_DIR/slice-roots.bin and OUT_DIR/roots.params (ROOT_PAGES, ROOT_SPLIT, ROOT_HI_BASE: the
die build's parameters). admit_digest, and so the lane key, are then a function of the image: the die
(ergo_page_check) releases a page only if it is the page this table names. --root-pages P pads the table with zero
roots to P entries, --pad-to-block to whole root blocks. --digests ROM.hex --root-pages P takes a table made
elsewhere (some tests use one that doesn't describe the image); a die built with
ROOT_CHECK = 1 opens no page of such an image. The table is derived before the salt is claimed and written to
OUT_DIR only after the claim, so a refused sealing leaves no OUT_DIR.

THE SALT RULE. MODEL, LAYOUT and admit_digest are fixed when the die is built; only the salt
separates two images sealed under one master for one die build. Every sealing of a new image takes a FRESH RANDOM
256-bit salt: pass --salt new (os.urandom(32)). The salt is public: it is recorded in the manifest and offered to the
die (wkey_salt) with the master key. A given salt may be reused only for the SAME page contents of a rank (to
reproduce a sealing) or for the other ranks of the same model image. The ledger enforces this. Before the first page is sealed, under a lock, the tool records (master fingerprint, salt, rank, content),
where content = SHA-256 over the image's SHA-256, the page size and every region's (base, beats, offset): all that
decides which bytes go to which page number. It refuses a salt the ledger already holds under the same master and
rank with another content. A run that stops part way has used its salt. The raw-master scheme has no salt in its key,
so there the entry says raw-master and only one content per rank is accepted. An entry in the shorter format (without v2) holds
only the image's hash, so its salt is refused. The die can't detect salt reuse itself, so the ledger and this rule are trusted. Keep ONE ledger per master key. --ledger is
required and must exist, so that a wrong path is not taken for an empty ledger; --new-ledger creates it the first
time. The master itself never enters it, only SHA-256("ERGO-WKEY-LEDGER-v1" || 0x00 || master).

INPUT CHECKS. Each of these inputs could reuse a (key, nonce):
  1. the image changes while it is sealed. The tool hashes the whole image before (the hash in the ledger), keeps a
     SHA-256 of each region's bytes exactly as they are encrypted, and after the last page hashes the whole image and
     every region again. Any difference deletes the sealed files and the derived root table and stops with an error.
     The ledger entry stays: the salt counts as used for the content recorded. Limit: page_roots.image_table reads the image by its path; a change made and undone while the table is
     derived is not seen here. The table then differs from the sealed pages, and the die faults those pages (it
     does not open them); no (key, nonce) is reused, since the ledger and the page nonces do not depend on the table.
  2. a region reaches past page 2^22 - 1 of a lane: the page number has 22 bits of page index, so the page would wrap
     onto another page's nonce. Refused.
  3. a master key that is not exactly 32 bytes (AES-256 and the KDF's HMAC key). Refused.
  4. --scheme master seals under the master key itself, with no LAYOUT or salt in the key, so the same pages under
     another LAYOUT would reuse each page's nonce under that key. The scheme exists only to show that the die rejects
     such an image, so it is limited to the public demo master key a0..bf.

IMAGE is build_image.py's plaintext image (IMAGE and IMAGE.idx). Every page of every region and lane is sealed
exactly as ergo_page_open opens it (as tb_top3.cpp's seal() does): one page = PAGE beats of 64 B of one lane,
page = {rank[2:0], lane[6:0], 22'(beat address / PAGE)}, IV = 0^64 || page (32 bits), AAD = "NDIE-IMMUTABLE-PAGE-v1"
|| 0x00 || MODEL || LAYOUT || 0^64 || page; AES-256-GCM, 128-bit tag. Beats past a region's end inside its last page
are zero (as the bench's plain_beat).
--scheme master seals under the master key itself (a negative control): the die must reject that image. Only
with the demo master key (input check 4).

THE RANGE CERTIFICATE. Before any salt is claimed or page written, the tool needs --range-cert CERT.json, a
certificate from sim/range_cert.py check over the summaries of ranks 0..7 (each summarized from its image file). It
recomputes the certificate from the summaries it holds (verdict PASS, complete, no overlay, every rank from an image
file), checks that this rank's entry names this image and index (SHA-256), and summarizes this image again itself:
the statistics must equal the certificate's entry for this rank. Otherwise it refuses. --no-range-cert seals without
one: only under the public demo master key (test images), and the manifest and the ledger say "none". Each manifest
records the certificate's digest (range_cert_digest), and the ledger entry carries it (rc=): every rank sealed under
one master key and salt must name the same certificate. Before deployment, `range_cert.py verify-set CERT M0..M7`
checks that the eight manifests name this one certificate, one per rank, each for the image it summarized. The
certificate's layout and weight format (from the idx header) must give the die build's schedule ROM (the one --layout
auto names, or --sched with an explicit --layout): with --layout auto that ties them to LAYOUT, which the die
recomputes from its loaded schedule; with an explicit LAYOUT, giving the build's own schedule is the operator's
obligation.
The gate runs on the SHA-256 that input check 1 takes through its one handle on the image, before the table is
derived; check 1's re-hash after sealing therefore also covers the bytes the certificate names. IMAGE.idx is read once:
the certificate's index hash, the regions sealed and the manifest's index hash all come from those bytes.

Writes OUT_DIR/dieR.sealed (records of PAGE*64 B ciphertext + 16 B tag), OUT_DIR/dieR.sealed.idx (one line per
region: base_page npages first_record, record = first_record + lane * npages + (page - base_page)) and
OUT_DIR/dieR.manifest (inputs, the salt, admit_digest, the key used, SHA-256 of the image and of the outputs).
"""
import argparse, fcntl, hashlib, io, os, shutil, sys, tempfile, time
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wkey_kdf  # noqa: E402

N_LANES = 128
PAGE_INDEX_BITS = 22                                             # page = {rank[2:0], lane[6:0], 22'(index)}


def sha256_file(p):
    with open(p, "rb") as f:
        return sha256_fd(f)


def sha256_fd(f):
    h = hashlib.sha256()
    f.seek(0)
    for chunk in iter(lambda: f.read(1 << 24), b""):
        h.update(chunk)
    return h.hexdigest()


def region_digests(f, regs):
    """SHA-256 of each region's bytes, all 128 lanes, read as the sealing loop reads them (input check 1)."""
    out = []
    for name, base, n, off in regs:
        h = hashlib.sha256()
        for lane in range(N_LANES):
            f.seek(off + lane * n * 64)
            h.update(f.read(n * 64))
        out.append(h.hexdigest())
    return out


DEMO_MASTER = bytes(range(0xa0, 0xc0))


def master_fingerprint(master):
    return hashlib.sha256(b"ERGO-WKEY-LEDGER-v1\0" + master).hexdigest()


def read_regions(text, page):
    """The .idx (its text, read once by main) as [(name, base, beats, offset)]. Two regions on one page number would
    reuse that page's IV: refused."""
    regs = []
    for line in text.splitlines(True):
        if not line.strip() or line.startswith("#"):
            continue
        role, name, layer, expert, base, n, off = line.split()
        base, n, off = int(base), int(n), int(off)
        if base < 0 or n <= 0 or off < 0 or base % page:
            sys.exit("region %s: base %d, %d beats, offset %d: not a region on a page boundary" % (name, base, n, off))
        if (base + n + page - 1) // page > 1 << PAGE_INDEX_BITS:
            sys.exit("REFUSED: region %s reaches page index %d; a lane has page indexes 0 to 2^%d - 1 (input check 2)" % (
                name, (base + n + page - 1) // page - 1, PAGE_INDEX_BITS))
        regs.append((name, base, n, off))
    end = 0
    for name, base, n, off in sorted(regs, key=lambda r: r[1]):
        if base < end:
            sys.exit("REFUSED: region %s starts inside the pages of the region before it" % name)
        end = (base + n + page - 1) // page * page
    return regs


def range_cert_gate(cert_path, image, rank, image_sha, idx_sha, sched):
    """The image's range certificate (sim/range_cert.py). Returns the manifest line, or exits REFUSED."""
    import json
    import range_cert
    try:
        with open(cert_path) as f:
            cert = json.load(f)
    except (OSError, ValueError) as e:
        sys.exit("REFUSED: range certificate %s cannot be read (%s)" % (cert_path, e))
    if not isinstance(cert, dict) or cert.get("version") != range_cert.VERSION or not isinstance(cert.get("summaries"), list):
        sys.exit("REFUSED: %s is not a range certificate of version %s" % (cert_path, range_cert.VERSION))
    again = range_cert.check(cert["summaries"])                  # recomputed: an edited verdict does not count
    if again["verdict"] != "PASS" or not again["sealable"]:
        sys.exit("REFUSED: the range certificate does not pass: %s" % "; ".join(again["problems"][:6] or
                 (["ranks %s were summarized from the packer, not from image files" % again["ranks_not_from_image"]]
                  if again["ranks_not_from_image"] else []) +
                 (["the images do not hold the whole model (%s)" % "; ".join(again["not_covered"][:3])] if again["not_covered"] else [])))
    mine = [s for s in cert["summaries"] if s.get("rank") == rank]
    if len(mine) != 1:
        sys.exit("REFUSED: the range certificate has no single entry for rank %d" % rank)
    if mine[0].get("sha256") != image_sha or mine[0].get("idx_sha256") != idx_sha:
        sys.exit("REFUSED: the range certificate's rank %d entry is for another image or index (sha256 %s, this image %s)"
                 % (rank, str(mine[0].get("sha256"))[:16], image_sha[:16]))
    now = json.loads(json.dumps(range_cert.summarize_image(os.path.abspath(image))))
    a = {k: v for k, v in now.items() if k != "image"}
    b = {k: v for k, v in mine[0].items() if k != "image"}
    if a != b:
        sys.exit("REFUSED: this image's range summary differs from the certificate's rank %d entry (%s)" % (
            rank, ", ".join(sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k)))))
    # the certificate's layout and weight format (from the idx header) must be the die build's: its schedule ROM
    if sched is None:
        sys.exit("REFUSED: a certified sealing needs the die build's schedule ROM (--layout auto:SCHED:..., or --sched "
                 "SCHED with an explicit --layout), to tie the certificate's layout to the die build")
    try:
        with open(sched, "rb") as f:
            given = f.read()
    except OSError as e:
        sys.exit("REFUSED: the schedule ROM %s cannot be read (%s)" % (sched, e))
    if range_cert.sched_rom_of(mine[0].get("layers"), mine[0].get("wfmt")) != given:
        sys.exit("REFUSED: the range certificate's rank %d entry is for a layout (%s layers, weight format %s) whose "
                 "schedule is not the die build's (%s)" % (rank, mine[0].get("layers"), mine[0].get("wfmt"), sched))
    return ("range certificate %s sha256 %s: PASS over ranks 0..7, smallest margin %.1f bits below 2^128; this image's "
            "summary recomputed and equal; its layout's schedule equals %s" % (
        cert_path, sha256_file(cert_path), again["min_margin_bits"], sched), again["digest"])


def content_digest(image_sha, page, regs):
    """Everything that decides the plaintext of each page number of a rank."""
    h = hashlib.sha256(b"ERGO-SEAL-CONTENT-v1\0" + bytes.fromhex(image_sha) + page.to_bytes(8, "big"))
    for _, base, n, off in sorted(regs, key=lambda r: r[1]):
        h.update(b"".join(x.to_bytes(8, "big") for x in (base, n, off)))
    return h.hexdigest()


def claim_salt(path, create, fp, salt, rank, content, note, rc="none"):
    """Record (fp, salt, rank, content) durably, or refuse. Returns True if the same sealing is already recorded.
    rc: the range certificate's digest, or none. Every rank sealed under one master and salt must name the
    same one, and one master key seals under one certificate only (none, the demo key's test images, and
    entries without the field are not compared)."""
    try:
        f = open(path, "x+" if create else "r+")
    except FileExistsError:
        sys.exit("--new-ledger: %s exists" % path)
    except FileNotFoundError:
        sys.exit("REFUSED: no ledger at %s. Give the ledger of this master key, or --new-ledger for a new master key" % path)
    with f:
        fcntl.flock(f, fcntl.LOCK_EX)                            # held until the entry is on disk
        text = f.read()
        if text and not text.endswith("\n"):
            sys.exit("REFUSED: %s ends in an incomplete line" % path)
        same = False
        for line in text.splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            e = line.split()
            if e[0] == "v2" and len(e) >= 5:
                key, old = e[1:4], e[4]
            elif len(e) >= 5 and len(e[0]) == 64:                # shorter format: fp salt rank image_sha256 scheme ...
                key, old = [e[0], e[1] if e[4] == "kdf" else "raw-master", e[2]], "unknown (short ledger entry)"
            else:
                sys.exit("REFUSED: %s has a line this tool does not know: %s" % (path, line))
            erc = [x[3:] for x in e[5:] if x.startswith("rc=")]
            if key[:2] == [fp, salt] and erc and erc[0] != rc:
                sys.exit("REFUSED: salt %s was used under this master key with range certificate %s (rank %s); this "
                         "sealing names %s. The ranks of one image set share one certificate" % (salt, erc[0][:16], key[2], rc[:16]))
            if key[0] == fp and erc and "none" not in (erc[0], rc) and erc[0] != rc:
                sys.exit("REFUSED: this master key already sealed an image set under range certificate %s (salt %s); "
                         "this sealing names %s. A master key seals one certified set: a new set needs a new master key "
                         "(the die does not authenticate the salt, so two sets under one key could be mixed on a board)" % (erc[0][:16], e[2] if e[0] == "v2" else e[1], rc[:16]))
            if key == [fp, salt, str(rank)]:
                if old != content:
                    sys.exit("REFUSED: salt %s was used under this master key for rank %d with other page contents (%s); "
                             "draw a fresh salt (--salt new)" % (salt, rank, old))
                same = True
        if not same:
            if not text:
                f.write("# wkey salt ledger (seal_image.py): v2 master_fingerprint salt rank content_sha256 out_dir utc\n")
            f.write("v2 %s %s %d %s %s rc=%s\n" % (fp, salt, rank, content, note, rc))
            f.flush(); os.fsync(f.fileno())
    return same


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("image"); ap.add_argument("out")
    ap.add_argument("--rank", type=int, required=True)
    ap.add_argument("--master", required=True)
    ap.add_argument("--salt", required=True, help="64 hex digits, or 'new' for a fresh random salt (the rule for a new image)")
    ap.add_argument("--ledger", required=True, help="the salt ledger of this master key")
    ap.add_argument("--new-ledger", action="store_true", help="create the ledger (first sealing under a new master key)")
    ap.add_argument("--model", required=True); ap.add_argument("--layout", required=True)
    ap.add_argument("--digests", help="a digest ROM made elsewhere; default: derive the table from IMAGE")
    ap.add_argument("--tag", required=True)
    ap.add_argument("--root-pages", type=int, default=0); ap.add_argument("--roots-per-block", type=int, required=True)
    ap.add_argument("--pad-to-block", action="store_true", help="pad the derived table with zero roots to whole root blocks")
    ap.add_argument("--scheme", choices=["kdf", "master"], default="kdf")
    ap.add_argument("--page", type=int, default=68)
    ap.add_argument("--build-word", type=lambda v: int(v, 0), default=0)
    ap.add_argument("--range-cert", default=None, help="the range certificate (sim/range_cert.py check, ranks 0..7)")
    ap.add_argument("--no-range-cert", action="store_true", help="seal without a range certificate: a test image only")
    ap.add_argument("--sched", default=None, help="with --range-cert and an explicit --layout: the die build's schedule ROM "
                    "(with --layout auto it is the one named there)")
    a = ap.parse_args()
    if os.path.exists(a.out) and os.listdir(a.out):
        sys.exit("%s exists and is not empty: sealed images go to a new directory" % a.out)
    auto = a.layout.startswith("auto:"); a.layout_spec = a.layout
    master, model, tag = (bytes.fromhex(x) for x in (a.master, a.model, a.tag))
    layout = None if auto else bytes.fromhex(a.layout)
    if len(master) != 32:
        sys.exit("REFUSED: the master key must be exactly 32 bytes (64 hex digits), not %d (input check 3)" % len(master))
    if a.scheme == "master" and master != DEMO_MASTER:
        sys.exit("REFUSED: --scheme master only with the public demo master key a0..bf (input check 4)")
    salt = os.urandom(32) if a.salt == "new" else bytes.fromhex(a.salt)
    if len(salt) != 32 or salt == b"\0" * 32:
        sys.exit("the salt must be 32 nonzero bytes (the die refuses a zero salt)")
    if not 0 <= a.rank < 8:
        sys.exit("the rank must be 0 to 7")
    ledger = os.path.abspath(a.ledger)
    fp = master_fingerprint(master)
    if a.no_range_cert and a.range_cert:
        sys.exit("give --range-cert or --no-range-cert, not both")
    rc_digest = "none"
    if a.no_range_cert:
        if master != DEMO_MASTER:
            sys.exit("REFUSED: --no-range-cert only with the public demo master key (test images); a real master key "
                     "needs --range-cert")
        rc_note = "range certificate: none (--no-range-cert: a test image under the demo key, not to be deployed)"
    elif not a.range_cert:
        sys.exit("REFUSED: no range certificate. Give --range-cert CERT.json (sim/range_cert.py check over ranks 0..7), "
                 "or --no-range-cert for a test image that is not to be deployed")
    img = open(a.image, "rb")                                    # one handle for the hashes and the pages (check 1)
    st0 = os.fstat(img.fileno())
    image_sha = sha256_fd(img)
    with open(a.image + ".idx", "rb") as f:                      # the index read once: certified, parsed and recorded
        idx_bytes = f.read()                                     # from the same bytes
    idx_sha = hashlib.sha256(idx_bytes).hexdigest()
    if a.range_cert:                                             # certificate of these bytes (check 1 holds them)
        sched = a.layout.split(":")[1] if auto else a.sched
        rc_note, rc_digest = range_cert_gate(a.range_cert, a.image, a.rank, image_sha, idx_sha, sched)
    regs = read_regions(idx_bytes.decode(), a.page)
    content = content_digest(image_sha, a.page, regs)
    derived = a.digests is None
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    stage = tempfile.mkdtemp(prefix=".seal-stage-", dir=os.path.dirname(os.path.abspath(a.out)))
    try:
        if derived:                                              # the root table from the image, staged
            import page_roots
            with open(os.path.join(stage, "roots.log"), "w") as rl:
                table, n, covered, served, split, hi_base = page_roots.image_table(a.image, a.rank, a.page, N_LANES, log=rl)
            if a.pad_to_block and not a.root_pages:
                a.root_pages = -(-n // a.roots_per_block) * a.roots_per_block
            if a.root_pages:
                if a.root_pages < n:
                    sys.exit("--root-pages %d is below the table's length %d" % (a.root_pages, n))
                table += b"\0" * (32 * (a.root_pages - n))
                if not hi_base:
                    split = a.root_pages
            a.root_pages = len(table) // 32
            with io.StringIO() as quiet:                         # write_table prints roots.params; keep stdout the manifest
                so, sys.stdout = sys.stdout, quiet
                try:
                    page_roots.write_table(stage, table, tag, a.roots_per_block, extra="ROOT_SPLIT=%d ROOT_HI_BASE=%d\nrank %d page %d lanes %d covered_slices %d lane_pages %d blind zero image %s\n" % (
                        split, hi_base, a.rank, a.page, N_LANES, covered, served, a.image))
                finally:
                    sys.stdout = so
            rom = os.path.join(stage, "root-block-digests.hex")
        elif not a.root_pages:
            sys.exit("--digests needs --root-pages")
        else:
            rom = a.digests
        dig = wkey_kdf.admit_digest(tag, a.root_pages, a.roots_per_block, wkey_kdf.read_rom(rom))
        if auto:
            if not derived:
                sys.exit("--layout auto needs the table derived from the image")
            import layout_id
            f = a.layout.split(":")
            layout = bytes.fromhex(layout_id.layout_id(layout_id.read_sched(f[1]), int(f[2], 0), int(f[3], 0), int(f[4], 0), a.page, N_LANES,
                                                       1, int(f[5], 0), int(f[6], 0), a.root_pages, split, hi_base,
                                                       int(f[7], 0), a.roots_per_block, int(f[8], 0) if len(f) > 8 else 1))
            a.layout = layout.hex()
        lk = wkey_kdf.lane_key(master, model, layout, dig, salt, a.build_word)
        assert lk == wkey_kdf.lane_key_openssl(master, model, layout, dig, salt, a.build_word)
        key = lk if a.scheme == "kdf" else master
        resealed = claim_salt(ledger, a.new_ledger, fp, salt.hex() if a.scheme == "kdf" else "raw-master", a.rank, content,
                              "%s %s" % (os.path.abspath(a.out).replace(" ", "%20"), time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())),
                              rc_digest)
        os.makedirs(a.out, exist_ok=True)
        staged = sorted(os.listdir(stage))                       # the derived table's files (deleted again by check 1)
        for name in staged:
            os.replace(os.path.join(stage, name), os.path.join(a.out, name))
    finally:
        shutil.rmtree(stage, ignore_errors=True)
    if derived:
        a.digests = os.path.join(a.out, "root-block-digests.hex")
    gcm = AESGCM(key)
    P = a.page
    stem = os.path.join(a.out, "die%d" % a.rank)
    sealed_digests = []
    t0 = time.time(); rec = 0; pages = 0
    with open(stem + ".sealed", "wb") as out, open(stem + ".sealed.idx", "w") as idx:
        idx.write("# seal_image.py: base_page npages first_record (record = first_record + lane * npages + page - base_page); "
                  "record = %d B ciphertext + 16 B tag; scheme %s\n" % (P * 64, a.scheme))
        for name, base, n, off in regs:
            bp, np_ = base // P, (n + P - 1) // P
            idx.write("%d %d %d %s\n" % (bp, np_, rec, name))
            rh = hashlib.sha256()
            for lane in range(N_LANES):
                img.seek(off + lane * n * 64)
                data = img.read(n * 64)
                if len(data) != n * 64:
                    sys.exit("region %s reaches past the end of the image" % name)
                rh.update(data)
                data += b"\0" * (np_ * P * 64 - len(data))
                for k in range(np_):
                    page = (a.rank << 29) | (lane << 22) | (bp + k)
                    iv = b"\0" * 8 + page.to_bytes(4, "big")
                    aad = b"NDIE-IMMUTABLE-PAGE-v1\0" + model + layout + b"\0" * 8 + page.to_bytes(4, "big")
                    out.write(gcm.encrypt(iv, data[k * P * 64:(k + 1) * P * 64], aad))
                    pages += 1
            rec += N_LANES * np_
            sealed_digests.append(rh.hexdigest())
    # input check 1: the bytes sealed are the bytes whose hash is in the ledger
    st1 = os.fstat(img.fileno())
    try:
        st_path = os.stat(a.image)
    except OSError:
        st_path = None
    changed = []
    if sha256_fd(img) != image_sha:
        changed.append("the image's SHA-256")
    if region_digests(img, regs) != sealed_digests:
        changed.append("a region's bytes between the sealing and the check after it")
    if (st1.st_size, st1.st_mtime_ns) != (st0.st_size, st0.st_mtime_ns):
        changed.append("the image's size or modification time")
    if st_path is None or (st_path.st_dev, st_path.st_ino) != (st0.st_dev, st0.st_ino):
        changed.append("the file at the image's path (replaced)")
    if changed:
        for x in [stem + ".sealed", stem + ".sealed.idx"] + [os.path.join(a.out, n) for n in staged]:
            if os.path.exists(x):
                os.remove(x)
        sys.exit("REFUSED: the image changed while it was sealed (%s); the sealed pages and the derived root table were deleted. The salt stays "
                 "recorded for the content hashed before sealing (input check 1)" % "; ".join(changed))
    secs = time.time() - t0
    with open(stem + ".manifest", "w") as m:
        m.write("seal_image.py, %s UTC, %.1f s\n" % (time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), secs))
        m.write("scheme %s (%s)\n" % (a.scheme, "lane_key = KBKDF(master; MODEL, LAYOUT, admit_digest, salt)" if a.scheme == "kdf"
                                       else "the master key itself, a negative control: the die must reject it"))
        m.write("rank %d page %d beats regions %d pages %d\n" % (a.rank, P, len(regs), pages))
        m.write("image %s sha256 %s\nimage.idx sha256 %s\n" % (a.image, image_sha, idx_sha))
        m.write("salt %s (%s; offer it to the die as wkey_salt with the master key)\n" % (
            salt.hex(), "fresh random, os.urandom" if a.salt == "new" else "given"))
        m.write("content sha256 %s (image, page size, regions)\n" % content)
        m.write(rc_note + "\n")
        m.write("range_cert_digest %s\n" % rc_digest)
        m.write("ledger %s (%s)\n" % (ledger, "this salt and content were already recorded: a re-seal of the same pages" if resealed
                                        else "new entry"))
        m.write("master fingerprint %s%s\nMODEL %s\nLAYOUT %s\nMODEL_TAG %s\nroot_pages %d roots_per_block %d digests %s sha256 %s\n" % (
            fp, " (master = the demo key a0..bf)" if master == DEMO_MASTER else "", a.model, a.layout, a.tag, a.root_pages, a.roots_per_block, a.digests, sha256_file(a.digests)))
        m.write("root table: %s\n" % ("DERIVED from the image (page_roots.py); roots.params: " + " ".join(open(os.path.join(a.out, "roots.params")).read().split("\n")[0:2])
                                       if derived else "NOT derived from the image (--digests): a ROOT_CHECK = 1 die opens no page of it"))
        m.write("admit_digest %s\nlane_key %s\nsealing key %s\nbuild_word %d\n" % (dig.hex(), lk.hex(), key.hex(), a.build_word))
        if auto:
            m.write("LAYOUT computed (layout_id.py) from %s\n" % ":".join(["auto"] + a.layout_spec.split(":")[1:]))
        m.write("image checked unchanged after sealing: whole-image SHA-256, %d region digests, size, mtime, path\n" % len(regs))
        m.write("die%d.sealed sha256 %s\ndie%d.sealed.idx sha256 %s\n" % (a.rank, sha256_file(stem + ".sealed"), a.rank,
                                                                         sha256_file(stem + ".sealed.idx")))
    print(open(stem + ".manifest").read(), end="")


if __name__ == "__main__":
    main()
