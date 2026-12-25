"""Tests of seal_image.py's salt ledger.
  python3 -B sim/test_seal_ledger.py            (needs the cryptography package; writes only to a temporary folder)
Small random images, the public demo master key. OLD_TOOL=PATH runs the reuse cases against another seal_image.py
that lacks --new-ledger (the control: the tool before the fix must fail them)."""
import concurrent.futures, hashlib, os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
OLD = os.environ.get("OLD_TOOL")
TOOL = OLD or os.path.join(HERE, "seal_image.py")
MASTER = bytes(range(0xa0, 0xc0)).hex()
X, REGION = "11" * 32, 68 * 64 * 128                             # one page on each of the 128 lanes


class Ledger(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.d = self.tmp.name; self.n = 0
        self.w("dig.hex", "".join(hashlib.sha256(b"r%d" % i).hexdigest() + "\n" for i in range(2)).encode())
        self.image("a", [0, 1]); self.image("b", [0, 1])
        self.led = os.path.join(self.d, "ledger.txt")
        if not OLD:
            self.assertEqual(self.seal("a", "first", extra=["--new-ledger"], salt="22" * 32).returncode, 0)

    def tearDown(self): self.tmp.cleanup()

    def w(self, name, data):
        with open(os.path.join(self.d, name), "wb") as f: f.write(data)

    def image(self, name, order, data=None):
        self.w(name, data or os.urandom(2 * REGION))
        self.w(name + ".idx", "".join("1 r%d 0 0 %d 68 %d\n" % (i, 68 * i, REGION * o) for i, o in enumerate(order)).encode())

    def seal(self, image, out, salt=X, rank=3, ledger=None, extra=(), master=MASTER, popen=False):
        cmd = [sys.executable, "-B", TOOL, image, out, "--rank", str(rank), "--master", master, "--salt", salt,
               "--model", "61" * 32, "--layout", "47" * 32, "--digests", "dig.hex", "--tag", "2b" * 32, "--root-pages", "8",
               "--roots-per-block", "4", *extra]
        if ledger or not OLD: cmd += ["--ledger", ledger or self.led]
        if not OLD: cmd += ["--no-range-cert"]                     # these small random images have no range certificate
        return subprocess.run(cmd, cwd=self.d, capture_output=True, text=True)

    def ok(self, r): self.assertEqual(r.returncode, 0, r.stderr)

    def refused(self, r, out, why="was used under this master key"):
        self.assertNotEqual(r.returncode, 0, "accepted")
        self.assertNotIn("Traceback", r.stderr); self.assertIn(why, r.stderr)
        self.assertFalse(os.path.exists(os.path.join(self.d, out)), "pages were written")

    def test_same_pages_again_and_other_ranks(self):
        self.ok(self.seal("a", "o1")); self.ok(self.seal("a", "o2")); self.ok(self.seal("b", "o3", rank=4))

    def test_other_image(self):
        self.ok(self.seal("a", "o1")); self.refused(self.seal("b", "o2"), "o2"); self.ok(self.seal("b", "o3", salt="new"))

    def test_same_bytes_other_index(self):                        # case (a)
        with open(os.path.join(self.d, "a"), "rb") as f: self.image("swap", [1, 0], f.read())
        self.ok(self.seal("a", "o1")); self.refused(self.seal("swap", "o2"), "o2")

    def test_other_output_folder(self):                           # case (b)
        os.makedirs(os.path.join(self.d, "p")); os.makedirs(os.path.join(self.d, "q"))
        self.ok(self.seal("a", "p/o1")); self.refused(self.seal("b", "q/o2"), "q/o2")

    def test_interrupted_run(self):                               # case (c): the seal fails after its first region
        with open(os.path.join(self.d, "a"), "rb") as f: self.w("cut", f.read()[:-64])
        with open(os.path.join(self.d, "a.idx"), "rb") as f: self.w("cut.idx", f.read())
        self.assertNotEqual(self.seal("cut", "o1").returncode, 0)
        self.assertTrue(os.path.getsize(os.path.join(self.d, "o1", "die3.sealed")) > 0)
        self.refused(self.seal("b", "o2"), "o2")

    def test_two_at_once(self):
        for k in range(4):
            s = os.urandom(32).hex()
            with concurrent.futures.ThreadPoolExecutor(2) as ex:
                r = list(ex.map(lambda i: self.seal(i, "t%d%s" % (k, i), salt=s), "ab"))
            self.assertEqual(sorted(x.returncode != 0 for x in r), [False, True])

    def test_missing_and_damaged_ledger(self):
        self.refused(self.seal("a", "o1", ledger=os.path.join(self.d, "none.txt")), "o1", "no ledger at")
        self.refused(self.seal("a", "o2", extra=["--new-ledger"]), "o2", "exists")
        with open(self.led, "a") as f: f.write("v2 half")
        self.refused(self.seal("a", "o3"), "o3", "ends in an incomplete line")

    def test_older_entries(self):
        fp = hashlib.sha256(b"ERGO-WKEY-LEDGER-v1\0" + bytes.fromhex(MASTER)).hexdigest()
        with open(os.path.join(self.d, "a"), "rb") as f: sha = hashlib.sha256(f.read()).hexdigest()
        with open(self.led, "a") as f: f.write("%s %s 3 %s kdf /x 2026-01-01T00:00:00Z\n" % (fp, X, sha))
        self.refused(self.seal("a", "o1"), "o1")

    def test_raw_master_scheme(self):
        raw = ["--scheme", "master"]
        self.ok(self.seal("a", "o1", extra=raw)); self.refused(self.seal("b", "o2", salt="new", extra=raw), "o2")

    def test_page_number_used_twice(self):
        with open(os.path.join(self.d, "a.idx")) as f: self.w("a.idx", f.read().replace(" 68 68 ", " 0 68 ").encode())
        self.refused(self.seal("a", "o1"), "o1", "starts inside the pages of the region before it")

    def test_zero_salt(self): self.refused(self.seal("a", "o1", salt="00" * 32), "o1", "the salt must be 32 nonzero bytes")


if __name__ == "__main__":
    unittest.main()
