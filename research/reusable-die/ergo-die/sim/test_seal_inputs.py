"""Tests of seal_image.py's four input checks.
  python3 -B sim/test_seal_inputs.py -v        (needs the cryptography package; writes only to a temporary folder)
SEAL_TOOL=PATH runs the same cases against another seal_image.py (a control: a copy without the checks must
fail every case, because it accepts each input). Each case is an input under which a sealing could reuse a
(key, nonce) pair:
  1. the image changes while it is sealed (kept changed; changed and restored with its modification time; the file
     at the path replaced);
  2. a region reaches past page index 2^22 - 1 of a lane;
  3. a master key that is not 32 bytes;
  4. --scheme master with a key other than the public demo key.
Case 1 runs the tool in-process through a small driver that wraps AESGCM, so that the image is written at a fixed
point of the sealing loop (deterministic; nothing in the tool is changed for the test)."""
import hashlib, os, subprocess, sys, tempfile, textwrap, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.environ.get("SEAL_TOOL") or os.path.join(HERE, "seal_image.py")
MASTER = bytes(range(0xa0, 0xc0)).hex()
REGION = 68 * 64 * 128                                           # one page on each of the 128 lanes
# the tool refuses to seal without a range certificate unless --no-range-cert (demo master only) is given. These
# cases are about the four input checks, not the certificate, so they pass --no-range-cert to a
# tool that has it.
# Each refusal must name its input check: a non-demo master with --no-range-cert is refused by the demo-only rule
# too, so an exit code alone would not show that checks 3 and 4 work.
with open(TOOL) as _f:
    NO_CERT = ["--no-range-cert"] if "--no-range-cert" in _f.read() else []

DRIVER = textwrap.dedent('''
    import os, sys, importlib.util
    tool, mode, image = sys.argv[1], sys.argv[2], sys.argv[3]
    spec = importlib.util.spec_from_file_location("seal_image_under_test", tool)
    m = importlib.util.module_from_spec(spec); sys.path.insert(0, os.path.dirname(tool)); spec.loader.exec_module(m)
    real, count = m.AESGCM, [0]
    st = os.stat(image); orig = open(image, "rb").read()
    def flip(at):
        with open(image, "r+b") as f:
            f.seek(at); b = f.read(64); f.seek(at); f.write(bytes(x ^ 0xff for x in b))
    class Wrapped:
        def __init__(self, key): self.g = real(key)
        def encrypt(self, iv, data, aad):
            count[0] += 1
            if count[0] == 1:                                    # during region 0: change region 1 (not yet read)
                if mode == "replace":
                    tmp = image + ".new"; open(tmp, "wb").write(orig); os.replace(tmp, image)
                elif mode in ("keep", "restore"):
                    flip(%d)
            if mode == "restore" and count[0] == 129:            # region 1 was read changed: put it back, and the mtime
                flip(%d); os.utime(image, ns=(st.st_atime_ns, st.st_mtime_ns))
            return self.g.encrypt(iv, data, aad)
    m.AESGCM = Wrapped
    sys.argv = [tool] + sys.argv[4:]
    m.main()
''' % (REGION, REGION))


class Inputs(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.d = self.tmp.name
        self.w("dig.hex", "".join(hashlib.sha256(b"r%d" % i).hexdigest() + "\n" for i in range(2)).encode())
        self.w("drive.py", DRIVER.encode())
        self.image("a", [(0, 68, 0), (68, 68, REGION)])
        self.led = os.path.join(self.d, "ledger.txt")

    def tearDown(self): self.tmp.cleanup()

    def w(self, name, data):
        with open(os.path.join(self.d, name), "wb") as f: f.write(data)

    def image(self, name, regions):                              # regions: (base beats, beats, offset)
        size = max(off + 128 * n * 64 for _, n, off in regions)
        self.w(name, os.urandom(size))
        self.w(name + ".idx", "".join("1 r%d 0 0 %d %d %d\n" % (i, b, n, o) for i, (b, n, o) in enumerate(regions)).encode())

    def args(self, image, out, salt="new", rank=3, master=MASTER, extra=(), derived=False):
        table = ["--pad-to-block"] if derived else ["--digests", "dig.hex", "--root-pages", "8"]   # derived: the page check's table
        a = [image, out, "--rank", str(rank), "--master", master, "--salt", salt, "--model", "61" * 32, "--layout",
             "47" * 32, *table, "--tag", "2b" * 32, "--roots-per-block", "4",
             "--ledger", self.led, *NO_CERT, *extra]
        if not os.path.exists(self.led): a.append("--new-ledger")
        return a

    def run_tool(self, *a, **k):
        return subprocess.run([sys.executable, "-B", TOOL, *self.args(*a, **k)], cwd=self.d, capture_output=True, text=True)

    def run_driver(self, mode, *a, **k):
        return subprocess.run([sys.executable, "-B", "drive.py", TOOL, mode, os.path.join(self.d, "a"), *self.args(*a, **k)],
                              cwd=self.d, capture_output=True, text=True)

    def ok(self, r): self.assertEqual(r.returncode, 0, r.stderr)

    def refused(self, r, out, written_ok=False, check=None):
        self.assertNotEqual(r.returncode, 0, "accepted")
        self.assertNotIn("Traceback", r.stderr)
        if check is not None:
            self.assertIn("(input check %d)" % check, r.stderr, "refused, but not by input check %d" % check)
        sealed = os.path.join(self.d, out, "die3.sealed")
        if written_ok:                                           # refused after sealing: the pages must be gone
            self.assertFalse(os.path.exists(sealed), "sealed pages were left")
            left = [n for n in ("roots.hex", "root-block-digests.hex", "slice-roots.bin", "roots.params", "roots.log")
                    if os.path.exists(os.path.join(self.d, out, n))]
            self.assertEqual(left, [], "the derived root table was left")
        else:
            self.assertFalse(os.path.exists(os.path.join(self.d, out)), "pages were written")

    # 1. the image changes while it is sealed
    def test_1_image_changed_and_kept(self):
        self.refused(self.run_driver("keep", "a", "o1"), "o1", written_ok=True, check=1)

    def test_1_image_changed_and_restored(self):
        self.refused(self.run_driver("restore", "a", "o1"), "o1", written_ok=True, check=1)

    def test_1_image_replaced_at_its_path(self):
        self.refused(self.run_driver("replace", "a", "o1"), "o1", written_ok=True, check=1)

    def test_1_driver_unchanged_image_passes(self):              # the driver itself does not cause the refusal
        self.ok(self.run_driver("none", "a", "o1"))

    def test_1_image_changed_derived_table(self):               # the page check's derived table: deleted with the pages
        self.refused(self.run_driver("keep", "a", "o1", derived=True), "o1", written_ok=True, check=1)

    def test_1_driver_unchanged_derived_table_passes(self):
        r = self.run_driver("none", "a", "o1", derived=True)
        self.ok(r)
        self.assertTrue(os.path.exists(os.path.join(self.d, "o1", "root-block-digests.hex")))

    # 2. page index 2^22
    def test_2_region_past_page_2_22(self):
        self.image("hi", [((2 ** 22 - 1) * 68, 136, 0)]); self.refused(self.run_tool("hi", "o1", rank=0), "o1", check=2)

    def test_2_region_up_to_last_page_passes(self):
        self.image("hi", [((2 ** 22 - 1) * 68, 68, 0)]); self.ok(self.run_tool("hi", "o1", rank=0))

    # 3. master key length
    def test_3_master_16_bytes(self): self.refused(self.run_tool("a", "o1", master="a5" * 16), "o1", check=3)

    def test_3_master_33_bytes(self): self.refused(self.run_tool("a", "o1", master="a5" * 33), "o1", check=3)

    # 4. raw-master scheme only with the demo key
    def test_4_raw_master_other_key(self):
        self.refused(self.run_tool("a", "o1", master="a5" * 32, extra=["--scheme", "master"]), "o1", check=4)

    def test_4_raw_master_demo_key_passes(self):
        self.ok(self.run_tool("a", "o1", extra=["--scheme", "master"]))


if __name__ == "__main__":
    unittest.main()
