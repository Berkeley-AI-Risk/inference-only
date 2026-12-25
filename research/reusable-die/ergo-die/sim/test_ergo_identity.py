"""Small public synthetic fixtures. No model, RTL build or external data required."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
PAGE_BYTES = 128 * 64 * 68
QWEN = "611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df"
ZERO_PAGE = ("829157e212af71446f0036d6d595a525fab579bf10fb009f6df261afef4bc168",
             "54612056a0a5cde01c865113f5245593028ece3b3cbf5746a8ba657116db5131")


def python(script, *args):
    return subprocess.run([sys.executable, "-I", "-S", "-B", HERE / script, *args],
                          capture_output=True, text=True)


class FixtureTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.build = self.root / "build"
        (self.build / "src").mkdir(parents=True)
        self.configure(2)
        for rank in range(8):
            (self.root / f"die{rank}.img").write_bytes(bytes([rank]) * PAGE_BYTES)
            (self.root / f"die{rank}.img.idx").write_text(self.embedding())

    def configure(self, layers, *options):
        self.layers = str(layers)
        config = python("token_shapes.py", "--layers", self.layers, "--tokens", "0", *options)
        config.check_returncode()
        (self.build / "run.cfg").write_text(config.stdout)
        self.cfg = dict(line.split() for line in config.stdout.splitlines() if len(line.split()) == 2)
        schedule = python("sched_rom.py", self.build / "run.cfg")
        schedule.check_returncode()
        (self.build / "sched.hex").write_text(schedule.stdout)
        (self.build / "fence.txt").write_text(f"{self.cfg['kv_base']} {self.cfg['kv_hi']}\n")

    def embedding(self, page=0, offset=0):
        return f"14 emb -1 -1 {int(self.cfg['emb_base']) + page * 68} 68 {offset}\n"

    def generate(self, *args, target="die", reject=None):
        p = python("ergo_identity.py", "--images", self.root, "--build", self.build,
                   "--layers", self.layers, "--target", target, *args)
        if reject:
            self.assertNotEqual(p.returncode, 0)
            self.assertEqual(p.stdout, "")
            self.assertIn("Ergo identity refused: ", p.stderr)
            self.assertIn(reject, p.stderr)
            self.assertNotIn("Traceback", p.stderr)
            return
        self.assertEqual(p.returncode, 0, p.stderr)
        record = json.loads((self.build / "identity.json").read_bytes())
        self.assertIs(record["model"]["fixture_only"], True)
        ids = (record["model_sha256"], record["layout_sha256"])
        self.assertEqual(p.stdout, " ".join(ids) + "\n")
        return ids

    def test_reproducible_die(self):
        self.assertEqual(self.generate(), ZERO_PAGE)
        self.assertEqual(self.generate("--expect", ZERO_PAGE[0]), ZERO_PAGE)
        self.generate("--expect", QWEN, reject="unexpected Ergo fixture model")
        self.generate("--expect", ZERO_PAGE[1], reject="unexpected Ergo fixture model")
        self.generate("--rank", "8", reject="invalid target rank")
        # Ignore machine-specific comments for logical identity only.
        (self.root / "die0.img.idx").write_text("# directory /somewhere\n" + self.embedding())
        self.assertEqual(self.generate(), ZERO_PAGE)
        (self.root / "die0.img").write_bytes(b"x" + bytes(PAGE_BYTES - 1))
        self.generate("--expect", ZERO_PAGE[0], reject="unexpected Ergo fixture model")
        new_model, layout = self.generate()
        self.assertNotEqual(new_model, ZERO_PAGE[0])
        self.assertEqual(layout, ZERO_PAGE[1])

    def test_card_assignment_and_order(self):
        card, layout = self.generate(target="card")
        self.assertNotEqual(card, ZERO_PAGE[0])
        self.assertEqual(self.generate(target="card"), (card, layout))
        self.generate("--expect", ZERO_PAGE[0], target="card", reject="unexpected Ergo fixture model")
        r1, r7 = self.root / "die1.img", self.root / "die7.img"
        first, last = r1.read_bytes(), r7.read_bytes()
        r1.write_bytes(last)
        r7.write_bytes(first)
        self.generate("--expect", card, target="card", reject="unexpected Ergo fixture model")
        changed, same_layout = self.generate(target="card")
        self.assertNotEqual(card, changed)
        self.assertEqual(layout, same_layout)
        r1.write_bytes(bytes(PAGE_BYTES))
        self.assertNotEqual(self.generate("--rank", "1")[0], ZERO_PAGE[0])
        r7.unlink()
        self.generate(target="card", reject="die7.img")

    def test_region_order_and_bad_indices(self):
        index = self.root / "die0.img.idx"
        (self.root / "die0.img").write_bytes(bytes(PAGE_BYTES) + b"z" * PAGE_BYTES)
        a, b = self.embedding(), self.embedding(1, PAGE_BYTES)
        index.write_text(a + b)
        ordered = self.generate()
        index.write_text(b + a)
        reordered = self.generate()
        self.assertNotEqual(ordered[0], reordered[0])
        self.assertNotEqual(ordered[1], reordered[1])
        for invalid, why in (("", "empty region index"), ("bad\n", "invalid region index line"),
                             (a + a, "overlapping lane addresses"),
                             (self.embedding(1, 2 * PAGE_BYTES), "region outside image"),
                             ("# build_image.py: die 2;\n" + a, "index rank differs from rank"),
                             ("14 emb -1 -1 1 68 0\n", "unaligned region or K/V overlap")):
            with self.subTest(index=invalid):
                index.write_text(invalid)
                self.generate(reject=why)

    def test_configuration_and_repeated_layers(self):
        self.configure(2, "--wfmt", "int8")
        (self.root / "die0.img.idx").write_text(self.embedding())
        self.assertNotEqual(self.generate()[0], ZERO_PAGE[0])
        self.configure(64)
        base = int(self.cfg["lconst_base"])
        (self.root / "die0.64.idx").write_text("".join(
            f"16 lconst {layer} -1 {base + layer * 68} 68 0\n" for layer in range(1, 64)))
        options = ("--index-suffix", ".64.idx")
        self.generate(*options, "--expect", ZERO_PAGE[0], reject="unexpected Ergo fixture model")
        self.generate(*options)
        model = json.loads((self.build / "identity.json").read_bytes())["model"]
        self.assertEqual(model["fixture"], "aliased-regions")
        self.assertEqual(model["shards"][0]["reused_slices"], 62)
        self.assertEqual(model["layers"], 64)
        (self.build / "sched.hex").write_text("0\n")
        self.generate(*options, reject="wrong schedule")

    def test_compiled_runtime_guard(self):
        for name in ("softmax-exp2.hex", "sigmoid_q32.hex"):
            (self.build / name).write_text("00\n")
        model, layout = self.generate()
        self.assertNotEqual(model, ZERO_PAGE[0])
        self.assertEqual(layout, ZERO_PAGE[1])
        source = self.build / "verify.cpp"
        source.write_text('''#include <cstdlib>
#include "ergo_identity.h"
int main(int argc, char** argv) {
    return argc == 4 && verify_ergo_input(std::atoi(argv[1]), argv[2], argv[3]) ? 0 : 1;
}
''')
        compiler = [os.environ.get("CXX", "c++"), "-std=c++17", "-I", HERE,
                    "-I", self.build / "src"]
        prefix = os.environ.get("OSSL")
        if not prefix and sys.platform == "darwin":
            prefix = next((p for p in ("/opt/homebrew/opt/openssl@3", "/usr/local/opt/openssl@3")
                           if Path(p).is_dir()), None)
        if prefix:
            compiler.extend(["-I", Path(prefix) / "include", "-L", Path(prefix) / "lib"])
        exe = self.build / "verify"

        # the guard reads the fixture's layout commitment as FIXTURE_LAYOUT_HEX (the RTL's LAYOUT_HEX is
        # the page check's layout_id when the layout binding is on) and fails without it, or without MODEL_HEX.
        def compile_guard(identity, fixture_layout=layout, rtl_layout="0" * 64):
            defs = [f'-DLAYOUT_HEX="{rtl_layout}"'] + ([f'-DMODEL_HEX="{identity}"'] if identity is not None else [])
            if fixture_layout is not None:
                defs.append(f'-DFIXTURE_LAYOUT_HEX="{fixture_layout}"')
            subprocess.run([*compiler, *defs, source, "-lcrypto", "-o", exe], check=True)

        def verdict(rank=0):
            cmd = [exe, str(rank), self.root / "die0.img", self.root / "die0.img.idx"]
            return subprocess.run(cmd, cwd=self.build).returncode

        compile_guard(model)
        self.assertEqual(verdict(), 0)
        self.assertEqual(verdict(1), 1)
        for path in [self.root / "die0.img", self.root / "die0.img.idx",
                     *(self.build / name for name in ("run.cfg", "fence.txt", "sched.hex",
                                                       "sigmoid_q32.hex", "softmax-exp2.hex"))]:
            with self.subTest(path=path.name):
                original = path.read_bytes()
                path.write_bytes(original + b"x")
                self.assertEqual(verdict(), 1)
                path.write_bytes(original)
        self.assertEqual(verdict(), 0)
        compile_guard(QWEN)
        self.assertEqual(verdict(), 1)
        compile_guard(model, fixture_layout=None)
        self.assertEqual(verdict(), 1)
        compile_guard(None)                          # no MODEL_HEX fails as well
        self.assertEqual(verdict(), 1)
        compile_guard(model, fixture_layout="1" * 64)
        self.assertEqual(verdict(), 1)
        compile_guard(model, rtl_layout=layout)
        self.assertEqual(verdict(), 0)


if __name__ == "__main__":
    unittest.main()
