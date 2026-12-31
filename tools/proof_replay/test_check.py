"""Change inputs in a temporary copy and run the same check as CI."""

from contextlib import contextmanager
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check


class InputChanges(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name)
        cls.record = check.load(check.ROOT)
        files = {path for group in cls.record["groups"].values() for path in group.get("files", {})}
        for name in files | {check.RECORD, check.PAGE, check.GUIDE, "tools/proof_replay/check.py"}:
            target = cls.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(check.ROOT / name, target)

    def run_check(self, *affected):
        proc = subprocess.run([sys.executable, "-I", "-S", "-B", "tools/proof_replay/check.py"],
                              cwd=self.root, capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode, 1 if affected else 0, proc.stderr)
        self.assertEqual(set(re.findall(r"^Rerun (\S+) ", proc.stderr, re.M)), set(affected), proc.stderr)
        for name in affected:
            for theorem in self.record["replays"][name]["theorems"]:
                self.assertIn(theorem, proc.stderr)
        return proc.stderr

    @contextmanager
    def change(self, name):
        copy = self.root / name
        try:
            yield copy
        finally:
            if copy.is_symlink():
                copy.unlink()
            shutil.copyfile(check.ROOT / name, copy)

    def test_one_byte_in_theorem(self):
        name = "evidence/simplestories-first-v-profile/all-vocabulary-profiles.lisp"
        with self.change(name) as book:
            data = book.read_bytes()
            book.write_bytes(bytes([data[0] ^ 1]) + data[1:])
            self.assertIn(name, self.run_check("first-v"))

    def test_shared_hardware(self):
        name = ("demos/simplestories-v2-5m/variants/kv-protected/hardware/"
                "project/adapter.sv")
        with self.change(name) as path:
            path.write_bytes(path.read_bytes() + b"// edit\n")
            self.assertIn(name, self.run_check("step", "clear"))

    def test_shared_acl2_book(self):
        name = "evidence/stories260k-fit14/sources/accesses.lisp"
        with self.change(name) as book:
            book.write_bytes(book.read_bytes() + b"\n")
            self.assertIn(name, self.run_check("fit14-rtl", "fit14-netlist",
                                                "fit03-rtl", "fit03-netlist"))

    def test_fit03_package_only(self):
        name = ("evidence/stories260k-fit14/replay/loaded-versions/"
                "0397c519a9128e81ee6399032c87c1dbf81bf81d47872a090395a3a712b058fc/"
                "native-public-service-terminal.lisp")
        with self.change(name) as book:
            book.write_bytes(book.read_bytes() + b"\n")
            msg = self.run_check("fit14-netlist")
            self.assertIn("Recheck fit03-netlist", msg)
            self.assertIn("rebuild.py --check", msg)
            self.assertIn("No seeded netlist proof input changed", msg)
            self.assertIn(name, msg)
            proc = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "tools/proof_replay/check.py",
                 "--fingerprint", "fit03-netlist"], cwd=self.root,
                capture_output=True, text=True, timeout=60)
            self.assertEqual(proc.returncode, 1)
            self.assertEqual(proc.stdout, "")

    def test_precheck_and_shared_dependency(self):
        name = "evidence/stories260k-fit14/sources/accesses.lisp"
        with self.change(name) as book:
            book.unlink()
            msg = self.run_check("fit14-rtl", "fit14-netlist", "fit03-rtl", "fit03-netlist")
            self.assertIn("Recheck fit03-netlist", msg)
            self.assertNotIn("No seeded netlist proof input changed", msg)

    def test_precheck_cannot_be_dropped(self):
        with self.change(check.RECORD) as path:
            data = json.loads(path.read_bytes())
            del data["replays"]["fit03-netlist"]["package_checks"]
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "preliminary checks"):
                check.load(self.root)

    def test_boot_simulator_pin(self):
        with self.change(check.RECORD) as path:
            data = json.loads(path.read_bytes())
            tools = data["groups"]["boot"]["tools"]
            tools["Icarus Verilog"] = "changed"
            path.write_text(json.dumps(data))
            self.assertIn("Input fingerprint changed", self.run_check("boot"))
            del tools["Icarus Verilog"]
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "boot simulator"):
                check.load(self.root)

    def test_shared_model(self):
        name = "demos/simplestories-v2-5m/assets/board1-real-semantic-image2048.bin"
        with self.change(name) as image:
            with image.open("ab") as f:
                f.write(b"!")
            self.assertIn(name, self.run_check("first-v", "step", "clear"))

    def test_generated_lean_input(self):
        name = "evidence/stories260k-fit14-lean/Stories260k/Generated/service_wiremap.json"
        with self.change(name) as path:
            path.write_text("{}")
            self.assertIn(name, self.run_check("fit14-lean"))

    def test_tool_and_generated_pins(self):
        for group, field in (("lean", "tools"), ("sampled-netlist", "generated")):
            with self.subTest(group=group), self.change(check.RECORD) as path:
                data = json.loads(path.read_bytes())
                values = data["groups"][group][field]
                values[next(iter(values))] = "0" * 64
                path.write_text(json.dumps(data))
                self.run_check("fit14-lean" if group == "lean" else "fit03-netlist")

    def test_missing_and_symbolic_link(self):
        name = "evidence/simplestories-four-bank-boot/order-reset.lisp"
        with self.change(name) as book:
            book.unlink()
            self.assertIn(name, self.run_check("boot"))
            book.symlink_to(check.ROOT / name)
            self.assertIn(name, self.run_check("boot"))

    def test_symlinked_parent(self):
        directory = self.root / "evidence/simplestories-four-bank-boot"
        saved = directory.with_name("original-boot")
        directory.rename(saved)
        try:
            directory.symlink_to(saved, target_is_directory=True)
            self.assertIn("symbolic link", self.run_check("boot"))
        finally:
            if directory.is_symlink():
                directory.unlink()
            saved.rename(directory)

    def test_added_proof(self):
        name = "evidence/stories260k-fit03-rtl/new-book.lisp"
        book = self.root / name
        self.addCleanup(book.unlink)
        book.write_text("; extra proof file\n")
        self.assertIn(name, self.run_check("fit03-rtl"))

    def test_unrelated_text(self):
        (self.root / "README.md").write_text("Unrelated release documentation.\n")
        self.run_check()

    def test_generated_docs_match_each_replay(self):
        page = (self.root / check.PAGE).read_text()
        guide = (self.root / check.GUIDE).read_text()
        self.assertEqual(page, check.render(self.record))
        self.assertEqual(guide, check.guide(self.root, self.record))
        for row in self.record["replays"].values():
            line, = [s for s in page.splitlines() if f"](../{row['guide']})" in s]
            self.assertIn(row["date"], line)
            self.assertIn(row["machine"], line)
            for field in ("command", "commit", "result", "input_sha256"):
                self.assertIn(row[field], guide)
            for name in row["theorems"]:
                self.assertIn(name, guide)

    def test_stale_or_missing_run_details(self):
        for name, option in ((check.PAGE, "--page"), (check.GUIDE, "--guide")):
            with self.subTest(name=name), self.change(name) as path:
                original = path.read_bytes()
                path.write_bytes(original + b"extra")
                proc = subprocess.run([sys.executable, "-ISB", "tools/proof_replay/check.py"],
                                      cwd=self.root, capture_output=True, text=True, timeout=60)
                self.assertEqual(proc.returncode, 1)
                self.assertIn(option, proc.stderr)
                fixed = subprocess.check_output([sys.executable, "-ISB",
                                                 "tools/proof_replay/check.py", option],
                                                cwd=self.root, timeout=60)
                self.assertEqual(fixed, original)
        with self.change(check.GUIDE) as path:
            path.write_text("No marker")
            with self.assertRaisesRegex(ValueError, "marker"):
                check.guide(self.root, self.record)

    def test_unfinished_replay(self):
        for key, value in (("status", "pending"), ("evidence_sha256", {}),
                           ("commit", "1234567"), ("evidence_sha256", {"log": "missing"})):
            with self.subTest(field=key), self.change(check.RECORD) as path:
                data = json.loads(path.read_bytes())
                data["replays"]["boot"][key] = value
                path.write_text(json.dumps(data))
                with self.assertRaises(ValueError):
                    check.load(self.root)

    def test_fingerprint_refuses_unrecorded_change(self):
        name = "evidence/simplestories-first-v-profile/all-vocabulary-profiles.lisp"
        with self.change(name) as book:
            book.write_bytes(b"")
            proc = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "tools/proof_replay/check.py",
                 "--fingerprint", "first-v"], cwd=self.root,
                capture_output=True, text=True, timeout=60)
            self.assertEqual(proc.returncode, 1)
            self.assertIn("Files differ", proc.stderr)
            self.assertEqual(proc.stdout, "")

    def test_complete_inventory(self):
        with self.change(check.RECORD) as path:
            data = json.loads(path.read_bytes())
            del data["replays"]["clear"]
            path.write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                check.load(self.root)


if __name__ == "__main__":
    unittest.main()
