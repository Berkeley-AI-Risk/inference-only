"""Offline decision tests. All changes are in memory."""
from copy import deepcopy
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("approval", Path(__file__).with_name("check.py"))
approval = importlib.util.module_from_spec(spec)
spec.loader.exec_module(approval)


class ApprovalTests(unittest.TestCase):
    def setUp(self):
        self.profile = approval.read(approval.PROFILE)
        self.request = approval.read(approval.HERE / "allowed.json")

    def test_allowed_options(self):
        approval.check_profile(self.profile)
        approval.check_request(self.profile, self.request)
        for code in (0, 2):
            for seed in ("0" * 32, "f" * 32):
                for length, count in ((2048, 1), (1921, 128)):
                    approval.check_request(self.profile, {
                        "prompt_ids": [4018] * length, "steps": count,
                        "temperature_code": code, "seed_hex": seed})

    def test_board_supported_but_excluded(self):
        with self.assertRaisesRegex(ValueError, "temperature"):
            approval.check_request(self.profile, approval.read(approval.HERE / "denied.json"))
        with self.assertRaisesRegex(ValueError, "temperature"):
            approval.check_request(self.profile, dict(self.request, temperature_code=1))

    def test_changed_commitments(self):
        for field in self.profile["commitments_sha256"]:
            candidate = deepcopy(self.profile)
            candidate["commitments_sha256"][field] = "0" * 64
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "new approval"):
                approval.check_profile(candidate)

    def test_changed_function_or_controls(self):
        for section, field, value in [
                ("numbers", "normalization", "truncate"),
                ("numbers", "format", "FP16"),
                ("numbers", "attention_denominator_bits", 40),
                ("decoding", "allowed_codes", [0, 1, 2, 3]),
                ("decoding", "seed", "hidden device seed"),
                ("decoding", "generator", "replacement"),
                ("session", "stop_at_eos", True),
                ("session", "max_steps", 129)]:
            candidate = deepcopy(self.profile)
            candidate[section][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "new approval"):
                approval.check_profile(candidate)
        with self.assertRaises(ValueError):
            approval.check_profile(dict(self.profile, updates="unlimited"))

    def test_invalid_request(self):
        for change in [
                {"prompt_ids": []}, {"prompt_ids": [4019]}, {"prompt_ids": [-1]},
                {"prompt_ids": [True]}, {"prompt_ids": [0] * 2048, "steps": 2},
                {"steps": 0}, {"steps": 129}, {"steps": 1.0}, {"steps": True},
                {"seed_hex": "a" * 33}, {"seed_hex": "x" * 32},
                {"temperature_code": 4}, {"temperature_code": False},
                {"temperature_code": 2.0}, {"top_k": 2}]:
            with self.subTest(field=list(change)), self.assertRaises(ValueError):
                approval.check_request(self.profile, {**self.request, **change})
        with self.assertRaises(ValueError):
            approval.unique([("temperature_code", 1), ("temperature_code", 2)])

    def test_altered_payload(self):
        original = Path.read_bytes

        def substitute(path):
            data = original(path)
            if path.name == "board1-real-semantic-image2048.bin":
                return data[:-1] + bytes([data[-1] ^ 1])
            return data

        with patch.object(Path, "read_bytes", substitute), self.assertRaisesRegex(
                ValueError, "changed file board1-real"):
            approval.check_release(self.profile["commitments_sha256"])


if __name__ == "__main__":
    unittest.main()
