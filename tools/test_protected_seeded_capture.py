"""Reject altered exchanges even when the outer digest check is bypassed by the test."""
import copy
from pathlib import Path
import runpy
import unittest

capture = runpy.run_path(str(Path(__file__).with_name("check_protected_seeded_capture.py")))
protocol = runpy.run_path(str(capture["PROTOCOL"]))
wire = capture["load"](capture["HERE"] / "UART-TRACE.json")
check_frames = capture["check_frames"]


class ProtectedSeededControl(unittest.TestCase):
    def test_exact_record(self):
        sample = check_frames(wire, protocol)
        self.assertEqual(sample["commands_and_replies"], 21)
        self.assertEqual(sample["sample_before_clear"], sample["sample_after_clear"])

    def test_changed_exchange(self):
        for phase in ("seeded_image_default", "seeded_image_sample"):
            for index in range(len(wire["phases"][phase])):
                for field in ("tx", "rx"):
                    with self.subTest(phase=phase, index=index, field=field):
                        bad = copy.deepcopy(wire)
                        event = bad["phases"][phase][index]
                        data = bytearray.fromhex(event[field])
                        data[-1] ^= 1
                        event[field] = data.hex()
                        with self.assertRaises(ValueError):
                            check_frames(bad, protocol)

    def test_wrong_valid_response_and_missing_exchange(self):
        bad = copy.deepcopy(wire)
        rows = bad["phases"]["seeded_image_sample"]
        rows[3]["rx"] = rows[4]["rx"]
        with self.assertRaises(ValueError):
            check_frames(bad, protocol)
        rows.pop()
        with self.assertRaises(ValueError):
            check_frames(bad, protocol)


if __name__ == "__main__":
    unittest.main()
