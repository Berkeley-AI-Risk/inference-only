"""Check the encrypted inventory and reject an unrecognized build before opening a device."""
import json
from pathlib import Path
import tempfile
import unittest
import runtime_profile as profile


class ReleaseTargetTests(unittest.TestCase):
    def test_exact_encrypted_inventory(self):
        self.assertEqual(profile.VARIANTS['encrypted-memory']['inputs_sha256'],
                         '3361bbe05cd8ea087553a674ef0b3bcf2071d5131ef0b2f84bff150a1a4ba86b')
        self.assertEqual(len(profile.hardware_inputs()), 100)

    def test_unrecognized_receipt_rejected(self):
        with tempfile.TemporaryDirectory(prefix="offline-old-build-") as folder:
            path = Path(folder) / "BUILD.json"
            record = {"schema": profile.BUILD_SCHEMA, "variant": "encrypted-memory", "flow_completed": True,
                "source_inputs_verified": True, "source_inputs_unchanged": True,
                "hardware_inputs_sha256": "0" * 64}
            path.write_text(json.dumps(record))
            with self.assertRaisesRegex(ValueError, "selected sources"):
                profile.check_build(path)


if __name__ == "__main__":
    unittest.main()
