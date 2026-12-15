"""Exercise the public H5 protocol with two disposable signer/verifier bindings."""
import hashlib
import json
from pathlib import Path
import secrets
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "reference"))
import home_auth as h
from check_signer_capacity import remaining

MODEL = hashlib.sha256(b"disposable home authorization test model").digest()


class DisposableSignerTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.policy = self.directory / "policy.json"
        self.policy.write_text(json.dumps(h.policy_for([MODEL])))

    def start(self, authority, state):
        # Change only the public fixture selector at construction time.
        with patch.object(h, "HOME_AUTHORITY", authority):
            return h.HomeBase(self.policy, state)

    def challenge(self, key, nonce):
        device = h.BootDevice(key, clock=lambda: 0.0,
                              nonce_source=lambda size: nonce.to_bytes(size, "big"))
        return device, device.boot_verified_root(MODEL)

    def check_grant(self, signer, key, nonce, leaf):
        device, request = self.challenge(key, nonce)
        grant = signer.authorize(request)
        self.assertEqual(int.from_bytes(grant[h.REQUEST_BYTES:h.REQUEST_BYTES + 4], "big"), leaf)
        device.accept(grant)
        self.assertEqual(device.require_inference(), MODEL)
        return grant

    def test_restart_exhaustion_and_rebinding(self):
        first, second = secrets.SystemRandom().sample(range(1 << 31, 1 << 32), 2)
        old_key = h.su.DemoAuthority(first).public_key
        new_key = h.su.DemoAuthority(second).public_key
        fixed_key = h.su.DemoAuthority(h.HOME_AUTHORITY).public_key
        self.assertEqual(len({key[24:] for key in (fixed_key, old_key, new_key)}), 3)
        self.assertNotEqual(old_key[8:24], new_key[8:24])
        old_state = self.directory / "first.json"
        new_state = self.directory / "second.json"
        signer = self.start(first, old_state)
        for q in range(31):
            self.check_grant(signer, old_key, q + 1, q)
        self.assertEqual(remaining(old_state, old_key), 1)

        # Reopen the same file with an empty cache. Only leaf 31 remains.
        signer = self.start(first, old_state)
        last = self.check_grant(signer, old_key, 32, 31)
        exhausted = old_state.read_bytes()
        self.assertEqual(remaining(old_state, old_key), 0)
        self.assertEqual(signer.authorize(last[:h.REQUEST_BYTES]), last)
        _, fresh = self.challenge(old_key, 33)
        for service in (signer, self.start(first, old_state)):
            with self.assertRaisesRegex(h.Reject, "exhausted"):
                service.authorize(fresh)

        replacement = self.start(second, new_state)
        initial = self.check_grant(replacement, new_key, 32, 0)
        # Match the entire request so only the verifier binding differs.
        for key, wrong_grant in ((old_key, initial), (new_key, last)):
            device, request = self.challenge(key, 32)
            self.assertEqual(request, wrong_grant[:h.REQUEST_BYTES])
            with self.assertRaisesRegex(h.Reject, "invalid home signature"):
                device.accept(wrong_grant)
            with self.assertRaises(h.Reject):
                device.require_inference()
        with self.assertRaises(ValueError):
            remaining(new_state, old_key)
        with self.assertRaises(h.Reject):
            self.start(first, new_state).authorize(fresh)
        self.assertEqual(remaining(new_state, new_key), 31)
        self.check_grant(self.start(second, new_state), new_key, 33, 1)
        self.assertEqual(old_state.read_bytes(), exhausted)

    def test_preflight_preserves_missing_and_invalid_state(self):
        state = self.directory / "bad.json"
        key = h.su.DemoAuthority(h.HOME_AUTHORITY).public_key
        with self.assertRaises(FileNotFoundError):
            remaining(state, key)
        self.assertFalse(state.exists())
        for value in (None, True, -1, 33):
            data = json.dumps({"schema": 1, "PUBLIC_DEMO_ONLY": True,
                               "key_sha256": hashlib.sha256(key).hexdigest(),
                               "next_leaf": value})
            state.write_text(data)
            with self.assertRaises(ValueError):
                remaining(state, key)
            self.assertEqual(state.read_text(), data)


if __name__ == "__main__":
    unittest.main()
