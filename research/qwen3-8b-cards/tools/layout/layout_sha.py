"""sha(path): streaming SHA-256 of a file, as hex.

The layout generator imported this one function from the F2 build guard run_native.py. That
guard checks a rented F2 host and is not part of the release, so the function is shipped alone,
byte-for-byte the same body.
"""
import hashlib


def sha(path):
    with path.open('rb') as stream:
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(1024 ** 2), b''):
            digest.update(block)
        return digest.hexdigest()
