"""Compare the six sets of Verilator inputs against the recorded build."""

import argparse
from hashlib import sha256
from pathlib import Path


EXPECTED = {
    'sim': '79888a7cc4105f2fc7cfe44781ea99186cc7cb70d9528c16023d561e4a8bb12c',
    'restart-sim': 'ccaf216363abe7d5c23ac9411fd40839bde60998c05b41e52d3e5efffbc801a4',
    'sim-src/lane': 'd7c240e9aa1c496896b20a107c5e3808c3767d5fa3ece942a73f23a6e8b2b990',
    'sim-src/vec': '07574a33f182f6b79e3b32909ee28cc5e97bfc112d0f6c2285ab8c37ad082336',
    'sim-src/att': '51141095049a822e6e331a83f47650997cefd7a9fe049d1115f08274897965c0',
    'sim-src/rec': '7632e88ee33291efb86d89119b807f2a59513605b8b2947d2db0174677e66291',
}


def check(scratch):
    for name, expected in EXPECTED.items():
        # Hash the sorted sha256sum listing of direct inputs, excluding obj/.
        files = sorted(p for p in (scratch / name).iterdir() if p.is_file())
        listing = ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.name}\n' for p in files)
        actual = sha256(listing.encode()).hexdigest()
        if actual != expected:
            raise ValueError(f'{name} input manifest mismatch, got {actual}')
        print(f'PASS {name} {len(files)} files {actual}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scratch', type=Path)
    check(parser.parse_args().scratch)
