"""Verify the 1,154 ACL2 Community Books sources and optionally run cert.pl."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--books", required=True, type=Path, help="patched ACL2 8.7 Community Books root")
    parser.add_argument("--certify-with", type=Path, help="certify the required system books with this ACL2")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    books = args.books.resolve()
    sources = json.loads((HERE / "system-books.json").read_text())
    for name, digest in sources.items():
        path = books / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"System source differs from the accepted proof: {name}")
    print(f"Matched {len(sources)} ACL2 system book sources, including the patched VL front end.", flush=True)
    if args.certify_with:
        targets = [name[:-5] + ".cert" for name in sorted(sources)]
        env = dict(os.environ, ACL2_SYSTEM_BOOKS=str(books), ACL2_CUSTOMIZATION="NONE")
        subprocess.run([str(books / "build/cert.pl"), "--acl2", str(args.certify_with.resolve()),
                        "-j", str(args.jobs), *targets], cwd=books, env=env, check=True)


if __name__ == "__main__":
    main()
