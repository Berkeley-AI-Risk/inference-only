"""Rebuild the four-die RTL with renewable admission and service controllers."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CARD = Path("research/reusable-die/hbm-qwen-w4")
BASE = "3eb6bd7530327f7e1db0b8ab20c2a4a29b1c31c07a0788a5819df88f3f354d7d"
CONTROLLERS = ("q533_admission.sv", "q533_service.sv")
MANIFEST = "sources.sha256"

# The session test also uses the released OpenSSL reference and fixtures.
DEPENDENCIES = {
    "protected/evidence/short.json": "a0ed796893dd554c00ba6be4da593bda471ae35d043377cc2c86495db0a072e8",
    "protected/limits.py": "a0da0eb86d14f78a5ca63290b9891702d80a5d0f495bf6df3b7e6a5280a610b4",
    "protected/inputs/oracle.hpp": "e3ca69a287e88eb5f6604fb7cc02875b4eb531d4819fb9c970f78fca97ca6b18",
    "protected/inputs/grants.cpp": "2ed65d35783db5ff2bba89e30f619c0cedc24c3fd6c7bc21ae6a8fdf7d8cbaa6",
    "card/transport/gcm_reference.hpp": "7398e055a5e66dbaa088a288b3715781083d51f1238f132634b6246bca0a9a55",
}
ELABORATION = {
    "protected/elaborate.py": "48c966c6301342b60d4d93e51c8dfdd99ef549cff0281070ddd5cd59038129c2",
    "protected/check_release.py": "0654847f2253b6ece4653950f5affcba4f619f619010c9c86146c42c4d4cd9ae",
    "card/scripts/check.py": "d1aace73c0c10b75ae24389d16842898165a7a92741abdd96830f06ed2589631",
    "card/scripts/receipt.py": "e832acd619943efd23a6da491b996d7e2d8a52617e09ac4549ac702bcee5cb95",
}


def read(path: Path) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Expected a regular file at {path}")
    return path.read_bytes()


def check_files(root, pins):
    for name, digest in pins.items():
        if sha256(read(root / name)).hexdigest() != digest:
            raise ValueError(f"Changed public dependency: {name}")


def manifest(files):
    return "".join(f"{sha256(data).hexdigest()}  {name}\n"
                   for name, data in sorted(files.items())).encode("ascii")


def build(target: Path, public_root: Path | None = None) -> Path:
    """Stage in a new directory, returning the baseline protected directory."""
    card = HERE.parent if public_root is None else public_root.resolve() / CARD
    protected = card / "protected"
    rtl = protected / "rtl"
    base = read(rtl / MANIFEST)
    if sha256(base).hexdigest() != BASE:
        raise ValueError("Expected the released protected four-die RTL manifest")
    names = {line.split()[1] for line in base.decode("ascii").splitlines()}
    if len(names) != 67 or {p.name for p in rtl.iterdir()} != names | {MANIFEST}:
        raise ValueError("Unexpected baseline RTL inventory")
    files = {name: read(rtl / name) for name in names}
    if manifest(files) != base:
        raise ValueError("Baseline RTL differs from the pinned manifest")
    check_files(card, DEPENDENCIES)
    replacement = {name: read(HERE / name) for name in CONTROLLERS}
    if read(HERE / "CONTROLLERS.sha256") != manifest(replacement):
        raise ValueError("Unexpected controller hashes or filenames")
    for name, data in replacement.items():
        if data == files[name]:
            raise ValueError(f"Unchanged controller: {name}")
    files.update(replacement)
    if target.resolve().is_relative_to(rtl.resolve()):
        raise ValueError("Keep staging outside the baseline RTL inventory")
    target.mkdir()
    for name, data in files.items():
        (target / name).write_bytes(data)
    staged = manifest(files)
    (target / MANIFEST).write_bytes(staged)
    check_files(target, {MANIFEST: sha256(staged).hexdigest()})
    if manifest({p.name: read(p) for p in target.iterdir() if p.name != MANIFEST}) != staged:
        raise ValueError("Staged RTL verification failed")
    return protected


def elaborate_card(protected, target):
    check_files(protected.parent, ELABORATION)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(protected))
    from elaborate import check

    # The released checker elaborates relative to its input directory.
    start = Path.cwd()
    try:
        check(target)
    finally:
        os.chdir(start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public-root", type=Path, help="public checkout when running privately")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="create a new directory of four-die RTL")
    mode.add_argument("--check", action="store_true", help="stage and verify in temporary storage")
    mode.add_argument("--elaborate", action="store_true", help="also check the top with pyslang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="w4-renewal-") as tmp:
        target = args.out or Path(tmp) / "rtl"
        protected = build(target, args.public_root)
        print("PASS renewable RTL manifest", sha256(read(target / MANIFEST)).hexdigest(), flush=True)
        if args.elaborate:
            elaborate_card(protected, target)


if __name__ == "__main__":
    main()
