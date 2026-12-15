"""Read-only H5 capacity check for an existing public demo signer state."""
import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reference"))
import home_auth as h


def remaining(state: Path, public_key: bytes) -> int:
    with state.open("r", encoding="utf-8") as stream:
        fcntl.flock(stream, fcntl.LOCK_SH)
        value = json.load(stream)
    total = 1 << h.su.TREE_HEIGHT
    if (type(value) is not dict
            or set(value) != {"schema", "PUBLIC_DEMO_ONLY", "key_sha256", "next_leaf"}
            or type(value["schema"]) is not int or value["schema"] != 1
            or value["PUBLIC_DEMO_ONLY"] is not True
            or value["key_sha256"] != hashlib.sha256(public_key).hexdigest()
            or type(value["next_leaf"]) is not int
            or not 0 <= value["next_leaf"] <= total):
        raise ValueError("invalid state or wrong public demo authority")
    return total - value["next_leaf"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", required=True, type=Path)
    parser.add_argument("--required", required=True, type=int, help="planned new grants")
    args = parser.parse_args()
    if args.required < 1:
        parser.error("--required must be positive")
    try:
        available = remaining(args.state, h.su.DemoAuthority(h.HOME_AUTHORITY).public_key)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    report = f"Remaining leaves in this file = {available}, required = {args.required}"
    if available < args.required:
        parser.error(report)
    print(report)


if __name__ == "__main__":
    main()
