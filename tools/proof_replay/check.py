"""Check release inputs against full proof replays. Never launch a prover."""

import argparse
from datetime import date
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
RECORD = "tools/proof_replay/records.json"
PAGE = "docs/PROOF-REPLAYS.md"
GUIDE = "tools/proof_replay/README.md"
MARKER = "<!-- Generated from records.json by check.py --guide -->\n\n"
WHOLE = ("fit14-netlist", "fit14-rtl", "fit14-lean", "fit03-netlist", "fit03-rtl")
PARTS = ("boot", "first-v", "step", "clear")
HEX = re.compile("[0-9a-f]{64}")


def unique(pairs):
    data = {}
    for key, value in pairs:
        if key in data:
            raise ValueError(f"Duplicate field {key}")
        data[key] = value
    return data


def checked_path(name):
    path = PurePosixPath(name)
    if (not path.parts or path.is_absolute() or ".." in path.parts
            or "\\" in name or path.as_posix() != name):
        raise ValueError(f"Invalid relative path {name}")
    return path


def regular_file(root, name):
    path = root
    for part in checked_path(name).parts:
        path = path / part
        if path.is_symlink():
            raise ValueError(f"Symlink in {name}")
    if not path.is_file():
        raise ValueError(f"Missing regular file {name}")
    return path


def file_hash(root, name):
    with regular_file(root, name).open("rb") as stream:
        digest = sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
        return digest.hexdigest()


def fingerprint(inputs):
    raw = json.dumps(inputs, sort_keys=True, separators=(",", ":")).encode()
    return sha256(raw).hexdigest()


def load(root):
    filename = regular_file(root, RECORD)
    record = json.loads(filename.read_bytes(), object_pairs_hook=unique)
    if set(record) != {"schema", "groups", "replays"} or record["schema"] != 1:
        raise ValueError("Unexpected replay schema")
    if set(record["replays"]) != set(WHOLE + PARTS):
        raise ValueError("Expected five whole-service and four component records")
    used = set()
    for key, row in record["replays"].items():
        texts = ("title", "date", "source", "machine", "command", "result", "guide")
        if not all(isinstance(row[k], str) and row[k].strip() for k in texts):
            raise ValueError(f"Incomplete replay for {key}")
        if row["status"] != "passed" or not row["evidence_sha256"]:
            raise ValueError(f"No completed replay for {key}")
        for name, digest in row["evidence_sha256"].items():
            checked_path(name)
            if not HEX.fullmatch(digest):
                raise ValueError(f"Invalid evidence digest for {key}")
        if not re.fullmatch("[0-9a-f]{40}", row["commit"]):
            raise ValueError(f"Invalid source commit for {key}")
        if "tree" in row and not re.fullmatch("[0-9a-f]{40}", row["tree"]):
            raise ValueError(f"Invalid checkout tree for {key}")
        date.fromisoformat(row["date"])
        if not HEX.fullmatch(row["input_sha256"]):
            raise ValueError(f"Invalid input fingerprint for {key}")
        if (not isinstance(row["theorems"], list) or not row["theorems"]
                or not all(isinstance(t, str) and t.strip() for t in row["theorems"])):
            raise ValueError(f"Missing theorems for {key}")
        if not isinstance(row["inputs"], list) or not row["inputs"]:
            raise ValueError(f"Missing inputs for {key}")
        if len(row["inputs"]) != len(set(row["inputs"])):
            raise ValueError(f"Repeated input group for {key}")
        expected = ["fit14-loaded"] if key == "fit03-netlist" else []
        if row.get("package_checks", []) != expected:
            raise ValueError(f"Wrong preliminary checks for {key}")
        checked_path(row["guide"])
        used.update(row["inputs"])
    if used != set(record["groups"]):
        raise ValueError("Missing or unused input group")
    for name, group in record["groups"].items():
        if not group or group.keys() - {"files", "external", "generated", "tools", "discover"}:
            raise ValueError(f"Invalid group {name}")
        for kind in ("files", "external", "generated"):
            for path, value in group.get(kind, {}).items():
                checked_path(path)
                if not HEX.fullmatch(value):
                    raise ValueError(f"Invalid SHA-256 for {path}")
        for pattern in group.get("discover", []):
            checked_path(pattern)
        if group.get("discover") and not group.get("files"):
            raise ValueError(f"Discovery requires a file list for {name}")
        if not all(isinstance(v, str) and v.strip() for v in group.get("tools", {}).values()):
            raise ValueError(f"Missing tool version for {name}")
    groups = record["groups"]
    if not groups["boot"].get("tools", {}).get("Icarus Verilog"):
        raise ValueError("Missing boot simulator version")
    sources = groups["fit14-loaded"]["files"]
    required = groups["sampled-netlist-prerequisites"]["files"]
    if len(sources) != 977 or len(required) != 158 or not required.items() <= sources.items():
        raise ValueError("Inconsistent fit14 sources or sampled prerequisites")
    return record


def inspect(root, record, *, compare_fingerprint=True):
    """Read shared inputs once. Compare each row with its own replay."""
    observed = {}
    changes = {}
    cache = {}
    for name, group in record["groups"].items():
        errors = []
        observed[name] = dict(group)
        if "files" in group:
            paths = set(group["files"])
            for pattern in group.get("discover", []):
                paths.update(p.relative_to(root).as_posix() for p in root.glob(pattern)
                             if p.is_file() or p.is_symlink())
            files = {}
            for path in sorted(paths):
                if path not in cache:
                    try:
                        cache[path] = file_hash(root, path)
                    except (OSError, ValueError):
                        cache[path] = None
                got = cache[path]
                if got is None:
                    errors.append(f"{path} (unreadable, missing or symbolic link)")
                elif got != group["files"].get(path):
                    errors.append(path)
                files[path] = got
            observed[name]["files"] = files
        changes[name] = errors
    failed = {}
    blocked = {}
    for key, row in record["replays"].items():
        inputs = {name: observed[name] for name in row["inputs"]}
        errors = [e for name in inputs for e in changes[name]]
        if not any(g.get("files") for g in inputs.values()) or not any(
                g.get("tools") for g in inputs.values()):
            errors.append("Missing source files or tools")
        if compare_fingerprint and fingerprint(inputs) != row["input_sha256"]:
            errors.append("Input fingerprint changed")
        if errors:
            failed[key] = errors
        # A package check can read more files than a certificate depends on.
        checks = [e for name in row.get("package_checks", []) for e in changes[name]]
        if checks:
            blocked[key] = checks
    return failed, blocked


def render(record):
    lines = [
        "# Which proofs have been replayed?", "",
        "All five stories260K service results and four SimpleStories component",
        "results passed a clean replay. The tables give the last recorded run",
        "for each result on an Apple M2 Ultra or M3 Ultra. Follow a result’s",
        "link for the exact statement and assumptions.", "",
        "**What does CI check?** The [offline job](../.github/workflows/offline-checks.yml)",
        "checks that the listed files, tool versions and hashes of external",
        "inputs match the record of the last replay. It can flag a change",
        "and name the affected theorems. It does not rerun these proofs,",
        "inspect installed tools, download external inputs or test a board.", "",
        "## stories260K", "",
        "The source describes a circuit before synthesis. The netlist describes",
        "the circuit the synthesis tools produced. The two seeded results differ",
        "in scope. The source proof covers the order of internal work as well",
        "as the serial output. The seeded netlist proof covers the output.", "",
    ]
    for keys in (WHOLE, PARTS):
        if keys == PARTS:
            lines += ["## SimpleStories", "",
                      "These four proofs cover separate parts of the system. A successful",
                      "step links a reply to the hardware’s choice. The numerical proof",
                      "checks the first value vector in a reference model. A proof of the",
                      "[whole device](FORMAL-ARGUMENT.md) remains open.", ""]
        lines += ["| Result and guide | Last replay (UTC) | Machine | Prover |",
                  "| --- | --- | --- | --- |"]
        for key in keys:
            row = record["replays"][key]
            tools = versions(record, row)
            prover = "Lean" if "Lean" in tools else "ACL2"
            name = row["title"].removesuffix(" in " + prover)
            lines.append(f"| [{name}](../{row['guide']}) | {row['date']} "
                         f"| {row['machine']} | {prover} {tools[prover]} |")
        lines.append("")
        if keys == WHOLE:
            lines += ["The Lean proof checks the exported circuit equations and relies on",
                      "the Lean compiler. The native replay did not test the Docker image.", ""]
    lines += ["For CLEAR the date is the report date. Its serial result follows one",
              "execution. The boot date refers to the proof. A later simulation",
              "repeated the boot tests separately.", "",
              "A clean replay starts without earlier proof certificates or compiled",
              "modules from the project. Some runs used certified ACL2 system books.", "",
              "[Full run details, commands and input hashes](../tools/proof_replay/README.md#recorded-runs)",
              "· [Machine-readable record](../tools/proof_replay/records.json)", ""]
    return "\n".join(lines)


def versions(record, row):
    tools = {}
    for name in row["inputs"]:
        tools.update(record["groups"][name].get("tools", {}))
    return tools


def details(record):
    lines = ["## Recorded runs", "",
             "These commands summarize historical runs with paths replaced by",
             "variables. For a new run, use the linked guide. A release comparison",
             "identifies a matching export. The original checkout may be unavailable.",
             "Local commits identify offline checkouts. The [record](records.json)",
             "also gives their Git trees and the hashes of the logs or receipts.", ""]
    for key in WHOLE + PARTS:
        row = record["replays"][key]
        tools = versions(record, row)
        lines += [f"### {row['title']}", "",
                  f"[Guide](../../{row['guide']}) · {row['date']} UTC · {row['machine']}", "",
                  f"Source ({row['source']}) `{row['commit']}`", "",
                  row["result"], "",
                  ", ".join(f"{k} {v}" for k, v in sorted(tools.items())), ""]
        events = row["theorems"]
        if len(events) > 4:
            lines += [f"`{events[0]}`", "", "<details>",
                      "<summary>Other events in this replay</summary>", ""]
            lines += [f"- `{name}`" for name in events[1:]]
            lines += ["", "</details>", ""]
        else:
            lines += [f"- `{name}`" for name in events]
            lines.append("")
        lines += ["```sh", row["command"], "```", "",
                  f"Input SHA-256 for `{key}` is `{row['input_sha256']}`.", ""]
    return "\n".join(lines)


def guide(root, record):
    text = regular_file(root, GUIDE).read_text(encoding="utf-8")
    if text.count(MARKER) != 1:
        raise ValueError("Expected one recorded runs marker in " + GUIDE)
    return text.partition(MARKER)[0] + MARKER + details(record)


def check(root):
    record = load(root)
    failed, blocked = inspect(root, record)
    for key, errors in failed.items():
        row = record["replays"][key]
        print(f"Rerun {key} ({row['title']}) from a clean checkout.", file=sys.stderr)
        for event in row["theorems"]:
            print(f"  {event}", file=sys.stderr)
        for reason in errors[:8]:
            print(f"  {reason}", file=sys.stderr)
    for key, errors in blocked.items():
        print(f"Recheck {key} before publication. Its package check is blocked.", file=sys.stderr)
        print("  python3 -B evidence/stories260k-fit03/replay/rebuild.py --check", file=sys.stderr)
        if key not in failed:
            print("  No seeded netlist proof input changed.", file=sys.stderr)
        for reason in errors[:8]:
            print(f"  {reason}", file=sys.stderr)
    if regular_file(root, PAGE).read_bytes() != render(record).encode():
        print("Replay page differs from the record. Regenerate with --page.", file=sys.stderr)
        return 1
    if regular_file(root, GUIDE).read_bytes() != guide(root, record).encode():
        print("Run details differ from the record. Regenerate with --guide.", file=sys.stderr)
        return 1
    if failed or blocked:
        return 1
    print(f"Inputs match all {len(record['replays'])} replay records. No proof run.")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--page", action="store_true", help="print the page from the recorded data")
    mode.add_argument("--guide", action="store_true", help="refresh the run details on stdout")
    mode.add_argument("--fingerprint", choices=WHOLE + PARTS,
                      help="print the digest of recorded groups after a successful replay")
    args = parser.parse_args()
    try:
        if args.page or args.guide:
            record = load(ROOT)
            if any(inspect(ROOT, record)):
                raise ValueError("Check the replay inputs before publishing the page")
            sys.stdout.write(render(record) if args.page else guide(ROOT, record))
        elif args.fingerprint:
            record = load(ROOT)
            failed, blocked = inspect(ROOT, record, compare_fingerprint=False)
            if args.fingerprint in failed or args.fingerprint in blocked:
                raise ValueError("Files differ from the recorded inputs")
            row = record["replays"][args.fingerprint]
            print(fingerprint({n: record["groups"][n] for n in row["inputs"]}))
        else:
            return check(ROOT)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        print(f"Cannot verify proof inputs. {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
