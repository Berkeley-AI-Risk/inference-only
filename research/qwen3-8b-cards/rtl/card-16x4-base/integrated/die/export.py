"""Export the verified compute-die RTL and initialized ROMs from a private checkout."""
import argparse
from hashlib import sha256
import json
import subprocess
from pathlib import Path


def export(destination, ref, authorized=False):
    here = Path(__file__).resolve().parent
    repository = here.parents[3]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repository), *args])
    revision = git("rev-parse", "--verify", ref + "^{commit}").decode().strip()
    manifest_bytes = git("show", revision + ":research/reusable-die/integrated/die/sources.json")
    manifest = json.loads(manifest_bytes)
    if authorized:
        policy = json.loads(git("show", revision + ":research/reusable-die/integrated/treaty/sources.json"))
        if manifest.keys() & policy.keys():
            raise ValueError("Ambiguous HDL filename in authority export")
        manifest.update(policy)
        manifest_bytes = (json.dumps(manifest, sort_keys=True, indent=2) + "\n").encode()
    sources = {}
    for name, entry in manifest.items():
        data = git("show", revision + ":" + entry["path"])
        if sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError("Source differs from the trained implementation: " + entry["path"])
        sources[name] = data
    destination.mkdir(parents=True, exist_ok=False)
    for name, data in sources.items():
        (destination / name).write_bytes(data)
    # Compile the numerical order package before its consumer.
    units = [name for name in sources if Path(name).suffix in (".sv", ".v")]
    units.remove("vocabulary_winner.sv")
    (destination / "sources.f").write_text("\n".join(["vocabulary_winner.sv", *units]) + "\n")
    (destination / "sources.json").write_bytes(manifest_bytes)
    print(f"Exported {len(units)+1} RTL units, {len(sources)-len(units)-1} headers and ROMs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--authorized", action="store_true", help="Include the treaty and signed Home enforcement top")
    args = parser.parse_args()
    export(args.destination, args.ref, args.authorized)
