"""Negative checks for incomplete evidence, lost context and an unauthorized transfer."""
import copy
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_cutoff import HERE, load, verify, MODES


def main():
    record = load(HERE / "results.json")
    verify(record)
    count = 0

    def refuse(edit):
        nonlocal count
        changed = copy.deepcopy(record)
        edit(changed)
        try:
            verify(changed)
        except (ValueError, KeyError):
            count += 1
            return
        raise AssertionError("changed evidence accepted")

    for mode in MODES:
        run = record["runs"][mode]
        refuse(lambda r: r["runs"].pop(mode))
        refuse(lambda r: r["runs"][mode]["transfers"].append(1477))
        refuse(lambda r: r["runs"][mode]["prefix"]["predictions"].pop())
        for k in ("partial_residuals_sha256", "path_sha256", "scores_compared", "clocks"):
            refuse(lambda r: r["runs"][mode]["prefix"].update({k: "changed"}))
        for i in range(len(run["events"])):
            refuse(lambda r: r["runs"][mode]["events"].pop(i))
        for i, line in enumerate(run["events"]):
            fields = line.split()
            if fields[0] == "LIVE" and fields[1] in ("purged", "expire", "revoke", "cancel", "empty"):
                for j in range(2, len(fields)):
                    altered = fields.copy()
                    altered[j] = str(int(fields[j], 16 if j==4 else 10) + 1)
                    refuse(lambda r: r["runs"][mode]["events"].__setitem__(i, " ".join(altered)))
        refuse(lambda r: r["runs"][mode]["events"].append(
            "LIVE reply 3099908 3095784 88740001 2 2800000 6 1477 0 35 1 1477"))
    refuse(lambda r: r["runs"]["stall"]["transfers"].append(311))
    refuse(lambda r: r.update(binding="0"*64))
    refuse(lambda r: r.update(control="0"*64))
    print(f"PASS {count} invalid cutoff records rejected")


if __name__ == "__main__":
    main()
