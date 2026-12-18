"""Exercise refusal of substituted traces and damaged eight-step comparisons."""
import argparse
from copy import deepcopy
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_eight as check


def test(card):
    original = check.load(HERE / "results.json")
    check.verify(original, card)
    cases = []

    def trial(label, mode="renew"):
        data = deepcopy(original)
        cases.append((label, data))
        return data["runs"][mode]

    for mode in check.MODES:
        for i in range(8):
            trial(f"{mode} prediction {i}", mode)["steps"][i]["prediction"] ^= 1
    trial("missing last prediction")["steps"].pop()
    trial("changed feedback")["steps"][6]["input"] ^= 1
    trial("changed duration")["steps"][3]["clocks"] += 1
    trial("changed head")["steps"][7]["head_sha256"] = "0"*64
    trial("changed residual")["steps"][4]["residuals_sha256"] = "0"*64
    trial("missing score")["scores_compared"] -= 1
    trial("missing layer")["rank_layers_matched"] -= 1
    trial("same log twice")["stdout"] = original["runs"]["continuous"]["stdout"]
    trial("substituted control")["events"] = original["runs"]["continuous"]["events"]

    def event_indices(lines, kind):
        return [i for i, line in enumerate(lines) if line.split()[1] == kind]

    for i in range(4):
        for name in ("submit", "commit", "past"):
            lines = trial(f"missing {name} {i}")["events"]
            lines.pop(event_indices(lines, name)[i])
        for name, field in (("submit", "processing"), ("submit", "token"), ("commit", "position"),
                            ("commit", "layer"),
                            ("commit", "sequence"), ("commit", "deadline"), ("past", "session"),
                            ("past", "age"), ("commit", "clock"), ("reply", "reply"),
                            ("step", "token")):
            lines = trial(f"bad {name} {field} {i}")["events"]
            index = event_indices(lines, name)[2*i+1 if name in ("step", "reply") else i]
            fields = lines[index].split()
            at = 1 + check.FIELDS.index(field)
            fields[at] = str(int(fields[at]) ^ 1)
            lines[index] = " ".join(fields)
    for label, data in cases:
        try:
            check.verify(data, card)
        except ValueError:
            continue
        raise ValueError(f"accepted corrupted trial: {label}")
    print(f"PASS {len(cases)} invalid comparisons rejected")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--card", type=Path, default=check.CARD)
    test(ap.parse_args().card.resolve())
