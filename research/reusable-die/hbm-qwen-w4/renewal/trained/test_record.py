"""Refuse incomplete evidence, substituted runs, lost context and clock mistakes."""
import argparse
from copy import deepcopy
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare


def test(card):
    original = compare.load(HERE / "results.json")
    compare.verify(original, card)
    cases = []

    def renew():
        record = deepcopy(original)
        cases.append(record)
        return record["runs"]["renew"]

    renew()["steps"][1]["prediction"] ^= 1
    renew()["steps"][1]["input"] ^= 1
    renew()["steps"][0]["head_sha256"] = "0" * 64
    renew()["residuals_sha256"] = "0" * 64
    renew()["rank_layers_matched"] -= 1
    renew()["scores_compared"] -= 1
    renew()["events"].pop(5)
    renew()["events"] = original["runs"]["continuous"]["events"]
    renew()["stdout"] = original["runs"]["continuous"]["stdout"]
    for event, field, value in (
        ("admit", "deadline", "2000000"),
        ("submit", "processing", "0"),
        ("commit", "session", "88720002"),
        ("commit", "position", "0"),
        ("commit", "token", "0"),
        ("commit", "age", "750028"),
        ("commit", "sequence", "0"),
        ("past", "deadline", "800000"),
        ("past", "layer", "17"),
        ("reply", "reply", "0"),
    ):
        lines = renew()["events"]
        index = next(i for i, line in enumerate(lines) if line.split()[1] == event)
        parts = lines[index].split()
        parts[1 + compare.FIELDS.index(field)] = value
        lines[index] = " ".join(parts)
    for i, case in enumerate(cases):
        try:
            compare.verify(case, card)
        except ValueError:
            continue
        raise ValueError(f"corrupted record {i} accepted")
    print(f"PASS {len(cases)} invalid comparisons rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--card", type=Path, default=HERE.parents[1])
    test(parser.parse_args().card.resolve())
