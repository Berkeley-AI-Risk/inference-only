"""Preserve each LRAT pivot and sort its remaining clause literals by variable."""
import sys
from pathlib import Path

source, destination = map(Path, sys.argv[1:])
with source.open() as proof, destination.open("x") as result:
    for line in proof:
        words = line.split()
        if words[1] == "d":
            result.write(line)
            continue
        delimiter = words.index("0", 1)
        clause = words[1:delimiter]
        literals = clause[:1] + sorted(clause[1:], key=lambda value: abs(int(value)))
        result.write(" ".join((words[0], *literals, *words[delimiter:])) + "\n")
