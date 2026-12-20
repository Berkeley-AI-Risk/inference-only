"""Compare the arithmetic and traffic up to a cutoff with the published eight-step control."""
from hashlib import sha256
import json
import math
from pathlib import Path
import struct

CONTROL = Path(__file__).resolve().parents[1] / "eight/results.json"
CONTROL_SHA256 = "81bc1ce23e36463988ac4047c50584b1215035f52912bcc99c939c5dd2f15efe"

# These prefixes come from the uninterrupted native log. Recheck against both
# original logs with test_prefix.py --controls PATH_TO_PAIR. Counts include
# the attention residual and the layer output separately, in computation order.
# Each tuple gives STEP 6 vectors per die, their digest and the whole path digest.
PINS = {
    "expire": (33, "0a718cc169baaffc7be3baa4435a50204a862f9af3a399bcaf48ad319b676e43",
               "1a3b1ab1729427cebe02f66e9675676ecafd1bd72c3d48de0d5362cdb857edf5"),
    "verdict": (25, "d3bdc5937223803d52af2d2b11ddd31264d5f9f5625c641451d7ceb1f25ed7a4",
                "494280df789c4bc856f3565243dc0c5ba030d1251e8e8106b90c7bab8433a1b9"),
    "stall": (0, None, "9cf95da9a0c8f5f7479b6d18b1faf8c8377fc1bdd0cbfaa2a368ad309c877ee3"),
}
VOCAB = 151936
VECTOR = 8192
RANKS = 4


def require(ok, message):
    if not ok:
        raise ValueError(message)


def controls():
    raw = CONTROL.read_bytes()
    require(sha256(raw).hexdigest() == CONTROL_SHA256, "unexpected eight-step control")
    return json.loads(raw)["runs"]


def expected_prefix(mode):
    require(mode in PINS, "unknown cutoff")
    tail, residuals, path = PINS[mode]
    steps = controls()["continuous"]["steps"][:5]
    # TOKEN denotes a computed prediction. Only the separate LIVE record
    # establishes whether it was transferred (prediction five stalls in one run).
    return dict(predictions=[s["prediction"] for s in steps], clocks=[s["clocks"] for s in steps],
                scores_compared=len(steps)*VOCAB, complete_rank_layers=RANKS*len(steps)*36,
                partial_vectors_per_rank=tail, partial_residuals_sha256=residuals, path_sha256=path)


def winner(scores):
    """The BF16 encoding is the high half of a binary32. Ties go to the first index."""
    require(len(scores) == VOCAB*2, "incomplete scores")
    best, token = -math.inf, None
    for i, (bits,) in enumerate(struct.iter_unpack("<H", scores)):
        value = struct.unpack("<f", struct.pack("<I", bits << 16))[0]
        require(math.isfinite(value), "nonfinite score")
        if value > best:
            best, token = value, i
    return token


def residual_digest(rows, count):
    require(all(len(buf) == count*VECTOR for buf in rows), "incomplete or extra residuals")
    require(all(buf == rows[0] for buf in rows), "residuals disagree across dies")
    # Same ordered list of per-vector hashes as eight/check_eight.py.
    return sha256(b"".join(sha256(rows[0][i:i+VECTOR]).digest()
                           for i in range(0, count*VECTOR, VECTOR))).hexdigest() if count else None


def check_rows(lines, mode):
    expected = expected_prefix(mode)
    steps = controls()["continuous"]["steps"][:5]
    blocks = {tag: [bytearray() for _ in range(RANKS)] for tag in ("RES", "SCORES")}
    path, predictions, clocks = [], [], []
    last_clock, counters = -1, 0
    for line in lines:
        fields = line.split()
        require(fields and line.endswith("\n"), "empty or truncated row")
        tag = fields[0]
        if tag in ("LIVE", "STOP"):  # validated by the authorization checker
            continue
        pos = len(predictions)
        if tag in ("traffic", "PAIRS"):
            require(0 < pos <= len(steps) and counters < 2*RANKS, "unexpected counter")
            require(tag == ("traffic", "PAIRS")[counters % 2] and
                    fields[1:3] == [str(pos-1), str(counters//2)], "counter order")
            path.append(line)
            counters += 1
            continue
        require(pos == 0 or counters == 2*RANKS, "missing rank counters")
        if tag in blocks:
            require(len(fields) == 4, "malformed data block")
            rank, index = map(int, fields[1:3])
            require(0 <= rank < RANKS, "invalid rank")
            buf = blocks[tag][rank]
            if tag == "RES":
                size, count = 128, 64
                limit = (72 if pos < len(steps) else expected["partial_vectors_per_rank"])*VECTOR
                require(not blocks["SCORES"][rank], "residual after scoring")
            else:
                size, count, limit = 16, 4748, VOCAB*2//RANKS
                require(pos < len(steps) and len(blocks["RES"][rank]) == 72*VECTOR,
                        "unexpected scores")
            require(index == (len(buf)//size) % count and len(buf) < limit, "block order or count")
            raw = bytes.fromhex(fields[3])
            require(len(raw) == size, "bad block width")
            buf.extend(raw[::-1])
        elif tag == "TOKEN":
            position, token, duration = map(int, fields[1:])
            require(position == pos < len(steps), "unexpected TOKEN position")
            ref = steps[pos]
            require(residual_digest(blocks["RES"], 72) == ref["residuals_sha256"],
                    "intermediate residual mismatch")
            scores = b"".join(blocks["SCORES"])
            require(sha256(scores).hexdigest() == ref["head_sha256"], "vocabulary mismatch")
            require(winner(scores) == token == ref["prediction"], "wrong winner")
            require(duration == ref["clocks"], "STEP duration changed")
            predictions.append(token)
            clocks.append(duration)
            counters = 0
            for rows in blocks.values():
                for buf in rows:
                    buf.clear()
        elif tag in ("TRACE", "ARM", "AGREED"):
            clock, position = map(int, fields[1:3])
            require(position == pos and clock >= last_clock, "wrong compute position or clock")
            last_clock = clock
            path.append(line)
        elif tag in ("PROFILE", "BUFFER", "OVERLAP"):
            require(pos < len(steps) and int(fields[1]) == pos, "profile position")
            path.append(line)
        else:
            raise ValueError(f"unexpected native output {tag}")
    require(predictions == expected["predictions"] and clocks == expected["clocks"] and
            counters == 2*RANKS, "incomplete prediction or counters")
    require(not any(blocks["SCORES"]), "trailing scores")
    require(residual_digest(blocks["RES"], expected["partial_vectors_per_rank"]) ==
            expected["partial_residuals_sha256"], "wrong interrupted STEP residuals")
    # Keep absolute timestamps, positions, ranks and duplicates. Parallel
    # simulators can interleave displays on the same edge in different orders.
    require(sha256("".join(sorted(path)).encode()).hexdigest() == expected["path_sha256"],
            "compute path, profile or traffic changed")
    return expected


def validate_prefix(log: Path, mode: str) -> dict:
    with log.open(encoding="ascii") as lines:
        return check_rows(lines, mode)
