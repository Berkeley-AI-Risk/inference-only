#!/usr/bin/env python3
"""Check every requested storage bit before library mapping and after final cleanup.

check_copies.py DIRECTORY [--apart] word=word_b 'rail[0].u.=rail[1].u.'
Two trailing dots select complete visible register trees. See README.md for
the supported flat single-bit Yosys and ASAP7 representation and limitations.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import sys


OUTPUTS = {"Y", "Q", "QN", "CON", "SN", "H", "L"}
FLOP = re.compile(r"\$_(?:\w*DFF\w*|FF)_|DFF\w*_ASAP7\w*")
WIRE = re.compile(r"(?:INV|BUF|HB\d|CKINV)\w*|\$_(?:NOT|BUF)_")
CLOCK = {"C", "CLK"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(entries):
    out = {}
    for key, value in entries:
        require(key not in out, "duplicate JSON field " + key)
        out[key] = value
    return out


def output(cell, pin):
    directions = cell.get("port_directions")
    if directions is None:
        require("_ASAP7" in cell["type"], "unknown pin directions " + cell["type"])
        return pin in OUTPUTS
    require(directions[pin] in ("input", "output"), "ambiguous pin " + pin)
    return directions[pin] == "output"


def inputs(cell, skip_clock=False):
    for pin, bits in cell["connections"].items():
        if not output(cell, pin) and not (skip_clock and pin in CLOCK):
            yield from bits


def indices(net):
    bits = net["bits"]
    lo = net.get("offset", 0)
    require(bits and type(lo) is int and net.get("upto", 0) in (0, 1), "invalid bit range")
    order = reversed(bits) if net.get("upto") else bits
    return dict(enumerate(order, lo))


class Netlist:
    def __init__(self, path):
        with path.open() as stream:
            modules = json.load(stream, object_pairs_hook=unique)["modules"]
        tops = [n for n, m in modules.items() if int(m.get("attributes", {}).get("top", 0))]
        if not tops and len(modules) == 1:
            tops = list(modules)
        require(len(tops) == 1, "ambiguous top")
        self.top = tops[0]
        m = modules[self.top]
        self.cells = m["cells"]
        self.names = {n: indices(v) for n, v in m["netnames"].items() if not v.get("hide_name")}
        self.ports = {b for p in m["ports"].values() if p["direction"] == "input" for b in p["bits"]}
        self.driver = {}
        self.flops = {}
        for name, cell in self.cells.items():
            pins = cell["connections"]
            for pin, bits in pins.items():
                if output(cell, pin):
                    for b in bits:
                        require(type(b) is int and b not in self.ports and b not in self.driver,
                                f"{name}.{pin}: ambiguous driver {b}")
                        self.driver[b] = (name, pin)
            if FLOP.fullmatch(cell["type"]):
                # Both Q and QN of one storage cell denote the same state.
                outs = [p for p in ("Q", "QN") if pins.get(p)]
                clocks = CLOCK.intersection(pins)
                require(outs and len(pins.get("D", [])) == 1 and len(clocks) == 1 and
                        len(pins[next(iter(clocks))]) == 1, name + ": unsupported storage pins")
                for pin in outs:
                    require(len(pins[pin]) == 1 and self.driver.get(pins[pin][0]) == (name, pin),
                            name + ": invalid storage output " + pin)
                    self.flops[pins[pin][0]] = name
            elif any(p in pins for p in ("Q", "QN")):
                raise ValueError("unsupported storage " + cell["type"])

    def source(self, bit):
        seen = set()
        while True:
            require(bit not in seen, "wire cycle")
            seen.add(bit)
            if isinstance(bit, str):
                return "constant", bit
            require(type(bit) is int, "bad bit identifier")
            if bit in self.flops:
                return "flop", self.flops[bit]
            if bit not in self.driver:
                return ("input" if bit in self.ports else "undriven"), bit
            name, pin = self.driver[bit]
            cell = self.cells[name]
            if not WIRE.fullmatch(cell["type"]):
                return "logic", name
            data = list(inputs(cell))
            require(len(data) == 1 and len(cell["connections"][pin]) == 1, "ambiguous buffer")
            bit = data[0]

    def gates(self, cells):
        """Union across all non-clock inputs, stopping at storage or primary inputs."""
        found = set()
        todo = [b for name in cells for b in inputs(self.cells[name], skip_clock=True)]
        while todo:
            b = todo.pop()
            if b in ("0", "1") or b in self.flops or b in self.ports:
                continue
            require(b in self.driver, f"unknown or undriven fan-in {b}")
            name, pin = self.driver[b]
            if name not in found:
                found.add(name)
                todo.extend(inputs(self.cells[name]))
        return found

    def state(self, prefix, tree):
        if not tree:
            require(prefix in self.names, "no such name " + prefix)
            return {("", i): self.source(b) for i, b in self.names[prefix].items()}
        return {(name[len(prefix):], i): self.source(b)
                for name, bits in self.names.items() if name.startswith(prefix)
                for i, b in bits.items()}

MISSING = ("missing", None)


def compare(early, late, pair, strict):
    require(pair.count("=") == 1, "expected one pair")
    a, b = pair.split("=")
    tree = a.endswith(".")
    require(a and b and a != b and tree == b.endswith("."), "invalid names")
    snapshots = [(net.state(a, tree), net.state(b, tree)) for net in (early, late)]
    left, right = set(), set()
    aliases = []
    constants = paired = 0
    fields = set().union(*(d for snap in snapshots for d in snap))
    members = {name for name, i in fields if not tree or
               any(d.get((name, i), MISSING)[0] in ("flop", "constant", "undriven")
                   for snap in snapshots for d in snap)}
    expected = {key for key in fields if key[0] in members}
    for snap in snapshots:
        for side in snap:
            require(expected <= side.keys(), "missing member or index " + str(sorted(expected - side.keys())[:3]))
    correspondence = ({}, {})
    for name, i in sorted(fields):
        if name not in members:
            continue
        key = name, i
        label = f"{name or pair}[{i}]"
        old, new = [tuple(d.get(key, MISSING) for d in snap) for snap in snapshots]
        x, y = old
        if x[0] == y[0] == "flop":
            require(new == old, label + ": final storage or driver changed")
            for mapping, src, dst in ((correspondence[0], x[1], y[1]), (correspondence[1], y[1], x[1])):
                require(mapping.setdefault(src, dst) == dst, label + ": inconsistent alias")
            left.add(x[1])
            right.add(y[1])
            paired += 1
        elif x[0] == y[0] == "constant":
            require(x == y and x[1] in ("0", "1") and new == old, label + ": invalid constant")
            constants += 1
            print(f"     fixed {label} = {x[1]} on both sides")
        elif tree and {x[0], y[0]} == {"flop", "undriven"}:
            # Only tolerate a redundant name for already paired state, never
            # a missing member, a truncated vector or a new storage element.
            side = 0 if x[0] == "flop" else 1
            require(new[side] == old[side] and new[1-side][0] == "undriven",
                    label + ": alias changed")
            aliases.append((label, side, old[side][1]))
        else:
            raise ValueError(f"{label}: incomplete state {old} -> {new}")
    for label, side, cell in aliases:
        require(cell in (left, right)[side], label + ": unmatched storage " + cell)
        print(f"     alias {label} side {side+1} of paired {cell}, other name undriven")
    require(paired, "no paired storage")
    merged = left & right
    require(not merged, f"MERGED {len(merged)} storage cells across sides")
    shared = late.gates(left) & late.gates(right)
    print(f"     {paired} storage bit pairs, {constants} fixed pairs, "
          f"{len(left)}/{len(right)} distinct flops, {len(shared)} shared mapped gates")
    require(not (strict and shared), "strict shared-logic diagnostic")
    return left, right


def audit(directory, pairs, strict=False):
    early = Netlist(directory / "copies_registers.json")
    late = Netlist(directory / "copies_mapped.json")
    require(early.top == late.top, "different tops")
    bad = False
    all_left, all_right = set(), set()
    for pair in pairs:
        try:
            left, right = compare(early, late, pair, strict)
            all_left.update(left)
            all_right.update(right)
            print("ok", pair)
        except ValueError as exc:
            bad = True
            print("STOP", pair, exc)
    require(not all_left.intersection(all_right), "storage overlaps across requested pairs")
    if strict:
        require(not late.gates(all_left).intersection(late.gates(all_right)),
                "shared logic across requested pairs")
    # Other visible aliases are inventory only. Never count them as pairs.
    aliases = defaultdict(set)
    for name, bits in early.names.items():
        for i, b in bits.items():
            kind, cell = early.source(b)
            if kind == "flop":
                aliases[cell].add((name, i))
    for cell, names in sorted(aliases.items()):
        if len(names) > 1:
            print("     aliases", cell, "names:", ", ".join(sorted({n for n, _ in names})))
    return int(bad)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--apart", action="store_true")
    parser.add_argument("pairs", nargs="+")
    args = parser.parse_args()
    try:
        sys.exit(audit(args.directory, args.pairs, args.apart))
    except (ValueError, OSError, KeyError, TypeError, IndexError, AttributeError) as error:
        sys.exit(f"STOP unverifiable: {error}")
