"""Check selected mapped logic using parallel bit vectors and pinned Liberty arcs."""
import argparse
import ast
from functools import lru_cache
import json
from pathlib import Path
from random import Random
import re

import stage


def formulas(platform):
    result = {}
    for line in (stage.FLOW/"lib.sha256").read_text().splitlines():
        digest, name = line.split()
        path = platform/"lib"/name
        if stage.sha(path) != digest:
            raise ValueError(f"library mismatch {name}")
        for cell in path.read_text().split("  cell (")[1:]:
            formulas = re.findall(r' function : "([^"]+)";', cell)
            if len(formulas) == 1:
                expr = formulas[0].replace("!","~").replace("*","&").replace("+","|")
                result[cell.split(")")[0]] = ast.parse(expr, mode="eval").body
    return result


def evaluate(expr, inputs):
    if isinstance(expr, ast.Name):
        return inputs[expr.id]
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Invert):
        return ~evaluate(expr.operand, inputs)
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitAnd):
        return evaluate(expr.left, inputs) & evaluate(expr.right, inputs)
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitOr):
        return evaluate(expr.left, inputs) | evaluate(expr.right, inputs)
    raise ValueError("Unsupported formula in transfer cone")


def check(platform, route):
    lib = formulas(platform)
    cells = json.loads((route/"mapped.json").read_text())["modules"]["av_lane"]["cells"]
    drivers = {cell["connections"][p][0]:k for k,cell in cells.items()
               for p in ("Y","QN") if p in cell["connections"]}
    regs = {(w,int(i)):r for r,w,i in (s.split() for s in (route/"bits.tsv").read_text().splitlines())}
    # Each bit index is a distinct test. Retain one clean, then 264 data
    # and stored parity flips, then 252 peer errors, then random data.
    directed = 1+264+252
    count = directed+8192
    mask = (1<<count)-1
    for control in range(8):
        current, values, odd = control>>2, (control>>1)&1, control&1
        rng = Random(533)
        qn = {}
        def set_control(name, value, width):
            for i in range(width):
                qn[regs[name,i]] = ~(-((value>>i)&1))
        set_control("current",current,1)
        set_control("position",1024+odd,12)
        set_control("send_values",values,1)
        set_control("state",9,4)  # SEND
        set_control("row",0,11)
        set_control("kready",3,2)
        set_control("vready",3,2)
        expected = mask
        for i in range(252):
            error = 1<<(1+264+i)
            qn[regs["peer_error",i]] = ~error
            if not current or (i//63)%2==0:
                expected &= ~error
        for bank in range(8):
            parity = 0
            for i in range(33):
                value = (rng.getrandbits(8192)<<directed) | (1<<(1+bank*33+i))
                parity ^= value
                qn[regs[f"returned[{bank}]",i]] = ~value
            if bank>>2==values and (not current or (bank&1)==odd):
                expected &= ~parity

        @lru_cache(None)
        def compute(bit):
            name = drivers[bit]
            cell = cells[name]
            if cell["type"] == "DFFHQNx1_ASAP7_75t_R":
                return qn[name]
            inputs = {p:compute(b[0]) for p,b in cell["connections"].items() if p!="Y"}
            return evaluate(lib[cell["type"]],inputs)

        got = compute(cells[regs["passed",0]]["connections"]["D"][0]) & mask
        if got != expected:
            raise ValueError(f"mapped transfer mismatch for control {control}")
    print(f"PASS transfer {8*count} vectors, including {8*directed} directed inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("platform", type=Path)
    parser.add_argument("route", type=Path)
    args = parser.parse_args()
    check(args.platform, args.route)
