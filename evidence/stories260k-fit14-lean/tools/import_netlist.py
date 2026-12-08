#!/usr/bin/env python3
"""Strict, fail-closed structural Verilog netlist importer for stories260K fit14.

Verifies the pinned SHA-256 digest of `stories260k.vg` (and optionally Gowin
`prim_sim.v`), parses the exact structural Verilog-1995 subset with a strict
lexer + recursive-descent parser (rejecting any unsupported syntax, primitive,
parameter, or width mismatch), flattens `stories260k_service`,
`stories260k_boundary`, and key submodules into topologically-sorted Lean 4
`Netlist` definitions, and extracts all 169 `pROM` INIT_RAM tables.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

NETLIST_SHA256 = "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"
VENDOR_SHA256 = "7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544"

ALLOWED_PRIMITIVES = {
    "VCC", "GND", "INV", "IBUF", "OBUF", "GSR",
    "LUT2", "LUT3", "LUT4",
    "MUX2_LUT5", "MUX2_LUT6", "MUX2_LUT7",
    "ALU",
    "DFFRE", "DFFSE", "DFFCE", "DFFPE",
    "RAM16SDP4", "pROM", "SDPB", "SDPX9B",
    "MULT12X12", "MULT27X36", "MULTALU27X18",
    "PLL",
}

FORBIDDEN_KEYWORDS = {
    "assign", "always", "initial", "inout", "reg", "tri", "supply0", "supply1",
    "generate", "endgenerate", "for", "if", "case", "function", "task",
    "parameter", "localparam", "primitive", "specify",
}


# ---------------------------------------------------------------------------
# Strict Tokenizer + Recursive Descent Parser
# ---------------------------------------------------------------------------

@dataclass
class Token:
    kind: str  # IDENT, NUMBER, STRING, SYM
    val: str
    line: int


def tokenize(src: str) -> List[Token]:
    tokens: List[Token] = []
    i = 0
    n = len(src)
    line = 1
    while i < n:
        ch = src[i]
        if ch in " \t\r":
            i += 1
        elif ch == "\n":
            line += 1
            i += 1
        elif ch == "/" and i + 1 < n and src[i + 1] == "/":
            i = src.find("\n", i)
            if i == -1:
                break
        elif ch == "/" and i + 1 < n and src[i + 1] == "*":
            end = src.find("*/", i + 2)
            if end == -1:
                raise ValueError(f"Unterminated block comment at line {line}")
            line += src[i:end + 2].count("\n")
            i = end + 2
        elif ch == "`":
            # Only allow `timescale directive
            nl = src.find("\n", i)
            directive = src[i:] if nl == -1 else src[i:nl]
            if not directive.startswith("`timescale"):
                raise ValueError(f"Unsupported compiler directive at line {line}: {directive!r}")
            i = n if nl == -1 else nl
        elif ch == "\\":
            # Escaped Verilog identifier: terminated by whitespace
            j = i + 1
            while j < n and src[j] not in " \t\r\n":
                j += 1
            ident = src[i + 1:j]
            if not ident:
                raise ValueError(f"Empty escaped identifier at line {line}")
            tokens.append(Token("IDENT", ident, line))
            i = j
        elif ch == '"':
            j = i + 1
            while j < n and src[j] != '"':
                if src[j] == "\n":
                    raise ValueError(f"Unterminated string literal at line {line}")
                j += 1
            if j >= n:
                raise ValueError(f"Unterminated string literal at line {line}")
            tokens.append(Token("STRING", src[i + 1:j], line))
            i = j + 1
        elif ch.isdigit():
            j = i
            while j < n and (src[j].isalnum() or src[j] in "'_"):
                j += 1
            tokens.append(Token("NUMBER", src[i:j], line))
            i = j
        elif ch.isalpha() or ch == "_":
            j = i
            while j < n and (src[j].isalnum() or src[j] in "_$"):
                j += 1
            tokens.append(Token("IDENT", src[i:j], line))
            i = j
        elif ch in "(),;.[]:{}=#":
            tokens.append(Token("SYM", ch, line))
            i += 1
        else:
            raise ValueError(f"Unexpected character {ch!r} at line {line}")
    return tokens


@dataclass
class WireDecl:
    name: str
    direction: str  # 'input', 'output', 'wire'
    msb: int
    lsb: int

    @property
    def width(self) -> int:
        return abs(self.msb - self.lsb) + 1


@dataclass
class InstanceAST:
    kind: str
    name: str
    pins: Dict[str, List[Tuple[str, Optional[int], Optional[int]]]]
    params: Dict[str, str] = field(default_factory=dict)


@dataclass
class ModuleAST:
    name: str
    ports: List[str]
    decls: Dict[str, WireDecl]
    instances: List[InstanceAST]


class Parser:
    def __init__(self, tokens: List[Token]):
        self.toks = tokens
        self.pos = 0

    def peek(self, off: int = 0) -> Optional[Token]:
        idx = self.pos + off
        return self.toks[idx] if idx < len(self.toks) else None

    def next(self) -> Token:
        if self.pos >= len(self.toks):
            raise ValueError("Unexpected EOF")
        t = self.toks[self.pos]
        self.pos += 1
        return t

    def expect_sym(self, s: str) -> Token:
        t = self.next()
        if t.kind != "SYM" or t.val != s:
            raise ValueError(f"Expected {s!r} at line {t.line}, got {t}")
        return t

    def expect_ident(self, expected: Optional[str] = None) -> Token:
        t = self.next()
        if t.kind != "IDENT":
            raise ValueError(f"Expected identifier at line {t.line}, got {t}")
        if expected is not None and t.val != expected:
            raise ValueError(f"Expected {expected!r} at line {t.line}, got {t.val!r}")
        return t

    def parse_range(self) -> Tuple[int, int]:
        self.expect_sym("[")
        hi_t = self.next()
        if hi_t.kind != "NUMBER" or not hi_t.val.isdigit():
            raise ValueError(f"Expected integer range bound at line {hi_t.line}, got {hi_t}")
        self.expect_sym(":")
        lo_t = self.next()
        if lo_t.kind != "NUMBER" or not lo_t.val.isdigit():
            raise ValueError(f"Expected integer range bound at line {lo_t.line}, got {lo_t}")
        self.expect_sym("]")
        return int(hi_t.val), int(lo_t.val)

    def parse_expr_atom(self) -> Tuple[str, Optional[int], Optional[int]]:
        name = self.expect_ident().val
        if self.peek() and self.peek().kind == "SYM" and self.peek().val == "[":
            self.next()
            a = self.next()
            if a.kind != "NUMBER" or not a.val.isdigit():
                raise ValueError(f"Expected integer index at line {a.line}, got {a}")
            if self.peek() and self.peek().kind == "SYM" and self.peek().val == ":":
                self.next()
                b = self.next()
                if b.kind != "NUMBER" or not b.val.isdigit():
                    raise ValueError(f"Expected integer slice bound at line {b.line}, got {b}")
                self.expect_sym("]")
                return (name, int(a.val), int(b.val))
            self.expect_sym("]")
            return (name, int(a.val), None)
        return (name, None, None)

    def parse_pin_expr(self) -> List[Tuple[str, Optional[int], Optional[int]]]:
        """Returns MSB-first list of (wire_name, hi_or_idx, lo_or_None)."""
        if self.peek() and self.peek().kind == "SYM" and self.peek().val == "{":
            self.next()
            parts: List[Tuple[str, Optional[int], Optional[int]]] = []
            while True:
                parts.append(self.parse_expr_atom())
                t = self.peek()
                if t and t.kind == "SYM" and t.val == ",":
                    self.next()
                    continue
                break
            self.expect_sym("}")
            return parts
        return [self.parse_expr_atom()]

    def parse_module(self) -> ModuleAST:
        self.expect_ident("module")
        name = self.expect_ident().val
        self.expect_sym("(")
        ports: List[str] = []
        if not (self.peek() and self.peek().kind == "SYM" and self.peek().val == ")"):
            while True:
                ports.append(self.expect_ident().val)
                if self.peek() and self.peek().kind == "SYM" and self.peek().val == ",":
                    self.next()
                    continue
                break
        self.expect_sym(")")
        self.expect_sym(";")

        decls: Dict[str, WireDecl] = {}
        instances: List[InstanceAST] = []
        inst_by_name: Dict[str, InstanceAST] = {}
        defparams: List[Tuple[str, str, str, int]] = []

        while True:
            t = self.peek()
            if t is None:
                raise ValueError(f"Unexpected EOF inside module {name}")
            if t.kind == "IDENT" and t.val == "endmodule":
                self.next()
                break
            if t.kind == "IDENT" and t.val in FORBIDDEN_KEYWORDS:
                raise ValueError(f"Unsupported Verilog construct {t.val!r} at line {t.line} in {name}")
            if t.kind == "IDENT" and t.val in ("input", "output", "wire"):
                direction = self.next().val
                msb, lsb = (0, 0)
                if self.peek() and self.peek().kind == "SYM" and self.peek().val == "[":
                    msb, lsb = self.parse_range()
                wname = self.expect_ident().val
                self.expect_sym(";")
                if wname in decls:
                    raise ValueError(f"Duplicate declaration {wname!r} in module {name} at line {t.line}")
                decls[wname] = WireDecl(wname, direction, msb, lsb)
            elif t.kind == "IDENT" and t.val == "defparam":
                self.next()
                inst_name = self.expect_ident().val
                self.expect_sym(".")
                param_name = self.expect_ident().val
                self.expect_sym("=")
                val_tok = self.next()
                if val_tok.kind == "STRING":
                    val_str = f'"{val_tok.val}"'
                elif val_tok.kind == "NUMBER":
                    val_str = val_tok.val
                else:
                    raise ValueError(f"Invalid defparam value {val_tok} at line {val_tok.line}")
                self.expect_sym(";")
                defparams.append((inst_name, param_name, val_str, t.line))
            elif t.kind == "IDENT":
                kind = self.next().val
                inst_name = self.expect_ident().val
                if inst_name in inst_by_name:
                    raise ValueError(f"Duplicate instance {inst_name!r} in {name} at line {t.line}")
                self.expect_sym("(")
                pins: Dict[str, List[Tuple[str, Optional[int], Optional[int]]]] = {}
                if not (self.peek() and self.peek().kind == "SYM" and self.peek().val == ")"):
                    while True:
                        self.expect_sym(".")
                        pname = self.expect_ident().val
                        if pname in pins:
                            raise ValueError(f"Duplicate pin .{pname} on {name}.{inst_name}")
                        self.expect_sym("(")
                        pexpr = self.parse_pin_expr()
                        self.expect_sym(")")
                        pins[pname] = pexpr
                        if self.peek() and self.peek().kind == "SYM" and self.peek().val == ",":
                            self.next()
                            continue
                        break
                self.expect_sym(")")
                self.expect_sym(";")
                inst = InstanceAST(kind, inst_name, pins)
                instances.append(inst)
                inst_by_name[inst_name] = inst
            else:
                raise ValueError(f"Unexpected token {t} inside module {name}")

        for inst_name, param_name, val_str, ln in defparams:
            if inst_name not in inst_by_name:
                raise ValueError(f"Unbound defparam {inst_name}.{param_name} in {name} at line {ln}")
            inst = inst_by_name[inst_name]
            if param_name in inst.params:
                raise ValueError(f"Duplicate defparam {inst_name}.{param_name} in {name} at line {ln}")
            inst.params[param_name] = val_str

        return ModuleAST(name, ports, decls, instances)

    def parse_all(self) -> Dict[str, ModuleAST]:
        mods: Dict[str, ModuleAST] = {}
        while self.peek() is not None:
            m = self.parse_module()
            if m.name in mods:
                raise ValueError(f"Duplicate module {m.name}")
            mods[m.name] = m
        return mods


def parse_verilog_int(val: str) -> int:
    val = val.strip()
    if val.isdigit():
        return int(val)
    m = re.fullmatch(r"(\d+)'([bdhBDH])([0-9a-fA-F]+)", val)
    if not m:
        raise ValueError(f"Expected binary/decimal/hex integer literal, got {val!r}")
    base = {"b": 2, "d": 10, "h": 16}[m.group(2).lower()]
    return int(m.group(3), base)


# ---------------------------------------------------------------------------
# Flattener + Topological Sorter + Strict Validator
# ---------------------------------------------------------------------------

class UnionFind:
    def __init__(self) -> None:
        self.parent: List[int] = []

    def new(self) -> int:
        idx = len(self.parent)
        self.parent.append(idx)
        return idx

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a: int, b: int) -> int:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            # Prefer smaller id as canonical representative
            if ra < rb:
                self.parent[rb] = ra
                return ra
            else:
                self.parent[ra] = rb
                return rb
        return ra


@dataclass
class FlattenedNetlist:
    top_module: str
    num_wires: int
    input_wires: List[Tuple[str, int]]
    output_wires: List[Tuple[str, int]]
    wire_names: Dict[str, int]  # hierarchical name -> canonical dense WireId
    comb_cells: List[tuple]     # topologically sorted combinational cells
    dffs: List[dict]
    ram16s: List[dict]
    proms: List[dict]
    sdpbs: List[dict]
    sdpx9bs: List[dict]
    dsps: List[dict]
    rom_tables: List[Tuple[str, List[int]]]  # (inst_path, 64 x 256-bit ints)


def flatten_module(
    mods: Dict[str, ModuleAST],
    top_name: str,
    root_prefix: str = "",
    stop_modules: Optional[set] = None,
) -> FlattenedNetlist:
    stop_modules = stop_modules or set()
    uf = UnionFind()
    raw_names: Dict[str, int] = {}
    raw_comb: List[tuple] = []
    raw_dffs: List[dict] = []
    raw_ram16s: List[dict] = []
    raw_proms: List[dict] = []
    raw_sdpbs: List[dict] = []
    raw_sdpx9bs: List[dict] = []
    raw_dsps: List[dict] = []
    raw_clocks: List[Tuple[str, int, bool]] = []
    rom_tables: List[Tuple[str, List[int]]] = []

    def full_path(prefix: str, local: str) -> str:
        return f"{prefix}/{local}" if prefix else local

    def alloc_module(mname: str, prefix: str) -> Dict[str, List[int]]:
        """Allocate LSB-first bit IDs for every wire/port in module `mname`."""
        mod = mods[mname]
        # Map decl name -> list of wire IDs indexed by offset 0..width-1 (LSB first)
        local_bits: Dict[str, List[int]] = {}
        for dname, decl in mod.decls.items():
            ids: List[int] = []
            if decl.width == 1 and decl.msb == 0 and decl.lsb == 0:
                wid = uf.new()
                ids.append(wid)
                raw_names[full_path(prefix, dname)] = wid
            else:
                step = 1 if decl.msb >= decl.lsb else -1
                bit_indices = list(range(decl.lsb, decl.msb + step, step))
                for bidx in bit_indices:
                    wid = uf.new()
                    ids.append(wid)
                    raw_names[f"{full_path(prefix, dname)}[{bidx}]"] = wid
            local_bits[dname] = ids

        def resolve_expr(expr: List[Tuple[str, Optional[int], Optional[int]]]) -> List[int]:
            """Resolve Verilog MSB-first expr into LSB-first list of WireIds."""
            lsb_first: List[int] = []
            for wname, hi, lo in reversed(expr):
                if wname not in mod.decls:
                    raise ValueError(f"Undeclared wire {wname!r} in {mname} ({prefix})")
                decl = mod.decls[wname]
                bits = local_bits[wname]
                if hi is None:
                    lsb_first.extend(bits)
                elif lo is None:
                    if decl.msb >= decl.lsb:
                        off = hi - decl.lsb
                    else:
                        off = decl.lsb - hi
                    if not (0 <= off < len(bits)):
                        raise ValueError(f"Bit index {wname}[{hi}] out of range in {mname}")
                    lsb_first.append(bits[off])
                else:
                    # Slice [hi:lo]
                    if decl.msb >= decl.lsb:
                        if hi < lo or lo < decl.lsb or hi > decl.msb:
                            raise ValueError(f"Invalid slice {wname}[{hi}:{lo}] in {mname}")
                        for bidx in range(lo, hi + 1):
                            lsb_first.append(bits[bidx - decl.lsb])
                    else:
                        raise ValueError(f"Unsupported ascending bus slice {wname}[{hi}:{lo}]")
            return lsb_first

        def pin1(inst: InstanceAST, pname: str) -> int:
            if pname not in inst.pins:
                raise ValueError(f"Missing pin .{pname} on {mname}.{inst.name} ({inst.kind})")
            bits = resolve_expr(inst.pins[pname])
            if len(bits) != 1:
                raise ValueError(f"Expected 1-bit pin .{pname} on {mname}.{inst.name}, got {len(bits)}")
            return bits[0]

        def pinN(inst: InstanceAST, pname: str, width: int) -> List[int]:
            if pname not in inst.pins:
                raise ValueError(f"Missing pin .{pname} on {mname}.{inst.name} ({inst.kind})")
            bits = resolve_expr(inst.pins[pname])
            if len(bits) != width:
                raise ValueError(f"Expected {width}-bit pin .{pname} on {mname}.{inst.name}, got {len(bits)}")
            return bits

        for inst in mod.instances:
            ipath = full_path(prefix, inst.name)
            kind = inst.kind
            if kind in stop_modules:
                continue
            if kind in mods:
                if inst.params:
                    raise ValueError(f"Unexpected defparams on submodule {ipath}: {inst.params}")
                sub_bits = alloc_module(kind, ipath)
                sub_mod = mods[kind]
                for pname, pexpr in inst.pins.items():
                    if pname not in sub_bits:
                        raise ValueError(f"Unknown port .{pname} on submodule {ipath} ({kind})")
                    outer = resolve_expr(pexpr)
                    inner = sub_bits[pname]
                    if len(outer) != len(inner):
                        raise ValueError(
                            f"Port width mismatch on {ipath}.{pname}: outer={len(outer)} inner={len(inner)}"
                        )
                    for ow, iw in zip(outer, inner):
                        uf.union(ow, iw)
                continue

            if kind not in ALLOWED_PRIMITIVES:
                raise ValueError(f"Unsupported primitive {kind!r} at {ipath}")

            if kind == "VCC":
                raw_comb.append(("vcc", pin1(inst, "V")))
            elif kind == "GND":
                raw_comb.append(("gnd", pin1(inst, "G")))
            elif kind in ("IBUF", "OBUF"):
                raw_comb.append(("buf", pin1(inst, "O"), pin1(inst, "I")))
            elif kind == "INV":
                raw_comb.append(("inv", pin1(inst, "O"), pin1(inst, "I")))
            elif kind == "LUT2":
                init = parse_verilog_int(inst.params["INIT"])
                raw_comb.append(("lut2", init, pin1(inst, "F"), pin1(inst, "I0"), pin1(inst, "I1")))
            elif kind == "LUT3":
                init = parse_verilog_int(inst.params["INIT"])
                raw_comb.append(("lut3", init, pin1(inst, "F"), pin1(inst, "I0"), pin1(inst, "I1"), pin1(inst, "I2")))
            elif kind == "LUT4":
                init = parse_verilog_int(inst.params["INIT"])
                raw_comb.append(("lut4", init, pin1(inst, "F"), pin1(inst, "I0"), pin1(inst, "I1"), pin1(inst, "I2"), pin1(inst, "I3")))
            elif kind in ("MUX2_LUT5", "MUX2_LUT6", "MUX2_LUT7"):
                raw_comb.append(("mux2", pin1(inst, "O"), pin1(inst, "I0"), pin1(inst, "I1"), pin1(inst, "S0")))
            elif kind == "ALU":
                mode = parse_verilog_int(inst.params.get("ALU_MODE", "0"))
                if mode not in (0, 1, 2, 3):
                    raise ValueError(f"Unsupported ALU_MODE={mode} on {ipath}")
                raw_comb.append(("alu", mode, pin1(inst, "SUM"), pin1(inst, "COUT"),
                                 pin1(inst, "I0"), pin1(inst, "I1"), pin1(inst, "I3"), pin1(inst, "CIN")))
            elif kind in ("DFFRE", "DFFSE", "DFFCE", "DFFPE"):
                default_init = "1'b1" if kind in ("DFFSE", "DFFPE") else "1'b0"
                init_val = parse_verilog_int(inst.params.get("INIT", default_init))
                if init_val not in (0, 1):
                    raise ValueError(f"Invalid INIT={init_val} on {ipath}")
                ctrl_pin = {"DFFRE": "RESET", "DFFSE": "SET", "DFFCE": "CLEAR", "DFFPE": "PRESET"}[kind]
                clk_expr = inst.pins["CLK"]
                if len(clk_expr) != 1 or clk_expr[0][1] is not None:
                    raise ValueError(f"Complex CLK expression on {ipath}: {clk_expr}")
                clk_name = clk_expr[0][0]
                if clk_name == "core_clk":
                    neg_edge = False
                elif clk_name == "n9_6" and mname == "stories260k_boundary":
                    neg_edge = True
                else:
                    raise ValueError(f"Unexpected clock wire {clk_name!r} on {ipath}")
                raw_clocks.append((f"{ipath}.CLK", pin1(inst, "CLK"), neg_edge))
                raw_dffs.append({
                    "name": ipath,
                    "kind": kind.lower(),
                    "initVal": bool(init_val),
                    "negEdge": neg_edge,
                    "q": pin1(inst, "Q"),
                    "d": pin1(inst, "D"),
                    "ce": pin1(inst, "CE"),
                    "ctrl": pin1(inst, ctrl_pin),
                })
            elif kind == "RAM16SDP4":
                if inst.params:
                    raise ValueError(f"Unexpected params on RAM16SDP4 {ipath}: {inst.params}")
                raw_clocks.append((f"{ipath}.CLK", pin1(inst, "CLK"), False))
                ridx = len(raw_ram16s)
                raw_ram16s.append({
                    "name": ipath,
                    "wre": pin1(inst, "WRE"),
                    "wad": pinN(inst, "WAD", 4),
                    "di": pinN(inst, "DI", 4),
                })
                raw_comb.append(("ram16Rd", ridx, pinN(inst, "DO", 4), pinN(inst, "RAD", 4)))
            elif kind == "pROM":
                bw = parse_verilog_int(inst.params["BIT_WIDTH"])
                if bw not in (1, 4, 16):
                    raise ValueError(f"Unsupported pROM BIT_WIDTH={bw} on {ipath}")
                if parse_verilog_int(inst.params.get("READ_MODE", "1'b0")) != 0:
                    raise ValueError(f"Unsupported pROM READ_MODE on {ipath}")
                if inst.params.get("RESET_MODE", '"SYNC"') != '"SYNC"':
                    raise ValueError(f"Unsupported pROM RESET_MODE on {ipath}")
                if inst.pins["OCE"] != [("GND", None, None)]:
                    raise ValueError(f"Expected pROM OCE=GND on {ipath}")
                raw_clocks.append((f"{ipath}.CLK", pin1(inst, "CLK"), False))
                rows = []
                for r in range(64):
                    key = f"INIT_RAM_{r:02X}"
                    rows.append(parse_verilog_int(inst.params.get(key, "256'h0")))
                rom_idx = len(rom_tables)
                rom_tables.append((ipath, rows))
                do_all = pinN(inst, "DO", 32)
                raw_proms.append({
                    "name": ipath,
                    "bitWidth": bw,
                    "romIdx": rom_idx,
                    "ce": pin1(inst, "CE"),
                    "rst": pin1(inst, "RESET"),
                    "ad": pinN(inst, "AD", 14),
                    "dout": do_all[:bw],
                })
            elif kind == "SDPB":
                bw0 = parse_verilog_int(inst.params["BIT_WIDTH_0"])
                bw1 = parse_verilog_int(inst.params["BIT_WIDTH_1"])
                if bw0 != bw1 or bw0 not in (1, 16, 32):
                    raise ValueError(f"Unsupported SDPB widths ({bw0}, {bw1}) on {ipath}")
                if parse_verilog_int(inst.params.get("READ_MODE", "1'b0")) != 0:
                    raise ValueError(f"Unsupported SDPB READ_MODE on {ipath}")
                if inst.params.get("RESET_MODE", '"SYNC"') != '"SYNC"':
                    raise ValueError(f"Unsupported SDPB RESET_MODE on {ipath}")
                if parse_verilog_int(inst.params.get("BLK_SEL_0", "3'b000")) != 0:
                    raise ValueError(f"Unsupported SDPB BLK_SEL_0 on {ipath}")
                if parse_verilog_int(inst.params.get("BLK_SEL_1", "3'b000")) != 0:
                    raise ValueError(f"Unsupported SDPB BLK_SEL_1 on {ipath}")
                if inst.pins["OCE"] != [("GND", None, None)]:
                    raise ValueError(f"Expected SDPB OCE=GND on {ipath}")
                if inst.pins["BLKSELA"] != [("GND", None, None)] * 3:
                    raise ValueError(f"Expected SDPB BLKSELA=GND on {ipath}")
                if inst.pins["BLKSELB"] != [("GND", None, None)] * 3:
                    raise ValueError(f"Expected SDPB BLKSELB=GND on {ipath}")
                raw_clocks.append((f"{ipath}.CLKA", pin1(inst, "CLKA"), False))
                raw_clocks.append((f"{ipath}.CLKB", pin1(inst, "CLKB"), False))
                di_all = pinN(inst, "DI", 32)
                do_all = pinN(inst, "DO", 32)
                raw_sdpbs.append({
                    "name": ipath,
                    "bitWidth": bw0,
                    "cea": pin1(inst, "CEA"),
                    "ceb": pin1(inst, "CEB"),
                    "rst": pin1(inst, "RESET"),
                    "ada": pinN(inst, "ADA", 14),
                    "adb": pinN(inst, "ADB", 14),
                    "di": di_all[:bw0],
                    "dout": do_all[:bw0],
                })
            elif kind == "SDPX9B":
                bw0 = parse_verilog_int(inst.params["BIT_WIDTH_0"])
                bw1 = parse_verilog_int(inst.params["BIT_WIDTH_1"])
                if bw0 != 9 or bw1 != 9:
                    raise ValueError(f"Unsupported SDPX9B widths ({bw0}, {bw1}) on {ipath}")
                if parse_verilog_int(inst.params.get("READ_MODE", "1'b0")) != 0:
                    raise ValueError(f"Unsupported SDPX9B READ_MODE on {ipath}")
                if inst.params.get("RESET_MODE", '"SYNC"') != '"SYNC"':
                    raise ValueError(f"Unsupported SDPX9B RESET_MODE on {ipath}")
                if inst.pins["OCE"] != [("GND", None, None)]:
                    raise ValueError(f"Expected SDPX9B OCE=GND on {ipath}")
                if inst.pins["BLKSELA"] != [("GND", None, None)] * 3 or inst.pins["BLKSELB"] != [("GND", None, None)] * 3:
                    raise ValueError(f"Expected SDPX9B BLKSEL=GND on {ipath}")
                raw_clocks.append((f"{ipath}.CLKA", pin1(inst, "CLKA"), False))
                raw_clocks.append((f"{ipath}.CLKB", pin1(inst, "CLKB"), False))
                di_all = pinN(inst, "DI", 36)
                do_all = pinN(inst, "DO", 36)
                raw_sdpx9bs.append({
                    "name": ipath,
                    "cea": pin1(inst, "CEA"),
                    "ceb": pin1(inst, "CEB"),
                    "rst": pin1(inst, "RESET"),
                    "ada": pinN(inst, "ADA", 14),
                    "adb": pinN(inst, "ADB", 14),
                    "di": di_all[:9],
                    "dout": do_all[:9],
                })
            elif kind == "MULT12X12":
                for pkey in ("AREG_CLK", "BREG_CLK", "PREG_CLK", "OREG_CLK"):
                    if inst.params.get(pkey) != '"BYPASS"':
                        raise ValueError(f"Unsupported MULT12X12 {pkey}={inst.params.get(pkey)} on {ipath}")
                pinN(inst, "CLK", 2)
                raw_comb.append(("mult12", pinN(inst, "DOUT", 24), pinN(inst, "A", 12), pinN(inst, "B", 12)))
            elif kind == "MULT27X36":
                for pkey, expected in [
                    ("AREG_CLK", '"CLK0"'), ("BREG_CLK", '"CLK0"'),
                    ("AREG_CE", '"CE0"'), ("BREG_CE", '"CE0"'),
                    ("AREG_RESET", '"RESET0"'), ("BREG_RESET", '"RESET0"'),
                    ("DREG_CLK", '"BYPASS"'), ("PREG_CLK", '"BYPASS"'), ("OREG_CLK", '"BYPASS"'),
                    ("PSEL_IREG_CLK", '"BYPASS"'), ("PADDSUB_IREG_CLK", '"BYPASS"'),
                    ("DYN_P_SEL", '"FALSE"'), ("P_SEL", "1'b0"),
                    ("DYN_P_ADDSUB", '"FALSE"'), ("P_ADDSUB", "1'b0"),
                    ("MULT_RESET_MODE", '"SYNC"'),
                ]:
                    if inst.params.get(pkey) != expected:
                        raise ValueError(f"Unsupported MULT27X36 {pkey}={inst.params.get(pkey)} on {ipath}")
                clk_vec = pinN(inst, "CLK", 2)
                raw_clocks.append((f"{ipath}.CLK[0]", clk_vec[0], False))
                didx = len(raw_dsps)
                ce_vec = pinN(inst, "CE", 2)
                rst_vec = pinN(inst, "RESET", 2)
                raw_dsps.append({
                    "name": ipath, "wa": 27, "wb": 36, "wout": 63,
                    "ce": ce_vec[0], "rst": rst_vec[0],
                    "a": pinN(inst, "A", 27), "b": pinN(inst, "B", 36),
                })
                raw_comb.append(("mult27Rd", didx, pinN(inst, "DOUT", 63)))
            elif kind == "MULTALU27X18":
                for pkey, expected in [
                    ("AREG_CLK", '"CLK0"'), ("BREG_CLK", '"CLK0"'),
                    ("AREG_CE", '"CE0"'), ("BREG_CE", '"CE0"'),
                    ("AREG_RESET", '"RESET0"'), ("BREG_RESET", '"RESET0"'),
                    ("DREG_CLK", '"BYPASS"'), ("PREG_CLK", '"BYPASS"'), ("OREG_CLK", '"BYPASS"'),
                    ("C_IREG_CLK", '"BYPASS"'), ("C_PREG_CLK", '"BYPASS"'),
                    ("PSEL_IREG_CLK", '"BYPASS"'), ("PADDSUB_IREG_CLK", '"BYPASS"'),
                    ("ACCSEL_IREG_CLK", '"BYPASS"'), ("ACCSEL_PREG_CLK", '"BYPASS"'),
                    ("ADDSUB0_IREG_CLK", '"BYPASS"'), ("ADDSUB0_PREG_CLK", '"BYPASS"'),
                    ("ADDSUB1_IREG_CLK", '"BYPASS"'), ("ADDSUB1_PREG_CLK", '"BYPASS"'),
                    ("CSEL_IREG_CLK", '"BYPASS"'), ("CSEL_PREG_CLK", '"BYPASS"'),
                    ("CASISEL_IREG_CLK", '"BYPASS"'), ("CASISEL_PREG_CLK", '"BYPASS"'),
                    ("FB_PREG_EN", '"FALSE"'), ("SOA_PREG_EN", '"FALSE"'),
                    ("PRE_LOAD", "48'h000000000000"),
                    ("DYN_P_SEL", '"FALSE"'), ("P_SEL", "1'b0"),
                    ("DYN_P_ADDSUB", '"FALSE"'), ("P_ADDSUB", "1'b0"),
                    ("DYN_A_SEL", '"FALSE"'), ("A_SEL", "1'b0"),
                    ("DYN_ACC_SEL", '"FALSE"'), ("ACC_SEL", "1'b0"),
                    ("DYN_C_SEL", '"FALSE"'), ("C_SEL", "1'b0"),
                    ("DYN_CASI_SEL", '"FALSE"'), ("CASI_SEL", "1'b0"),
                    ("DYN_ADD_SUB_0", '"FALSE"'), ("ADD_SUB_0", "1'b0"),
                    ("DYN_ADD_SUB_1", '"FALSE"'), ("ADD_SUB_1", "1'b0"),
                    ("MULT12X12_EN", '"FALSE"'), ("MULT_RESET_MODE", '"SYNC"'),
                ]:
                    if inst.params.get(pkey) != expected:
                        raise ValueError(f"Unsupported MULTALU27X18 {pkey}={inst.params.get(pkey)} on {ipath}")
                clk_vec = pinN(inst, "CLK", 2)
                raw_clocks.append((f"{ipath}.CLK[0]", clk_vec[0], False))
                didx = len(raw_dsps)
                ce_vec = pinN(inst, "CE", 2)
                rst_vec = pinN(inst, "RESET", 2)
                raw_dsps.append({
                    "name": ipath, "wa": 27, "wb": 18, "wout": 48,
                    "ce": ce_vec[0], "rst": rst_vec[0],
                    "a": pinN(inst, "A", 27), "b": pinN(inst, "B", 18),
                })
                raw_comb.append(("multAluRd", didx, pinN(inst, "DOUT", 48)))
            else:
                raise ValueError(f"Primitive {kind!r} not allowed inside {top_name} ({ipath})")

        return local_bits

    top_bits = alloc_module(top_name, root_prefix)

    # Verify every sequential primitive's clock connection against top-level core_clk
    if raw_clocks:
        if "core_clk" not in top_bits or mods[top_name].decls["core_clk"].direction != "input":
            raise ValueError(f"Top module {top_name!r} has clocked primitives without 1-bit input core_clk")
        top_clk_root = uf.find(top_bits["core_clk"][0])
        for label, clk_raw, is_neg in raw_clocks:
            c_root = uf.find(clk_raw)
            if not is_neg:
                if c_root != top_clk_root:
                    raise ValueError(f"Clock mismatch on {label}: not connected to top-level core_clk")
            else:
                if top_name != "stories260k_boundary":
                    raise ValueError(f"Unexpected negEdge clock on {label} outside stories260k_boundary")
                if not any(c[0] == "inv" and uf.find(c[1]) == c_root and uf.find(c[2]) == top_clk_root for c in raw_comb):
                    raise ValueError(f"NegEdge clock on {label} is not driven by INV(core_clk)")

    # Compact canonical wire IDs via UnionFind
    canon_map: Dict[int, int] = {}

    def dense(wid: int) -> int:
        r = uf.find(wid)
        if r not in canon_map:
            canon_map[r] = len(canon_map)
        return canon_map[r]

    def dense_list(wids: List[int]) -> List[int]:
        return [dense(w) for w in wids]

    # Map top-level inputs & outputs
    top_mod = mods[top_name]
    input_wires: List[Tuple[str, int]] = []
    output_wires: List[Tuple[str, int]] = []
    for pname in top_mod.ports:
        decl = top_mod.decls[pname]
        bits = top_bits[pname]
        if decl.width == 1 and decl.msb == 0 and decl.lsb == 0:
            pair = (pname, dense(bits[0]))
            if decl.direction == "input":
                input_wires.append(pair)
            elif decl.direction == "output":
                output_wires.append(pair)
        else:
            step = 1 if decl.msb >= decl.lsb else -1
            for bidx, wid in zip(range(decl.lsb, decl.msb + step, step), bits):
                pair = (f"{pname}[{bidx}]", dense(wid))
                if decl.direction == "input":
                    input_wires.append(pair)
                elif decl.direction == "output":
                    output_wires.append(pair)

    # Remap all cells to dense WireIds
    comb_cells = []
    for c in raw_comb:
        tag = c[0]
        if tag in ("vcc", "gnd"):
            comb_cells.append((tag, dense(c[1])))
        elif tag in ("buf", "inv"):
            comb_cells.append((tag, dense(c[1]), dense(c[2])))
        elif tag == "lut2":
            comb_cells.append((tag, c[1], dense(c[2]), dense(c[3]), dense(c[4])))
        elif tag == "lut3":
            comb_cells.append((tag, c[1], dense(c[2]), dense(c[3]), dense(c[4]), dense(c[5])))
        elif tag == "lut4":
            comb_cells.append((tag, c[1], dense(c[2]), dense(c[3]), dense(c[4]), dense(c[5]), dense(c[6])))
        elif tag == "mux2":
            comb_cells.append((tag, dense(c[1]), dense(c[2]), dense(c[3]), dense(c[4])))
        elif tag == "alu":
            comb_cells.append((tag, c[1], dense(c[2]), dense(c[3]), dense(c[4]), dense(c[5]), dense(c[6]), dense(c[7])))
        elif tag == "mult12":
            comb_cells.append((tag, dense_list(c[1]), dense_list(c[2]), dense_list(c[3])))
        elif tag == "ram16Rd":
            comb_cells.append((tag, c[1], dense_list(c[2]), dense_list(c[3])))
        elif tag in ("mult27Rd", "multAluRd"):
            comb_cells.append((tag, c[1], dense_list(c[2])))
        else:
            raise AssertionError(tag)

    dffs = [
        {**d, "q": dense(d["q"]), "d": dense(d["d"]), "ce": dense(d["ce"]), "ctrl": dense(d["ctrl"])}
        for d in raw_dffs
    ]
    ram16s = [
        {**r, "wre": dense(r["wre"]), "wad": dense_list(r["wad"]), "di": dense_list(r["di"])}
        for r in raw_ram16s
    ]
    proms = [
        {**p, "ce": dense(p["ce"]), "rst": dense(p["rst"]), "ad": dense_list(p["ad"]), "dout": dense_list(p["dout"])}
        for p in raw_proms
    ]
    sdpbs = [
        {**s, "cea": dense(s["cea"]), "ceb": dense(s["ceb"]), "rst": dense(s["rst"]),
         "ada": dense_list(s["ada"]), "adb": dense_list(s["adb"]),
         "di": dense_list(s["di"]), "dout": dense_list(s["dout"])}
        for s in raw_sdpbs
    ]
    sdpx9bs = [
        {**s, "cea": dense(s["cea"]), "ceb": dense(s["ceb"]), "rst": dense(s["rst"]),
         "ada": dense_list(s["ada"]), "adb": dense_list(s["adb"]),
         "di": dense_list(s["di"]), "dout": dense_list(s["dout"])}
        for s in raw_sdpx9bs
    ]
    dsps = [
        {**d, "ce": dense(d["ce"]), "rst": dense(d["rst"]),
         "a": dense_list(d["a"]), "b": dense_list(d["b"])}
        for d in raw_dsps
    ]
    wire_names = {k: dense(v) for k, v in raw_names.items()}

    # Topological sort of combinational cells (Kahn's algorithm; fails closed on any cycle)
    def cell_io(c: tuple) -> Tuple[List[int], List[int]]:
        tag = c[0]
        if tag in ("vcc", "gnd"):
            return [], [c[1]]
        if tag in ("buf", "inv"):
            return [c[2]], [c[1]]
        if tag == "lut2":
            return [c[3], c[4]], [c[2]]
        if tag == "lut3":
            return [c[3], c[4], c[5]], [c[2]]
        if tag == "lut4":
            return [c[3], c[4], c[5], c[6]], [c[2]]
        if tag == "mux2":
            return [c[2], c[3], c[4]], [c[1]]
        if tag == "alu":
            return [c[4], c[5], c[6], c[7]], [c[2], c[3]]
        if tag == "mult12":
            return c[2] + c[3], c[1]
        if tag == "ram16Rd":
            return c[3], c[2]
        if tag in ("mult27Rd", "multAluRd"):
            return [], c[2]
        raise AssertionError(tag)

    driver_of: Dict[int, int] = {}
    for idx, c in enumerate(comb_cells):
        _, outs = cell_io(c)
        for o in outs:
            if o in driver_of:
                # Duplicate VCC/GND cells across submodules may share a aliased wire? Check!
                prev = comb_cells[driver_of[o]]
                if prev[0] == c[0] and c[0] in ("vcc", "gnd"):
                    continue
                raise ValueError(f"Multiple combinational drivers for wire {o} in {top_name}: {prev} vs {c}")
            driver_of[o] = idx

    adj: List[List[int]] = [[] for _ in range(len(comb_cells))]
    indeg = [0] * len(comb_cells)
    for idx, c in enumerate(comb_cells):
        ins, _ = cell_io(c)
        deps = set()
        for w in ins:
            if w in driver_of:
                d = driver_of[w]
                if d == idx:
                    raise ValueError(f"Self-loop in combinational cell {c} in {top_name}")
                deps.add(d)
        for d in deps:
            adj[d].append(idx)
            indeg[idx] += 1

    q = collections.deque(i for i, deg in enumerate(indeg) if deg == 0)
    topo: List[tuple] = []
    while q:
        u = q.popleft()
        topo.append(comb_cells[u])
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)

    if len(topo) != len(comb_cells):
        raise ValueError(f"Combinational cycle detected in {top_name}: sorted {len(topo)} / {len(comb_cells)}")

    return FlattenedNetlist(
        top_module=top_name,
        num_wires=len(canon_map),
        input_wires=input_wires,
        output_wires=output_wires,
        wire_names=wire_names,
        comb_cells=topo,
        dffs=dffs,
        ram16s=ram16s,
        proms=proms,
        sdpbs=sdpbs,
        sdpx9bs=sdpx9bs,
        dsps=dsps,
        rom_tables=rom_tables,
    )


# ---------------------------------------------------------------------------
# Lean 4 Code Emitters
# ---------------------------------------------------------------------------

def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_nat_arr(xs: Sequence[int]) -> str:
    return "#[" + ", ".join(str(x) for x in xs) + "]"


def lean_comb(c: tuple) -> str:
    tag = c[0]
    if tag == "vcc":
        return f".vcc {c[1]}"
    if tag == "gnd":
        return f".gnd {c[1]}"
    if tag == "buf":
        return f".buf {c[1]} {c[2]}"
    if tag == "inv":
        return f".inv {c[1]} {c[2]}"
    if tag == "lut2":
        return f".lut2 0x{c[1]:x} {c[2]} {c[3]} {c[4]}"
    if tag == "lut3":
        return f".lut3 0x{c[1]:x} {c[2]} {c[3]} {c[4]} {c[5]}"
    if tag == "lut4":
        return f".lut4 0x{c[1]:x} {c[2]} {c[3]} {c[4]} {c[5]} {c[6]}"
    if tag == "mux2":
        return f".mux2 {c[1]} {c[2]} {c[3]} {c[4]}"
    if tag == "alu":
        return f".alu {c[1]} {c[2]} {c[3]} {c[4]} {c[5]} {c[6]} {c[7]}"
    if tag == "mult12":
        return f".mult12 {lean_nat_arr(c[1])} {lean_nat_arr(c[2])} {lean_nat_arr(c[3])}"
    if tag == "ram16Rd":
        return f".ram16Rd {c[1]} {lean_nat_arr(c[2])} {lean_nat_arr(c[3])}"
    if tag == "mult27Rd":
        return f".mult27Rd {c[1]} {lean_nat_arr(c[2])}"
    if tag == "multAluRd":
        return f".multAluRd {c[1]} {lean_nat_arr(c[2])}"
    raise AssertionError(tag)


def emit_chunked_array(name: str, elem_type: str, items: List[str], chunk_size: int = 250) -> List[str]:
    if len(items) <= chunk_size:
        body = ",\n  ".join(items)
        return [f"def {name} : Array {elem_type} := #[\n  {body}\n]\n"]
    lines: List[str] = []
    chunks: List[str] = []
    for idx in range(0, len(items), chunk_size):
        cname = f"{name}_chunk{idx // chunk_size}"
        chunks.append(cname)
        body = ",\n  ".join(items[idx:idx + chunk_size])
        lines.append(f"private def {cname} : Array {elem_type} := #[\n  {body}\n]\n")
    joined = " ++ ".join(chunks)
    lines.append(f"def {name} : Array {elem_type} := {joined}\n")
    return lines


def emit_netlist_defs(prefix: str, flat: FlattenedNetlist) -> List[str]:
    lines: List[str] = []
    in_items = [f"({lean_str(n)}, {w})" for n, w in flat.input_wires]
    lines.append(f"def {prefix}Inputs : Array (String × WireId) := #[{', '.join(in_items)}]\n")
    out_items = [f"({lean_str(n)}, {w})" for n, w in flat.output_wires]
    lines.append(f"def {prefix}Outputs : Array (String × WireId) := #[{', '.join(out_items)}]\n")

    comb_items = [lean_comb(c) for c in flat.comb_cells]
    lines.extend(emit_chunked_array(f"{prefix}Comb", "CombCell", comb_items))

    dff_items = [
        f"{{ name := {lean_str(d['name'])}, kind := .{d['kind']}, initVal := {str(d['initVal']).lower()}, "
        f"negEdge := {str(d['negEdge']).lower()}, q := {d['q']}, d := {d['d']}, ce := {d['ce']}, ctrl := {d['ctrl']} }}"
        for d in flat.dffs
    ]
    lines.extend(emit_chunked_array(f"{prefix}Dffs", "DffCell", dff_items))

    ram16_items = [
        f"{{ name := {lean_str(r['name'])}, wre := {r['wre']}, wad := {lean_nat_arr(r['wad'])}, di := {lean_nat_arr(r['di'])} }}"
        for r in flat.ram16s
    ]
    lines.extend(emit_chunked_array(f"{prefix}Ram16s", "Ram16Cell", ram16_items))

    prom_items = [
        f"{{ name := {lean_str(p['name'])}, bitWidth := {p['bitWidth']}, romIdx := {p['romIdx']}, "
        f"ce := {p['ce']}, rst := {p['rst']}, ad := {lean_nat_arr(p['ad'])}, dout := {lean_nat_arr(p['dout'])} }}"
        for p in flat.proms
    ]
    lines.extend(emit_chunked_array(f"{prefix}Proms", "PromCell", prom_items))

    sdpb_items = [
        f"{{ name := {lean_str(s['name'])}, bitWidth := {s['bitWidth']}, cea := {s['cea']}, ceb := {s['ceb']}, rst := {s['rst']}, "
        f"ada := {lean_nat_arr(s['ada'])}, adb := {lean_nat_arr(s['adb'])}, di := {lean_nat_arr(s['di'])}, dout := {lean_nat_arr(s['dout'])} }}"
        for s in flat.sdpbs
    ]
    lines.extend(emit_chunked_array(f"{prefix}Sdpbs", "SdpbCell", sdpb_items))

    sdpx9b_items = [
        f"{{ name := {lean_str(s['name'])}, cea := {s['cea']}, ceb := {s['ceb']}, rst := {s['rst']}, "
        f"ada := {lean_nat_arr(s['ada'])}, adb := {lean_nat_arr(s['adb'])}, di := {lean_nat_arr(s['di'])}, dout := {lean_nat_arr(s['dout'])} }}"
        for s in flat.sdpx9bs
    ]
    lines.extend(emit_chunked_array(f"{prefix}Sdpx9bs", "Sdpx9bCell", sdpx9b_items))

    dsp_items = [
        f"{{ name := {lean_str(d['name'])}, wa := {d['wa']}, wb := {d['wb']}, wout := {d['wout']}, "
        f"ce := {d['ce']}, rst := {d['rst']}, a := {lean_nat_arr(d['a'])}, b := {lean_nat_arr(d['b'])} }}"
        for d in flat.dsps
    ]
    lines.extend(emit_chunked_array(f"{prefix}Dsps", "DspCell", dsp_items))

    lines.append(
        f"def {prefix}Netlist : Netlist :=\n"
        f"  {{ numWires := {flat.num_wires}\n"
        f"    inputWires := {prefix}Inputs\n"
        f"    combCells := {prefix}Comb\n"
        f"    dffs := {prefix}Dffs\n"
        f"    ram16s := {prefix}Ram16s\n"
        f"    proms := {prefix}Proms\n"
        f"    sdpbs := {prefix}Sdpbs\n"
        f"    sdpx9bs := {prefix}Sdpx9bs\n"
        f"    dsps := {prefix}Dsps }}\n"
    )
    return lines


def emit_rom_data(out_path: Path, service_flat: FlattenedNetlist) -> None:
    lines = [
        "/-",
        "  AUTO-GENERATED by tools/import_netlist.py from pinned stories260k.vg",
        f"  Netlist SHA-256: {NETLIST_SHA256}",
        "  Contains all 169 Gowin pROM INIT_RAM_00..3F tables (64 x 256-bit rows each).",
        "-/",
        "",
        "namespace Stories260k.Generated.RomData",
        "",
    ]
    names = []
    for idx, (ipath, rows) in enumerate(service_flat.rom_tables):
        rname = f"rom_{idx}"
        names.append(rname)
        hex_rows = ",\n  ".join(f"0x{r:064x}" for r in rows)
        lines.append(f"-- {ipath}")
        lines.append(f"def {rname} : Array Nat := #[\n  {hex_rows}\n]\n")
    lines.append("def serviceRoms : Array (Array Nat) := #[\n  " + ",\n  ".join(names) + "\n]\n")
    meta = ",\n  ".join(
        f"({idx}, {lean_str(ipath)}, {service_flat.proms[idx]['bitWidth']})"
        for idx, (ipath, _) in enumerate(service_flat.rom_tables)
    )
    lines.append("def serviceRomMeta : Array (Nat × String × Nat) := #[\n  " + meta + "\n]\n")
    lines.append("end Stories260k.Generated.RomData\n")
    write_if_changed(out_path, "\n".join(lines))


def write_if_changed(path: Path, text: str) -> None:
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return
    path.write_text(text, encoding="utf-8")


def format_pin_expr(parts: List[Tuple[str, Optional[int], Optional[int]]]) -> str:
    if len(parts) == 1:
        name, hi, lo = parts[0]
        if hi is None:
            return name
        if lo is None:
            return f"{name}[{hi}]"
        return f"{name}[{hi}:{lo}]"
    return "{" + ",".join(format_pin_expr([p]) for p in parts) + "}"


def emit_startup_netlist(out_path: Path, mods: Dict[str, ModuleAST], boundary_flat: FlattenedNetlist) -> None:
    # Check exact structural startup wiring against stories260k_board, boundary, service, rx, tx
    board = mods["stories260k_board"]
    bound = mods["stories260k_boundary"]
    svc = mods["stories260k_service"]
    rx = mods["fixed_uart_rx"]
    tx = mods["fixed_uart_tx"]

    def get_inst(m: ModuleAST, iname: str) -> InstanceAST:
        for i in m.instances:
            if i.name == iname:
                return i
        raise ValueError(f"Missing {m.name}.{iname}")

    tx_lut = get_inst(tx, "uart_tx_d_s")
    tx_busy = get_inst(tx, "busy_q_s2")
    tx_shift = get_inst(tx, "shift_q_0_s1")
    rx_inv = get_inst(rx, "n6_s2")
    gsr = get_inst(board, "GSR")
    assert gsr.kind == "GSR" and gsr.pins["GSRI"] == [("VCC", None, None)]
    assert rx_inv.kind == "INV" and rx_inv.pins["I"] == [("service_rst_n", None, None)] and rx_inv.pins["O"] == [("n6_6", None, None)]
    assert tx_busy.kind == "DFFCE" and tx_busy.pins["CLEAR"] == [("n6_6", None, None)]
    assert tx_shift.kind == "DFFPE" and tx_shift.pins["PRESET"] == [("n6_6", None, None)]
    assert tx_lut.kind == "LUT2" and tx_lut.pins["I0"] == [("shift_q", 0, None)] and tx_lut.pins["I1"] == [("busy_q", None, None)]

    tx_lut_init = parse_verilog_int(tx_lut.params["INIT"])
    tx_busy_init = parse_verilog_int(tx_busy.params["INIT"])
    tx_shift_init = parse_verilog_int(tx_shift.params["INIT"])

    def emit_board_cell(inst: InstanceAST) -> str:
        ports_str = ", ".join(
            f"({lean_str(p)}, {lean_str(format_pin_expr(expr))})"
            for p, expr in inst.pins.items()
        )
        params_str = ", ".join(
            f"({lean_str(k)}, {lean_str(v)})"
            for k, v in inst.params.items()
        )
        return f"  {{ prim := {lean_str(inst.kind)}, inst := {lean_str(inst.name)}, ports := #[{ports_str}], params := #[{params_str}] }}"

    board_mod_entries = [
        ("stories260k_board", board.instances),
        ("stories260k_boundary", bound.instances),
        ("stories260k_service", [i for i in svc.instances if i.name in {"rx", "tx", "core", "VCC_cZ", "GND_cZ"}]),
        ("fixed_uart_rx", [rx_inv]),
        ("fixed_uart_tx", [tx_lut, tx_busy, tx_shift]),
    ]

    lines = [
        "/-",
        "  AUTO-GENERATED by tools/import_netlist.py from pinned stories260k.vg",
        f"  Netlist SHA-256: {NETLIST_SHA256}",
        "  Exact startup boundary slice (`stories260k_boundary`), top-level board-pad",
        "  wiring (`stories260k_board` -> `stories260k_boundary` -> `stories260k_service`",
        "  -> `fixed_uart_rx` / `fixed_uart_tx`), and TX async reset cut.",
        "-/",
        "",
        "import Stories260k.Netlist",
        "",
        "namespace Stories260k.Generated.Startup",
        "",
        "open Stories260k Stories260k.Netlist",
        "",
        f"def netlistSha256 : String := {lean_str(NETLIST_SHA256)}",
        f"def vendorSimlibSha256 : String := {lean_str(VENDOR_SHA256)}",
        "",
        "structure BoardCell where",
        "  prim   : String",
        "  inst   : String",
        "  ports  : Array (String × String)",
        "  params : Array (String × String)",
        "  deriving DecidableEq, Repr, BEq",
        "",
        "def boardWiringModules : Array (String × Array BoardCell) := #[",
    ]
    for m_idx, (mname, insts) in enumerate(board_mod_entries):
        comma = "," if m_idx + 1 < len(board_mod_entries) else ""
        lines.append(f"  ({lean_str(mname)}, #[")
        for i_idx, inst in enumerate(insts):
            ic = "," if i_idx + 1 < len(insts) else ""
            lines.append("  " + emit_board_cell(inst) + ic)
        lines.append(f"  ]){comma}")
    lines.extend([
        "]",
        "",
        f"def txLutInit : Nat := 0x{tx_lut_init:x}",
        f"def txBusyInit : Bool := {str(bool(tx_busy_init)).lower()}",
        f"def txShift0Init : Bool := {str(bool(tx_shift_init)).lower()}",
        "",
    ])
    lines.extend(emit_netlist_defs("boundary", boundary_flat))
    # Also export key wire IDs for boundary
    for wname in [
        "reset_button_d", "core_clk", "pll_lock", "O_LOCK_3", "uart_rx_d",
        "service_rst_n", "n9_6", "button_sync[0]", "button_sync[1]",
        "button_sync_Z[0]", "button_sync_Z[1]", "lock_sync[0]", "lock_sync[1]",
    ]:
        wid = boundary_flat.wire_names[wname]
        lean_ident = "wire_" + re.sub(r"[^A-Za-z0-9_]", "_", wname)
        lines.append(f"def {lean_ident} : WireId := {wid}")
    lines.append("")
    lines.append("end Stories260k.Generated.Startup\n")
    write_if_changed(out_path, "\n".join(lines))


def emit_submodules(out_path: Path, mods: Dict[str, ModuleAST], exp_rom_indices: Dict[str, int]) -> None:
    targets = [
        ("uartRx", "fixed_uart_rx"),
        ("uartTx", "fixed_uart_tx"),
        ("w10Mul", "board1_w10_a16_mul_exact"),
        ("expLut", "board1_fixed_attention_exp_lut_sync"),
        ("isqrtU45", "board0_exact_isqrt_u45_iterative"),
        ("divSigned64", "board0_exact_rne_div_signed64_iterative"),
    ]
    lines = [
        "/-",
        "  AUTO-GENERATED by tools/import_netlist.py from pinned stories260k.vg",
        f"  Netlist SHA-256: {NETLIST_SHA256}",
        "  Standalone flattened Gowin netlists for core submodules (for modular bv_decide proofs).",
        "-/",
        "",
        "import Stories260k.Netlist",
        "",
        "namespace Stories260k.Generated.Submodules",
        "",
        "open Stories260k Stories260k.Netlist",
        "",
    ]
    for prefix, mname in targets:
        flat = flatten_module(mods, mname)
        # Re-index expLut pROM romIdx to match RomData.serviceRoms
        if mname == "board1_fixed_attention_exp_lut_sync":
            for p in flat.proms:
                full = "chip/service/core/exponential/" + p["name"]
                if full not in exp_rom_indices:
                    raise ValueError(f"Cannot map exp ROM {full}")
                p["romIdx"] = exp_rom_indices[full]
        lines.append(f"-- ===== Module {mname}: {len(flat.comb_cells)} comb, {len(flat.dffs)} DFF, {len(flat.proms)} pROM, {len(flat.dsps)} DSP =====")
        lines.extend(emit_netlist_defs(prefix, flat))
        # Export wire IDs for inputs, outputs, and all DFF Qs
        lines.append(f"def {prefix}WireMap : Array (String × WireId) := #[")
        important = list(flat.input_wires) + list(flat.output_wires)
        seen = {n for n, _ in important}
        for d in flat.dffs:
            if d["name"] not in seen:
                important.append((d["name"], d["q"]))
                seen.add(d["name"])
        lines.append("  " + ",\n  ".join(f"({lean_str(n)}, {w})" for n, w in important))
        lines.append("]\n")
    lines.append("end Stories260k.Generated.Submodules\n")
    write_if_changed(out_path, "\n".join(lines))


def emit_service_netlist(out_path: Path, wiremap_json: Path, flat: FlattenedNetlist) -> None:
    lines = [
        "/-",
        "  AUTO-GENERATED by tools/import_netlist.py from pinned stories260k.vg",
        f"  Netlist SHA-256: {NETLIST_SHA256}",
        f"  Complete flattened stories260k_service: {flat.num_wires} wires, {len(flat.comb_cells)} comb cells,",
        f"  {len(flat.dffs)} DFFs, {len(flat.ram16s)} RAM16SDP4, {len(flat.proms)} pROM,",
        f"  {len(flat.sdpbs)} SDPB, {len(flat.sdpx9bs)} SDPX9B, {len(flat.dsps)} DSP.",
        "-/",
        "",
        "import Stories260k.Netlist",
        "",
        "namespace Stories260k.Generated.Service",
        "",
        "open Stories260k Stories260k.Netlist",
        "",
    ]
    lines.extend(emit_netlist_defs("service", flat))
    # Key service port wire IDs
    for pname, wid in flat.input_wires + flat.output_wires:
        lines.append(f"def wire_{pname} : WireId := {wid}")
    # Identify index of serial_meta_q DFF (the single register affected by RX=0 on first reset edge)
    rx_meta_indices = [i for i, d in enumerate(flat.dffs) if d["name"].endswith("rx/serial_meta_q_s0")]
    assert len(rx_meta_indices) == 1, rx_meta_indices
    lines.append(f"def dffIdx_rx_serial_meta_q : Nat := {rx_meta_indices[0]}")
    lines.append("")
    lines.append("end Stories260k.Generated.Service\n")
    write_if_changed(out_path, "\n".join(lines))

    # Save full hierarchical wire map + DFF/RAM indices as JSON for observer binding & validation
    wiremap_json.write_text(json.dumps({
        "netlist_sha256": NETLIST_SHA256,
        "num_wires": flat.num_wires,
        "inputs": dict(flat.input_wires),
        "outputs": dict(flat.output_wires),
        "wire_names": flat.wire_names,
        "dff_names": [d["name"] for d in flat.dffs],
        "prom_names": [p["name"] for p in flat.proms],
        "sdpb_names": [s["name"] for s in flat.sdpbs],
        "sdpx9b_names": [s["name"] for s in flat.sdpx9bs],
        "ram16_names": [r["name"] for r in flat.ram16s],
        "dsp_names": [d["name"] for d in flat.dsps],
    }, indent=2), encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--netlist", type=Path, required=True, help="Path to pinned stories260k.vg")
    ap.add_argument("--primitives", type=Path, default=None, help="Optional path to Gowin prim_sim.v to verify SHA-256")
    ap.add_argument("--out-dir", type=Path, required=True, help="Output directory (Stories260k/Generated)")
    args = ap.parse_args()

    raw_bytes = args.netlist.read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    if actual_sha != NETLIST_SHA256:
        raise ValueError(f"Netlist SHA-256 mismatch: expected {NETLIST_SHA256}, got {actual_sha}")

    if args.primitives is not None:
        v_sha = hashlib.sha256(args.primitives.read_bytes()).hexdigest()
        if v_sha != VENDOR_SHA256:
            raise ValueError(f"Gowin prim_sim.v SHA-256 mismatch: expected {VENDOR_SHA256}, got {v_sha}")

    src = raw_bytes.decode("latin-1")
    tokens = tokenize(src)
    mods = Parser(tokens).parse_all()
    print(f"Strictly parsed {len(mods)} modules ({len(tokens)} tokens) from verified stories260k.vg.")

    boundary_flat = flatten_module(mods, "stories260k_boundary", stop_modules={"stories260k_service"})
    print(f"Flattened stories260k_boundary: {boundary_flat.num_wires} wires, {len(boundary_flat.comb_cells)} comb, {len(boundary_flat.dffs)} DFFs.")

    service_flat = flatten_module(mods, "stories260k_service", root_prefix="chip/service")
    print(
        f"Flattened stories260k_service: {service_flat.num_wires} wires, "
        f"{len(service_flat.comb_cells)} comb, {len(service_flat.dffs)} DFFs, "
        f"{len(service_flat.ram16s)} RAM16, {len(service_flat.proms)} pROM, "
        f"{len(service_flat.sdpbs)} SDPB, {len(service_flat.sdpx9bs)} SDPX9B, "
        f"{len(service_flat.dsps)} DSP."
    )

    args.out_dir.mkdir(parents=True, exist_ok=True)
    emit_startup_netlist(args.out_dir / "StartupNetlist.lean", mods, boundary_flat)
    emit_rom_data(args.out_dir / "RomData.lean", service_flat)
    exp_rom_indices = {p["name"]: p["romIdx"] for p in service_flat.proms}
    emit_submodules(args.out_dir / "ServiceSubmodules.lean", mods, exp_rom_indices)
    emit_service_netlist(args.out_dir / "ServiceNetlist.lean", args.out_dir / "service_wiremap.json", service_flat)
    print(f"Generated Lean 4 netlist artifacts in {args.out_dir}")


if __name__ == "__main__":
    main()
