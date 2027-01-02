#!/usr/bin/env python3
"""Find every second copy and code in the die's source, keep them through synthesis, and count them in the final cells.

  python3 copies.py list WORK               translate the source, elaborate the die, write WORK/list.tsv, compare it with list.tsv
  python3 copies.py map WORK FLOW [UNIT..]  map the units. FLOW is `settings`, `none`, or `without`: each second net left out of the settings in turn
  python3 copies.py count WORK FLOW         count the copies in the final cells, and print area and longest path
  python3 copies.py measure WORK [UNIT..]   write WORK/list.tsv with the last two columns measured in the maps of all three flows; with UNIT, only for these
  python3 copies.py controls WORK           leave out entries or merge a pair: the count must notice each
  python3 copies.py equal WORK [MODULE..]   find equal and opposite registers in every module, listed or not

Needs Yosys 0.68, sv2v and Python 3.10. `map` also needs LIB, a folder with the five ASAP7 liberty files named below. README.md explains it.
"""
import collections, json, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIE = HERE.parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
import equal  # noqa: E402
from check_copies import WIRE, Netlist, indices, inputs, output  # noqa: E402

FILES = """qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv
lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv ergo_mlkem_keccak1600.sv ergo_mlkem_ntt.sv ergo_mlkem1024_seq.sv
ergo_lka2_eph.sv ergo_link_pqc.sv kv_entropy_source.sv kv_record_key.sv kv_aes256_pipe.sv awic_root_block_verifier.sv
awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv ergo_wkey_kdf.sv gated_lane/gather_lane.sv gather_rank.sv
ergo_controls.sv ergo_fault_counter.sv HardFloat_primitives.v HardFloat_rawFN.v fNToRecFN.v recFNToFN.v recFNToRecFN.v addRecFN.v
mulRecFN.v divSqrtRecFN_small.v HardFloat_specialize.v isSigNaNRecFN.v qwen_fp32_add_stage.sv qwen_fp32_mul_stage.sv qwen_exp_negative.sv
ergo_lane_mac.sv ergo_stream_lane.sv ergo_page_open.sv ergo_stream_lane_open.sv ergo_kv_digest.sv ergo_kv_ao_guard.sv ergo_attention.sv
ergo_kv_record.sv ergo_kv_path.sv moe_elem.sv moe_vec.sv moe_router.sv ergo_vec_blk.sv ergo_rope.sv ergo_qk_prep.sv ergo_head_reduce.sv
ergo_vec.sv link_bind_hash.sv link_share_bind.sv link_share_bind_ov.sv link_session_gen.sv ergo_gather_seq.sv ergo_page_audit.sv
ergo_layout_bind.sv ergo_die.sv ergo_die_dp.sv ergo_die_top.sv""".split()
TOP = "ergo_die_top"
# The full-depth die. The two commitments and the digests only have to be nonzero here: no copy depends on their value.
BUILD = {"LAYERS": "64", "SCHED_WORDS": "159", "KV_LO": "268435508", "KV_HI": "268601268", "LINK_EMULATION": "1", "LINK_POSITION": "0",
         "ROOT_PAGES": "141312", "MODEL": "256'h" + "5a17" * 16, "LAYOUT": "256'h" + "17a5" * 16}
LIBS = ["SEQ_RVT_TT_nldm_220123", "SIMPLE_RVT_TT_nldm_211120", "INVBUF_RVT_TT_nldm_220122", "AO_RVT_TT_nldm_211120", "OA_RVT_TT_nldm_211120"]


def stop(text):
    sys.exit("STOP " + text)


def run(cmd, log, cwd):
    with open(log, "w") as out:
        code = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, cwd=cwd).returncode
    return code


# ---------------------------------------------------------------- the source
def translate(work):
    paths = [next(p for p in (DIE / "rtl" / f, DIE / "copied/hardened" / f) if p.exists()) for f in FILES]
    used = {p.name for p in paths}
    spare = [p.name for d in ("rtl", "copied/hardened") for p in sorted((DIE / d).iterdir()) if p.suffix in (".sv", ".v") and p.name not in used]
    if spare != ["qwen_weight_page_open.sv"]:      # an older opener that the die doesn't use
        stop("source files that the die's list doesn't name: " + " ".join(spare))
    text = subprocess.run(["sv2v", "-DSYNTHESIS", f"-I{DIE/'rtl'}", f"-I{DIE/'copied/hardened'}", *map(str, paths)],
                          check=True, capture_output=True, text=True).stdout
    # The vector path is arithmetic that Yosys can't elaborate in reasonable time. Its ports and the units in it that hold copies stay.
    modules = dict(re.findall(r"^(?:\(\*.*?\*\)\s*)?module (\w+) (.*?^endmodule)$", text, re.S | re.M))
    marked = {m for m, t in modules.items() if re.search(r"\(\*[^)]*\bkeep", t) or re.search(r"\(\*[^)]*\bkeep[^)]*\*\)\s*module " + m + r"\b", text)}

    def below(m):
        found = {c for c in modules if c != m and re.search(r"^\s*(?:\(\*.*?\*\)\s*)?" + c + r"\s+(?:#\(|\w+\s*\()", modules[m], re.M)}
        return found.union(*(below(c) for c in found))
    old = modules["ergo_vec"]
    if "ergo_vec" in marked or below("ergo_vec") & marked != {"qwen_zeroize_sweep_checked"} or old.count("qwen_zeroize_sweep_checked #(") != 1:
        stop("ergo_vec holds other copies than its checked sweep")
    call = re.search(r"qwen_zeroize_sweep_checked #\((.*?)\n\t\) (\w+)\(", old, re.S)
    ports = old[:[m.end() for m in re.finditer(r"^\t(?:input|output) [^;]*;\n", old, re.M)][-1]]
    text = text.replace(old, f"{ports}\tqwen_zeroize_sweep_checked #({call[1]}) {call[2]}();\nendmodule")
    (work / "die.v").write_text(text)
    return text


def elaborate(work):
    for p in (DIE / "copied/hardened").glob("*.hex"):
        (work / p.name).write_bytes(p.read_bytes())
    for name, lines in ("sched.hex", int(BUILD["SCHED_WORDS"])), ("root-block-digests.hex", int(BUILD["ROOT_PAGES"]) // 1024):
        (work / name).write_text("".join(f"{i+1:064x}\n" if lines == 138 else f"{i+1:x}\n" for i in range(lines)))
    (work / "elab.ys").write_text(f"""read_verilog -sv -defer die.v
chparam {' '.join(f'-set {k} {v}' for k, v in BUILD.items())} {TOP}
hierarchy -top {TOP}
write_rtlil die.il
""")
    if run(["yosys", "-Qq", "-l", "elab.log", "elab.ys"], work / "elab.out", work):
        stop("elaboration failed, see " + str(work / "elab.out"))


# ---------------------------------------------------------------- the elaborated die
def parse(path):
    """The modules of an RTLIL file: attributes, wires, memories, cells, and the text of each."""
    mods, cur, pend, depth, cell = {}, None, {}, 0, None
    text = []
    for line in open(path):
        s = line.strip()
        text.append(line)
        if s.startswith("attribute "):
            k, _, v = s[10:].partition(" ")
            pend[k.lstrip("\\")] = v.strip('"')
        elif cur is None:
            if s.startswith("module "):
                cur, pend, depth = dict(attrs=pend, wires={}, mems={}, cells={}), {}, 0
                mods[s[7:]] = cur
            elif not s or s.startswith("#") or s.startswith("autoidx"):
                text = []
        else:
            w = s.split(" ", 1)[0]
            number = lambda key, default: int(m[1]) if (m := re.search(rf"\b{key} (-?\d+)", s)) else default
            if depth == 0 and w == "wire":
                cur["wires"][s.split(" ")[-1]] = dict(width=number("width", 1), attrs=pend, port="input" if " input " in s else "output" if " output " in s else "")
            elif depth == 0 and w == "memory":
                cur["mems"][s.split(" ")[-1]] = dict(width=number("width", 1), size=number("size", 0), attrs=pend)
            elif depth == 0 and w == "cell":
                _, kind, name = s.split(" ", 2)
                cur["cells"][name] = dict(type=kind, attrs=pend)
                depth = 1
            elif w == "process":
                depth = 1
            elif w == "switch":
                depth += 1
            elif s == "end":
                if depth:
                    depth -= 1
                else:
                    cur["text"], text, cur = "".join(text), [], None
            if w not in ("attribute",):
                pend = {}
    return mods


def base(name):
    return name.split("\\")[1] if name.startswith("$paramod\\") else name.rsplit("\\", 1)[-1]


def on(attrs, *keys):
    return any(attrs.get(k) not in (None, "0", "1'0") for k in keys)


def write_unit(path, mods, full):
    """The modules in `full`, and every other module that they use as a box with ports."""
    part = path.with_suffix(f".{os.getpid()}")           # several `map` commands may run side by side
    with open(part, "w") as f:
        for x in sorted({c["type"] for x in full for c in mods[x]["cells"].values() if c["type"] in mods} - set(full)):
            f.write(f"attribute \\blackbox 1\nmodule {x}\n")
            for i, (k, v) in enumerate((k, v) for k, v in mods[x]["wires"].items() if v["port"]):
                f.write(f"  wire width {v['width']} {v['port']} {i+1} {k}\n")
            f.write("end\n")
        for x in full:
            f.write(mods[x]["text"])
    part.rename(path)


# ---------------------------------------------------------------- names
ALONE = "no second copy in this module"
TIMING = {"off_p2", "wi_p1", "issued_p1", "reqs_p1", "nb_p2", "c_p2"}     # kept for a shorter path; the source says so at each
ARITHMETIC = re.compile(r"\w*(RecFN|rawFN|RawFN|RecF32|fp32|sha256|keccak|ntt|x25519)", re.I)      # no controls in them
CLEAR = re.compile(r"(_n|_qn|_bn|_b|_b_q|_b_n|_b_d|_f|_false|_dn|_ne|okb|live_rb)(\[\d+\])*$")
CODES = {"link_share_bind_ov": {"cc": "both copies of each commitment", "v_done": "flag that is checked together with v_tok", "v_tok": "code"},        # not marked in the source
         "ergo_page_open": {"release_count": "second count of the released words, checked against out_index"}}
ENDS = [("_a_d", "_b_d"), ("_a_q", "_b_q"), ("_a_q", "_b_n"), ("_a", "_b"), ("_a", "_bn"), ("_ok_a", "_ok_b"), ("_a_q", "_c_q"), ("_q", "_qn"), ("_q", "_b_q"), ("_q", "_n"),
        ("_t", "_f"), ("_true", "_false"), ("_a", "_n"), ("_eq", "_ne"), ("_1", "_2"), ("_up", "_dn"), ("", "_b"), ("", "_n"), ("", "_bn"), ("", "b"), ("", "_dn"), ("", "2")]


def partners(name, names):
    """The first copies that `name` can be the second copy of."""
    head, dot, last = name.rpartition(".")
    last, index = re.fullmatch(r"(\w+?)((?:\[\d+\])*)", last).groups() if re.fullmatch(r"\w+?(?:\[\d+\])*", last) else (last, "")
    tries = [last[:len(last) - len(b)] + a for a, b in ENDS if last.endswith(b) and len(last) > len(b)]
    # side a and side b in the middle of a name, and two counts that run against each other
    tries += [re.sub(r"^b_|_b_|^b(?=[a-z]+_n$)", lambda m: m[0].replace("b", "a"), last)]
    tries += {"elapsed": ["remaining"], "count_b": ["run_a"], "count_b_next": ["run_a_next"], "rel_q": ["rrem_q"], "tel_q": ["trem_q"], "el_q": ["rem_q"],
              "b_calc_n": ["a_calc"], "b_stored_n": ["a_stored"], "zp_q": ["rep_q"], "mac_plain": ["plain"], "rr_ccne": ["rr_cceq"], "rr_cb": ["rr_ca"],
              "live_eb": ["live_ea"], "live_sb_q": ["live_sa_q"], "s1b": ["s1a"], "s2b": ["s2a"], "row_mac_bad_b": ["row_mac_ok"],
              "row_fold_bad_b": ["row_fold_ok"], "row_check_n": ["row_check_ok"], "live_rb": ["live_ra"], "conf_match2": ["conf_match1"], **{f"lcn{i}": [f"lc{i}"] for i in range(4)}}.get(last, [])
    return [n for t in tries for n in [head + dot + t + index] if n != name and n in names]


# Second copies whose first copy has an unrelated name, found by reading the source.
# A name like `die.go_n` is a port of an instance. The source writes the expression there and gives it no name.
PAIRS = {"awic_root_block_verifier": {"digest_ok": "bad_digest", "read_half": "pub_index"}, "ergo_controls": {"fault_b_cone": "fault", "gates.linked_b": "lka_token_linked", "key_gate.erased_b": "key_gate.erased"},
         "ergo_die_dp": {"die.go_n": "die.go"}, "ergo_die_top": {"dp.go_n": "dp.go"},
         "ergo_kv_open": {"tag_stage2": "tag_stage1", "row_label2": "row_label_ok", "row_rel_n": "row_valid", "row_open": "row_valid",
                          "bad_tag": "tag_stage2", "rp_c": "rel_ptr"},
         "ergo_kv_path": {"w_same_b": "w_cmd_match", "w_glob_b": "job_glob"}, "ergo_kv_ks": {"valid_b": "valid_a", "tag_b": "tag_a"},
         "ergo_page_open": {"tag_match": "failed_q"}, "kv_entropy_source": {"chk": "entropy"}, "link_share_bind_ov": {"cc_ne_b": "rr_cceq", "rr_on": "rr_o"},
         "gather_lane": {"keyed": "key_tok_bad", "rx_write": "copy_tok_bad"},
         "qwen_peer_gcm_frame": {"tag_agree": "good"}}
# Here the first copy repeats the second one's check inside its own expression, and the second copy also stands behind it by another way, on purpose:
# `row_valid` decodes the state again, and it also hashes the row, which passes only if `row_open`. So the walk back from the first copy ends at the
# last gate of the second. What it still meets of the second copy's gates is a merged check.
REPEATED = {"ergo_kv_open": {"row_open"}}
# Two unmarked instances of one module whose data differ, and the registers in them that must agree: {module: (second, first, registers)}.
INSIDE = {"ergo_kv_ks": ("aes_b", "aes_a", r"v|tg\[\d+\]|ph|ph_n")}
TOGETHER = {"ergo_kv_path"}        # `map without` leaves out all second nets of this one at once, because one map takes long
# Copies whose other copy is in another module, so nothing here can compare the two.
ELSEWHERE = {"ergo_kv_attn_guard_state": {b: f"second copy of {a} in the module around it" for b, a in
                                          [("st_n", "st"), ("n_n", "n"), ("g_n", "G"), ("issued_n", "issued"), ("landed_n", "landed"), ("fin_cnt_n", "fin_cnt")]},
             "ergo_controls": {"adm_a": "first copy of adm_b in ergo_ctl_gates"}}
# Names that look like a second copy and aren't one. `list` stops at any other such name without a partner.
OTHER = {
    "active-low reset": {"ergo_die": ["rrst_n"], "ergo_die_dp": ["srst_n"], "ergo_controls": ["ent_rst_n", "lane_session_n"], "ergo_die_top": ["lane_session_n"]},
    "a count, a next value or a nonce": {"les_lane": ["h_n"], "ergo_mlkem1024_seq": ["sp_cbd_n"], "ergo_kv_path": ["xq_n"], "link_share_bind_ov": ["leaves_n", "lq_n", "tq_n"],
        "ergo_token_seq": ["await_n", "dv_b", "dv_n", "hx_n", "kv_n", "rl_n", "tk_n"], "lka_hmac": ["two_b"], "ergo_link_pqc": ["c_dn", "p_n", "q_n"]},
    "a second user, lane or engine with data of its own": {"ergo_entropy_share": ["clr_b"], "ergo_kv_ks": ["block_b", "parity_b", "out_b"],
        "ergo_gather_seq": ["rd_data_b", "rd_v_b", "vq_b"], "ergo_die_top": ["g_rd_data_b"]},
    "the output of a listed module or a part of one": {"ergo_kv_ks": ["ready_b"], "ergo_controls": ["run_f"], "ergo_kv_path": ["c_drop_b", "or_rel_n", "glob_b_d"], "ergo_attention": ["guard_n_n", "guard_st_n"],
        "ergo_kv_port_rail_n": ["valid_n"], "ergo_kv_row_fold_b": ["row_b"]},
    "a listed register, read or inverted": {"ergo_kv_open": ["rp_b"], "ergo_live_permit": ["btok_b", "bclk_b"], "ergo_kv_write_ok_next": ["ann_b"],
        "ergo_kv_write_pos_next": ["base_b", "cap_b"]}}


def other(module, name):
    return any(re.sub(r"(\[\d+\])+$", "", name) in x.get(base(module), []) for x in OTHER.values())


def copies_in(module, m):
    """{second copy: first copy} by name. A pair needs equal widths. With no mark on either side it also needs a clear ending."""
    names = {k.lstrip("\\"): v for k, v in m["wires"].items() if k[0] == "\\" and "autoblock" not in k and "$func$" not in k}
    marked = {n for n, v in names.items() if on(v["attrs"], "keep", "dont_touch")}
    out = {}
    for n, v in names.items():
        good = [q for q in partners(n, names) if names[q]["width"] == v["width"]]
        if n in marked:
            good = [q for q in good if q in marked or not names[q]["port"]]
        elif v["port"] == "input" or ARITHMETIC.match(base(module)) or other(module, n) or not CLEAR.search(n):
            good = [q for q in good if q in marked and v["port"] != "input" and CLEAR.search(n)]
        if good:
            out[n] = ([q for q in good if q in marked and n in marked] or good)[0]
    return out | PAIRS.get(base(module), {})


def undecided(mods):
    """Names that sound like a second copy, without a mark, without a partner and without a reason above."""
    for k, m in mods.items():
        pairs = copies_in(k, m)
        for n, v in m["wires"].items():
            n = n.lstrip("\\") if n[0] == "\\" and "autoblock" not in n and "$func$" not in n else ""
            if (CLEAR.search(n) and v["port"] != "input" and not on(v["attrs"], "keep", "dont_touch") and n not in pairs and n not in pairs.values()
                    and not ARITHMETIC.match(base(k)) and not other(k, n)):
                yield f"{base(k)}.{n}"


def units_of(work):
    """One unit for each different module that holds a marked item, how often the die has it, and the path of its first copy."""
    mods = parse(work / "die.il")
    top = next(n for n in mods if base(n) == TOP)
    order, seen = [], set()

    def down(n):
        if n not in seen:
            seen.add(n)
            for c in mods[n]["cells"].values():
                if c["type"] in mods:
                    down(c["type"])
            order.append(n)
    down(top)
    count, path = collections.Counter({top: 1}), {top: TOP}
    for n in reversed(order):
        for name, c in mods[n]["cells"].items():
            if c["type"] in mods:
                count[c["type"]] += count[n]
                path.setdefault(c["type"], path[n] + "/" + name.lstrip("\\"))
    hier = lambda n: on(mods[n]["attrs"], "keep_hierarchy")
    out = []
    (work / "units").mkdir(exist_ok=True)
    for n in order:
        m = mods[n]
        kept = {k.lstrip("\\"): c["type"] for k, c in m["cells"].items() if c["type"] in mods and (on(c["attrs"], "keep_hierarchy") or hier(c["type"]))}
        if not (hier(n) or kept or copies_in(n, m) or any(on(v["attrs"], "keep", "dont_touch") for d in ("wires", "mems") for v in m[d].values())):
            continue
        # the unit, its marked instances and what is marked in them; every other instance as a box with ports
        inside = {x: m["cells"]["\\" + x]["type"] for x in INSIDE.get(base(n), ())[:2]}
        full, todo = [n], [*kept.values(), *inside.values()]
        # an unmarked instance of the same kind as a marked one is its first copy
        twins = {k.lstrip("\\"): c["type"] for k, c in m["cells"].items() if c["type"] in kept.values()}
        while todo:
            x = todo.pop()
            if x not in full:
                full.append(x)
                todo += [c["type"] for c in mods[x]["cells"].values() if c["type"] in mods and hier(c["type"])]
        unit = f"u{len(out):02d}_{base(n)}"
        write_unit(work / "units" / (unit + ".il"), mods, full)
        out.append(dict(unit=unit, module=n, base=base(n), count=count[n], path=path[n], kept_module=hier(n), instances=kept | twins, inside=inside))
    return mods, out


# ---------------------------------------------------------------- the list
def listing(mods, units):
    rows = []
    for u in units:
        m = mods[u["module"]]
        names = {k.lstrip("\\"): v for k, v in m["wires"].items() if k[0] == "\\"}
        regs, clocked = set(), False       # what a process updates at a clock or reset edge; an `always_comb` only makes nets
        for word, name in re.findall(r"^\s*(sync \w+|update) ?\\?(\S*)", m["text"], re.M):
            if word == "update":
                regs |= {name} if clocked else set()
            else:
                clocked = word not in ("sync always", "sync init")
        marked = {n: v for n, v in names.items() if on(v["attrs"], "keep", "dont_touch")}
        mems = {k.lstrip("\\"): v for k, v in m["mems"].items() if on(v["attrs"], "keep", "dont_touch")}
        put = lambda *r: rows.append((u["unit"], u["path"], u["count"], *r))
        first = copies_in(u["module"], m)
        inner = {}
        if u["inside"]:
            b, a, which = INSIDE[u["base"]]
            k = mods[u["inside"][a]]
            inner = {f"{x}.{w[1:]}": v for x in (a, b) for w, v in k["wires"].items() if re.fullmatch(which, w[1:])}
            first |= {n: a + n[len(b):] for n in inner if n.startswith(b + ".")}
        names |= inner
        regs |= set(inner)
        marked |= {n: v for n, v in inner.items() if on(v["attrs"], "keep", "dont_touch")}
        u["pairs"], u["inner"] = first, list(inner)
        for n in dict.fromkeys([*marked, *first, *first.values(), *CODES.get(u["base"], {})]):
            v = names.get(n) or dict(width=1, attrs={})
            seconds = " and ".join(x for x, y in first.items() if y == n)
            what = ", ".join([f"second copy of {y}" for x, y in first.items() if x == n] + [f"first copy of {seconds}"] * bool(seconds))
            if not what:
                what = "kept for timing, not a copy" if n.rpartition(".")[2] in TIMING else CODES.get(u["base"], {}).get(n) or (
                    ELSEWHERE[u["base"]][n] if n in ELSEWHERE.get(u["base"], {}) else
                    "code" if v["attrs"].get("fsm_encoding") == "none" else ALONE)
            put("port" if n not in names else "register" if n in regs else "net", n, v["width"], "marked" if n in marked else "NOT MARKED", what)
        for n, v in mems.items():
            put("array", n, v["width"] * v["size"], "marked", "code")
        for n, k in u["instances"].items():
            put("instance", n, 1, "marked" if on(m["cells"]["\\" + n]["attrs"], "keep_hierarchy") or on(mods[k]["attrs"], "keep_hierarchy") else "NOT MARKED", base(k))
    return rows


# ---------------------------------------------------------------- mapping
STATE = re.compile(r"\$(\w*dff\w*|\w*latch\w*|sr|ff|mem\w*|assert|scopeinfo)")


def prepared(work, u):
    """The unit after Yosys's `proc`, which every later step starts from. It takes long where a GCM product is unrolled, so it's done once."""
    path = work / "units" / (u["unit"] + ".proc.il")
    if not path.exists():
        part = path.with_suffix(".part")
        path.with_suffix(".ys").write_text(f"read_rtlil {path.parent / u['unit']}.il\nhierarchy -top {u['module']}\nproc\nwrite_rtlil {part}\n")
        if run(["yosys", "-Qq", path.with_suffix(".ys").name], path.with_suffix(".out"), path.parent):
            stop("could not prepare " + u["unit"])
        part.rename(path)
    return path


def at_port(m, name):
    """The bits at a port of an instance, `instance.port`."""
    cell, _, port = name.rpartition(".")
    return m["cells"][cell]["connections"][port]


def own_gates(work, u, nets):
    """For each net the cells of its own expression: back from the net to the next names of the source, registers and ports."""
    if not nets:
        return {}
    path = work / "units" / (u["unit"] + ".nets.json")
    if not path.exists():
        part = path.with_suffix(f".{os.getpid()}")
        path.with_suffix(".ys").write_text(f"read_rtlil {prepared(work, u)}\nhierarchy -top {u['module']}\ncd {u['module']}\nselect *\nwrite_json -selected {part}\n")
        if run(["yosys", "-Qq", path.with_suffix(".ys").name], path.with_suffix(".out"), path.parent):
            stop("could not read the nets of " + u["unit"])
        part.rename(path)
    m = json.load(open(path))["modules"][u["module"].lstrip("\\")]
    named = {b for v in m["netnames"].values() if not v["hide_name"] for b in v["bits"]}
    driver = {b: n for n, c in m["cells"].items() if c["type"][0] == "$" and not c["type"].startswith("$paramod") and not STATE.fullmatch(c["type"])
              for p, bits in c["connections"].items() if c["port_directions"][p] == "output" for b in bits}
    out, used = {}, set()
    for net in nets:
        cells, todo = [], [driver.get(b) for b in (m["netnames"][net]["bits"] if net in m["netnames"] else at_port(m, net))]
        while todo:
            n = todo.pop()
            if n is None or n in used:
                continue
            used.add(n)
            cells.append(n)
            c = m["cells"][n]
            todo += [driver.get(b) for p, bits in c["connections"].items() if c["port_directions"][p] == "input" for b in bits if b not in named]
        if cells:
            out[net] = cells
    return out


def script(work, u, flow, leave_out=()):
    lib = Path(os.environ["LIB"]).resolve()
    seq, *comb = [lib / f"asap7sc7p5t_{x}.lib" for x in LIBS]
    ports = {r[1] for r in u["rows"] if r[0] == "port"}
    strip = mark = nets = bits = flat = look = split = drop = ""
    arrays = "\n".join(f"memory_map c:{n}" for n in u["arrays"])                    # the listed arrays become flip-flops in both flows
    words = "\n".join(f"setattr -set keep 1 w:{n}?[0123456789]*" for n in u["arrays"])
    if flow == "none":       # every mark of the source is taken off and the marked instances are dissolved
        strip = ("setattr -unset keep -unset dont_touch -unset fsm_encoding -unset keep_hierarchy */w:* */c:* */m:*\n"
                 "setattr -mod -unset keep_hierarchy -unset dont_touch *")
        flat = "flatten"
        # By now equal registers and gates are one. This only keeps the listed names, so that count can say what each became.
        look = "\n".join([words, *(f"setattr -set keep 1 w:{n}" for n in u["names"])])
    else:
        mark = f"script {HERE}/keep_registers.ys"
        if u["inner"]:       # the two instances become one module, so that only the marks keep them apart
            mark += "\nflatten\n" + "\n".join(f"setattr -set keep 1 w:{n}" for n in u["inner"])
        bits = f"""{words}
simplemap t:$dff t:$dffe t:$sdff t:$sdffe t:$sdffce t:$adff t:$adffe t:$aldff t:$aldffe t:$dffsr t:$dffsre
setattr -set keep 1 t:$_*DFF*"""
        nets = "\n".join(f"setattr -set keep 1 w:{n}" for n in u["unmarked"])
        own = own_gates(work, u, [n for n in u["second_nets"] if n not in leave_out])     # a module for each second net's gates
        memories = re.search(r"^  memory ", prepared(work, u).read_text(), re.M)       # submod refuses a module with these in it
        split = "\n".join(["memory_collect" if own and memories else "", f"cd {u['module']}", *(f"select -set own {' '.join('c:' + c for c in cells)}\nsubmod -name own_gates_{i} @own"
                           for i, cells in enumerate(own.values())), "cd ..", "setattr -mod -set keep_hierarchy 1 own_gates_*" if own else ""])
        drop = "\n".join(f"setattr -unset keep w:{n}\nsetattr -unset keep w:{n} %ci1 t:$_*DFF* %i" for n in leave_out if n not in ports)     # only for the controls
        look = "\n".join(f"setattr -set keep 1 w:{n}" for n in leave_out if n not in ports)
    libs = " ".join(f"-liberty {x}" for x in comb)
    return f"""read_rtlil {prepared(work, u)}
hierarchy -top {u['module']}
{strip}
{nets}
{split}
design -save merged_copies
setattr -mod -unset keep_hierarchy *
setattr -unset keep_hierarchy t:*
flatten
write_json copies_source.json
design -load merged_copies
{flat}
{mark}
{drop}
script {HERE}/coarse_safe.ys
opt -fast -full
{arrays}
{bits}
{drop}
opt -undriven -fine
techmap -map {HERE}/shiftx.v
techmap
opt -fast
opt_clean
script {HERE}/save_registers.ys
{look}
dfflibmap -liberty {seq}
abc -script +strash;&get,-n;&dch,-f;&nf,{{D}};&put;buffer;upsize,{{D}};dnsize,{{D}};stime,-p {libs} -D 1000
opt_clean -purge
script {HERE}/save_mapped.ys
write_json kept.json
setattr -mod -unset keep_hierarchy *
setattr -unset keep_hierarchy t:*
flatten -noscopeinfo
opt_clean -purge
write_json flat.json
tee -o stat.txt stat -liberty {seq} {libs}
"""


def map_unit(work, u, flow, name=None, leave_out=()):
    d = work / (name or flow) / u["unit"]
    d.mkdir(parents=True)
    (d / "map.ys").write_text(script(work, u, flow, leave_out))
    if run(["yosys", "-Qq", "-l", "map.log", "map.ys"], d / "map.out", d):
        return d, "STOP yosys failed: " + " ".join(x for x in open(d / "map.out", errors="replace").read().splitlines() if "ERROR" in x)[:300]
    if re.search(r"Executing (PEEPOPT|ALUMACC) pass", open(d / "map.log", errors="replace").read()):
        return d, "STOP one of the two excluded passes ran"
    if re.search(r"Warning: Selection .* did not match|as it contains (memories|processes)", open(d / "map.log", errors="replace").read()):
        return d, "STOP one of the settings found nothing to act on, see map.log"
    return d, "ok"


# ---------------------------------------------------------------- counting
def find(net, name, array=0):
    """Bits of a listed item in a flat netlist: {(name, index): bit}. An array may have become one wire for each word."""
    if name in net.names:
        return {(name, i): b for i, b in net.names[name].items()}
    words = {n: v for n, v in net.names.items() if n.startswith(name + "[") and re.fullmatch(r"(?:\[\d+\])+", n[len(name):])}
    if array:          # Yosys may make more words than the array has
        words = {n: v for n, v in words.items() if int(n[len(name) + 1:-1]) < array // len(v)}
    return {(n, i): b for n, v in words.items() for i, b in v.items()}


def count_unit(d, rows, pairs, limits, through=(), own=()):
    """Every listed register bit must have a final flip-flop of its own, every listed net bit a final driver of its own.

    Behind the two copies of a pair, back to the registers, no more gates may be shared than in the reviewed map. `limits` has these numbers from list.tsv.
    For a pair in `through`, see REPEATED. Each net in `own` must come out of a module of its own, which no other logic can share."""
    bad, notes, total, hurt, behind, starts = [], [], collections.Counter(), set(), {}, {}
    early, late = Netlist(d / "copies_registers.json"), Netlist(d / "copies_mapped.json")
    source = json.load(open(d / "copies_source.json"))["modules"]
    top = next(m for m in source.values() if int(m.get("attributes", {}).get("top", 0)))
    origin = {n: indices(v) for n, v in top["netnames"].items()}
    inverse = {y: a for c in top["cells"].values() if c["type"] in ("$not", "$logic_not", "$pos") and len(c["connections"]["A"]) in (1, len(c["connections"]["Y"]))
               for a, y in zip(c["connections"]["A"], c["connections"]["Y"])}

    def first_wire(key):
        bit = origin.get(key[0], {}).get(key[1])
        while bit in inverse:
            bit = inverse[bit]
        return bit

    def last(bit):
        """What makes a bit: a flip-flop, or a gate, or one output of a box."""
        sort, cell = late.source(bit)
        if sort == "logic" and "_ASAP7" not in late.cells[cell]["type"]:
            while late.driver[bit][0] != cell:
                bit = next(iter(inputs(late.cells[late.driver[bit][0]])))
            return sort, (cell, bit)
        return sort, cell
    cells = json.load(open(d / "kept.json"))["modules"]
    kept = next(m for m in cells.values() if int(m.get("attributes", {}).get("top", 0)))
    owner, driver, holds = {}, {}, {}

    def cone(bits, end=()):
        """The gates behind some bits, back to registers, ports and boxes and to the gates in `end`, without buffers and inverters."""
        found, todo = set(), list(bits)
        while todo:
            b = todo.pop()
            if isinstance(b, str) or b in late.flops or b in late.ports or b not in late.driver:
                continue
            n = late.driver[b][0]
            if n not in found and n not in end and "_ASAP7" in late.cells[n]["type"]:
                found.add(n)
                todo += inputs(late.cells[n])
        return {n for n in found if not WIRE.fullmatch(late.cells[n]["type"])}
    for kind, name, width, mark, what in rows:
        if kind == "instance":
            c = kept["cells"].get(name)
            gates = len(cells.get(c["type"], {}).get("cells", {})) if c else 0
            if gates:
                total["instances"] += 1
            else:
                bad.append(f"instance {name} is gone")
                hurt.add(name)
            continue
        if kind == "port":      # no name, so only the gates behind it can be compared
            starts[name] = at_port({"cells": late.cells}, name)
            total["ports"] += 1
            continue
        a, b = (find(net, name, width if kind == "array" else 0) for net in (early, late))
        if len(b) != width or (kind != "net" and a.keys() != b.keys()):
            bad.append(f"{kind} {name}: {len(b)} of {width} bits found in the final cells")
            hurt.add(name)
            continue
        wanted = name in pairs or name in pairs.values()
        if wanted:          # a register's gates are those at its inputs
            starts[name] = [x for bit in b.values() for x in (inputs(late.cells[late.source(bit)[1]], skip_clock=True)
                                                               if kind != "net" and late.source(bit)[0] == "flop" else [bit])]
        for key, bit in sorted(b.items()):
            sort, cell = last(bit)
            label = f"{key[0]}[{key[1]}]"
            if sort == "constant":
                total[f"{kind} bits that are always {cell}"] += 1
                continue
            if kind != "net":
                if sort == "logic" and isinstance(cell, tuple) and "1" in late.cells[cell[0]].get("parameters", {}).get("RD_CLK_ENABLE", ""):
                    sort = "flop"       # Yosys made the register the output register of a memory block
                    total["register bits in the output register of a memory"] += 1
                elif early.source(a[key]) != (sort, cell):
                    sort = "changed"
                if sort != "flop":
                    bad.append(f"{label}: {sort}, not a flip-flop of its own")
                    hurt.add(name)
                elif cell in owner:
                    bad.append(f"{label} MERGED with {owner[cell]}")
                    hurt.add(name)
                else:
                    owner[cell] = label
                    holds[key] = late.source(late.cells[cell]["connections"]["D"][0]) if isinstance(cell, str) else cell
                    total["register bits"] += 1
            else:
                first = first_wire(key)
                other = driver.setdefault((sort, cell), (label, first, key[0], what.split()[0]))
                if other[0] == label:
                    total["net bits"] += 1
                elif other[2] == key[0]:
                    total["net bits that share a gate with another bit of the same net"] += 1
                elif other[3] == what.split()[0] in ("first", "second"):
                    total["net bits that share a gate with another net of the same side"] += 1
                elif other[1] == first and first is not None:
                    notes.append(f"{label} and {other[0]} are one signal in the source")
                    total["net bits that are one signal in the source"] += 1
                else:
                    bad.append(f"net {label} SHARES its last gate with {other[0]}")
                    hurt.add(name)
    for kind, name, width, mark, what in rows:       # not a fault of the synthesis: in the source both copies have one input
        if kind != "net" and name in pairs:
            first = pairs[name]
            for n, i in list(holds):
                if (n == name or n.startswith(name + "[")) and holds[n, i][0] == "logic" and holds[n, i] == holds.get((n.replace(name, first, 1), i)):
                    total["pairs of register bits behind one gate"] += 1
                    notes.append(f"{n}[{i}] and its first copy get their input from one gate")
    for second, first in pairs.items():
        if second in starts and first in starts:
            mine, other = cone(starts[second]), cone(starts[first], {late.source(b)[1] for b in starts[second]} if second in through else ())
            behind[second] = len(mine & other), len(mine)
            shared, every = limits.get(second, (-1, 0))
            if len(mine & other) > shared:
                bad.append(f"{second} SHARES {len(mine & other)} of its {len(mine)} gates with {first}, in the list " + (f"{shared} of {every}" if every or not shared else "no number"))
            total["pairs with gates compared back to the registers"] += 1
    # each module that the settings made for one net's gates must still be there
    made = set(re.findall(r"^submod -name (own_gates_\d+)", (d / "map.ys").read_text(), re.M)) if (d / "map.ys").exists() else set()
    left = {c["type"].lstrip("\\") for c in kept["cells"].values() if cells.get(c["type"], {}).get("cells")}
    total["modules made for one net"] += len(made & left)
    bad += [f"{x}, the gates of one net, is gone" for x in sorted(made - left)]
    maker = {b: c["type"].lstrip("\\") for c in kept["cells"].values() for p, bits in c["connections"].items() if output(c, p) for b in bits}
    for name in own:
        ends = kept["netnames"][name]["bits"] if name in kept["netnames"] else at_port(kept, name) if "." in name else []
        if any(isinstance(b, int) and maker.get(b) not in made & left for b in ends):
            bad.append(f"{name} doesn't come out of a module of its own")
    return bad, notes, total, hurt, behind


# ---------------------------------------------------------------- area and longest path
def cost(d):
    """Area in um2, flip-flops and longest path in ps, after abc has buffered and sized the finished gates of the whole unit.

    That step changes no logic. Without it a net between two separately mapped modules has no buffer, and neither has a flip-flop's output.
    A value that Yosys or ABC didn't print is an error, never zero."""
    lib = Path(os.environ["LIB"]).resolve()
    clocked = re.findall(r"used for sequential elements: +([\d.]+)", open(d / "stat.txt").read())
    mods = json.load(open(d / "flat.json"))["modules"]
    m = next(m for m in mods.values() if int(m.get("attributes", {}).get("top", 0)))
    gate = lambda c: "_ASAP7" in c["type"] and "DFF" not in c["type"]
    pin = lambda b: f"n{b}" if isinstance(b, int) else "one" if b == "1" else "zero"
    outs = {"Y", "CON", "SN", "H", "L"}
    lines, made, read = [], set(), set()
    for c in m["cells"].values():
        con = {p: pin(b[0]) for p, b in c["connections"].items() if b} if gate(c) else {}
        if gate(c):
            lines.append(f".gate {c['type']} " + " ".join(f"{p}={n}" for p, n in con.items()))
            made |= {n for p, n in con.items() if p in outs}
            read |= {n for p, n in con.items() if p not in outs}
        elif "DFF" in c["type"]:
            read.add(pin(c["connections"]["D"][0]))
    ends = {pin(b) for p in m["ports"].values() if p["direction"] == "output" for b in p["bits"]} | {pin(c["connections"]["D"][0]) for c in m["cells"].values() if "DFF" in c["type"]}
    (d / "gates.blif").write_text(".model unit\n.inputs " + " ".join(sorted((read | ends) - made)) + "\n.outputs " + " ".join(sorted(ends - {"one", "zero"})) +
                                  "\n" + "\n".join(lines) + "\n.end\n")
    libs = "; ".join(f"read_lib {'-m ' if i else ''}-w {lib}/asap7sc7p5t_{x}.lib" for i, x in enumerate(LIBS[1:]))
    out = subprocess.run(["yosys-abc", "-c", f"{libs}; read_blif gates.blif; topo; buffer -c; upsize -D 1000; dnsize -D 1000; print_stats; stime"], cwd=d, capture_output=True, text=True).stdout
    gates, delay = re.search(r"area = *([\d.]+)", out), re.search(r"Delay = +([\d.]+) ps", out)
    flops = sum("DFF" in c["type"] for c in m["cells"].values())
    missing = [f"no {what}" for what, found in (("area of the flip-flops", clocked or not flops), ("area of the gates", gates), ("longest path", delay)) if not found]
    if missing:
        raise ValueError(", ".join(missing))
    return round(float(clocked[-1] if clocked else 0) + float(gates[1]), 2), flops, float(delay[1])


# ---------------------------------------------------------------- equal and opposite registers, listed or not
def equal_in(work, mods, module, number, codes):
    """Lines for one module: groups of registers with different names that stay equal or opposite, see equal.py."""
    d = work / "equal" / f"m{number:03d}"
    d.mkdir(parents=True)
    write_unit(d / "unit.il", mods, [module])
    (d / "equal.ys").write_text(f"read_rtlil unit.il\nhierarchy -top {module}\n{equal.PREPARE.replace('SHIFTX', str(HERE / 'shiftx.v'))}write_json equal.json\n")
    if run(["yosys", "-Qq", "equal.ys"], d / "equal.out", d):
        stop("yosys failed in " + module)
    groups, registers, boxes, settled = equal.equal_registers(d / "equal.json", codes)
    lines = collections.Counter(tuple(sorted({re.sub(r"\[\d+\]$", "", n) for n in g if "$func$" not in n})) for g in groups)
    return [(len(names), bits, names) for names, bits in sorted(lines.items()) if len(names) > 1], registers, boxes, settled


# ---------------------------------------------------------------- commands
def load(work):
    """The units and the list, with what the settings need from the list."""
    mods, units = units_of(work)
    known = measured()
    rows = listing(mods, units)
    for u in units:
        mine = [r[3:] for r in rows if r[0] == u["unit"]]
        u["rows"] = mine
        u["names"] = [r[1] for r in mine if r[0] in ("register", "net")]
        u["unmarked"] = [r[1] for r in mine if r[3] == "NOT MARKED" and r[0] not in ("instance", "port") and r[1] not in u["inner"]]
        u["arrays"] = [r[1] for r in mine if r[0] == "array"]
        u["limits"] = {r[1]: tuple(map(int, known[u["unit"], r[1]][0].split(" of "))) for r in mine if known.get((u["unit"], r[1]), [""])[0]}
        u["through"] = REPEATED.get(u["base"], ())
        u["second_nets"] = [r[1] for r in mine if r[0] in ("net", "port") and (r[1] in u["pairs"] or r[4] == ALONE or r[1] in ELSEWHERE.get(u["base"], {}))]
    return mods, units, rows


def measured():
    """The last two columns of list.tsv, {(unit, name): [gates shared, what happens without the settings]}. `measure` writes them."""
    lines = (HERE / "list.tsv").read_text().splitlines()[1:]
    return {(x[0], x[4]): (x[8:] + ["", ""])[:2] for x in (y.split("\t") for y in lines)}


def table(rows, known):
    return ("unit\tplace of the first one in the die\thow often\tkind\tname\tbits\tmark in the source\twhat it is\tgates shared with the first copy\twithout the settings\n" +
            "".join("\t".join([*map(str, r), *known.get((r[0], r[4]), ["", ""])]) + "\n" for r in rows))


def second_nets(u):
    """The nets whose own module has a first copy to be compared with."""
    return [n for n in u["second_nets"] if n in u["pairs"]]


def measure(work, units, rows, only):
    """Fill the last two columns from the maps `settings`, `none` and `without`."""
    known = measured()
    for u in units:
        if only and u["unit"] not in only:
            continue
        result = {flow: count_unit(work / flow / u["unit"], u["rows"], u["pairs"], {}, u["through"])[3:] for flow in ("settings", "none")}
        keep, (hurt, off) = result["settings"][1], result["none"]
        single = {}
        for d in sorted((work / "without").glob(u["unit"] + ".*/" + u["unit"])):
            left = json.load(open(d / "left_out.json"))
            h, b = count_unit(d, u["rows"], u["pairs"], {}, u["through"])[3:]
            single |= {n: (n in h, b.get(n)) for n in left}
        for kind, name, width, mark, what in u["rows"]:
            shared, text = "", ""
            if name in u["pairs"]:
                shared = "%d of %d" % keep[name]
            own = lambda x: x[1] - x[0]
            if kind == "instance":
                text = "dissolved"
            elif name in single:
                merges, now = single[name]
                text = "merges" if merges else "shares %d of %d" % now if now[0] > keep[name][0] else "stays apart"
            elif name in u["pairs"] or kind in ("register", "array"):
                now = off.get(name)
                text = "merges" if name in hurt else "its gates merge" if now and now[0] > keep[name][0] and own(now) < own(keep[name]) else "stays apart"
            known[u["unit"], name] = [shared, text]
    (work / "list.tsv").write_text(table(rows, known))


def count(work, units, flow, show=6):
    wrong, sums, areas = 0, collections.Counter(), 0
    inside = {k for u in units for k in [*u["instances"].values(), *u["inside"].values()]}         # measured with the unit that they stand in
    for u in units:
        d = work / flow / u["unit"]
        bad, notes, total, _, _ = count_unit(d, u["rows"], u["pairs"], u["limits"], u["through"], () if flow == "none" else own_gates(work, u, u["second_nets"]))
        try:
            area, flops, path = cost(d)
        except ValueError as error:
            stop(f"{u['unit']}: {error}")
        sums.update(total)
        areas += area * u["count"] * (u["module"] not in inside)
        wrong += bool(bad)
        print(f"{'STOP' if bad else 'ok  '} {u['unit']} x{u['count']}: {total['register bits']} register bits, {total['net bits']} net bits, {total['instances']} instances; "
              f"{area:.2f} um2, {flops} flip-flops, {path} ps")
        for b in bad[:show]:
            print("      " + b)
        if len(bad) > show:
            print(f"      and {len(bad) - show} more")
        for n, k in collections.Counter(re.sub(r"\[\d+\](?= and | is |$)", "", n) for n in notes).items():
            print(f"      note: {n}" + (f" ({k} bits)" if k > 1 else ""))
    print("In one of each unit: " + ", ".join(f"{v} {k}" for k, v in sorted(sums.items())))
    print(f"Area of the mapped units, each as often as the die has it: {areas / 1e6:.3f} mm2")
    print(f"{len(units) - wrong} of {len(units)} units keep every copy")
    return wrong


def controls(work, units):
    """Each of these must be noticed, and nothing else may be reported. There is one exception. Without a module of its own, a net's gates are optimized together
    with the rest of the unit, so the numbers of other pairs may change too, and may rise."""
    u = {x["base"]: x for x in units}       # the last unit of each module
    failed = 0

    def expect(text, got, want, others=False):
        nonlocal failed
        plain = [re.sub(r"SHARES \d+ of its \d+ gates with (\w+), in the list.*", r"SHARES more gates with \1", x) for x in got]
        rest = [x for x in plain if x not in want]
        good = all(x in plain for x in want) and (not rest or others and all("SHARES more gates" in x for x in rest))
        failed += not good
        print(("ok   " if good else "STOP ") + text + ": " + ("; ".join(got) or "nothing reported"), flush=True)
    check = lambda d, x: count_unit(d, x["rows"], x["pairs"], x["limits"], x["through"], own_gates(work, x, x["second_nets"]))[0]
    source, sweep = u["kv_entropy_source"], u["qwen_zeroize_sweep_checked"]
    for k, (x, name, want) in enumerate([
            (source, "valid_token", [f"valid_token[{i}] MERGED with valid_token[0]" for i in (2, 5, 7)]),
            (sweep, "wiping_b", ["wiping_b[0] MERGED with wiping_a[0]"]),
            (source, "take_b", ["net take_b[0] SHARES its last gate with take_a[0]", "take_b SHARES more gates with take_a"]),
            (u["ergo_lka2_eph"], "conf_match2", ["conf_match2 SHARES more gates with conf_match1"]),
            (u["link_share_bind_ov"], "cc_ne_b", ["cc_ne_b SHARES more gates with rr_cceq"]),
            (u["ergo_page_open"], "tag_match", ["tag_match SHARES more gates with failed_q"]),
            (u["ergo_kv_open"], "row_open", ["row_open SHARES more gates with row_valid"]),
            (u["link_share_bind_ov"], "root_okb", []),
            (u["ergo_die_dp"], "die.go_n", [])]):
        d, state = map_unit(work, x, "settings", f"left_out_{k}", [name])
        alone = name in x["second_nets"]
        expect(f"{x['base']}, {name} left out of the settings", check(d, x) if state == "ok" else [state],
               want + [f"{name} doesn't come out of a module of its own"] * alone, alone)
    # one pair merged by hand in the finished cells, and one name removed
    for k, text in enumerate(("merged by hand", "without its name")):
        d, old = work / f"by_hand_{k}", work / "settings" / sweep["unit"]
        d.mkdir()
        (d / "map.ys").write_text((old / "map.ys").read_text())
        for f in "copies_source.json", "kept.json", "copies_registers.json", "copies_mapped.json":
            j = json.load(open(old / f))
            if f.startswith("copies_") and f != "copies_source.json":
                m = next(m for m in j["modules"].values() if "wiping_b" in m["netnames"])
                if k:
                    del m["netnames"]["wiping_b"]
                else:
                    a, b = Netlist(old / f), m["netnames"]["wiping_b"]["bits"][0]
                    del m["cells"][a.source(b)[1]]
                    m["netnames"]["wiping_b"]["bits"] = m["netnames"]["wiping_a"]["bits"]
            json.dump(j, open(d / f, "w"))
        expect(f"{sweep['base']}, wiping_b {text}", check(d, sweep),
               ["register wiping_b: 0 of 1 bits found in the final cells"] if k else ["wiping_b[0] MERGED with wiping_a[0]"])
    # the measurement must refuse a missing value
    for k, (f, old_text, new_text, text, want) in enumerate((
            ("flat.json", r'"type": "(?!\w*DFF)\w+_ASAP7', '"type": "UNKNOWN_ASAP7', "a gate that the library doesn't have", "no area of the gates, no longest path"),
            ("stat.txt", r".*used for sequential elements.*\n", "", "no flip-flop area in Yosys's report", "no area of the flip-flops"))):
        d, old = work / f"unmeasured_{k}", work / "settings" / sweep["unit"]
        d.mkdir()
        for g in "flat.json", "stat.txt":
            (d / g).write_text((old / g).read_text())
        changed, n = re.subn(old_text, new_text, (d / f).read_text(), count=1)
        (d / f).write_text(changed)
        try:
            got = [f"area and path {cost(d)}"]
        except ValueError as error:
            got = [str(error)]
        expect(f"{sweep['base']}, {text}", got if n else ["nothing was changed"], [want])
    return failed


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in ("list", "map", "count", "measure", "controls", "equal"):
        sys.exit(__doc__)
    command, work, rest = sys.argv[1], Path(sys.argv[2]).resolve(), sys.argv[3:]
    if command == "list":
        work.mkdir(parents=True)
        translate(work)
        elaborate(work)
    mods, units, rows = load(work)
    if command == "list":
        (work / "list.tsv").write_text(table(rows, measured()))
        print(f"{len(rows)} items in {len(units)} units")
        if (HERE / "list.tsv").read_text() != table(rows, measured()):
            stop("this isn't the recorded list.tsv: the source has gained, lost or renamed a copy")
        print("the same as list.tsv")
        if names := sorted(set(undecided(mods))):
            stop("these names sound like second copies, and nobody has decided what they are: " + " ".join(names))
    elif command == "map" and rest[0] == "without":
        for u in units:
            nets = second_nets(u)
            groups = [nets] if u["base"] in TOGETHER else [[n] for n in nets]
            for i, g in enumerate(x for x in groups if x):
                if not rest[1:] or u["unit"] in rest[1:] or f"{u['unit']}.{i}" in rest[1:]:
                    d, state = map_unit(work, u, "settings", f"without/{u['unit']}.{i}", g)
                    (d / "left_out.json").write_text(json.dumps(g))
                    print(f"{u['unit']}.{i}", *g, state, flush=True)
                    if state != "ok":
                        sys.exit(1)
    elif command == "map":
        for u in units:
            if not rest[1:] or u["unit"] in rest[1:]:
                state = map_unit(work, u, rest[0])[1]
                print(u["unit"], state, flush=True)
                if state != "ok":
                    sys.exit(1)
    elif command == "measure":
        measure(work, units, rows, rest)
    elif command == "count":
        sys.exit(bool(count(work, units, rest[0])))
    elif command == "controls":
        sys.exit(bool(controls(work, units)))
    else:
        listed, codes = collections.defaultdict(set), collections.defaultdict(set)
        for u in units:
            listed[u["module"]].update(r[1] for r in u["rows"])
            codes[u["module"]].update(r[1] for r in u["rows"] if r[4] in (ALONE, "code"))
        for i, n in enumerate(sorted(mods)):
            if ARITHMETIC.match(base(n)) or rest and base(n) not in rest:
                continue
            lines, registers, boxes, settled = equal_in(work, mods, n, i, codes[n])
            if registers:
                print(f"{base(n)}: {registers} flip-flops, {boxes} boxes, {'settled' if settled else 'not settled'}", flush=True)
            for _, bits, names in lines:
                plain = {x.lstrip("~") for x in names}
                print(f"  {'listed' if plain <= listed[n] else 'NOT LISTED'} x{bits}:", *names, flush=True)


if __name__ == "__main__":
    main()
