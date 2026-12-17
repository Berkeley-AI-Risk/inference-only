"""Reconstruct the 72 G50 parser inputs from the released four-bank sources."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DEMO = HERE.parents[2] / "demos/simplestories-v2-5m"
RELEASE = DEMO / "prebuilt/kv-protected-reset-guarded/RELEASE.json"
RELEASE_SHA256 = "148eb1a9d3c488cdf9c683ccbccd4c9a6665cd00f64c5710653f2dce9698ddd8"
PINS = HERE.parent / "books/g50-input-pins.lisp"
PINS_SHA256 = "1218524926a102d4606c8aa8b6b205cdbf45b5ccbafd52430d81feae13805a2e"
UART = {"fixed_uart_rx.sv", "fixed_uart_tx.sv", "token_only_model0_uart_bridge.sv",
        "board1_fixed_command_adapter.sv", "uart_core.sv"}


def checked(data, expected, name):
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {name}")
    return data


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected exactly one occurrence of {old!r}")
    return text.replace(old, new)


def inline_response(text):
    """Inline this bridge's two-argument task at each call site."""
    start = text.index("    task automatic prepare_response(")
    end = text.index("    endtask\n", start) + len("    endtask\n")
    task = text[start:end]
    body = task[task.index("        begin\n"):task.index("    endtask")]
    lines = [line[8:] for line in body.splitlines() if not line.lstrip().startswith("//")]

    def expand(match):
        indent, kind, token = match.groups()
        block = "\n".join(indent + line for line in lines)
        block = replace_once(block, "<= kind;", f"<= {kind};")
        return replace_once(block, "<= token;", f"<= {token};")

    # The first argument can contain a concatenation with an internal comma.
    call = r"^( +)prepare_response\(([^;\n]+),\s*(12'b0|out_token_i)\);"
    result, count = re.subn(call, expand, text[:start] + text[end:], flags=re.M)
    if count != 8:
        raise ValueError("Expected eight prepare_response calls")
    return result


def explicit_sha_arguments(text):
    """Move function calls on SHA adder ports into named 32-bit wires."""
    count = 0

    def rewrite(instance):
        declarations = []

        def wire(call):
            nonlocal count
            name = f"g42_explicit_sha_argument_{count}"
            count += 1
            declarations.append(f"    wire [31:0] {name} = {call.group()};\n")
            return name

        ports = re.sub(r"(?<=\.[abxy]_i\()\w+\([^()]*\)", wire, instance.group())
        return "".join(declarations) + ports

    result = re.sub(r"^    tang_sha_(?:dsp|csa3)_add32 u_[^;]+;", rewrite, text, flags=re.M)
    if count != 14:
        raise ValueError("Expected fourteen SHA port expressions")
    return result


def parser_text(name, text):
    if name == "simulation_defines.vh":
        return replace_once(text, "`define SYNTHESIS\n", "`define SYNTHESIS 1\n")
    # Preserve the original line numbering except in the five UART sources.
    text = re.sub(r"^`default_nettype (?:none|wire)\n", "" if name in UART else "\n",
                  text, flags=re.M)
    if name == "shared_token_probe.sv":
        declarations = "    wire auth_fault;\n    logic core_fault_to_boundary_q;\n"
        for line in declarations.splitlines(keepends=True):
            text = replace_once(text, line, "")
        return replace_once(text, "\n);\n", "\n);\n" + declarations)
    if name == "sha.sv":
        return explicit_sha_arguments(text)
    if name == "token_only_model0_uart_bridge.sv":
        return inline_response(text)
    return text


def stage(cache):
    if not cache.is_dir() or any(cache.iterdir()):
        raise ValueError("Supply an existing empty cache directory")
    release = json.loads(checked(RELEASE.read_bytes(), RELEASE_SHA256, RELEASE))
    original = release["original_inputs"]
    inventory = DEMO / original["path"]
    sources = json.loads(checked(inventory.read_bytes(), original["sha256"], inventory))
    datapath, = (name for name in release["changed_inputs"] if name.endswith(".sv"))
    pins = checked(PINS.read_bytes(), PINS_SHA256, PINS).decode()
    rows = re.findall(r'\("([^"]+)" \. "([0-9a-f]{64})"\)', pins)
    if len(rows) != 72 or len({Path(path).name for path, _ in rows}) != 72:
        raise ValueError("Expected 72 distinct G50 parser inputs")

    files = {}
    for path, digest in rows:
        name = Path(path).name
        basename = "defines.v" if name == "simulation_defines.vh" else name
        source, = (p for p in sources if Path(p).name == basename)
        raw = (DEMO / "variants/kv-protected/hardware" / source).read_bytes()
        text = checked(raw, sources[source], source).decode()
        if source == datapath:
            text = replace_once(text, "if (!kv_read_valid_q) begin",
                                "if (rst_n && !kv_read_valid_q) begin")
            checked(text.encode(), release["changed_inputs"][source], source)
        data = parser_text(name, text).encode()
        # The ACL2 book resolves its pinned paths from g50-qualification.
        target = (cache / "g50-qualification" / path).resolve()
        target.relative_to(cache.resolve())
        files[target] = checked(data, digest, path)

    for target, data in files.items():
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as output:
            output.write(data)
    print(f"Verified and staged {len(files)} G50 parser inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="existing empty cache directory")
    stage(parser.parse_args().cache)
