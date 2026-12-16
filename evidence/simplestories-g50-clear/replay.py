#!/usr/bin/env python3
"""Stage released inputs and certify the guarded four-bank busy-CLEAR results."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FP = "demos/simplestories-v2-5m"
PROJECT = FP + "/variants/kv-protected/hardware/project/"
RELEASE = FP + "/prebuilt/kv-protected-reset-guarded/"
PUBLIC_INPUTS = {
    "model.bin": (FP + "/assets/board1-real-semantic-image2048.bin", "cad8d015db37a3603e340edfc0009f36d6b12de2bc789d60687011fc700cc3b0"),
    "digests32.memh": (PROJECT + "digests32.memh", "2c4bb7908d6e957b8a20e99b230c6e8a3d7fafddeb391581dfcbcb1cce7bf672"),
    "metadata192.memh": (PROJECT + "metadata192.memh", "1535aa2d84de71c736b71e40694940f1b291dfd1db6c9f02d10b8605552ccdb9"),
    "norm_rom34.memh": (PROJECT + "fpga/token_only_model0_ddr_board1/fixed_vector_rmsnorm0/recorded/norm_rom34.memh", "2f57bc170e24c059c3fbd4023979405ff058399ba424c50e54d80105f8b1a5d4"),
    "exp_neg_q30.memh": (PROJECT + "model_rtl_evidence/attention_sublayer/exp_neg_q30.memh", "c3e491c6abcd545f73dce0fabb37f86d2eed31a0334268da1e035a75f4c62a3f"),
    "RELEASE.json": (RELEASE + "RELEASE.json", "148eb1a9d3c488cdf9c683ccbccd4c9a6665cd00f64c5710653f2dce9698ddd8"),
    "shared_product.fs": (RELEASE + "project/impl/pnr/shared_product.fs", "0e9a17722a3e9ab1336e27bbe25b576bddbc4a2ca3c507286665a8aa9a76468f"),
}
ENDS = [12000, 36000, 250000, 500000, 750000, 1000000, 1250000, 1500000, 1750000, 2000000, 2250000, 2450000, 2606800, 2606875, 2622011]
STRICT = ':uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all'


def name(edge):
    return f"uart-{edge}" if edge else "uart-machine"


def chunk(edge, before):
    prev = str(before) if before else "origin"
    size = edge - before
    return f"""(in-package "SV")
(include-book "{name(before)}" {STRICT})

; Cache one ground call locally so the equality proof can reuse its
; evaluation. The defconst is quoted by MAKE-EVENT for cheap readback.
(defun a644-eval-{edge} (key)
  (declare (ignore key) (xargs :guard t))
  (ec-call (a644-block {size} *a644-{prev}*)))

(local (memoize 'a644-eval-{edge}))

(make-event
 (let ((answer (a644-eval-{edge} nil)))
   (if (equal (a644-finished answer) {edge})
       (value (list 'defconst '*a644-{edge}* (list 'quote answer)))
     (er soft 'a644 "Failed to reach clock {edge}. Result ~x0." answer))))

(local
 (defthm a644-link-{edge}-eval
   (equal (a644-eval-{edge} nil) *a644-{edge}*)
   :rule-classes nil))

(defthm a644-link-{edge}
  (equal (a644-block {size} *a644-{prev}*) *a644-{edge}*)
  :hints (("Goal" :use (a644-link-{edge}-eval)
           :in-theory (e/d (a644-eval-{edge})
                           ((:executable-counterpart a644-eval-{edge})
                            (:executable-counterpart a644-block)))))
  :rule-classes nil)
"""


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def verify(file, expected):
    if digest(file) != expected:
        raise ValueError(f"Digest mismatch for {file}")


def memh(data, count, width, name):
    words = [int(s, 16) for s in data.decode("ascii").split()]
    if len(words) != count or any(w < 0 or w >> width for w in words):
        raise ValueError(f"Wrong array dimensions for {name}")
    return words


def pack(words, width):
    # Index zero occupies the high end of the flattened packed value.
    result = 0
    for w in words:
        result = (result << width) | w
    return result


def prepare_rom(rom, exp_rtl):
    rom.mkdir()
    files = {}
    for key, (path, expected) in PUBLIC_INPUTS.items():
        files[key] = ROOT / path
        verify(files[key], expected)
    # G50 loads all four quarters and its endpoint from this pinned file.
    exp_text = exp_rtl.read_text()
    required = ["$readmemh(FILE, initialization_image);",
                "value_mem[address] = initialization_image[address];",
                *(f"value_mem[address + {delta}] = initialization_image[address + {delta}];"
                  for delta in (1024, 2048, 3072)),
                "endpoint_value = initialization_image[4096];"]
    if any(exp_text.count(line) != 1 for line in required):
        raise ValueError("Unexpected exponent ROM bindings in the G50 input")
    shape = {"digests32.memh": (14192, 32), "metadata192.memh": (2328, 192),
             "norm_rom34.memh": (3328, 34), "exp_neg_q30.memh": (4097, 32)}
    words = {name: memh(files[name].read_bytes(), count, width, name)
             for name, (count, width) in shape.items()}
    exp = words["exp_neg_q30.memh"]
    dpath = ("u_machine", "u_six_layers", "u_datapath")
    bindings = [
        (("u_auth",), "digest_rom", pack(words["digests32.memh"], 32)),
        (("u_auth", "g_metadata"), "memory", pack(words["metadata192.memh"], 192)),
        (dpath + ("u_rmsnorm", "u_norm_rom"), "norm_rom", pack(words["norm_rom34.memh"], 34)),
        (("u_machine", "u_token_shell", "u_final_rmsnorm", "u_norm_rom"), "norm_rom",
         pack(words["norm_rom34.memh"], 34)),
        (dpath + ("u_attention", "u_exp_lut"), "value_mem", pack(exp[:-1], 32)),
        (dpath + ("u_attention", "u_exp_lut"), "endpoint_value", exp[-1]),
    ]
    rom_values = []
    for scope, signal, value in bindings:
        path = " ".join(json.dumps(part) for part in scope)
        rom_values.append(f' ((:var ({path} . {json.dumps(signal)}) . 0) . #x{value:x})')
    (rom / "rom.lsp").write_text("(\n" + "\n".join(rom_values) + "\n)\n")
    image = files["model.bin"].read_bytes()
    if len(image) != 227062 * 32:
        raise ValueError("Incorrect packed image length")
    with (rom / "image.lsp").open("x") as stream:
        stream.write("(\n")
        for offset in range(0, len(image), 32):
            stream.write(f"#x{int.from_bytes(image[offset:offset+32], 'little'):x}\n")
        stream.write(")\n")
    rom_inputs = {
        "rom.lsp": "6a4a6379204474068c10192bdf0ca794ec51a3f7ebcf2320cbcaec1cc432cbee",
        "image.lsp": "345734f38f86bc6d497b5c3c63c27d7a92aef3f95d7647b4a3c61dd27b09ca53",
    }
    for name, expected in rom_inputs.items():
        verify(rom / name, expected)


DRAIN = "g50-file-digests g50-checked-solver g50-input-pins g50-elaboration g50-reset-edge drain-edge drain-clock drain-history drain".split()
RESET = "reset-counts reset-owners read-launch issue-labels reset-to-drain".split()
UART = [name(0), *map(name, ENDS), "uart-bridge", "uart-result"]
EVENTS = {
    "drain": """d491-entire-history d491-no-live-reply d491-raw-sample
                d491-g50-single-read-busy-clear-drain""".split(),
    "reset-to-drain": """z641-entry z641-route-from-reset z641-prefix
                         z641-raw-issue-from-reset z641-station-from-reset
                         z641-qualifies z641-g50-drain-from-reset""".split(),
    "uart-result": [f"a644-link-{end}" for end in ENDS] + """
        a644-fixed-parameters a644-override-tests-absent a644-fsm-reduction
        a644-reduce-lhs a644-join a644-step-tick a644-checked-step
        a644-serial-run-completes a644-every-clock a644-phase-correct a644-low-correct
        a644-state-step a644-uart-to-miss a644-uart-to-drain""".split(),
}


def prepare(work):
    cache = work / "tree/cache"
    cache.mkdir(parents=True)
    subprocess.run([sys.executable, "-I", "-S", "-B", HERE / "inputs/stage.py", cache], check=True)
    stage = cache / "g50-qualification"
    for path in (HERE / "books").glob("*.lisp"):
        copyfile(path, stage / path.name)
    pins = re.findall(r'\("([^"]+)" \. "([0-9a-f]{64})"\)', (stage / "g50-input-pins.lisp").read_text())
    if len(pins) != 72 or len(dict(pins)) != 72:
        raise ValueError("Expected 72 distinct G50 parser inputs")
    for file, expected in pins:
        verify(stage / file, expected)
    exp_rtl, = [stage / f for f, _ in pins if f.endswith("/board1_fixed_attention_exp_lut_sync.sv")]
    prepare_rom(work / "rom", exp_rtl)
    for adapter in ("normalize-lrat.py", "satlink-cadical.sh"):
        copyfile(HERE / adapter, stage / adapter)
    for prev, end in zip([0] + ENDS, ENDS):
        (stage / (name(end) + ".lisp")).write_text(chunk(end, prev))
    sources = {book: digest(stage / (book + ".lisp")) for book in DRAIN + RESET + UART}
    (work / "sources.json").write_text(json.dumps(sources, indent=2) + "\n")
    print("Verified 72 parser inputs, guarded image identity, model and ROMs. Staged 32 books.", flush=True)
    return stage


def readback(book):
    # Load the chain into a separate ACL2 process without a certification preamble.
    deck = f"""(set-ld-error-action '(:exit 1) state)
(include-book "{book}" {STRICT})
(assert-event (not (global-val 'skip-proofs-seen (w state))))
(assert-event (not (global-val 'redef-seen (w state))))
(in-package "SV")
"""
    for event in EVENTS[book]:
        deck += f"(assert-event (getpropc '{event} 'acl2::theorem nil (w state)))\n"
        if not event.startswith("a644-link-"):
            deck += f":pe {event}\n"
    return deck


FAIL = re.compile(r"ACL2 Error|\*{8} FAILED|ABORTING from raw Lisp|Skipping proofs|uncertified book", re.I)


def run(args, stage, env, book, reload=False):
    label = ("readback-" if reload else "certify-") + book
    out = args.work / label
    out.mkdir()
    if reload:
        forms = readback(book)
    else:
        forms = (HERE / "preamble.lsp").read_text()
        forms += f'(certify-book "{book}" ? nil :ttags :all :defaxioms-okp nil :skip-proofs-okp nil)\n'
    marker = ":" + label.upper() + "-PASSED"
    deck = out / "input.lsp"
    deck.write_text(forms + f"(value-triple {marker})\n(good-bye 0)\n")
    log = out / "acl2.log"
    print("Starting", label, flush=True)
    clock = monotonic()
    with log.open("xb") as output:
        result = subprocess.run([args.acl2], cwd=stage, env=env, input=deck.read_bytes(),
                                stdout=output, stderr=subprocess.STDOUT)
    elapsed = round(monotonic() - clock, 2)
    stdout = log.read_text(errors="replace")
    expected = EVENTS[book][-1].upper() if reload else f'Form:  (CERTIFY-BOOK "{book}" ...)'
    if (result.returncode or FAIL.search(stdout) or expected not in stdout
            or not re.search(r"^[A-Z][A-Z0-9-]* [p!]*> +" + marker + r"[ \t]*$", stdout, re.M)
            or not (stage / (book + ".cert")).is_file()):
        raise RuntimeError(f"{label} failed. See {log}")
    receipt = {"job": label, "seconds": elapsed, "deck_sha256": digest(deck), "log_sha256": digest(log)}
    (out / "passed.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(label, "passed in", elapsed, "seconds", flush=True)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=("prepare", "drain", "reset", "full"))
    parser.add_argument("--work", type=Path, required=True, help="New or empty scratch directory")
    for option in ("acl2", "books", "cadical"):
        parser.add_argument("--" + option, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    args.work = args.work.resolve()
    if not re.fullmatch(r"[/A-Za-z0-9_.-]+", str(args.work)):
        parser.error("Use a simple work path without spaces or shell metacharacters")
    if args.work.exists() and any(args.work.iterdir()):
        parser.error("Use empty scratch to exclude old certificates and checkpoints")
    if args.target != "prepare":
        if not (args.acl2 and args.books and args.cadical):
            parser.error("Certification needs --acl2, --books and --cadical")
        for path, expected in json.loads((HERE / "library.json").read_text()).items():
            verify(args.books / path, expected)
        if subprocess.check_output([args.cadical, "--version"], text=True).strip() != "3.0.0":
            parser.error("Use CaDiCaL 3.0.0")
    stage = prepare(args.work)
    if args.target == "prepare":
        return
    env = dict(os.environ, ACL2_SYSTEM_BOOKS=str(args.books), ACL2_CUSTOMIZATION="NONE",
               TMPDIR=str(args.work), QUICKLISP_ASDF_HOME=str(args.work / "acl2-asdf"),
               G50_CADICAL=str(args.cadical), G50_PYTHON=sys.executable)
    groups = {"drain": [DRAIN], "reset": [DRAIN, RESET], "full": [DRAIN, RESET, UART]}
    passed = []
    for group in groups[args.target]:
        for book in group:
            passed.append(run(args, stage, env, book))
        passed.append(run(args, stage, env, group[-1], reload=True))
    (args.work / "passed.json").write_text(json.dumps(passed, indent=2) + "\n")
    print(f"Passed {args.target} replay with {len(passed)} fresh ACL2 processes.")


if __name__ == "__main__":
    main()
