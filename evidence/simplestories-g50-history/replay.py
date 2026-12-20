"""Prepare the guarded G50 history sources or certify them with ACL2 8.7."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
CLEAR = HERE.parent / "simplestories-g50-clear"
sys.path.insert(0, str(HERE))
import sources

BOARD = ("g50-file-digests", "g50-checked-solver", "g50-input-pins",
         "g50-elaboration", "g50-reset-edge", "ssv-spec")
STRICT = ":uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all"
FAIL = re.compile(r"ACL2 Error|\*{8} FAILED|ABORTING from raw Lisp|Skipping proofs|uncertified book", re.I)
EVENTS_SHA = "49947ad8d17ed3885b62bc067abf2dd6d4c6e56f281aaa86492630f64735a96e"
PREAMBLE_SHA = "f262376b959e02413cd7707a5614e3f046dfd9e1de9886e5aef8dc427b4859d7"
TARGETS_SHA = "b9cf60ee67849cc7d356d3ac30151faf506f22d77fec87b0b215abb801d1ff1b"


def checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Input changed: {path}")
    return data


def plans(stage):
    preamble = checked(CLEAR / "preamble.lsp", PREAMBLE_SHA).decode()
    events = json.loads(checked(HERE / "events.json", EVENTS_SHA))
    order = sources.order()
    graph = {}
    for name in order:
        text = (stage / (name + ".lisp")).read_text()
        graph[name] = {dep for dep, opts in sources.INCLUDE.findall(text)
                       if not re.search(r":dir\s+:system\b", opts, re.I)}
    used = set().union(*graph.values())
    if graph.keys() - used != {"service-fault-write", "service-uart-distinct",
                               "service-uart-final", "step-reachability-tail"}:
        raise ValueError("Unexpected proof roots")
    decks = {}
    for name in order:
        marker = ":FQ468-CERTIFIED" if name in BOARD else ":FQ468-PROOF-CERTIFIED"
        command = f'(certify-book "{name}" ? nil :ttags :all :defaxioms-okp nil :skip-proofs-okp nil)\n'
        decks[name] = (preamble + command, marker)
    readbacks = {}
    for packet, spec in events.items():
        forms = "(set-ld-error-action '(:exit 1) state)\n"
        for name in spec["checks"]:
            forms += f'(include-book "{stage / name}" {STRICT})\n'
        forms += ("(assert-event (not (global-val 'skip-proofs-seen (w state))))\n"
                  "(assert-event (not (global-val 'redef-seen (w state))))\n"
                  '(in-package "SV")\n')
        names = [e for group in spec["checks"].values() for e in group]
        for e in names:
            forms += f"(assert-event (getpropc '{e} 'acl2::theorem nil (w state)))\n:pe {e}\n"
        tag = spec["tag"]
        control = None
        if "controls_sha256" in spec:
            controls = HERE / (packet + "-controls.lsp")
            forms += checked(controls, spec["controls_sha256"]).decode() + "\n"
            control = f":{tag}-NATIVE-CONTROLS-PASSED"
        readbacks[packet] = (forms, f":{tag}-STRICT-READBACK-COMPLETE", names, control)
    return graph, decks, readbacks


def deck(forms, marker):
    return (forms + f"(value-triple {marker})\n(good-bye 0)\n").encode()


def check_log(log, marker, events=(), control=None):
    for token in (marker, control):
        if token and not re.search(r"^[A-Z][A-Z0-9-]* [p!]*> +" + re.escape(token) + r"[ \t]*$", log, re.M):
            raise ValueError(f"Missing completion marker {token}")
    if FAIL.search(log):
        raise ValueError("ACL2 failure in transcript")
    for event in events:
        if not re.search(r"\(DEFTHM(?:D)?\s+" + re.escape(event.upper()) + r"(?=\s)", log):
            raise ValueError(f"Missing theorem statement: {event}")


def run(args, stage, label, slot, forms, marker, events=(), control=None):
    directory = args.work / label
    directory.mkdir()
    data = deck(forms, marker)
    (directory / "input.lsp").write_bytes(data)
    # The two shifter books share an algebra lemma. Use the plain preset
    # to produce traces accepted by the ACL2 8.7 LRAT checker for that lemma.
    shift = label in {"certify-rms-shift", "certify-projection-normalizer-shift"}
    env = dict(os.environ, G50_PRESET="--plain" if shift else "--unsat",
               ACL2_SYSTEM_BOOKS=str(args.books), ACL2_CUSTOMIZATION="NONE",
               TMPDIR=str(directory), QUICKLISP_ASDF_HOME=str(args.work / "asdf" / str(slot)),
               G50_CADICAL=str(args.cadical), G50_PYTHON=sys.executable)
    start = time.monotonic()
    path = directory / "acl2.log"
    with path.open("xb") as output:
        result = subprocess.run([args.acl2], input=data, cwd=stage, env=env,
                                stdout=output, stderr=subprocess.STDOUT)
    elapsed = round(time.monotonic() - start, 3)
    if result.returncode:
        raise RuntimeError(f"ACL2 exited with {result.returncode}. See {path}")
    log = path.read_bytes()
    check_log(log.decode(errors="replace"), marker, events, control)
    record = {"input_sha256": sha256(data).hexdigest(), "log_sha256": sha256(log).hexdigest(),
              "wall_seconds": elapsed, "theorem_prints": len(events)}
    if label.startswith("certify-"):
        cert = stage / (label.removeprefix("certify-") + ".cert")
        if not cert.is_file() or cert.is_symlink() or not cert.stat().st_size:
            raise ValueError(f"Missing fresh certificate: {cert}")
        if shift:
            record["solver_preset"] = "--plain"
        record["certificate_sha256"] = sha256(cert.read_bytes()).hexdigest()
    (directory / "run.json").write_text(json.dumps(record, indent=2) + "\n")
    print(label, "passed in", elapsed, "seconds", flush=True)
    return record


def certify(args, stage, graph, decks):
    if any(stage.glob("*.cert")):
        raise ValueError("A fresh stage cannot contain existing certificates")
    done = {}
    for name in BOARD:
        if not graph[name] <= done.keys():
            raise ValueError(f"Foundation dependencies missing for {name}")
        done[name] = run(args, stage, "certify-" + name, 0, *decks[name])
    # Assign one ASDF cache per concurrent ACL2 process. A book becomes
    # runnable only after all its local includes have passed certification.
    pending = dict.fromkeys(n for n in graph if n not in done)
    slots = list(range(args.jobs))
    running = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            ready = [n for n in pending if graph[n] <= done.keys()]
            for name in ready[:len(slots)]:
                slot = slots.pop()
                task = pool.submit(run, args, stage, "certify-" + name, slot, *decks[name])
                running[task] = (name, slot)
                del pending[name]
            if not running:
                raise ValueError("Unresolved dependency in local books")
            for task in wait(running, return_when=FIRST_COMPLETED).done:
                name, slot = running.pop(task)
                done[name] = task.result()
                slots.append(slot)
    return done


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "certify"))
    parser.add_argument("--work", required=True, type=lambda p: Path(p).resolve())
    for key in ("acl2", "books", "cadical"):
        parser.add_argument("--" + key, type=lambda p: Path(p).resolve(strict=True))
    parser.add_argument("--jobs", type=int, default=1, help="maximum concurrent proof processes")
    args = parser.parse_args()
    if not re.fullmatch(r"[/A-Za-z0-9_.-]+", str(args.work)) or args.jobs < 1:
        parser.error("Use a simple absolute path and a positive worker count")
    targets = checked(HERE / "system-targets.txt", TARGETS_SHA).decode().splitlines()
    if args.action == "certify":
        if not (args.acl2 and args.books and args.cadical):
            parser.error("Certification needs --acl2, --books and --cadical")
        for path, pin in json.loads((CLEAR / "library.json").read_text()).items():
            checked(args.books / path, pin)
        for target in [*targets, "centaur/sv/vl/svstmt-compile.cert"]:
            if not (args.books / target).is_file():
                parser.error(f"Missing system certificate: {target}")
        if subprocess.check_output([args.cadical, "--version"], text=True).strip() != "3.0.0":
            parser.error("Use CaDiCaL 3.0.0")
    stage = sources.prepare(args.work)
    graph, decks, readbacks = plans(stage)
    count = sum(len(spec[2]) for spec in readbacks.values())
    if args.action == "prepare":
        print(f"Prepared {len(decks)} certification decks and {count} event checks. No ACL2 invocation.")
        return
    records = certify(args, stage, graph, decks)
    runs = {packet: run(args, stage, "readback-" + packet, 0, *spec)
            for packet, spec in readbacks.items()}
    sources.verify(stage)
    for name, record in records.items():
        checked(stage / (name + ".cert"), record["certificate_sha256"])
    report = {"source_map_sha256": sources.PLAN_SHA, "certifications": records, "readbacks": runs}
    (args.work / "passed.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Verified {len(records)} certificates and {count} theorem prints in four fresh sessions.")


if __name__ == "__main__":
    main()
