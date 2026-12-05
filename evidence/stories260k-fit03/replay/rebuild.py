"""Rebuild the certified temperature-one fit03 proof from the public sources."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import runpy
import shutil
import subprocess

from check_startup import check as check_startup
from fitted_parser import write_parser_inputs
from stage_machine import stage

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
GREEDY = ROOT.parent / "stories260k-fit14/replay"
FIT14 = runpy.run_path(str(GREEDY / "check-loaded.py"))
NETLIST = ROOT / "netlist/stories260k.vg"
STRICT = ":uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil"
BAD_LOG = re.compile(
    r"ACL2 Error|HARD ACL2 ERROR|\*{8} FAILED|ABORTING from raw Lisp|"
    r"book-hash-mismatch|its certificate requires the book|"
    r"Skipping proofs|uncertified (?:book|include)|Redefinition of", re.I)
PORTCULLIS = ("centaur/sv", "centaur/fgl", "centaur/gl", "projects/sat/lrat")
REFERENCE = ("sampled-reference/program", *(f"sampled-reference/sampled/{name}"
             for name in ("sampler", "product", "cdf", "sampler-bounds")))


def json_file(path):
    return json.loads(path.read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_file(path, expected):
    if digest(path) != expected:
        raise ValueError(f"SHA-256 mismatch: {path}")


def lisp_path(path):
    return FIT14["STAGING"]["lisp_string"](str(path))


def certify_order(plan):
    return (*REFERENCE, *plan["certification_order"])


def verify_package():
    plan = json_file(HERE / "plan.json")
    providers = json_file(HERE / "prerequisites.json")
    graph = FIT14["verify"]()
    checked_relative = FIT14["STAGING"]["checked_relative"]
    literal_includes = FIT14["STAGING"]["literal_includes"]
    if plan["format"] != 1 or len(plan["event_sets"]) != 306:
        raise ValueError("Unexpected sampled proof plan")
    sources = {path.relative_to(ROOT).as_posix()
               for path in (ROOT / "proof").rglob("*.lisp")}
    if sources != set(plan["sources"]):
        raise ValueError("Proof source inventory differs from the plan")
    for name, sha in plan["sources"].items():
        check_file(ROOT / checked_relative(name), sha)
    fit = json_file(ROOT / "board/qualified.json")
    check_file(NETLIST, fit["synthesis_netlist_sha256"])
    if plan["generated"]["original.v"] != fit["synthesis_netlist_sha256"]:
        raise ValueError("Proof input and recorded fit use different netlists")
    check_file(ROOT / "rtl/inputs.json", fit["source_manifest_sha256"])
    for relative, sha in json_file(HERE / "historical-loads.json").items():
        if sha != plan["sources"].get("proof/" + relative, plan["generated"].get(relative)):
            raise ValueError(f"Missing admitted proof source: {relative}")

    seen = set()
    shared = set()
    for book in certify_order(plan):
        if book in seen:
            raise ValueError(f"Duplicate certification target: {book}")
        relative = checked_relative(book + ".lisp")
        if book + ".lisp" not in plan["generated"]:
            source = ROOT / "proof" / relative
            for name, tag in literal_includes(source):
                if tag == "system":
                    continue
                if tag:
                    shared.add(f"{tag}/{name}")
                else:
                    required = posixpath.normpath((relative.parent / name).as_posix())
                    checked_relative(required)
                    if required not in seen:
                        raise ValueError(f"{book} needs {required} earlier in the plan")
        seen.add(book)
    if plan["certification_order"][-1] != plan["top_book"] or shared != set(providers):
        raise ValueError("Incorrect top book or shared include inventory")
    for alias, pin in providers.items():
        tag, name = alias.split("/")
        instance = pin["instance"]
        if not re.fullmatch(r"fit14-[a-z-]+", tag) or instance.split("/")[-1] != name:
            raise ValueError(f"Invalid provider binding: {alias}")
        if graph["sources"][graph["books"][instance]["source"]] != pin["sha256"]:
            raise ValueError(f"Wrong release source for {alias}")
    for book, marker in plan["event_sets"].items():
        if not re.fullmatch(r"check-[a-z0-9-]+", book) or not re.fullmatch(r"SAMPLED-[A-Z0-9-]+", marker):
            raise ValueError(f"Invalid readback entry: {book}")
        if ":" + marker.lower() not in (ROOT / "proof" / (book + ".lisp")).read_text().lower():
            raise ValueError(f"Missing expected marker for {book}")
    print(f"Verified {len(plan['sources'])} proof sources, {len(shared)} shared bindings and the exact fit03 netlist.")
    return plan, providers, graph


def stage_inputs(work, primitives, plan):
    check_startup(NETLIST, primitives)
    stage(NETLIST, primitives, work, row_memory=True, probability_rom=True,
          sampler_transfers=True)
    write_parser_inputs(NETLIST, primitives, work / "fitted-parser-inputs.lisp")
    for name, sha in plan["generated"].items():
        check_file(work / name, sha)
    for book in certify_order(plan):
        name = book + ".lisp"
        if name not in plan["generated"]:
            target = work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / "proof" / name, target)
    for name in ("satlink-cadical.sh", "normalize-lrat.py"):
        target = work / name
        shutil.copy2(GREEDY / name, target)
        # The checker invokes this adapter as a command from the scratch directory.
        if name.endswith(".sh"):
            target.chmod(0o755)
    print("Regenerated the authenticated fit03 hardware inputs.", flush=True)


def shared_setup(work, baseline, providers):
    journal = {row["book"]: row["certificate_sha256"]
               for row in map(json.loads, (baseline / "certified.jsonl").read_text().splitlines())}
    tags = {}
    for alias, pin in providers.items():
        tag, name = alias.split("/")
        directory = work / "shared" / tag
        tags[tag] = directory
        directory.mkdir(parents=True, exist_ok=True)
        origin = baseline / "books" / pin["instance"] / name
        check_file(origin.with_suffix(".lisp"), pin["sha256"])
        check_file(origin.with_suffix(".cert"), journal[pin["instance"]])
        for ext in (".lisp", ".cert", ".port"):
            source = origin.with_suffix(ext)
            target = directory / (name + ext)
            if not source.is_file():
                raise ValueError(f"Missing rebuilt fit14 dependency: {source}")
            if not target.is_symlink():
                target.symlink_to(source)
            if target.resolve(strict=True) != source.resolve(strict=True):
                raise ValueError(f"Wrong existing provider alias: {target}")
    setup = [f'(include-book "{book}/portcullis" :dir :system {STRICT} :ttags :all)'
             for book in PORTCULLIS]
    setup.insert(1, "(acl2::set-slow-alist-action nil)")
    setup.extend(f'(add-include-book-dir :{tag} {lisp_path(str(path) + "/")})'
                 for tag, path in sorted(tags.items()))
    return "\n".join(setup) + "\n"


def run_acl2(acl2, cwd, log_name, forms, system):
    script = cwd / (log_name + ".in")
    script.write_text(forms + "\n(good-bye 0)\n")
    log = cwd / (log_name + ".log")
    env = dict(os.environ, ACL2_CUSTOMIZATION="NONE")
    with script.open("rb") as stdin, log.open("wb") as stdout:
        subprocess.run([str(acl2)], cwd=cwd, env=env, stdin=stdin, stdout=stdout,
                       stderr=subprocess.STDOUT, check=True)
    output = log.read_text(errors="replace")
    if BAD_LOG.search(output):
        raise RuntimeError(f"ACL2 failed. See {log}")
    for line in output.splitlines():
        if line.startswith("TTAG NOTE"):
            origin = re.fullmatch(r"TTAG NOTE .*? from book (.+?)\.", line)
            if origin is None or system not in Path(origin[1]).resolve().parents:
                raise RuntimeError(f"Unexpected trust tag. See {log}")
    return output


def certify(acl2, work, book, setup, system):
    stem = work / book
    prefix, count, tags = ("", "0", "nil") if book in REFERENCE else (setup, "?", ":all")
    run_acl2(acl2, stem.parent, "cert-" + stem.name,
             prefix + f'(certify-book "{stem.name}" {count} nil '
             f':skip-proofs-okp nil :defaxioms-okp nil :ttags {tags})', system)
    return digest(stem.with_suffix(".cert"))


def readback(acl2, work, setup, system, plan, baseline, graph):
    top = plan["top_book"]
    output = work / "loaded-books.paths"
    forms = [
        setup, (GREEDY / "readback.lsp").read_text(),
        f'(include-book "{top}" {STRICT} :ttags :all :load-compiled-file nil)',
        "(in-package \"ACL2\")",
        f"(fit14-save-book-paths {lisp_path(output)} state)",
        """(assert-event
          (and (not (global-val 'skip-proofs-seen (w state)))
               (not (global-val 'redef-seen (w state)))
               (fit14-system-tags-p (global-val 'ttags-seen (w state)))
               (fit14-check-loads (global-val 'include-book-alist-all (w state)))))""",
    ]
    forms.extend((ROOT / "proof" / (check + ".lisp")).read_text()
                 for check in plan["event_sets"])
    log = run_acl2(acl2, work, "readback", "\n".join(forms), system)
    seen = re.findall(r"^ACL2 !> :(SAMPLED-[A-Z0-9-]+)\s*$", log, re.M)
    if seen != list(plan["event_sets"].values()):
        raise RuntimeError(f"The exact readback did not match. See {work / 'readback.log'}")

    sampled = json_file(HERE / "historical-loads.json")
    system_pins = json_file(GREEDY / "system-books.json")
    shared_sources = {(Path(book["source"]).name, graph["sources"][book["source"]])
                      for book in graph["books"].values()}
    seen_sampled = set()
    for line in output.read_text().splitlines():
        kind, name = line.split(" ", 1)
        path = (system / name if kind == "SYSTEM" else Path(name)).resolve(strict=True)
        if system in path.parents:
            check_file(path, system_pins[path.relative_to(system).as_posix()])
        elif work in path.parents:
            relative = path.relative_to(work).as_posix()
            check_file(path, sampled[relative])
            seen_sampled.add(relative)
        elif baseline in path.parents and (path.name, digest(path)) in shared_sources:
            continue
        else:
            raise ValueError(f"Unlisted proof dependency: {path}")
    if seen_sampled != set(sampled):
        raise ValueError(f"Sampled load inventory differs: {set(sampled) ^ seen_sampled}")
    print(f"Strictly matched {len(seen)} exact event sets, including {top}.")


def rebuild(args, plan, providers, graph):
    work, acl2, baseline = (p.resolve() for p in (args.work, args.acl2, args.fit14_build))
    if any(c.isspace() for c in str(work)) or any(c.isspace() for c in str(baseline)):
        raise ValueError("Use space-free build directories for ACL2")
    system = Path(os.environ["ACL2_SYSTEM_BOOKS"]).resolve()
    system_pins = json_file(GREEDY / "system-books.json")
    for name, sha in system_pins.items():
        check_file(system / name, sha)
    order = certify_order(plan)
    if args.through and args.through not in order:
        raise ValueError(f"Unknown certification target: {args.through}")
    stamp = {"plan_sha256": digest(HERE / "plan.json"),
             "provider_sha256": digest(HERE / "prerequisites.json"),
             "acl2_sha256": digest(acl2), "system_books": str(system),
             "fit14_build": str(baseline),
             "primitives_sha256": digest(args.primitives)}
    if not args.resume:
        stage_inputs(work, args.primitives.resolve(), plan)
        (work / "inputs.json").write_text(json.dumps(stamp, indent=2) + "\n")
    with (work / "rebuild.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if json_file(work / "inputs.json") != stamp:
            raise ValueError("Replay inputs have changed")
        for name, sha in plan["generated"].items():
            check_file(work / name, sha)
        for book in order:
            name = book + ".lisp"
            if name not in plan["generated"]:
                check_file(work / name, plan["sources"]["proof/" + name])
        setup = shared_setup(work, baseline, providers)
        journal = work / "certified.jsonl"
        done = {}
        if journal.exists():
            for row in map(json.loads, journal.read_text().splitlines()):
                done[row["book"]] = row["certificate_sha256"]
        if tuple(done) != order[:len(done)]:
            raise ValueError("Certified prefix differs from the published proof plan")
        with journal.open("a", buffering=1) as stream:
            for index, book in enumerate(order, 1):
                cert = (work / book).with_suffix(".cert")
                if book in done:
                    check_file(cert, done[book])
                else:
                    print(f"{index}/{len(order)} {book}", flush=True)
                    sha = certify(acl2, work, book, setup, system)
                    stream.write(json.dumps({"book": book, "certificate_sha256": sha}) + "\n")
                if args.through == book and book != plan["top_book"]:
                    return
        readback(acl2, work, setup, system, plan, baseline, graph)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify the packaged files without ACL2 or Gowin")
    mode.add_argument("--prepare-only", action="store_true", help="generate and check the Verilog and Lisp inputs")
    parser.add_argument("--work", type=Path, help="new space-free build directory")
    parser.add_argument("--fit14-build", type=Path, help="completed public fit14 rebuild directory")
    parser.add_argument("--primitives", type=Path, help="pinned Gowin GW5A prim_sim.v")
    parser.add_argument("--acl2", type=Path, help="ACL2 executable using the corrected system books")
    parser.add_argument("--resume", action="store_true", help="continue certification in the same work directory")
    parser.add_argument("--through", help="stop after the named book for a partial rebuild")
    args = parser.parse_args()
    plan, providers, graph = verify_package()
    if args.check:
        return
    if args.work is None or args.primitives is None:
        parser.error("--work and --primitives are required")
    if args.prepare_only:
        stage_inputs(args.work.resolve(), args.primitives.resolve(), plan)
        return
    if args.acl2 is None or args.fit14_build is None or "ACL2_SYSTEM_BOOKS" not in os.environ:
        parser.error("set ACL2_SYSTEM_BOOKS and pass --acl2 and --fit14-build")
    rebuild(args, plan, providers, graph)


if __name__ == "__main__":
    main()
