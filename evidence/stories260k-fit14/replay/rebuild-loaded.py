"""Certify the project books from clean sources using the attested fit14 recipes."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "check-loaded.py"))
STRICT = ":uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all"
HARDWARE = json.loads((HERE / "ancestor-hardware.json").read_text())


def lisp_string(value):
    return CHECK["STAGING"]["lisp_string"](value)


def include(path, system=False):
    directory = " :dir :system" if system else ""
    return f"(include-book {lisp_string(path)}{directory} {STRICT})"


def job_dir(work, key):
    return work / "books" / key


def run_acl2(executable, cwd, script, log):
    env = dict(os.environ, ACL2_CUSTOMIZATION="NONE")
    with log.open("wb") as output:
        proc = subprocess.run([str(executable)], input=script.encode(), cwd=cwd, env=env,
                              stdout=output, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(f"ACL2 exited with code {proc.returncode}. See {log}")


def check_log(log):
    with log.open("rb") as input_file:
        for line in input_file:
            if b"ACL2 Error" in line or b"******** FAILED ********" in line or b"HARD ACL2 ERROR" in line:
                raise RuntimeError(f"ACL2 reported a failure. See {log}")


def book_path(work, key):
    return job_dir(work, key) / Path(key).name


def stage(work, key, book, hardware):
    cwd = job_dir(work, key)
    name = Path(key).name
    cwd.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(HERE.parent / book["source"], cwd / (name + ".lisp"))
    tags = {}
    for edge, dep in book["imports"].items():
        tag, relative = edge.split("/", 1)
        directory = cwd if tag == "." else cwd / "include" / tag
        if tag != ".":
            tags[tag] = directory
        alias = directory / relative
        alias.parent.mkdir(parents=True, exist_ok=True)
        for ext in (".lisp", ".cert", ".port"):
            dest = alias.with_suffix(ext)
            origin = book_path(work, dep).with_suffix(ext)
            if dest.is_symlink() and dest.resolve() == origin:
                continue
            dest.symlink_to(origin)
    inputs = HARDWARE["books"].get(name + ".lisp")
    if inputs:
        for file in inputs["direct"] + inputs["headers"]:
            shutil.copyfile(hardware / file, cwd / file)
    for file in ("satlink-cadical.sh", "normalize-lrat.py"):
        shutil.copy2(HERE / file, cwd / file)
    commands = [f"(add-include-book-dir :{tag} {lisp_string(str(directory) + '/')})"
                for tag, directory in sorted(tags.items())]
    for op in book["preamble"]:
        if op[0] == "project":
            commands.append(include(book_path(work, op[1])))
        elif op[0] == "include":
            commands.append(include(op[2], system=True))
        elif op[0] == "slow-alist":
            commands.append(f"(acl2::set-slow-alist-action {op[1]})")
        elif op[0] == "label":
            commands.append(f"(deflabel {op[1]})")
    if name == "native-slow-issue-arithmetic":
        commands.append("(value-triple (acl2::tshell-ensure))")
    commands.extend([f'(certify-book "{name}" ? nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)',
                     "(good-bye 0)"])
    (cwd / "certify.lsp").write_text("\n".join(commands) + "\n")
    return cwd


def certify(work, key, book, executable, hardware):
    cwd = stage(work, key, book, hardware)
    stem = book_path(work, key)
    if stem.with_suffix(".cert").exists() or (cwd / "certify.log").exists():
        archive = work / "prior-attempts" / key / str(time.time_ns())
        archive.mkdir(parents=True)
        for old in (stem.with_suffix(".cert"), stem.with_suffix(".port"), cwd / "certify.log"):
            if old.exists():
                old.rename(archive / old.name)
    start = time.monotonic()
    log = cwd / "certify.log"
    run_acl2(executable, cwd, (cwd / "certify.lsp").read_text(), log)
    cert = book_path(work, key).with_suffix(".cert")
    check_log(log)
    if not cert.is_file():
        raise RuntimeError(f"Certification failed for {key}. See {log}")
    return {"book": key, "seconds": round(time.monotonic() - start, 3),
            "certificate_sha256": CHECK["digest"](cert)}


def readback(work, graph, executable, system):
    reports = []
    for root in graph["roots"]:
        name = Path(root).name
        is_powerup = name == "fit14-inference-from-powerup"
        theorem = "stories260k-inference-only" + ("-from-configured-powerup" if is_powerup else "")
        body = "*fit14-powerup-body*" if is_powerup else "*fit14-post-reset-body*"
        output = work / ("readback-" + name + ".paths")
        log = output.with_suffix(".log")
        if output.exists():
            output.rename(output.with_name(output.name + "." + str(time.time_ns())))
        commands = [(HERE / "readback.lsp").read_text(), include(book_path(work, root)),
                    f"(fit14-check-world {theorem} {body})",
                    f"(fit14-save-book-paths {lisp_string(output)} state)", "(good-bye 0)"]
        run_acl2(executable, work, "\n".join(commands) + "\n", log)
        check_log(log)
        project = set()
        system_books = set()
        for line in output.read_text().splitlines():
            kind, name_or_path = line.split(" ", 1)
            if kind == "SYSTEM":
                CHECK["STAGING"]["checked_relative"](name_or_path)
                system_books.add(name_or_path)
                continue
            if kind != "FILE" or not Path(name_or_path).is_absolute():
                raise ValueError(f"Unrecognized loaded book identity: {line}")
            path = Path(name_or_path).resolve(strict=True)
            if system in path.parents:
                system_books.add(path.relative_to(system).as_posix())
                continue
            key = path.parent.relative_to(work / "books").as_posix()
            if key not in graph["books"] or path != book_path(work, key).with_suffix(".lisp"):
                raise ValueError(f"Loaded unrecognized project book: {path}")
            source = graph["books"][key]["source"]
            if CHECK["digest"](path) != graph["sources"][source]:
                raise ValueError(f"Loaded source changed: {path}")
            project.add(key)
        checked = {"instances": len(project), "sha256": CHECK["load_digest"](project)}
        if checked != graph["accepted_loads"][root]:
            raise ValueError(f"Newly loaded project inventory differs for {root}: {checked}")
        reports.append({"theorem": theorem, "statement_and_rule_classes_match": True,
                        "book_annotations_and_system_tags_checked": True,
                        "system_book_count": len(system_books), "project_loads": checked})
    (work / "readback.json").write_text(json.dumps(reports, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--acl2", required=True, type=Path)
    parser.add_argument("--hardware", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path, help="new, space-free directory")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--resume", action="store_true", help="continue a run in the same work directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    executable, work, hardware = (p.resolve() for p in (args.acl2, args.work, args.hardware))
    if any(c.isspace() for c in str(work)):
        parser.error("choose a space-free work directory for ACL2")
    system = Path(os.environ["ACL2_SYSTEM_BOOKS"]).resolve()
    frontend = system / "centaur/sv/vl/svstmt-compile.lisp"
    expected_frontend = json.loads((HERE / "source-map.json").read_text())["corrected_frontend_sha256"]
    if CHECK["digest"](frontend) != expected_frontend:
        raise ValueError("Incorrect ACL2 Community Books front end")
    for name, record in HARDWARE["files"].items():
        if CHECK["digest"](hardware / name) != record["sha256"]:
            raise ValueError(f"Incorrect prepared hardware file {name}")
    graph = CHECK["verify"]()
    books = graph["books"]
    setup = {"manifest": CHECK["digest"](HERE / "loaded-books.json"), "hardware": CHECK["digest"](HERE / "ancestor-hardware.json"),
             "acl2": str(executable), "executable_sha256": CHECK["digest"](executable), "system_books": str(system),
             "corrected_frontend": expected_frontend}
    work.mkdir(parents=True, exist_ok=args.resume)
    lock = (work / "rebuild.lock").open("a")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        raise RuntimeError(f"Another rebuild owns {work}")
    stamp = work / "inputs.json"
    journal = work / "certified.jsonl"
    done = set()
    if args.resume:
        if json.loads(stamp.read_text()) != setup:
            raise ValueError("Replay inputs have changed")
        for line in journal.read_text().splitlines():
            row = json.loads(line)
            key = row["book"]
            source = book_path(work, key).with_suffix(".lisp")
            certificate = book_path(work, key).with_suffix(".cert")
            if (CHECK["digest"](source) != graph["sources"][books[key]["source"]]
                    or CHECK["digest"](certificate) != row["certificate_sha256"]):
                raise ValueError(f"Completed book changed: {key}")
            done.add(key)
    else:
        stamp.write_text(json.dumps(setup, indent=2) + "\n")
        journal.touch()
    remaining = {k: CHECK["dependencies"](b) for k, b in books.items() if k not in done}
    active = {}
    with journal.open("a", buffering=1) as results, ThreadPoolExecutor(args.jobs) as pool:
        while remaining or active:
            for key in sorted(remaining):
                if len(active) == args.jobs:
                    break
                if remaining[key].issubset(done):
                    future = pool.submit(certify, work, key, books[key], executable, hardware)
                    active[future] = key
                    del remaining[key]
            if not active:
                raise RuntimeError("No ready certification jobs")
            for future in wait(active, return_when=FIRST_COMPLETED).done:
                key = active.pop(future)
                row = future.result()
                done.add(key)
                results.write(json.dumps(row) + "\n")
                print(f"{len(done)}/{len(books)} {key} {row['seconds']}s", flush=True)
    readback(work, graph, executable, system)
    print("Certified all project books and verified both fresh theorem readbacks.")


if __name__ == "__main__":
    main()
