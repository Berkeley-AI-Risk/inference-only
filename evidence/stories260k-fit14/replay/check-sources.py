"""Verify the published project-owned ACL2 source bundle and stage its books."""
import argparse
from collections import deque
from functools import lru_cache
import hashlib
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import shutil

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parent
INDEX = HERE / "source-map.json"
ACCEPTED_SOURCE_BINDINGS_SHA256 = "36e4f207ec67ec8a7a8bd578634e23ce9a36381225f1c551304b6025ca5f098e"
STRICT = ":uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil"
PORTCULLIS = (
    "centaur/sv/portcullis", "centaur/fgl/portcullis", "centaur/gl/portcullis",
    "projects/sat/lrat/portcullis",
)
TOKENS = re.compile(r';[^\n]*|#\||\|#|"(?:\\.|[^"\\])*"|[()]|[^\s();"]+', re.S)


def checked_relative(name):
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or path.as_posix() != name or name == ".":
        raise ValueError(f"Unsafe or noncanonical package path: {name!r}")
    return path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tokens(text):
    depth = 0
    for match in TOKENS.finditer(text):
        token = match[0]
        if token == "#|":
            depth += 1
        elif token == "|#":
            depth -= 1
        elif depth == 0 and not token.startswith(";"):
            yield token


@lru_cache(maxsize=None)
def literal_includes(path):
    code = list(tokens(path.read_text(encoding="utf-8")))
    edges = []
    for i in range(len(code) - 2):
        if code[i] != "(" or code[i + 1].lower() not in ("include-book", "acl2::include-book"):
            continue
        args = []
        nesting = 0
        for token in code[i + 2:]:
            if token == ")" and nesting == 0:
                break
            args.append(token)
            nesting += {"(": 1, ")": -1}.get(token, 0)
        if not args or not args[0].startswith('"'):
            continue
        directory = next((args[j + 1][1:].lower() for j, arg in enumerate(args[:-1])
                          if arg.lower() == ":dir"), "")
        edges.append((args[0][1:-1], directory))
    return edges


def verify_sources(index, system_books=None):
    if index["format"] != 1:
        raise ValueError("Unexpected proof source map format")
    files = index["files"]
    bindings = index["bindings"]
    named = index["named_directories"]
    for relative, expected in files.items():
        path = EVIDENCE / checked_relative(relative)
        if path.suffix != ".lisp" or EVIDENCE not in path.resolve().parents or sha(path) != expected:
            raise ValueError(f"Book source differs from the published digest: {relative}")
    for slot, source in bindings.items():
        if checked_relative(slot).suffix != ".lisp" or source not in files:
            raise ValueError(f"Invalid book binding: {slot}")
    for tag, directory in named.items():
        if not re.fullmatch(r"fit14-[a-z0-9-]+", tag):
            raise ValueError(f"Invalid ACL2 include directory tag: {tag}")
        checked_relative(directory)
    roots = [*index["roots"], "proof/native-history.lisp", "proof/native-rom.lisp", "proof/service-v2.lisp"]
    pending = deque(roots)
    visited = set()
    system = set(PORTCULLIS)
    while pending:
        slot = pending.popleft()
        if slot in visited:
            continue
        visited.add(slot)
        if slot not in bindings:
            raise ValueError(f"Missing fit14 proof book: {slot}")
        for name, tag in literal_includes(EVIDENCE / bindings[slot]):
            if tag == "system":
                system.add(name)
                continue
            directory = named[tag] if tag else str(PurePosixPath(slot).parent)
            dependency = posixpath.normpath(posixpath.join(directory, name + ".lisp"))
            if dependency not in bindings:
                raise ValueError(f"{slot} includes an unbound book: {dependency}")
            pending.append(dependency)
    if system_books is not None:
        for name in sorted(system):
            if not (system_books / checked_relative(name + ".lisp")).is_file():
                raise ValueError(f"Missing ACL2 system book: {name}")
        frontend = system_books / "centaur/sv/vl/svstmt-compile.lisp"
        if sha(frontend) != index["corrected_frontend_sha256"]:
            raise ValueError("The ACL2 SystemVerilog front end does not match the pinned correction")
    receipt = json.loads((EVIDENCE / "verification.json").read_text())
    accepted = receipt["clean_checkout_readback"]["bindings_sha256"]
    if index["accepted_binding_inventory_sha256"] != accepted:
        raise ValueError("Source map differs from the binding inventory pinned by the accepted fit14 replay")
    pinned_sources = {slot: files[source] for slot, source in bindings.items()}
    projection = json.dumps(pinned_sources, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(projection).hexdigest() != ACCEPTED_SOURCE_BINDINGS_SHA256:
        raise ValueError("Book versions or paths differ from the accepted post-reset and startup bindings")
    return len(visited), len(system)


def lisp_string(value):
    return '"' + str(value).replace("\\", "\\\\").replace('"', '\\"') + '"'


def materialize(index, work):
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    for slot, source in index["bindings"].items():
        target = work / slot
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(EVIDENCE / source, target)
    for directory in ("proof", *index["named_directories"].values()):
        dst = work / directory
        dst.mkdir(exist_ok=True)
        for name in ("satlink-cadical.sh", "normalize-lrat.py"):
            shutil.copy2(HERE / name, dst / name)
    prelude = [f'(include-book "{name}" :dir :system {STRICT} :ttags :all)'
               for name in PORTCULLIS]
    prelude.append("(acl2::set-slow-alist-action nil)")
    for tag, directory in index["named_directories"].items():
        prelude.append(f'(add-include-book-dir :{tag} {lisp_string(str(work / directory) + "/")})')
    (work / "include-dirs.lsp").write_text("\n".join(prelude) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--system-books", type=Path, help="also verify ACL2 system source paths and the VL patch")
    parser.add_argument("--materialize", type=Path, help="copy the staged book sources into a new directory")
    args = parser.parse_args()
    index = json.loads(INDEX.read_text())
    reached, system = verify_sources(index, args.system_books)
    if args.materialize is not None:
        materialize(index, args.materialize)
    print(f"Verified {len(index['files'])} distinct sources, {len(index['bindings'])} staged paths, "
          f"{reached} reachable project book paths, and resolved {system} system book names.")


if __name__ == "__main__":
    main()
