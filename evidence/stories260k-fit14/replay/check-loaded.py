"""Check the fit14 project sources and the two certificate-derived load inventories."""
import hashlib
import json
import re
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parent
STAGING = runpy.run_path(str(HERE / "check-sources.py"))
IDENTIFIER = re.compile(r"stage-[0-9]{2}/[a-z][a-z0-9-]+")
MANIFEST = HERE / "loaded-books.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_digest(names):
    return hashlib.sha256(("\n".join(sorted(names)) + "\n").encode()).hexdigest()


def dependencies(book):
    return set(book["imports"].values()) | {op[1] for op in book["preamble"] if op[0] == "project"}


def verify():
    graph = json.loads(MANIFEST.read_text())
    books = graph["books"]
    sources = graph["sources"]
    if len(books) != 1190 or len(sources) != 977 or graph["format"] != 1:
        raise ValueError("Unexpected fit14 source inventory")
    accepted_sources = {key: sources[book["source"]] for key, book in books.items()}
    projection = json.dumps(accepted_sources, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(projection).hexdigest() != "5f4d3f512ff9daddf2da38b9ccdbe0071d9420ce7a3948f82d8cdff44e140756":
        raise ValueError("Book versions differ from the accepted certificate load inventories")
    for source, expected in sources.items():
        path = EVIDENCE / STAGING["checked_relative"](source)
        if not path.is_file() or digest(path) != expected:
            raise ValueError(f"Incorrect fit14 source: {source}")

    for key, book in books.items():
        name = key.rsplit("/", 1)[-1] + ".lisp"
        source = book["source"]
        if not IDENTIFIER.fullmatch(key) or source not in sources or Path(source).name != name:
            raise ValueError(f"Incorrect source binding for {key}")
        literal = STAGING["literal_includes"](EVIDENCE / source)
        expected = {(tag or ".") + "/" + path for path, tag in literal if tag != "system"}
        if set(book["imports"]) != expected:
            raise ValueError(f"Literal include mismatch for {key}")
        for include, target in book["imports"].items():
            if Path(include).name != target.rsplit("/", 1)[-1]:
                raise ValueError(f"{key} resolves {include} to {target}")
        for op in book["preamble"]:
            if op[0] == "include" and len(op) == 3 and op[1] == "system":
                STAGING["checked_relative"](op[2])
            elif op[0] == "project" and len(op) == 2 and op[1] in books:
                pass
            elif op in (["slow-alist", "nil"], ["slow-alist", ":warning"]):
                pass
            elif op[0] == "label" and len(op) == 2 and re.fullmatch(r"(SV::)?[A-Z0-9-]+", op[1]):
                pass
            else:
                raise ValueError(f"Unknown certification preamble for {key}: {op}")
        if not dependencies(book).issubset(books):
            raise ValueError(f"Missing parent book for {key}")

    def closure(key, pending, done):
        if key in pending:
            raise ValueError(f"Cyclic project include at {key}")
        if key not in done:
            pending.add(key)
            for parent in dependencies(books[key]):
                closure(parent, pending, done)
            pending.remove(key)
            done.add(key)

    combined = set()
    for root in graph["roots"]:
        loaded = set()
        closure(root, set(), loaded)
        expected = graph["accepted_loads"][root]
        if len(loaded) != expected["instances"] or load_digest(loaded) != expected["sha256"]:
            raise ValueError(f"Project load inventory differs for {root}")
        combined.update(loaded)
    if combined != set(books) or set(sources) != {b["source"] for b in books.values()}:
        raise ValueError("Unreachable fit14 book or source")
    return graph


if __name__ == "__main__":
    result = verify()
    for root in result["roots"]:
        print(root, result["accepted_loads"][root]["instances"], "loaded project book instances")
    print("Verified 977 distinct sources across 1,190 certificate-derived instances.")
