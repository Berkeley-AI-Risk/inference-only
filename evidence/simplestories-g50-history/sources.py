"""Stage the G50 service-history ACL2 sources using only this release."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
from shutil import copyfile

HERE = Path(__file__).resolve().parent
PLAN_SHA = "60844cb562cf26e32b3eaeb9dde99bbd8454b80e990dd3d51377280eff3ae7f3"
ORDER_SHA = "b1991ec0b2b7dcb357da0922b92cb9416cd282bc166d01c91c22a9f60068f8ff"
FOUNDATIONS = {
    name: f"simplestories-g50-clear/books/{name}.lisp"
    for name in ("g50-checked-solver", "g50-elaboration", "g50-input-pins", "g50-reset-edge")
}
FOUNDATIONS["g50-file-digests"] = "simplestories-kv-record/proof/kv-joined-book-checked-sat/kv-joined-pins.lisp"
FOUNDATIONS["ssv-spec"] = "stories260k-fit14/sources/engine-math/first-value-numeric/ssv-spec.lisp"
# First model word and number of words in each region, in 256-bit units.
REGIONS = {
    "embedding-weight": (171480, 40320),
    "projection-metadata": (211920, 1824),
    "embedding-metadata": (213744, 504),
}
TEMPLATES = {k.replace("metadata", "auth-metadata") + "-image" for k in REGIONS}
GENERATED = TEMPLATES | {"attention-exp-lut-image-data", "rms-gamma-image", "final-rms-gamma-image"}


def generated_books(clear):
    """Generate the exact six Lisp books containing constants from the model and ROMs."""
    def read(name):
        path, expected = clear["PUBLIC_INPUTS"][name]
        raw = (clear["ROOT"] / path).read_bytes()
        if sha256(raw).hexdigest() != expected:
            raise ValueError(f"Input changed: {name}")
        return raw

    def table(name, count, width):
        return clear["memh"](read(name), count, width, name)

    image = read("model.bin")
    pack = clear["pack"]
    strict = clear["STRICT"]

    def region(start, count):
        return int.from_bytes(image[32 * start:32 * (start + count)], "little")

    def constant(name, value):
        return f"(defconst *fq468-{name}* #x{value:x})\n"

    sv = '(in-package "SV")\n'
    exp = table("exp_neg_q30.memh", 4097, 32)
    gamma = pack(table("norm_rom34.memh", 3328, 34), 34)
    metadata = pack(table("metadata192.memh", 2328, 192), 192)
    yield "attention-exp-lut-image-data", (
        sv + constant("attention-exp-low-rom", pack(exp[:-1], 32))
        + constant("attention-exp-endpoint", exp[-1])).encode()
    yield "rms-gamma-image", (
        sv + f'(include-book "ssv-spec" {strict})\n\n'
        + "; Hardware words are stored from the most significant end of this vector.\n"
        + constant("rms-gamma-memory", gamma)
        + "; Model regions use the little-endian packed-image convention of SSV-REGION.\n"
        + constant("model-layer-zero-gamma", region(211800, 10))
        + constant("model-layer-zero-gamma-metadata", region(214248, 8))).encode()
    yield "final-rms-gamma-image", (
        sv + f'(include-book "rms-gamma-image" {strict})\n\n'
        + constant("model-final-rms-gamma", region(214250, 10))
        + constant("model-final-rms-metadata", region(214260, 1))).encode()
    for key, (start, count) in REGIONS.items():
        book = key.replace("metadata", "auth-metadata") + "-image"
        header = sv + "\n"
        if key == "embedding-metadata":
            header += constant("auth-metadata-memory", metadata)
        words = "\n".join(f"#x{region(i, 1):x}" for i in range(start, start + count))
        if key == "embedding-weight":
            words += "\n"  # The weight book closes its list on a separate line.
        header += f"(defconst *fq468-pinned-{key}-words* '(\n{words}))\n\n"
        yield book, header.encode() + (HERE / "templates" / f"{book}.lisp").read_bytes()


def order():
    raw = (HERE / "history-order.txt").read_bytes()
    if sha256(raw).hexdigest() != ORDER_SHA:
        raise ValueError("Unexpected book order")
    return raw.decode().splitlines()


INCLUDE = re.compile(r'^\s*(?:\(local\s*)?\(include-book\s+"([^"\n]+)"([^)]*)\)', re.M | re.I)


def verify(stage):
    """Check all bytes and ensure every local include precedes its first use."""
    hashes = {}
    for name in order():
        data = (stage / f"{name}.lisp").read_bytes()
        for dep, options in INCLUDE.findall(data.decode()):
            if not re.search(r":dir\s+:system\b", options, re.I) and dep not in hashes:
                raise ValueError(f"Unresolved dependency of {name}: {dep}")
        hashes[name] = sha256(data).hexdigest()
    encoded = json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()
    if len(hashes) != 809 or sha256(encoded).hexdigest() != PLAN_SHA:
        raise ValueError("G50 history book set changed")
    return hashes


def prepare(work, root=None):
    """Create the qualification tree in new or empty scratch. No prover runs."""
    root = Path(root).resolve() if root else HERE.parents[1]
    work = Path(work).resolve()
    if work.is_relative_to(root) or work.is_relative_to(HERE) or (work.exists() and any(work.iterdir())):
        raise ValueError("Supply an empty scratch directory outside the checkout")
    evidence = root / "evidence"
    clear_dir = evidence / "simplestories-g50-clear"
    clear = runpy.run_path(str(clear_dir / "replay.py"))
    cache = work / "tree/cache"
    cache.mkdir(parents=True)
    runpy.run_path(str(clear_dir / "inputs/stage.py"))["stage"](cache)
    stage = cache / "g50-qualification"
    exp_rtl, = cache.rglob("board1_fixed_attention_exp_lut_sync.sv")
    clear["prepare_rom"](work / "rom", exp_rtl)
    copyfile(clear_dir / "normalize-lrat.py", stage / "normalize-lrat.py")
    copyfile(HERE / "satlink-cadical.sh", stage / "satlink-cadical.sh")
    for name, path in FOUNDATIONS.items():
        copyfile(evidence / path, stage / f"{name}.lisp")
    for name, data in generated_books(clear):
        (stage / f"{name}.lisp").write_bytes(data)
    for name in set(order()) - FOUNDATIONS.keys() - GENERATED:
        copyfile(HERE / "books" / f"{name}.lisp", stage / f"{name}.lisp")
    hashes = verify(stage)
    (work / "sources.json").write_text(json.dumps(hashes, indent=2) + "\n")
    copyfile(HERE / "history-order.txt", work / "history-order.txt")
    print(f"Verified {len(hashes)} G50 history books and their dependency order.")
    return stage


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--root", type=Path, help="release checkout, defaults to this repository")
    args = parser.parse_args()
    prepare(args.work, args.root)
