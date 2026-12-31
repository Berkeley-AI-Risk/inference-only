"""Verify the five-layer TLM26 image and route inputs without network access."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from xml.etree import ElementTree


HERE = Path(__file__).resolve().parent
DEMO = HERE.parents[1]
PREBUILT = DEMO / "prebuilt" / HERE.name
HELD = DEMO.parents[1] / "evidence/tlm26-tang-five-layer-kv-board/IMAGE-SOURCE.json"


def require(condition, label):
    if not condition:
        raise ValueError(f"Route input mismatch for {label}")


def pin(data):
    return {"bytes": len(data), "sha256": sha256(data).hexdigest()}


def read(path, expected):
    require(path.is_file() and not path.is_symlink(), path)
    data = path.read_bytes()
    require(pin(data) == expected, path)
    return data


def record(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, path)
    return json.loads(data)


def verify(vendor=None):
    # Start with the two original, independently recorded inventories.
    held = record(HELD, "5f52b0f9481a79fa0b558be45866da69d4d9f7bb3b545fa8fc8f196afdd2d0f6")
    image = record(PREBUILT / "IMAGE.json",
                   "383b1780c0b3f7852c5fbcad5142d5e014bd3c13b6fe8bf059c14e29fc5f0f33")
    sources = image["source_identity"]
    require((PREBUILT / sources["original_held_image"]).resolve() == HELD, "held record")
    require(image["matched_held_control_sha256"] == held["images"]["five_layer"]["image_sha256"],
            "held control")
    expected = held["native_route"]["candidate_native_input_hashes"].copy()
    require(set(sources["modified_hdl"]) == {"tlm_first_return.sv", "top.sv"}, "overrides")
    expected.update(sources["modified_hdl"])
    mapping = json.loads((HERE / "IMAGE-SOURCE.json").read_bytes())
    require(mapping["schema"] == "tlm26-five-external-kv-zero-hold-route-v1", "schema")
    require(len(expected) == 28 and set(mapping["inputs"]) == set(expected), "input list")
    require(mapping["image_sha256"] == image["files"]["tlm26.fs"]["sha256"], "image")
    read(PREBUILT / "tlm26.fs", image["files"]["tlm26.fs"])
    model = read(DEMO / image["shared_asset_directory"] / "model.bin", image["files"]["model.bin"])

    pins = json.loads((DEMO / "metadata/pins.json").read_bytes())["vendor_inputs"]
    require(set(pins) == {"ddr3_memory_interface.v", "gowin_pll.v", "gowin_pll_mod.v",
                          "pll_init.v"}, "vendor inputs")
    files = {}
    local = set()
    for name, identity in expected.items():
        entry = mapping["inputs"][name]
        if name in pins:
            require(entry == {**identity, "vendor": True}, name)
            require({k: pins[name][k] for k in identity} == identity, name)
            if vendor is not None:
                files[name] = read(vendor / name, identity)
        else:
            path = DEMO / entry["path"]
            require(entry == {**identity, "path": entry["path"]}, name)
            require(path.name == name and path.resolve().is_relative_to(DEMO), name)
            files[name] = read(path, identity)
            if path.parent == HERE / "rtl":
                local.add(name)
    require(local == {p.name for p in (HERE / "rtl").iterdir()}, "variant directory")
    project = ElementTree.fromstring(files["product.gprj"])
    enabled = [f.attrib["path"] for f in project.findall("FileList/File")
               if f.attrib["enable"] == "1"]
    extras = {"build.tcl", "product.gprj", "cos.hex", "sin.hex", "exp.hex", "page_digest.hex"}
    require(len(enabled) == len(set(enabled)) and set(enabled) == set(expected) - extras,
            "project file list")
    pages = [sha256(model[i:i+4096]).hexdigest() for i in range(0, len(model), 4096)]
    require(len(pages) == 768 and files["page_digest.hex"].decode().splitlines() == pages,
            "model page digests")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vendor", type=Path, help="directory with the four external files")
    parser.add_argument("--stage", type=Path, help="new build directory outside the repository")
    args = parser.parse_args()
    if args.stage and (not args.vendor or args.stage.resolve().is_relative_to(DEMO.parents[1])):
        parser.error("--stage requires --vendor and a destination outside the repository")
    files = verify(args.vendor)
    print("Verified 24 published inputs, four vendor pins, 768 model pages and the FPGA image.")
    if args.vendor:
        print("Verified all four vendor files.")
    if args.stage:
        args.stage.mkdir(exist_ok=False)
        for name, data in files.items():
            with (args.stage / name).open("xb") as output:
                output.write(data)
        print("Staged 28 inputs in", args.stage)


if __name__ == "__main__":
    main()
