"""Check a proposed SimpleStories policy and token request against one reviewed example."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
DEMO = HERE.parents[2] / "demos/simplestories-v2-5m"
REFERENCE = DEMO / "reference/seeded-sampling"
VARIANT = DEMO / "variants/seeded-sampling"
PROFILE = HERE / "profile-v1.json"
PROFILE_SHA = "81ab92c67307697a3a02ec1f8930dc707307fd561dc40b8cd897aeae0e34820e"
CAPTURE_SHA = "c732062231854a54ab85ee2a53ca2a9d3994a19d17faed3ef409a6e0202eb401"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON field")
    return obj


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def canonical_hash(obj):
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256((text + "\n").encode("ascii")).hexdigest()


def checked(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, f"changed file {path.name}")
    return raw


def check_profile(candidate):
    require(canonical_hash(candidate) == PROFILE_SHA,
            "profile differs from v1, new approval and capacity review required")


def check_request(profile, request):
    require(type(request) is dict and set(request) == {
        "prompt_ids", "steps", "temperature_code", "seed_hex"}, "unexpected request schema")
    session = profile["session"]
    ids = request["prompt_ids"]
    require(type(ids) is list and 1 <= len(ids) <= session["max_prompt_tokens"]
            and all(type(i) is int and 0 <= i < session["vocabulary_size"] for i in ids),
            "invalid prompt IDs or length")
    steps = request["steps"]
    require(type(steps) is int and 1 <= steps <= session["max_steps"]
            and len(ids) + steps <= session["tape_slots"], "step or tape limit")
    code = request["temperature_code"]
    require(type(code) is int and code in profile["decoding"]["allowed_codes"],
            "temperature outside the approved subset")
    seed = request["seed_hex"]
    require(type(seed) is str and re.fullmatch("[0-9a-f]{32}", seed),
            "expected 32 lowercase hexadecimal seed digits")


def check_release(pins):
    tok = json.loads(checked(DEMO / "host-app/assets/tokenizer.json", pins["tokenizer"]))
    vocab = tok["model"]["vocab"]
    require(tok["model"]["type"] == "WordPiece" and vocab["around"] == 378
            and sorted(vocab.values()) == list(range(4019)), "token map changed")
    prebuilt = DEMO / "prebuilt/seeded-sampling"
    build = read(prebuilt / "BUILD.json")
    checked(prebuilt / "project/impl/pnr/shared_product.fs", pins["fpga_image"])
    inventory = read(DEMO / "host-app/hardware-inputs-seeded-sampling.json")
    require(build["image_sha256"] == pins["fpga_image"] and
            canonical_hash(inventory) == build["hardware_inputs_sha256"]
            == pins["hardware_inputs_canonical"], "native inventory or build identity changed")
    for name, digest in inventory.items():
        source = VARIANT / "hardware" / name
        if name.startswith("project/official/") and not source.exists():
            continue  # Four separately licensed vendor files have digest records only.
        checked(source, digest)

    model = checked(DEMO / "assets/board1-real-semantic-image2048.bin", pins["model_image"])
    pages = [hashlib.sha256(model[i:i + 4096].ljust(4096, b"\0")).hexdigest()
             for i in range(0, len(model), 4096)]
    rom = (VARIANT / "hardware/project/digests32.memh").read_text()
    require(len(pages) == 1774 and "".join(pages) == "".join(rom.split()), "page ROM mismatch")
    checked(DEMO / "tools/materialize_image.py", pins["layout_builder"])
    checked(VARIANT / "tools/sampler_oracle.py", pins["sampler"])
    # This inventory describes the numerical reference. Its historical FPGA
    # field is not the current board identity. Check the latter in the CLI record.
    ref = json.loads(checked(REFERENCE / "SOURCE.json", pins["integer_reference_inventory"]))
    require(ref["model_image_sha256"] == pins["model_image"], "reference model mismatch")
    for group, base in (("files", REFERENCE), ("package_inputs", DEMO)):
        for name, digest in ref[group].items():
            checked(base / name, digest)


def check_trials(profile):
    pins = profile["commitments_sha256"]
    path = VARIANT / "tools/settings_codec.py"
    checked(path, pins["wire_codec"])
    spec = importlib.util.spec_from_file_location("settings_codec", path)
    codec = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(codec)
    record = json.loads(checked(DEMO / "evidence/seeded-sampling/current-candidate-cli.json",
                                CAPTURE_SHA))
    campaign, = [c for c in record["campaigns"] if c["suite"] == "matched128"]
    require(campaign["physical_fpga"] is True
            and campaign["image_sha256"] == record["image_sha256"] == pins["fpga_image"]
            and record["hardware_inputs_sha256"] == pins["hardware_inputs_canonical"]
            and record["model_image_sha256"] == pins["model_image"], "wrong trial identity")
    seed = "99aabbccddeeff001122334455667788"
    for code, temp in enumerate(profile["decoding"]["temperatures_by_wire_code"]):
        name = f"reference/seeded-sampling/goldens/around128-t{code}-seed-a.json"
        golden = read(DEMO / name)
        tokens = golden["generated_tokens"]
        require(codec.temperature_code(temp) == code and golden["temperature"] == temp
                and golden["model_image_sha256"] == pins["model_image"]
                and golden["prompt_tokens"] == [378] and golden["seed"] == "0x" + seed
                and len(tokens) == 128 and golden["stop_at_eos"] is False, "wrong fixture")
        clear = codec.encode_legacy(2)
        for run in (1, 2):
            # The second measurement exercises CLEAR replay with retained settings.
            commands, replies = [clear], [(0x82, 0)]
            if run == 1:
                commands.append(codec.encode_settings(code, int(seed, 16)))
                replies.append((0x83, code))
            commands += [codec.encode_legacy(0, 378)] + [codec.encode_legacy(1)] * 128 + [clear]
            replies += [(0x80, 0)] + [(0x81, t) for t in tokens] + [(0x82, 0)]
            label = f"around128-t{code}-run{run}"
            trial, = [t for t in campaign["cases"] if t["label"] == label]
            wire = trial["wire"]
            require(trial["main_reference"]["path"] == name and trial["generated_tokens"] == tokens
                    and len(wire) == 2 * len(commands), f"wrong record for {label}")
            for i, command in enumerate(commands):
                tx, rx = wire[2*i:2*i+2]
                response = codec.decode_response(bytes.fromhex(rx["frame_hex"]))
                require(tx["direction"] == "tx" and rx["direction"] == "rx"
                        and tx["frame_hex"] == command.hex()
                        and (response.kind, response.operand) == replies[i], f"{label} command {i}")
        decision = "in" if code in profile["decoding"]["allowed_codes"] else "outside"
        print(f"Code {code}, temperature {temp}, first IDs {tokens[:3]}, {decision} policy")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, default=PROFILE)
    parser.add_argument("--request", type=Path, default=HERE / "allowed.json")
    args = parser.parse_args()
    profile = read(args.candidate)
    check_profile(profile)
    check_request(profile, read(args.request))
    check_release(profile["commitments_sha256"])
    check_trials(profile)
    print("PASS offline profile and request, 1,774 pages and 8 recorded trials checked")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"FAIL {exc}")
