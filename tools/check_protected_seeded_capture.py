#!/usr/bin/env python3
"""Replay the protected seeded image's saved Tang token and SETTINGS exchanges."""

import hashlib
import json
from pathlib import Path
import runpy


REPO = Path(__file__).resolve().parents[1]
HERE = REPO / 'evidence/simplestories-tang-protected-seeded-board'
DEMO = REPO / 'demos/simplestories-v2-5m'
PROTOCOL = DEMO / 'host-app/sampling_protocol.py'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_bytes())


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def check_frames(capture, protocol):
    need(set(capture) == {"schema", "phases"} and capture["schema"] == "simplestories-protected-seeded-board-uart-v1",
         "Unexpected capture format")
    codec = protocol["codec"]

    def command(opcode, value, kind, operand=0):
        return codec.encode_legacy(opcode, value), kind, operand

    clear = command(2, 0, 0x82)
    prompt = command(0, 378, 0x80)
    greedy_tokens = [200, 15, 103, 200]
    greedy = [clear, prompt] + [command(1, 0, 0x81, token) for token in greedy_tokens[:3]]
    greedy += [clear, prompt, command(1, 0, 0x81, greedy_tokens[3]), clear]
    temperature = codec.temperature_code("1")
    seeded_tokens = list(protocol["SEQUENCES"][temperature])
    accepted = codec.encode_settings(temperature, protocol["SEED_A"]), 0x83, temperature
    rejected = codec.encode_settings(codec.temperature_code("0"), protocol["SEED_B"]), 0xC3, 0
    sampled = [command(1, 0, 0x81, token) for token in seeded_tokens]
    seeded = [accepted, prompt, rejected] + sampled + [clear, prompt] + sampled + [clear]
    expected = {"seeded_image_default": greedy, "seeded_image_sample": seeded}
    need(set(expected) <= set(capture["phases"]), "Missing protected seeded phase")
    commands, tx_bytes, rx_bytes = 0, 0, 0
    for phase, script in expected.items():
        observed = capture["phases"][phase]
        need(len(script) == len(observed), f"{phase} has the wrong number of exchanges")
        for index, (event, (tx, kind, operand)) in enumerate(zip(observed, script), 1):
            need(set(event) == {"tx", "rx"}, "Unexpected capture fields")
            raw_tx, raw_rx = bytes.fromhex(event["tx"]), bytes.fromhex(event["rx"])
            need(raw_tx == tx, f"{phase} command {index} changed")
            response = codec.decode_response(raw_rx)
            need((response.kind, response.operand) == (kind, operand), f"{phase} reply {index} changed")
            commands += 1
            tx_bytes += len(raw_tx)
            rx_bytes += len(raw_rx)
    need((commands, tx_bytes, rx_bytes) == (21, 135, 105), "Incorrect wire totals")
    return {"commands_and_replies": commands, "request_bytes": tx_bytes, "reply_bytes": rx_bytes,
            "settings_request_bytes": [len(accepted[0]), len(rejected[0])],
            "accepted_temperature": "1", "accepted_temperature_operand": temperature,
            "nonempty_tape_settings_reply": {"code": 0xC3, "operand": 0},
            "seeded_image_default": greedy_tokens,
            "sample_before_clear": seeded_tokens, "sample_after_clear": seeded_tokens,
            "settings_reissued_after_clear": False}


def main():
    # The complete raw files are immutable. Check only the two phases on this image.
    for name, digest in {
        'COMMON-SPEED.json': '47a71115df263867f12cd038ff063f6012fb67d5e5e41f85d207179d91c60748',
        'IMAGE-SOURCE.json': 'b5f02c4e7fc030f54ddd85fc372b66928dfcad8518e3ff09167120bc7ad70fbd',
        'UART-TRACE.json': '18f9634766063d2d07bdd11b3cc20ef66f29c1b573669cccae9cdf39ef7c85cb',
    }.items():
        need(sha(HERE / name) == digest, f'Changed evidence member {name}')
    identities = load(HERE / 'IMAGE-SOURCE.json')
    folder = DEMO / 'prebuilt/protected-seeded-sampling'
    receipt = load(folder / 'RELEASE.json')
    need(sha(folder / 'RELEASE.json') == '88c664709c8ac7c6c3b435c0368c773bee3838ed121df816be5659cb2eb85f51',
         'Wrong protected seeded release')
    need(receipt['image'] == identities['image_and_model_identities']['candidate']
         and sha(folder / receipt['image_relative_path']) == receipt['image']['sha256'],
         'Wrong protected seeded image')
    for path in (DEMO / receipt['model_relative_path'], DEMO / 'reference/seeded-sampling/settings_codec.py'):
        pin, = [p for n, p in identities['public_inputs'].items() if Path(n).name == path.name]
        need(path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256'], f'Changed input {path.name}')
    need(sha(PROTOCOL) == '8a68f65ed5ca4f5dec20425f7c024a99db69fafb87b14f62b0135d59527fcfc1',
         'Changed sampling protocol')
    old_name, = [n for n in identities['public_inputs'] if n.endswith('/settings_codec.py')]
    recorded = PROTOCOL.read_bytes().replace(b'reference/seeded-sampling/settings_codec.py',
                                              old_name.split('/', 2)[2].encode())
    pin = identities['public_inputs'][PROTOCOL.relative_to(REPO).as_posix()]
    need({'bytes': len(recorded), 'sha256': hashlib.sha256(recorded).hexdigest()} == pin,
         'Sampling protocol changed beyond the codec location')
    result = check_frames(load(HERE / "UART-TRACE.json"), runpy.run_path(str(PROTOCOL)))
    print(json.dumps({"passed": True, "scope": "recorded host UART and source-pinned public fixtures", **result},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
