"""Fault and CLEAR arms of the encrypted clocked serving group (internal review, card integrator).

Runs a binary built from test_group_arms.cpp with QWEN_ARM set:
  far-page   one bit of a weight burst on the last bank of die RANKS/2 is flipped during layer 2;
             the card must fault, publish nothing, hold the fault until CLEAR, rebind after CLEAR;
  clear-mid  the client issues CLEAR during layer 2; the card must stop without a fault and rebind.
  fault-zero far-page's port error on a QWEN_FAULT_PROBE build, and between the fault and CLEAR every weight
             port of die RANKS/2 holds zero opener key state and zero packed_data, revoked 1, permit 0;
  kv-zero    the same with one bit flipped in a K/V record read beat of die RANKS/2 (a die-internal error).
In both arms the same public input is then replayed on the rebound card to the layer-0 stop, and
every layer-0 residual (before and after) is checked against the dense reference on every die.

usage: run_arm.py --arm far-page|clear-mid|fault-zero|kv-zero --ranks R --sealed SEALED PRIVATE BINARY OUTPUT ROM
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "kv"))
from check_residual import trained_inputs, require
from check_decoder_layer import flits_per_lane


def main(a):
    ranks = a.ranks
    per_lane = flits_per_lane(ranks)
    all_ranks = (1 << ranks) - 1
    image, metadata, _, offsets, inputs, oracle, pin = trained_inputs(a.private)
    a.output.mkdir(parents=True, exist_ok=False)
    receipt = json.loads((a.sealed/"sealed.json").read_bytes())
    for name, digest in (("weights.bin", "ciphertext_sha256"), ("roots-tags.bin", "tag_table_sha256")):
        check = hashlib.sha256()
        with (a.sealed/name).open("rb") as f:
            while chunk := f.read(4 << 20):
                check.update(chunk)
        require(check.hexdigest() == receipt[digest], name)
    build = json.loads((a.binary.parent.parent/"signed-build.json").read_bytes())
    require(build["top"] == "qwen_clocked_serving_group" and int(build.get("ranks", 8)) == ranks and
            build.get("harness") == "test_group_arms.cpp" and build.get("encrypted_weights") and
            hashlib.sha256(a.binary.read_bytes()).hexdigest() == build["binary_sha256"], "arm binary identity")
    expected = [step["token"] for step in oracle["steps"][:2]]
    args = [a.binary, image, metadata, a.output, str(offsets[1]), str(inputs[0]), *map(str, expected),
            a.sealed/"weights.bin", a.sealed/"roots-tags.bin", a.sealed/"card-key.bin"]
    goal0 = oracle["steps"][0]["boundaries"]

    def residual(prefix, layer):
        for rank in range(ranks):
            with (a.output/f"{prefix}position-0-rank-{rank}.bin").open("rb") as f:
                f.seek(8192*layer)
                data = f.read(8192)
            require(len(data) == 8192 and hashlib.sha256(data).hexdigest() == goal0[f"model.layers.{layer}"],
                    (prefix, layer, rank, "trained residual"))
        return goal0[f"model.layers.{layer}"]

    env = os.environ.copy()
    env.pop("QWEN_STOP_AFTER_LAYER0", None)
    env["QWEN_ARM"] = a.arm
    faulting, zeroing = ("far-page", "fault-zero", "kv-zero"), ("fault-zero", "kv-zero")
    phase = "first"          # first -> armed -> settled -> rebound
    grants, commands, boundaries, keys, events = [], [], [], [], {}
    key_mask = 0
    stop = None
    with subprocess.Popen(args, cwd=a.rom, env=env, text=True, stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            word, *rest = line.split()
            if word == "PASS" and line.startswith("PASS signed Home lease "):
                require(int(rest[3]) == len(grants), "ordered grants")
                grants.append(int(rest[-1]))
            elif word == "WEIGHT_KEYS":
                accepted, present, when = map(int, rest)
                if phase != "first" and key_mask == all_ranks:
                    require("ARM_CLEAR" in events, "key delivery before CLEAR")
                    key_mask = 0     # fresh rank sessions after CLEAR: the keys are delivered again
                require(0 < accepted <= all_ranks and not (key_mask & accepted) and present == (key_mask | accepted), "rank key delivery")
                key_mask = present
                keys.append(dict(phase=phase, accepted=accepted, present=present, clock=when))
            elif word == "COMMAND":
                commands.append(dict(operation=int(rest[0]), value=int(rest[1]), clock=int(rest[3]), phase=phase))
            elif word == "BOUNDARY":
                pos, layer, clock = map(int, rest)
                require(pos == 0, "position")
                if phase == "first":
                    require(layer == len(boundaries), "boundary order")
                    boundaries.append(dict(layer=layer, clock=clock, sha256=residual("", layer)))
                else:
                    require(phase == "rebound" and layer == 0 and "rerun_boundary" not in events, "replay boundary")
                    events["rerun_boundary"] = dict(layer=0, clock=clock, sha256=residual("rerun-", 0))
            elif word.startswith("ARM_"):
                events.setdefault(word, []).append(line.split()[1:])
                if word == "ARM_TRIGGER":
                    require(phase == "first" and len(boundaries) == 2 and rest[0] == a.arm, "trigger")
                    phase = "armed"
                elif word == "ARM_SETTLED":
                    require(phase == "armed", "settle order"); phase = "settled"
                elif word == "ARM_REBOUND":
                    require(phase == "settled", "rebind order"); phase = "rebound"
                elif word == "ARM_FAULT":
                    require(a.arm in faulting and phase == "armed" and "ARM_DAMAGE_TAKEN" in events, "fault")
                elif word == "ARM_ZERO_OK":
                    require(a.arm in zeroing and phase == "settled" and "ARM_ZERO_PRE" in events and int(rest[3]) >= 1000, "zero probe")
                elif word == "ARM_ZERO_RELEASED":
                    require(a.arm in zeroing and phase == "rebound" and rest[2:] == ["revoked", "0", "permit", "1"], "release")
            elif word == "LAYER0_STOP":
                pos, token, clocks, flits, writes, reads, raw, meta = map(int, rest)
                require(phase == "rebound" and "rerun_boundary" in events and clocks == events["rerun_boundary"]["clock"], "stop")
                require((flits, writes, reads) == (2*ranks*per_lane, ranks, ranks), "replay link or K/V traffic")
                stop = dict(clocks=clocks, link_flits=flits, record_writes=writes, record_reads=reads,
                            payload_bytes=raw, metadata_bytes=meta)
            elif word == "TOKEN":
                require(False, "a token was published in an arm")
        code = proc.wait()
    require(code == 0 and stop is not None and key_mask == all_ranks, "terminal arm result")
    require(len(grants) == ranks, "grants")
    ops = [(c["operation"], c["value"]) for c in commands]
    require(ops == [(0, inputs[0]), (1, 151935), (2, 151935), (0, inputs[0]), (1, 151935)], "public command transcript")
    require(("ARM_FAULT" in events) == (a.arm in faulting), "fault presence")
    require(all((w in events) == (a.arm in zeroing) for w in ("ARM_ZERO_VIEWS", "ARM_ZERO_PRE", "ARM_ZERO_OK", "ARM_ZERO_RELEASED")), "zero probe presence")
    require("ARM_ZERO_FAIL" not in events, "zero probe failure")
    result = dict(arm=a.arm, ranks=ranks, oracle_sha256=pin, signed_build=build, home_grant_clocks=grants,
                  weight_keys=keys, public_commands=commands, boundaries_before=boundaries,
                  events={k: v for k, v in events.items()}, replay_layer0_stop=stop,
                  replay_layer0_residual_on_all_ranks=events["rerun_boundary"]["sha256"], encrypted_image=receipt)
    (a.output/"result.json").write_text(json.dumps(result, indent=2)+"\n")
    print(f"ARM_RESULT_OK {a.arm} ranks {ranks}", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--arm", choices=("far-page", "clear-mid", "fault-zero", "kv-zero"), required=True)
    p.add_argument("--ranks", type=int, choices=(8, 16), default=8)
    p.add_argument("--sealed", type=Path, required=True)
    for key in ("private", "binary", "output", "rom"):
        p.add_argument(key, type=Path)
    a = p.parse_args()
    for key in ("private", "binary", "output", "rom", "sealed"):
        setattr(a, key, getattr(a, key).resolve())
    main(a)
