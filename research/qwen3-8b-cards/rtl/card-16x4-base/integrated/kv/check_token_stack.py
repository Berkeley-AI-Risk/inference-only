"""Check one continuous native path through Qwen decoder layers, final norm, head and token ring."""
import argparse
from hashlib import sha256
import hmac
import json
import os
from pathlib import Path
import struct
import subprocess

from check_decoder_layer import FLITS_PER_LANE, verify_links
from check_residual import trained_inputs, require

LAYER_WIRE_BYTES = 16 * FLITS_PER_LANE * 33
HEAD_WIRE_BYTES = 16 * 14 * 33


def verify_winners(raw, row, generation, tape=0):
    """Decode each real 256-bit transfer, including its sender, recipient and originating rank."""
    require(len(raw) == HEAD_WIRE_BYTES, "winner capture length")
    lanes = [[] for _ in range(16)]
    for index in range(0, len(raw), 33):
        lane = raw[index]
        require(lane < 16, "bad winner lane")
        lanes[lane].append(raw[index+1:index+33])
    key = b"".join((0x01020304 + i).to_bytes(4, "big") for i in reversed(range(8)))
    for lane, frames in enumerate(lanes):
        require(len(frames) == 14, "winner lane coverage")
        rank, reverse = divmod(lane, 2)
        hop = -1 if reverse else 1
        for phase in range(7):
            origin = (rank - phase*hop) % 8
            local = row["ranks"][origin]
            payload = struct.pack("<II24x", local["winner_token"], local["winner_bf16"] << 16)
            header = struct.pack("<HHBBBBBBHHH", generation & 65535, row["position"] | (tape << 15), 36, 4, phase,
                                 rank, (rank+hop) % 8, origin, 0, 32, generation >> 16)
            require(frames[2*phase:2*phase+2] == [header+hmac.digest(key, header+payload, "sha256")[:16],payload],
                    ("winner frame", lane, phase))
    return {"frames": 112, "transfer_sha256": sha256(raw).hexdigest()}


def run(root, binary, folder, depth, reference, service, scalar=False, resident=False, bringup=False):
    require(not scalar or (service and depth==36), "scalar service configuration")
    require(not resident or scalar, "resident tapes require scalar service")
    require(not bringup or resident, "bringup requires resident tapes")
    model, metadata, rom, _, inputs, oracle, pin = trained_inputs(root)
    layout = json.loads((model.parent / "layout.json").read_bytes())
    first_layer = 36 - depth
    require(depth in (1, 36) and len(inputs) == 2, "two-position fixture")
    if first_layer:
        require(reference is not None, "the final layer requires both dense layer 34 residuals")
        for pos in range(2):
            x = (reference / f"position-{pos}.bin").read_bytes()
            require(len(x) == 8192 and sha256(x).hexdigest() == oracle["steps"][pos]["boundaries"]["model.layers.34"],
                    "injected residual differs from dense layer 34")
    heads = json.loads((Path(__file__).resolve().parents[1]/"attention/final-head.json").read_bytes())
    require(heads["oracle_sha256"] == pin, "local winners reference identity")
    folder.mkdir(parents=True, exist_ok=False)
    descriptions = []
    for layer in range(first_layer, 36):
        matrices = {m["kind"]: m for m in layout["matrices"] if m["layer"] == layer}
        vectors = {v["kind"]: v["offset"] for v in layout["vectors"] if v["layer"] == layer}
        weights = [matrices[k][field] for k in range(7) for field in ("codes_offset", "scales_offset")]
        if layer == first_layer:
            offsets = [vectors[0], layout["embedding"]["offset"], layout["rotary"]["offset"],
                       *weights[:6], vectors[1], vectors[2], *weights[6:], vectors[3]]
        else:
            descriptions.append([*(vectors[i] for i in (0, 1, 2, 3)), *weights])
    cmd = [binary, model, metadata, folder, *map(str, offsets)]
    if depth > 1:
        layout_file = folder / "offsets.txt"
        layout_file.write_text("".join(" ".join(map(str, row))+"\n" for row in descriptions))
        cmd.append(layout_file)
    norm, = [v for v in layout["vectors"] if v["kind"] == 4]
    vocab, = [m for m in layout["matrices"] if m["kind"] == 7]
    cmd.extend([str(norm["offset"]), str(vocab["codes_offset"]), str(vocab["scales_offset"]),reference or folder])
    jobs = {}
    env = os.environ.copy()
    env.pop("QWEN_RESIDENT_BRINGUP", None)
    if bringup:
        env["QWEN_RESIDENT_BRINGUP"] = "1"
    with subprocess.Popen(cmd, cwd=rom, env=env, text=True, stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            name, *numbers = line.split()
            require(name not in jobs and len(numbers) == 5, line)
            clocks, writes, reads, flits, held = map(int, numbers)
            pos = int(name == "second")
            tape = int(resident and name in ("first", "second", "parked-clear"))
            generation = 65538 if resident and name == "other" else 65537
            embedding_control = name in ("corrupt-embedding","clear-embedding","active-clear","parked-clear")
            if embedding_control:
                require(service and (writes,reads,flits,held)==(0,0,0,0), (name,"work after refused embedding"))
            else:
                require(writes == 8*depth and reads == 8*depth*(pos+1), (name, "K/V traffic"))
            result = dict(clocks=clocks, writes=writes, reads=reads, flits=flits, held=held)
            if name in ("first", "second", "other"):
                expected = oracle["steps"][pos]
                require(held >= 17 and flits==16*(depth*FLITS_PER_LANE+14), (name,"delivery traffic"))
                rows = []
                with (folder / (name + ".wire")).open("rb") as wire:
                    for layer in range(first_layer, 36):
                        exchanges = verify_links(wire.read(LAYER_WIRE_BYTES),expected["boundaries"],generation,pos | (tape << 15),0,layer)
                        rows.append(dict(layer=layer, exchanges=exchanges))
                        if layer < 35:
                            digest = expected["boundaries"][f"model.layers.{layer}"]
                            for rank in range(8):
                                value = (folder / f"{name}-to-{layer+1}-{rank}.bin").read_bytes()
                                require(len(value)==8192 and sha256(value).hexdigest()==digest,
                                        (pos,layer,rank,"internal residual"))
                            rows[-1]["eight_residual_sha256"] = digest
                    result["winner_exchange"] = verify_winners(wire.read(HEAD_WIRE_BYTES),heads["positions"][pos],generation,tape)
                    require(not wire.read(1),"extra trailing wire data")
                token = expected["token"]
                for rank in range(8):
                    require((folder / f"{name}-{rank}.bin").read_bytes() == struct.pack("<I12x",token),
                            (pos,rank,"published token"))
                visible, retired, finish = map(int,(folder / (name + ".times")).read_text().split())
                require(0 < visible < retired < finish and finish == clocks, (name,"token timing"))
                if service:
                    submitted, ordinal, last_word = map(int,(folder/(name+".embedding")).read_text().split())
                    require((submitted,ordinal)==(inputs[pos],pos) and 0<last_word<visible,"embedding readback")
                    result.update(input_token=submitted,embedding_clocks=last_word)
                result.update(token=token,first_visible_clocks=visible,last_accepted_clocks=retired,layers=rows)
                if scalar:
                    published, clock, *owner = map(int, (folder / (name+".public-token")).read_text().split())
                    require(owner == ([tape] if resident else []), (name, "public tape identity"))
                    if resident:
                        result["result_tape"] = tape
                    require(published == expected["token"] and clock == retired, (name, "scalar result handshake"))
                    result["public_token"] = published
                    result["public_handshake_cycle"] = clock
                print(f"{name}: all {depth} layers and all eight published tokens ({token}) checked",flush=True)
            elif embedding_control:
                require((folder/(name+".wire")).stat().st_size==0 and not list(folder.glob(name+"-*.bin")),
                        (name,"output upon invalidation"))
                require(not (folder/(name+".public-token")).exists(), (name, "unexpected public token"))
                if name == "parked-clear":
                    submitted, ordinal, end = map(int,(folder/(name+".embedding")).read_text().split())
                    require((submitted,ordinal)==(inputs[0],0) and 0 < end <= clocks, "surviving embedding")
                    result.update(input_token=submitted, embedding_clocks=end)
            else:
                require(depth==1 and name in ("old-winner-frame","withdraw-winner"),name)
                require(not list(folder.glob(name+"-*.bin")),(name,"unexpected token"))
                if name=="old-winner-frame":
                    require(16*FLITS_PER_LANE < flits < 16*(FLITS_PER_LANE+14) and held == 0, "replay timing")
                else:
                    require(flits == 16*(FLITS_PER_LANE+14) and held == 9, "held-token withdrawal")
            jobs[name]=result
            (folder / "checked.json").write_text(json.dumps(jobs,indent=2)+"\n")
        require(proc.wait() == 0, "native token run failed")
    if resident:
        expected_jobs = ["active-clear", "parked-clear"] if bringup else ["active-clear", "first", "other", "second"]
    else:
        expected_jobs = (["corrupt-embedding","clear-embedding"] if service else []) + ["first","second"]
        if depth == 1:
            expected_jobs += ["old-winner-frame","withdraw-winner"]
    require(list(jobs) == expected_jobs, "missing native cases")
    return dict(oracle_sha256=pin,authenticated_token_input=service,depth=depth,first_layer=first_layer,jobs=jobs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("root", "binary", "folder", "receipt"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--depth",type=int,choices=(1,36),required=True)
    parser.add_argument("--reference",type=Path)
    parser.add_argument("--service",action="store_true",help="Require typed token admission and embedding controls")
    parser.add_argument("--scalar",action="store_true",help="Check the single physical-group public result handshake")
    parser.add_argument("--resident",action="store_true",help="Check public token ownership for two resident tapes")
    parser.add_argument("--bringup",action="store_true",help="Stop after active and parked CLEAR embedding tests")
    args = parser.parse_args()
    checked=run(args.root.resolve(),args.binary.resolve(),args.folder.resolve(),args.depth,
                args.reference.resolve() if args.reference else None,args.service,args.scalar,args.resident,args.bringup)
    args.receipt.write_text(json.dumps(checked,indent=2)+"\n")
