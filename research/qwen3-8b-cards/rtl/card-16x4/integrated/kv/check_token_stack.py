"""Check one continuous native path through Qwen decoder layers, final norm, head and token ring."""
import argparse
from hashlib import sha256
import hmac
import json
import os
from pathlib import Path
import struct
import subprocess

from check_decoder_layer import WIDTH_CODE, flits_per_lane, verify_links
from peer_gcm import open_frame, open_record
from check_residual import trained_inputs, require

FLITS_PER_LANE = flits_per_lane(8)
LAYER_WIRE_BYTES = 16 * FLITS_PER_LANE * 33
HEAD_WIRE_BYTES = 16 * 14 * 33


def head_wire_bytes(ranks=8):
    """Winner exchange: 2*ranks lanes, ranks-1 phases of one header and one payload flit each."""
    return 2 * ranks * 2 * (ranks - 1) * 33


def verify_records(raw, generation, tape, ranks, boundaries=None):
    """Layer-0, position-0 K/V records as the record memory holds them at the layer-0 stop.

    Each record is header, 16 zero bytes, 128 Key and 128 Value BF16 words and an HMAC-SHA256 tag
    under the rank's own record key. A sixteen-rank card keeps key/value head h on ranks 2h and
    2h+1; the two copies must hold the same Key and Value.
    """
    rank_bits = {8: 3, 16: 4}[ranks]
    require(len(raw) == ranks * 584, "record capture length")
    heads = {}
    for rank in range(ranks):
        entry = raw[584*rank:584*(rank+1)]
        address, packet = int.from_bytes(entry[:8], "little"), entry[8:]
        require(address == (((tape << rank_bits) | rank) << 31), (rank, "record address"))
        header = struct.pack("<4I", generation, 0, (tape << rank_bits) | rank, 0)
        key = b"".join((0x10203040 + 8*rank + i).to_bytes(4, "big") for i in reversed(range(8)))
        try:
            payload = open_record(key, header, packet, generation, (tape << rank_bits) | rank, 0, 0)
        except Exception:
            require(False, (rank, "GCM record"))
        require(payload != packet[32:544], (rank, "K/V record stored in clear"))
        head = rank // (ranks // 8)
        require(heads.setdefault(head, payload) == payload, (rank, "K/V replica disagreement"))
    require(sorted(heads) == list(range(8)), "key/value head coverage")
    keys = b"".join(heads[h][:256] for h in range(8))
    values = b"".join(heads[h][256:] for h in range(8))
    result = {"records": ranks, "copies_per_head": ranks // 8,
              "keys_sha256": sha256(keys).hexdigest(), "values_sha256": sha256(values).hexdigest()}
    if boundaries is not None:
        # Recorded, not required: the dense reference stores the same tensors in its own coordinate order.
        result["keys_equal_dense_k_rotary"] = result["keys_sha256"] == boundaries.get("model.layers.0.self_attn.k_rotary")
        result["values_equal_dense_v_proj"] = result["values_sha256"] == boundaries.get("model.layers.0.self_attn.v_proj")
    return result


def verify_winners(raw, row, generation, tape=0, ranks=8, sequence=0):
    """Decode each real 256-bit transfer, including its sender, recipient and originating rank."""
    require(len(raw) == head_wire_bytes(ranks) and len(row["ranks"]) == ranks, "winner capture length")
    lanes = [[] for _ in range(2 * ranks)]
    for index in range(0, len(raw), 33):
        lane = raw[index]
        require(lane < 2 * ranks, "bad winner lane")
        lanes[lane].append(raw[index+1:index+33])
    key = b"".join((0x01020304 + i).to_bytes(4, "big") for i in reversed(range(8)))
    for lane, frames in enumerate(lanes):
        require(len(frames) == 2 * (ranks - 1), "winner lane coverage")
        rank, reverse = divmod(lane, 2)
        hop = -1 if reverse else 1
        for phase in range(ranks - 1):
            origin = (rank - phase*hop) % ranks
            local = row["ranks"][origin]
            payload = struct.pack("<II24x", local["winner_token"], local["winner_bf16"] << 16)
            header = struct.pack("<HHBBBBBBHHH", generation & 65535, row["position"] | (tape << 15), 36, WIDTH_CODE[ranks] | 4, phase,
                                 rank, (rank+hop) % ranks, origin, 0, 32, generation >> 16)
            head, cipher = frames[2*phase:2*phase+2]
            require(head[:16] == header, ("winner header", lane, phase))
            try:
                plain = open_frame(key, header, head[16:], cipher, sender=rank, receiver=(rank+hop) % ranks,
                                   generation=generation, position=row["position"] | (tape << 15), layer=36,
                                   stage=WIDTH_CODE[ranks] | 4, phase=phase, origin=origin, byte_offset=0,
                                   sequence=sequence)
            except Exception:
                require(False, ("winner GCM tag", lane, phase))
            require(plain == payload and cipher != payload, ("winner frame", lane, phase))
    return {"frames": 2 * ranks * (ranks - 1), "transfer_sha256": sha256(raw).hexdigest()}


# internal review link-attack suite (QWEN_LINK_ATTACKS): job name and the generation it was bound with.
LINK_ATTACKS = dict([("alter-body", 65537), ("replay-frame", 65539), ("splice-frame", 65540), ("stale-frame", 65541), ("stale-splice", 65542), ("clear-stall", 65543), ("after-clear", 65544)])


def run(root, binary, folder, depth, reference, service, scalar=False, resident=False, bringup=False,
        ranks=8, layer0_stop=False, attacks=False):
    require(not scalar or (service and depth==36), "scalar service configuration")
    require(not resident or scalar, "resident tapes require scalar service")
    require(not bringup or resident, "bringup requires resident tapes")
    require(ranks in (8, 16), "card ranks")
    require(not layer0_stop or (resident and not bringup), "the layer-0 stop is a resident service mode")
    require(not attacks or (resident and not bringup and not layer0_stop), "link attacks are a resident service mode")
    # The published-token check needs one local winner per rank: final-head.json holds eight, and
    # final-head-16.json sixteen (tools/make_winners16.py, internal review). The 16-rank full-token path
    # below has not been exercised by a 16-rank capture.
    per_lane = flits_per_lane(ranks)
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
    heads = json.loads((Path(__file__).resolve().parents[1]/("attention/final-head.json" if ranks == 8 else
                                                            f"attention/final-head-{ranks}.json")).read_bytes())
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
    env.pop("QWEN_STOP_AFTER_LAYER0", None)
    env.pop("QWEN_LINK_ATTACKS", None)
    if attacks:
        env["QWEN_LINK_ATTACKS"] = "1"
    if bringup:
        env["QWEN_RESIDENT_BRINGUP"] = "1"
    if layer0_stop:
        env["QWEN_STOP_AFTER_LAYER0"] = "1"
    with subprocess.Popen(cmd, cwd=rom, env=env, text=True, stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            name, *numbers = line.split()
            require(name not in jobs and len(numbers) == 5, line)
            clocks, writes, reads, flits, held = map(int, numbers)
            pos = int(name == "second")
            tape = int(resident and name in ("first", "second", "parked-clear"))
            generation = 65538 if resident and name == "other" else 65537
            # Job sequence of the tape's bind (qwen_compute_die job_numbers): "second" is tape 1's second job.
            sequence = 1 if resident and name == "second" else 0
            if attacks:
                require(name in LINK_ATTACKS, (name, "unexpected attack job"))
                tape, generation = 1, LINK_ATTACKS[name]
                sequence = 0
            stopped_job = (layer0_stop and name == "first") or (attacks and name == "after-clear")
            embedding_control = name in ("corrupt-embedding","clear-embedding","active-clear","parked-clear")
            if embedding_control:
                require(service and (writes,reads,flits,held)==(0,0,0,0), (name,"work after refused embedding"))
            elif attacks and not stopped_job:
                # A rejected frame must stop the card inside the layer-0 attention exchange, with no delivery.
                require(held == 0 and 0 < flits < 2*ranks*per_lane // 4, (name, "attack stopped outside the first exchange"))
                require(not list(folder.glob(name + "-*.bin")) and not (folder/(name+".public-token")).exists(),
                        (name, "output after a rejected frame"))
            elif layer0_stop or attacks:
                require(stopped_job and (writes, reads, flits, held) == (ranks, ranks, 2*ranks*per_lane, 0),
                        (name, "layer-0 traffic"))
            else:
                require(writes == ranks*depth and reads == ranks*depth*(pos+1), (name, "K/V traffic"))
            result = dict(clocks=clocks, writes=writes, reads=reads, flits=flits, held=held)
            if attacks and not stopped_job:
                result["rejected"] = True
            elif stopped_job:
                # The job ended when every die had taken back its complete layer-1 input.
                expected = oracle["steps"][0]
                wire = (folder / f"{name}.wire").read_bytes()
                exchanges = verify_links(wire, expected["boundaries"], generation, tape << 15, 0, 0, ranks)
                digest = expected["boundaries"]["model.layers.0"]
                for rank in range(ranks):
                    value = (folder / f"{name}-to-1-{rank}.bin").read_bytes()
                    require(len(value)==8192 and sha256(value).hexdigest()==digest, (rank, "layer-0 residual"))
                require(len(list(folder.glob(f"{name}-to-*.bin"))) == ranks and not list(folder.glob(f"{name}-[0-9]*.bin")),
                        "unexpected handoff or token files")
                submitted, ordinal, last_word = map(int, (folder/f"{name}.embedding").read_text().split())
                require((submitted, ordinal) == (inputs[0], 0) and 0 < last_word < clocks, "embedding readback")
                pages = [tuple(map(int, line.split())) for line in (folder/f"{name}.pages").read_text().splitlines()]
                require(len(pages) == 64 and all(0 < issued <= planned for issued, planned in pages), "bank page counts")
                result.update(input_token=submitted, embedding_clocks=last_word, ranks=ranks,
                              layers=[dict(layer=0, exchanges=exchanges, residual_copies=ranks, residual_sha256=digest)],
                              records=verify_records((folder/f"{name}.records").read_bytes(), generation, tape, ranks,
                                                     expected["boundaries"]),
                              pages_issued=sum(issued for issued, _ in pages),
                              pages_issued_per_bank=[issued for issued, _ in pages])
                require(not (folder/f"{name}.public-token").exists(), "token published before the stop")
                print(f"{name}: embedding, four layer-0 exchanges, {ranks} layer-0 residual copies and {ranks} K/V records checked",
                      flush=True)
            elif name in ("first", "second", "other"):
                expected = oracle["steps"][pos]
                require(held >= 17 and flits==2*ranks*(depth*per_lane+2*(ranks-1)), (name,"delivery traffic"))
                rows = []
                with (folder / (name + ".wire")).open("rb") as wire:
                    for layer in range(first_layer, 36):
                        exchanges = verify_links(wire.read(2*ranks*per_lane*33),expected["boundaries"],generation,pos | (tape << 15),0,layer,ranks,sequence)
                        rows.append(dict(layer=layer, exchanges=exchanges))
                        if layer < 35:
                            digest = expected["boundaries"][f"model.layers.{layer}"]
                            for rank in range(ranks):
                                value = (folder / f"{name}-to-{layer+1}-{rank}.bin").read_bytes()
                                require(len(value)==8192 and sha256(value).hexdigest()==digest,
                                        (pos,layer,rank,"internal residual"))
                            rows[-1]["eight_residual_sha256"] = digest
                    result["winner_exchange"] = verify_winners(wire.read(head_wire_bytes(ranks)),heads["positions"][pos],generation,tape,ranks,sequence)
                    require(not wire.read(1),"extra trailing wire data")
                token = expected["token"]
                for rank in range(ranks):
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
        expected_jobs = (["active-clear", "parked-clear"] if bringup else ["active-clear", "first"] if layer0_stop
                         else list(LINK_ATTACKS) if attacks else ["active-clear", "first", "other", "second"])
    else:
        expected_jobs = (["corrupt-embedding","clear-embedding"] if service else []) + ["first","second"]
        if depth == 1:
            expected_jobs += ["old-winner-frame","withdraw-winner"]
    require(list(jobs) == expected_jobs, "missing native cases")
    receipt = dict(oracle_sha256=pin,authenticated_token_input=service,depth=depth,first_layer=first_layer,jobs=jobs)
    if attacks:
        receipt["link_attacks"] = True
    if ranks != 8 or layer0_stop or attacks:
        # The eight-rank receipts of the existing modes keep their exact form.
        receipt.update(ranks=ranks, stopped_after_layer_0=layer0_stop or attacks)
    return receipt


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
    parser.add_argument("--ranks",type=int,choices=(8,16),default=8,help="Dies on the ring of the simulated card")
    parser.add_argument("--layer0-stop",action="store_true",
                        help="Stop the first clean job after layer 0 (QWEN_STOP_AFTER_LAYER0) and check that layer")
    parser.add_argument("--link-attacks",action="store_true",
                        help="Link attacks: altered, replayed and stale frames and CLEAR under stalls, then a layer-0 check")
    args = parser.parse_args()
    checked=run(args.root.resolve(),args.binary.resolve(),args.folder.resolve(),args.depth,
                args.reference.resolve() if args.reference else None,args.service,args.scalar,args.resident,args.bringup,
                args.ranks,args.layer0_stop,args.link_attacks)
    args.receipt.write_text(json.dumps(checked,indent=2)+"\n")
