"""Replay two dependent Qwen tokens over the burst memory interface of an 8- or 16-die card."""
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


def replay(private, binary, output, rom, signed=False, serving=False, prompt_pair=False, clocked=False, sealed=None, sampled=False,
           ranks=8, layer0_stop=False):
    if clocked and not serving:
        raise ValueError("the clocked binary requires --serving")
    require(ranks in (8, 16), "card ranks")
    require(not layer0_stop or (serving and not prompt_pair and not sampled), "the layer-0 stop is a serving-mode replay")
    per_lane = flits_per_lane(ranks)
    all_ranks = (1 << ranks) - 1
    stop = None
    image, metadata, _, offsets, inputs, oracle, pin = trained_inputs(private)
    output.mkdir(parents=True, exist_ok=False)
    expected = [step["token"] for step in oracle["steps"][:2]]
    if sampled:
        require(clocked and serving and not prompt_pair,"seeded dependent trajectory requires clocked token service")
        shot=Path(__file__).resolve().parents[2]/"sampling/results/clocked-oracle.json"
        data=shot.read_bytes()
        fixture=json.loads(data)
        require(fixture["dense_image"]==oracle["image"] and len(fixture["cases"])==2,"sampled image or length")
        first,second=fixture["cases"]
        require(first["input"]==inputs[0] and first["selected"]==second["input"] and
                all(first["layers"][i]==oracle["steps"][0]["boundaries"][f"model.layers.{i}"] for i in range(36)),
                "seeded first residual or dependent input")
        inputs=[c["input"] for c in fixture["cases"]]
        expected=[c["selected"] for c in fixture["cases"]]
        oracle={"steps":[{"boundaries":{f"model.layers.{i}":v for i,v in enumerate(c["layers"])}}
                         for c in fixture["cases"]]}
        pin=hashlib.sha256(data).hexdigest()
    args = [binary, image, metadata, output, str(offsets[1]), str(inputs[0]), *map(str, expected)]
    if sealed is not None:
        require(clocked and serving,"sealed fixture requires the signed independently clocked group")
        receipt=json.loads((sealed/"sealed.json").read_bytes())
        enrolled=json.loads((Path(__file__).resolve().parents[2]/"treaty/model-binding.json").read_bytes())
        require(receipt["model_sha256"]==enrolled["model_sha256"] and receipt["plaintext_bytes"]==image.stat().st_size,"sealed model identity")
        for name,digest in (("weights.bin","ciphertext_sha256"),("roots-tags.bin","tag_table_sha256")):
            check=hashlib.sha256()
            with (sealed/name).open("rb") as f:
                while chunk:=f.read(4<<20):check.update(chunk)
            require(check.hexdigest()==receipt[digest],name)
        args.extend([sealed/"weights.bin",sealed/"roots-tags.bin",sealed/"card-key.bin"])
    observations = []
    grants = []
    commands = []
    boundaries = []
    def check_layer(pos, layer, complete=False):
        goal = oracle["steps"][pos]["boundaries"][f"model.layers.{layer}"]
        for rank in range(ranks):
            path = output / f"position-{pos}-rank-{rank}.bin"
            if complete:
                require(path.stat().st_size == 35*8192, (path, "capture size"))
            with path.open("rb") as capture:
                capture.seek(8192 * layer)
                data=capture.read(8192)
                require(len(data)==8192 and hashlib.sha256(data).hexdigest()==goal,
                        (pos, layer, rank, "trained residual"))
        return goal
    if signed or serving:
        build=json.loads((binary.parent.parent/"signed-build.json").read_bytes())
        top = "qwen_serving_group" if serving else "authorized_burst_qwen_group"
        if clocked:
            top="qwen_clocked_serving_group"
        require(bool(build.get("sampled",False))==sampled,"wrong selection profile")
        require(int(build.get("ranks",8))==ranks,"wrong card shape")
        require(bool(build.get("encrypted_weights",False))==(sealed is not None),"wrong weight protection profile")
        require(build["top"]==top and hashlib.sha256(binary.read_bytes()).hexdigest()==build["binary_sha256"],"signed native binary identity")
    key_mask=0
    if prompt_pair:
        require(serving and "skip_prefix_head" in build,"need a serving binary with a known head policy")
        require(expected[0]==inputs[1],"second prompt token must match the reference history")
        args.append("prompt-skip" if build["skip_prefix_head"] else "prompt-full")
    env = os.environ.copy()
    env.pop("QWEN_STOP_AFTER_LAYER0", None)
    if layer0_stop:
        env["QWEN_STOP_AFTER_LAYER0"] = "1"
    with subprocess.Popen(args, cwd=rom, env=env, text=True, stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            if (signed or serving) and line.startswith("PASS signed Home lease "):
                _,_,_,_,rank,_,_,clock=line.split()
                require(int(rank)==len(grants) and (not grants or int(clock)>grants[-1]),"ordered signed grants")
                grants.append(int(clock))
            if line.startswith("WEIGHT_KEYS "):
                _,accepted,present,when=line.split()
                accepted,present,when=map(int,(accepted,present,when))
                require(sealed is not None and len(grants)==ranks and when>=grants[-1] and
                        0<accepted<=all_ranks and not (key_mask & accepted) and present==(key_mask|accepted),"rank key delivery")
                key_mask=present
            if serving and line.startswith("COMMAND "):
                _,operation,value,_,clock=line.split()
                require(len(grants)==ranks and int(clock)>grants[-1],"command before signed admission")
                require(not commands or int(clock)>commands[-1]["clock"],"command ordering")
                commands.append(dict(operation=int(operation),value=int(value),clock=int(clock)))
            if line.startswith("BOUNDARY "):
                _,pos,layer,clock=line.split()
                pos,layer,clock=map(int,(pos,layer,clock))
                require((pos,layer)==divmod(len(boundaries),35) and pos<2,"out-of-order layer receipt")
                require(clock>0 and (not layer or clock>boundaries[-1]["clock"]),"out-of-order boundary clock")
                boundaries.append(dict(position=pos,layer=layer,clock=clock,sha256=check_layer(pos,layer)))
                (output/"checked-boundaries.json").write_text(json.dumps(boundaries,indent=2)+"\n")
            if line.startswith("PREFIX "):
                _,pos,token,clocks,starts,flits,raw,meta=line.split()
                pos,token,clocks,starts,flits,raw,meta=map(int,(pos,token,clocks,starts,flits,raw,meta))
                require(prompt_pair and pos==0 and not observations and token==inputs[0] and clocks>0,"unexpected prefix")
                require(len(grants)==ranks and len(boundaries)==35,"incomplete prefix")
                require(starts==(0 if build["skip_prefix_head"] else ranks) and
                        flits==2*ranks*(36*per_lane+2*(ranks-1)*(starts//ranks)),"head or link count")
                observations.append(dict(position=0,submitted=token,public_token=None,completion=clocks,
                                         vocabulary_starts=starts,link_flits=flits,payload_bytes=raw,metadata_bytes=meta,
                                         residuals_on_all_eight=[check_layer(0,i,complete=True) for i in range(35)]))
                (output/"checked.json").write_text(json.dumps(observations,indent=2)+"\n")
            if line.startswith("LAYER0_STOP "):
                # The harness ended the first STEP when every die had taken back its layer-1 input.
                _,pos,token,clocks,flits,writes,reads,raw,meta=line.split()
                pos,token,clocks,flits,writes,reads,raw,meta=map(int,(pos,token,clocks,flits,writes,reads,raw,meta))
                require(layer0_stop and stop is None and pos==0 and token==inputs[0],"unexpected layer-0 stop")
                require(len(grants)==ranks and len(boundaries)==1 and clocks==boundaries[0]["clock"],"layer-0 boundary")
                require((flits,writes,reads)==(2*ranks*per_lane,ranks,ranks),"layer-0 link or K/V traffic")
                require([(c["operation"],c["value"]) for c in commands]==[(0,inputs[0]),(1,151935)],"public command transcript")
                stop=dict(position=0,submitted=token,clocks=clocks,link_flits=flits,record_writes=writes,record_reads=reads,
                          payload_bytes=raw,metadata_bytes=meta,ranks=ranks,
                          layer_0_residual_on_all_ranks=boundaries[0]["sha256"])
            if line.startswith("TOKEN "):
                if signed or serving:
                    require(len(grants)==ranks,"all signed grants precede public token")
                _, pos, submitted, result, visible, finish, dq, raw, meta = line.split()
                pos, submitted, result, visible, finish = map(int, (pos, submitted, result, visible, finish))
                if serving:
                    sequence=([(0,inputs[0]),(0,inputs[1]),(1,151935)] if prompt_pair else
                              [(0,inputs[0])]+[(1,151935)]*(pos+1))
                    require(not prompt_pair or pos==1,"private prefix exposed")
                    require([(c["operation"],c["value"]) for c in commands]==sequence,"public command transcript")
                require(pos == len(observations) and submitted == inputs[pos] and result == expected[pos]
                        and 0 < visible < finish, "dependent result and time")
                if serving or boundaries:
                    require(len(boundaries)==35*(pos+1),"missing live layer receipt")
                layer_hashes=[check_layer(pos,layer,complete=True) for layer in range(35)]
                observations.append(dict(position=pos, submitted=submitted, token=result, visible=visible,
                                         completion=finish, dq_bits=int(dq), payload_bytes=int(raw), metadata_bytes=int(meta),
                                         residuals_on_all_eight=layer_hashes))
                (output/"checked.json").write_text(json.dumps(observations,indent=2)+"\n")
        require(proc.wait() == 0 and (len(observations) == 2 if not layer0_stop else
                                      stop is not None and not observations), "terminal native result")
    result=dict(oracle_sha256=pin,positions=observations,prompt_pair=prompt_pair)
    if layer0_stop:
        result.update(stopped_after_layer_0=stop,boundaries=boundaries)
    if signed or serving:
        result.update(signed_build=build,home_grant_clocks=grants)
    if sealed is not None:
        require(key_mask==all_ranks,"incomplete rank key admission")
        result["encrypted_image"]=receipt
    if serving:
        require(len(commands)==(2 if layer0_stop else 3),"extra public command")
        result["public_commands"]=commands
    (output/"result.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument("--signed",action="store_true")
    mode.add_argument("--serving",action="store_true")
    p.add_argument("--clocked",action="store_true")
    p.add_argument("--sampled",action="store_true")
    p.add_argument("--sealed",type=Path,help="locally sealed simulation fixture for the encrypted build")
    p.add_argument("--prompt-pair",action="store_true",help="APPEND both reference inputs and issue one STEP")
    p.add_argument("--ranks",type=int,choices=(8,16),default=8,help="dies on the ring of the simulated card")
    p.add_argument("--layer0-stop",action="store_true",
                   help="stop the first STEP after layer 0 (QWEN_STOP_AFTER_LAYER0) and check that layer on every die")
    for key in ("private", "binary", "output", "rom"):
        p.add_argument(key,type=Path)
    args=p.parse_args()
    replay(args.private.resolve(), args.binary.resolve(), args.output.resolve(), args.rom.resolve(),args.signed,args.serving,args.prompt_pair,args.clocked,args.sealed.resolve() if args.sealed else None,args.sampled,
           args.ranks,args.layer0_stop)
