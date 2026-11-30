"""Replay two dependent Qwen tokens over the eight-die burst memory interface."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "kv"))
from check_residual import trained_inputs, require


def replay(private, binary, output, rom, signed=False, serving=False, prompt_pair=False, clocked=False, sealed=None, sampled=False):
    if clocked and not serving:
        raise ValueError("the clocked binary requires --serving")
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
        for rank in range(8):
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
        require(bool(build.get("encrypted_weights",False))==(sealed is not None),"wrong weight protection profile")
        require(build["top"]==top and hashlib.sha256(binary.read_bytes()).hexdigest()==build["binary_sha256"],"signed native binary identity")
    key_mask=0
    if prompt_pair:
        require(serving and "skip_prefix_head" in build,"need a serving binary with a known head policy")
        require(expected[0]==inputs[1],"second prompt token must match the reference history")
        args.append("prompt-skip" if build["skip_prefix_head"] else "prompt-full")
    with subprocess.Popen(args, cwd=rom, text=True, stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            if (signed or serving) and line.startswith("PASS signed Home lease "):
                _,_,_,_,rank,_,_,clock=line.split()
                require(int(rank)==len(grants) and (not grants or int(clock)>grants[-1]),"ordered signed grants")
                grants.append(int(clock))
            if line.startswith("WEIGHT_KEYS "):
                _,accepted,present,when=line.split()
                accepted,present,when=map(int,(accepted,present,when))
                require(sealed is not None and len(grants)==8 and when>=grants[-1] and
                        0<accepted<=255 and not (key_mask & accepted) and present==(key_mask|accepted),"rank key delivery")
                key_mask=present
            if serving and line.startswith("COMMAND "):
                _,operation,value,_,clock=line.split()
                require(len(grants)==8 and int(clock)>grants[-1],"command before signed admission")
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
                require(len(grants)==8 and len(boundaries)==35,"incomplete prefix")
                require(starts==(0 if build["skip_prefix_head"] else 8) and flits==16*(36*707+14*(starts//8)),"head or link count")
                observations.append(dict(position=0,submitted=token,public_token=None,completion=clocks,
                                         vocabulary_starts=starts,link_flits=flits,payload_bytes=raw,metadata_bytes=meta,
                                         residuals_on_all_eight=[check_layer(0,i,complete=True) for i in range(35)]))
                (output/"checked.json").write_text(json.dumps(observations,indent=2)+"\n")
            if line.startswith("TOKEN "):
                if signed or serving:
                    require(len(grants)==8,"all signed grants precede public token")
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
        require(proc.wait() == 0 and len(observations) == 2, "terminal native result")
    result=dict(oracle_sha256=pin,positions=observations,prompt_pair=prompt_pair)
    if signed or serving:
        result.update(signed_build=build,home_grant_clocks=grants)
    if sealed is not None:
        require(key_mask==255,"incomplete rank key admission")
        result["encrypted_image"]=receipt
    if serving:
        require(len(commands)==3,"extra public command")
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
    for key in ("private", "binary", "output", "rom"):
        p.add_argument(key,type=Path)
    args=p.parse_args()
    replay(args.private.resolve(), args.binary.resolve(), args.output.resolve(), args.rom.resolve(),args.signed,args.serving,args.prompt_pair,args.clocked,args.sealed.resolve() if args.sealed else None,args.sampled)
