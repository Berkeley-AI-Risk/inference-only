"""Compare direct residual-to-attention RTL with the frozen dense Qwen decoder."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

validation = Path(__file__).resolve().parents[2] / "memory-fabric/validation"
sys.path.insert(0, str(validation))
from replay import ARCHIVE, PREPARED_SHA, digest, require


def trained_inputs(root, prefix=None):
    archive = root / ARCHIVE
    manifest = archive / "PREPARED.json"
    require(digest(manifest) == PREPARED_SHA, "C65 manifest")
    pins = {Path(k).name: v["sha256"] for k, v in json.loads(manifest.read_bytes())["inputs_external"].items()}
    model_dir = root / "inputs/card-layout"
    model = model_dir / "model.bin"
    metadata = root / "inputs/card-layout/metadata-padded.bin"
    for path in (model, metadata):
        require(digest(path) == pins[path.name], path)
    rom = archive / "runtime-on16"
    require(digest(rom / "root-block-digests.hex") == "cd60b9ed6a56c9f61beddcb14c13c362382a7eb6c706724f262280983197635f", "model root ROM")
    layout = model_dir / "layout.json"
    require(digest(layout) == "47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a", "model layout")
    oracle = gzip.decompress((validation / "full-decoder/receipts/oracle.json.gz").read_bytes())
    oracle_sha = sha256(oracle).hexdigest()
    require(oracle_sha == "623dd37db4b2853dce5cef83203f33e7c064fafa20e48ffe28f70c74715572af", "dense oracle")
    oracle = json.loads(oracle)
    if prefix is not None:
        raw = (prefix / "oracle.json").read_bytes()
        oracle_sha = sha256(raw).hexdigest()
        require(oracle_sha == "45cde02da86b4483e8046d7945c63ada084765abd590b4d25298cb4b79a9e582", "65-position dense oracle")
        full = json.loads(raw)
        require(full["steps"][:8] == oracle["steps"] and len(full["steps"]) == 65 and
                full["prompt"] == oracle["prompt"] and full["image"] == oracle["image"], "dense prefix identity")
        oracle = full
    desc = json.loads(layout.read_bytes())
    vectors = {v["kind"]: v["offset"] for v in desc["vectors"] if v["layer"] == 0}
    matrices = {m["kind"]: m for m in desc["matrices"] if m["layer"] == 0}
    embedding = desc["embedding"]["offset"]
    offsets = [vectors[0], embedding, desc["rotary"]["offset"]]
    offsets.extend(matrices[k][field] for k in (0, 1, 2) for field in ("codes_offset", "scales_offset"))
    offsets.extend([vectors[1], vectors[2]])
    inputs = [oracle["prompt"][0], oracle["steps"][0]["token"]]
    require(inputs == [9707, 11], "prefix")
    if prefix is not None:
        inputs = oracle["prompt"] + [step["token"] for step in oracle["steps"][:-1]]
    with model.open("rb") as f:
        for i, token in enumerate(inputs):
            f.seek(embedding + token*8192)
            require(sha256(f.read(8192)).hexdigest() == oracle["steps"][i]["boundaries"]["model.embed_tokens"], "embedding")
    return model,metadata,rom,offsets,inputs,oracle,oracle_sha


def run(root, binary, prefix=None):
    model,metadata,rom,offsets,inputs,oracle,oracle_sha = trained_inputs(root,prefix)

    def one(rank, folder):
        rank_dir = folder / str(rank)
        rank_dir.mkdir()
        args = [binary,model,metadata,rank_dir,str(rank),*map(str,offsets)]
        if prefix is not None:
            args.append(folder / "tokens.txt")
        output = subprocess.check_output(args,cwd=rom,text=True)
        jobs = {}
        expected = {"first": (1,1,9), "second": (1,2,9), "prior-generation": (1,1,0), "after-clear": (1,1,9)}
        if rank in (0,7):
            expected.update({"bad-coefficient": (0,0,0), "late-model": (1,1,9), "revoke": (1,1,9), "clear-live-payload": (0,0,0), "recovery": (1,1,9), "rejected-bind-retry": (1,1,9)})
        if prefix is not None:
            expected = {f"position-{p}": (1,p+1+max(0,p+1-64),9) for p in range(len(inputs))}
        for line in output.splitlines():
            name, *fields = line.split()
            clocks, loaded, writes, reads, stalls = map(int,fields)
            valid_load = 0 <= loaded <= 512 if name == "clear-live-payload" else loaded == 512
            require(name in expected and name not in jobs and clocks > 0 and valid_load and
                    (writes, reads, stalls) == expected[name], (rank, line))
            jobs[name] = [clocks,writes,reads,stalls]
        require(jobs.keys() == expected.keys(), "missing job")
        return jobs
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        if prefix is not None:
            (folder / "tokens.txt").write_text("".join(f"{token}\n" for token in inputs))
        with ThreadPoolExecutor(max_workers=8) as pool:
            ranks = list(pool.map(lambda rank: one(rank,folder),range(8)))
        tensors = {}
        sequence = (("first", 0), ("second", 1), ("after-clear", 0)) if prefix is None else [
            (f"position-{pos}",pos) for pos in range(len(inputs))]
        for name, pos in sequence:
            words = [(folder / str(r) / (name+".bin")).read_bytes() for r in range(8)]
            require(all(len(w) == 1024 for w in words), "rank output size")
            tensors[name] = sha256(b"".join(words)).hexdigest()
            require(tensors[name] == oracle["steps"][pos]["boundaries"]["model.layers.0.self_attn.attention"], name)
        for r in ((0,7) if prefix is None else ()):
            for label in ("recovery","rejected-bind-retry"):
                require((folder/str(r)/"first.bin").read_bytes() == (folder/str(r)/(label+".bin")).read_bytes(), label)
    return {"oracle_sha256":oracle_sha, "input_tokens":inputs, "trained_coordinates_per_job":4096,
            "attention_sha256":tensors, "rank_counters":["clocks","record_writes","record_reads","held_clocks"],
            "ranks":ranks}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("root", "binary", "receipt"):
        p.add_argument(name, type=Path)
    p.add_argument("--prefix",type=Path,help="Long-context oracle directory from the 62-position reference generator")
    a = p.parse_args()
    result = run(a.root.resolve(),a.binary.resolve(),a.prefix)
    a.receipt.write_text(json.dumps(result,indent=2)+"\n")
    print(f"All eight ranks matched {len(result['attention_sha256'])} dense attention tensors.")
