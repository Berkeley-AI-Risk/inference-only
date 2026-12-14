"""Produce the immutable W4 simulation provisioning image outside the repository."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("public", "model", "out"):
        parser.add_argument(key, type=Path)
    a = parser.parse_args()
    card = a.public / "research/qwen3-8b-cards/inputs/card-layout/layout.json"
    sys.path.insert(0, str(a.public / "research/reusable-die/hbm-qwen-w4"))
    sys.path.insert(0, str(a.public / "demos/qwen3-1.7b/reference"))
    from reference import IMAGE, LAYOUT, digest
    from model_image import checked_asset
    if digest(a.model) != IMAGE or digest(card) != LAYOUT:
        raise ValueError("model commitment")
    m = json.loads(card.read_text())
    a.out.mkdir()
    image = np.memmap(a.model, dtype=np.uint8, mode="r")
    def section(x, offset="offset", size="bytes"):
        return image[x[offset]:x[offset]+x[size]]
    def rom(name, data, width):
        with (a.out / (name+".hex")).open("w") as out:
            for chunk in np.asarray(data).view("u1").reshape(-1,width):
                out.write(chunk[::-1].tobytes().hex()+"\n")
    rom("silu-bf16", np.fromfile(checked_asset("silu"), dtype="u1"), 2)
    vec = {(x["layer"],x["kind"]): section(x) for x in m["vectors"]}
    rom("constants", np.concatenate([vec[l,i] for l in range(36) for i in range(4)]
        + [vec[0,4], section(m["rotary"])[:4096*256]]),128)
    mats = {(x["layer"],x["kind"]):x for x in m["matrices"]}
    # One immutable key per rank and image. Test keys are intentionally public.
    demo = lambda label: hashlib.sha256(b"q533-demo-v1:"+label.encode()+bytes.fromhex(IMAGE+LAYOUT)).digest()
    keys = [demo("weights-"+str(i)) for i in range(4)] + [demo("link"),demo("history")]
    rom("keys", np.frombuffer(b"".join(keys),dtype=np.uint8).reshape(-1,32)[:,::-1].copy(),32)
    # Layout [lane][payload beats][grouped tags]. Use a separate embedding
    # region where each 4 KiB page holds that rank's halves of two tokens.
    for rank in range(4):
        aes = AESGCM(keys[rank])
        prefix = b"NDIE-IMMUTABLE-PAGE-v1\0"+bytes.fromhex(IMAGE+LAYOUT)
        def sealed(idx, raw):
            iv = idx.to_bytes(12, "big")
            data = aes.encrypt(iv, raw, prefix+iv)
            return data[:-16], data[-16:][::-1]
        stream = np.empty((128,230976*64),np.uint8)
        scales = []
        off = 0
        for l,k in [(l,k) for l in range(36) for k in range(7)]+[(0,7)]:
            x = mats[l,k]
            n, c = x["rows"], x["columns"]
            rows = n//4
            blocks = (rows+127)//128
            raw = section(x,"codes_offset","codes_bytes").reshape(4,n//128,c//8,32,8)
            ordered = raw.transpose(1,0,3,2,4).reshape(n,c)
            part = slice(rank*rows, (rank+1)*rows)
            weights = np.zeros((128*blocks,c),dtype="u1")
            weights[:rows] = ordered[part]
            stream[:,off:off+blocks*c] = weights.reshape(blocks,128,c).transpose(1,0,2).reshape(128,-1)
            off += blocks*c
            scale = np.ones(128*blocks,dtype="<f4")
            scale[:rows] = section(x,"scales_offset","scales_bytes").view("<f4")[part]
            scales.append(scale)
        if off != stream.shape[1] or sum(s.size for s in scales) != (36*76+297)*128:
            raise ValueError("schedule length")
        rom(f"scales{rank}",np.concatenate(scales),512)
        with (a.out / f"rank{rank}.bin").open("xb") as f:
            for lane in range(128):
                tags = bytearray()
                for page, word in enumerate(stream[lane].reshape(-1,4096)):
                    ciphertext, tag = sealed((lane<<24)+page,word.tobytes())
                    f.write(ciphertext)
                    tags += tag
                f.write(tags.ljust(903*64,b"\x00"))
            halves = section(m["embedding"]).reshape(-1,2,4,2048)
            for page, pair in enumerate(halves):
                ciphertext, tag = sealed(0x80000000+page,pair[:,rank,:].tobytes())
                f.write(ciphertext)
                f.write(tag+bytes(48))
        print("rank",rank,"complete",flush=True)
    result = dict(model=IMAGE,layout=LAYOUT,outputs={p.name:digest(p) for p in sorted(a.out.iterdir())})
    (a.out/"manifest.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__ == "__main__":
    main()
