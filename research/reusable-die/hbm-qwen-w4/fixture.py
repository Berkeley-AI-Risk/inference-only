"""Four dependent decoder layers with trained weights and a seeded 4095-position history."""
import argparse
import hashlib
import json
import sys
from pathlib import Path

import numpy as np
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from reference import IMAGE, LAYOUT, digest, quantize, round_bf16, norm, rotate, expand


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("public", "model", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    lp = args.public / "research/qwen3-8b-cards/inputs/card-layout/layout.json"
    if digest(lp) != LAYOUT or digest(args.model) != IMAGE:
        raise ValueError("release image/layout mismatch")
    sys.path.insert(0, str(args.public / "demos/qwen3-1.7b/reference"))
    from tree_attention import tree_qk_bits, ordered_av_bits
    from fixed_softmax import FixedSoftmax
    from model_image import checked_asset

    args.out.mkdir(exist_ok=False)
    layout = json.loads(lp.read_text())
    image = np.memmap(args.model, dtype=np.uint8, mode="r")
    def words(addr, count):
        return image[addr:addr+2*count].view("<u2")
    mats = {(m["layer"],m["kind"]):m for m in layout["matrices"]}
    vectors = {v["name"][:-7]:words(v["offset"],v["bytes"]//2) for v in layout["vectors"]}
    silu = np.fromfile(checked_asset("silu"), dtype="<u2")
    silu.tofile(args.out/"silu")
    softmax = FixedSoftmax()
    rng = np.random.default_rng(533)
    # Grouped Q/K/V and gate/up projections use the same activation. Ranks
    # own contiguous output slices of each matrix; lanes own every 128th row.
    plaintext = np.empty((4,128,4*(12*64+8*64+48*64+8*192)*64), dtype=np.uint8)
    offset = 0
    residual = words(layout["embedding"]["offset"] + 9707*8192, 4096)
    rot = expand(words(layout["rotary"]["offset"]+4095*256,128)).reshape(64,2)
    cos, sin = np.tile(rot,(2,1)).T
    rot.astype("<f4").tofile(args.out/"rot")
    shard_source = residual
    report = dict(image=IMAGE, layout=LAYOUT, seed=533, embedding_token=9707,
                  context=4096, layers=[])
    for layer in range(4):
        prefix=f"model.layers.{layer}"
        att=prefix+".self_attn"
        for i, name in enumerate((prefix+".input_layernorm",prefix+".post_attention_layernorm",
                                  att+".q_norm",att+".k_norm")):
            vectors[name].tofile(args.out/f"l{layer}norm{i}")
        def stage(index, kinds, operand, gather):
            nonlocal offset
            scale, codes = quantize(operand)
            codes.astype("<i2").tofile(args.out/f"l{layer}s{index}.act")
            gather.astype("<u2").tofile(args.out/f"l{layer}s{index}.gather")
            results, dots = [], [[] for _ in range(4)]
            rank_scales = [[] for _ in range(4)]
            for kind in kinds:
                m = mats[layer,kind]
                rows, cols = m["rows"], m["columns"]
                base = m["codes_offset"]
                packed = image[base:base+rows*cols].view(np.int8).reshape(4, rows//128, cols//8, 32, 8)
                logical = packed.transpose(1,0,3,2,4).reshape(rows,cols)
                row_sums = np.einsum("ij,j->i",logical,codes,dtype=np.int64)
                sb=m["scales_offset"]
                scales=image[sb:sb+4*rows].view("<f4")
                results.append(round_bf16((row_sums.astype("<f4") * scales) * scale))
                nx=rows//(4*128)*cols
                for rank in range(4):
                    rank_scales[rank].append(np.split(scales,4)[rank])
                    shard=logical[rank*rows//4:(rank+1)*rows//4]
                    plaintext[rank,:,offset:offset+nx]=shard.reshape(-1,128,cols).transpose(1,0,2).reshape(128,nx).view(np.uint8)
                    dots[rank].append(np.split(row_sums,4)[rank])
                offset+=nx
            for rank, data in enumerate(dots):
                np.concatenate(rank_scales[rank]).astype("<f4").tofile(args.out/f"l{layer}s{index}r{rank}.scales")
                np.concatenate(data).astype("<i8").tofile(args.out/f"l{layer}s{index}r{rank}.dots")
            return results

        q,k,v=stage(0,(0,1,2),norm(residual,vectors[prefix+".input_layernorm"]),shard_source)
        q=rotate(norm(q.reshape(32,128),vectors[att+".q_norm"]),cos,sin)
        k=rotate(norm(k.reshape(8,128),vectors[att+".k_norm"]),cos,sin)
        v=v.reshape(8,128)
        heads=[]
        for rank in range(4):
            queries=q[rank*8:rank*8+8]
            with (args.out/f"l{layer}r{rank}.att").open("wb") as f:
                queries.tofile(f)
                caches=[round_bf16(rng.standard_normal((2,4096,128),dtype=np.float32)) for _ in range(2)]
                for cache,last in zip(caches,(k,v)):
                    cache[:,-1,:]=last[rank*2:rank*2+2]
                    cache.tofile(f)
                for head in range(2):
                    score=tree_qk_bits(queries[4*head:4*head+4,None,:],caches[0][head,None,:,:])
                    heads.append(ordered_av_bits(softmax.bits(score),caches[1][head,None,:,:]).reshape(-1))
        joined=np.concatenate(heads)
        o,=stage(1,(3,),joined,joined)
        residual=round_bf16(expand(residual)+expand(o))
        gate,up=stage(2,(4,5),norm(residual,vectors[prefix+".post_attention_layernorm"]),o)
        prod=round_bf16(expand(silu[gate])*expand(up))
        down,=stage(3,(6,),prod,prod)
        residual=round_bf16(expand(residual)+expand(down))
        shard_source=down
        report["layers"].append(dict(layer=layer,residual_sha256=hashlib.sha256(residual.tobytes()).hexdigest()))
    assert offset==plaintext.shape[2]
    for rank in range(4):
        key=hashlib.sha256(f"Qwen533-integrated-demo-rank-{rank}".encode()).digest()
        cipher=AESGCM(key)
        with (args.out/f"r{rank}.mem").open("wb") as f:
            f.write(key+bytes.fromhex(IMAGE+LAYOUT))
            for lane, stream in enumerate(plaintext[rank]):
                tags=bytearray()
                for page,row in enumerate(stream.reshape(-1,4096)):
                    nonce=((lane<<24)+page).to_bytes(12,"big")
                    aad=b"NDIE-IMMUTABLE-PAGE-v1\0"+bytes.fromhex(IMAGE+LAYOUT)+nonce
                    sealed=cipher.encrypt(nonce,row.tobytes(),aad)
                    f.write(sealed[:-16])
                    tags.extend(sealed[-16:][::-1])
                f.write(tags)
    (args.out/"fixture.json").write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
