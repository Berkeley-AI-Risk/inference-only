"""Match every on-die residual and the wire tokens against independent reference traces."""
import argparse,hashlib,json
from pathlib import Path

PROFILE=["matrix_issue","wait_verified_weight","embedding","exchange","attention",
            "vector","projection_other","movement","command_and_commit","wait_for_other_dies"]
COUNTERS=["step","rank","hbm_weight","local","kv_read","kv_write","missing"]

def check(log,scenario,partial=False,profile=False):
    root=Path(__file__).resolve().parents[1]
    ref=json.loads((root/"oracle"/(scenario+".json")).read_text())["steps"]
    chunks=[bytearray() for _ in range(4)]
    seen=[[] for _ in range(4)]
    tokens=[]
    counters=[]
    events=[]
    scores=[bytearray() for _ in range(4)]
    heads=[]
    measured={}
    n=0
    def ensure(ok,desc):
        if not ok: raise ValueError(f"line {n}, {desc}")
    with log.open() as src:
        for n,line in enumerate(src,1):
            if partial and not line.endswith("\n"): break
            fields=line.split()
            if not fields: continue
            if fields[0]=="RES":
                rank,index=int(fields[1]),int(fields[2])
                raw=bytes.fromhex(fields[3])[::-1]
                ensure(len(raw)==128 and len(chunks[rank])==128*index,"residual chunk order or width")
                chunks[rank]+=raw
                if index==63:
                    number=len(seen[rank])
                    step,sub=divmod(number,72)
                    digest=hashlib.sha256(chunks[rank]).hexdigest()
                    if sub%2:
                        want=ref[step]["residual_sha256"][sub//2]
                        ensure(want==digest,f"rank {rank} step {step} layer {sub//2} residual {digest}, expected {want}")
                    seen[rank].append(digest)
                    chunks[rank].clear()
            elif fields[0]=="PROFILE":
                pos,r,*values=map(int,fields[1:])
                ensure(pos==ref[len(tokens)]["position"] and r in range(4) and len(values)==8,
                       "bad profile")
                ensure((pos,r) not in measured and min(values)>=0 and values[0]==230976,"issue count")
                measured[pos,r]=values
            elif fields[0]=="SCORES":
                rank,index=int(fields[1]),int(fields[2])
                raw=bytes.fromhex(fields[3])[::-1]
                ensure(len(raw)==16 and len(scores[rank])==16*index and index<4748,"score framing")
                scores[rank]+=raw
            elif fields[0]=="TOKEN":
                i,t,clocks=map(int,fields[1:])
                ensure(i==len(tokens) and ref[i]["token"]==t and clocks>0,"wrong prediction or timing")
                if profile or any(scores):
                    ensure(all(len(x)==37984*2 for x in scores),"incomplete vocabulary")
                    head=hashlib.sha256(b''.join(scores)).hexdigest()
                    ensure(head==ref[i]["head_sha256"],f"step {i} vocabulary mismatch {head}")
                    heads.append(head)
                    for x in scores: x.clear()
                if profile or measured:
                    pos=ref[i]["position"]
                    for r in range(4):
                        ensure((pos,r) in measured,"absent profile")
                        values=measured[pos,r]
                        values.extend([2,clocks-sum(values)-2])
                        ensure(values[-1]>=0,"negative skew")
                    ensure(any(measured[pos,r][-1]==0 for r in range(4)),"unattributed clocks")
                tokens.append(dict(input=ref[i]["input"],position=ref[i]["position"],prediction=t,clocks=clocks,
                    tokens_s_MHz=1e6/clocks,projected_at_1GHz=1e9/clocks))
            elif fields[0]=="traffic":
                i,r,w,l,k,v,m=map(int,fields[1:])
                ensure([i,r]==list(divmod(len(counters),4)),"counter sequence")
                ensure(w+l==(230976+903)*128*64+65*64 and l==385744896,"weight traffic")
                ensure(k==320*4*36*(1+ref[i]["position"]) and v==320*4*36 and m==0,"K/V traffic")
                counters.append([i,r,w,l,k,v,m])
            elif fields[0]=="TRACE":events.append(list(map(int,fields[1:])))
            elif fields[0]=="TRIP" or "%Error" in line: raise ValueError(line)
    sizes=list(map(len,seen))
    if partial: return dict(complete_vectors=sizes,checked_layers=[s//2 for s in sizes],events=len(events),tokens=tokens)
    ensure(len(tokens)==len(ref) and len(counters)==len(ref)*4,"incomplete steps")
    ensure(all(s==72*len(ref) for s in sizes) and not any(chunks),"incomplete residuals")
    ensure(all(x==seen[0] for x in seen),"intermediate residuals disagree across dies")
    ensure(not any(scores),"trailing scores")
    return dict(scenario=scenario,tokens=tokens,rank_layers_matched=sum(sizes)//2,
                head_sha256=heads,profile_fields=PROFILE if measured else [],
                profile=[dict(position=p,rank=r,clocks=v) for (p,r),v in sorted(measured.items())],
                counter_fields=COUNTERS,
                counters=counters,trace=events,rank0_residuals=seen[0])

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario",choices=["short","long"])
    parser.add_argument("log",type=Path)
    parser.add_argument("--partial",action="store_true")
    parser.add_argument("--profile",action="store_true")
    args=parser.parse_args()
    print(json.dumps(check(args.log,args.scenario,args.partial,args.profile),indent=2))
