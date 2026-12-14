"""Create or independently validate compact, tensor-free four-rank run receipts."""
from pathlib import Path
import argparse
import hashlib
import json
import re

from check import check, PROFILE, COUNTERS

HERE = Path(__file__).resolve().parents[1]
# Each named design is a pinned export of all raw modules, includes and the
# softmax ROM. No macros, simulator observers or run-specific paths enter it.
PIN = {"p": "760d7dde2ce2dc37da23935bb63b727b940a3079c97ae3e76778f76c4976e4d6", "w": "263f51e5e825d5d620e0becf083221a14cb352f5f0d50490a7d831cb27f98cff", "f": "9adb4030fd5fa55bd80022d243412357a86b40ffcca100d52fa87cb7ffc25e91", "r": "392dc41ca93d4f3c909144e177f4a512f8614a6ae1578ad788a60dc8e048d25a"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, what):
    if not ok:
        raise ValueError(what)


def schedule():
    yield 0, 0, 3  # two initial exchanges
    yield 0, 0, 3
    for layer in range(36):
        for stage in range(4):
            if stage:
                yield layer, stage, 3
            yield layer, stage, 8
            yield layer, stage, 11
            if stage == 0:
                yield layer, stage, 15
        yield layer, 3, 3  # completed down projection
    for state in (8, 11, 3, 17):
        yield 35, 4, state


def validate(result):
    kind = result['design']
    trial = result['scenario']
    require(result['rtl_manifest_sha256'] == PIN[kind], 'wrong design')
    require(trial in ('short','long'), 'unknown trial')
    refpath = HERE/'oracle'/(trial+'.json')
    ref = json.loads(refpath.read_text())['steps']
    require(result['reference_sha256']==digest(refpath), 'reference changed')
    require(result['rank_layers_matched']==144*len(ref), 'layer count')
    residuals=result['rank0_residuals']
    require(len(residuals)==72*len(ref) and all(isinstance(d,str) and
            re.fullmatch('[0-9a-f]{64}',d) for d in residuals),'residual shape')
    require(result.get('counter_fields')==COUNTERS,'counter fields')
    require(result.get('profile_fields')==(PROFILE if kind in ('f','r') else []),'profile fields')
    require(result['rank0_residuals'][1::2]==sum((s['residual_sha256'] for s in ref),[]),
            'end-of-layer digest')
    expected_heads = [s['head_sha256'] for s in ref] if kind in ('f','r') else []
    require(result['head_sha256']==expected_heads, 'BF16 vocabulary')
    require(len(result['profile'])==(len(ref)*4 if kind in ('f','r') else 0), 'profile count')
    require(len(result['tokens'])==len(ref), 'step count')
    require(len(result['counters'])==4*len(ref), 'traffic count')
    require(result['startup']==dict(fill_clocks=111035,bytes_per_die=385744896,
                                   admitted=4124,first_step=4125), 'startup')
    require(all(re.fullmatch('[0-9a-f]{64}', result[field]) for field in
                ('stdout_sha256','binary_sha256','stderr_sha256')), 'missing provenance')
    start=result['startup']['first_step']
    trace=result['trace']
    require(all(a[0]<b[0] for a,b in zip(trace,trace[1:])), 'clock order')
    require(set(s[1] for s in trace)==set(s['position'] for s in ref), 'positions')
    for i,(step,t) in enumerate(zip(ref,result['tokens'])):
        position=step['position']
        clocks=t['clocks']
        require([t['input'],t['position'],t['prediction']]==
                [step['input'],position,step['token']], 'predicted token')
        require(t['tokens_s_MHz']==1e6/clocks and t['projected_at_1GHz']==1e9/clocks,'rate')
        if i:
            require(t['input']==result['tokens'][i-1]['prediction'],'feedback')
        events=[s for s in trace if s[1]==position]
        observed=[tuple(s[2:]) for s in events]
        required=list(schedule())
        require(len(observed)>=len(required) and observed[:len(required)]==required and
                all(x==required[-1] for x in observed[len(required):]), 'die 0 program')
        require(events[0][0]>start and events[-1][0]==start+clocks-1,'command to commit')
        start+=clocks+1  # one edge to accept the held token
        for r in range(4):
            require(result['counters'][4*i+r]==[i,r,1513812032,385744896,
                    46080*(1+position),46080,0], 'traffic coverage')
            if kind in ('f','r'):
                row=result['profile'][4*i+r]
                cells=row['clocks']
                require([row['rank'],row['position']]==[r,position] and len(cells)==10
                        and cells[0]==230976 and cells[-2]==2 and min(cells)>=0 and
                        sum(cells)==clocks,'profile partition')
        if kind in ('f','r'):
            spans=[b[0]-a[0] for a,b in zip(events,events[1:]) if a[4]==15]
            require(len(spans)==36 and sum(spans)==result['profile'][4*i]['clocks'][4],
                    'rank 0 attention span')
            require(min(x['clocks'][-1] for x in result['profile'][4*i:4*i+4])==0,'last die')


def collect(kind,trial,base,rtl,binary):
    out=base.with_suffix('.log')
    err=base.with_suffix('.err')
    result=check(out,trial,profile=kind in ('f','r'))
    stderr=err.read_text().splitlines()
    require(stderr[-1]=='PASS '+trial, 'simulation incomplete')
    for r in range(4):
        require(stderr[r].startswith(f'preload rank={r} clocks=111035 bytes=385744896 at '),'preload')
    require(stderr[4].startswith('admitted 4124 seconds '),'admission')
    for line in (rtl/'sources.sha256').read_text().splitlines():
        expected,name=line.split()
        require(digest(rtl/name)==expected,'raw RTL changed '+name)
    result.update(design=kind,rtl_manifest_sha256=digest(rtl/'sources.sha256'),
                  reference_sha256=digest(HERE/'oracle'/(trial+'.json')),
                  stdout_sha256=digest(out),stderr_sha256=digest(err),binary_sha256=digest(binary),
                  startup=dict(fill_clocks=111035,bytes_per_die=385744896,admitted=4124,first_step=4125))
    validate(result)
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='action',required=True)
    c=sub.add_parser('collect')
    c.add_argument('kind',choices=PIN)
    c.add_argument('trial',choices=('short','long'))
    for name in ('base','rtl','binary'):
        c.add_argument(name,type=Path)
    r=sub.add_parser('verify')
    r.add_argument('receipts',type=Path,nargs='+')
    r.add_argument('--complete',action='store_true')
    a=p.parse_args()
    if a.action=='collect':
        print(json.dumps(collect(a.kind,a.trial,a.base,a.rtl,a.binary),separators=(',',':')))
        return
    tests={}
    for f in a.receipts:
        sample=json.loads(f.read_text())
        validate(sample)
        tag=sample['design']+'-'+sample['scenario']
        require(tag not in tests,'duplicate trial')
        tests[tag]=sample
        print('PASS',tag,[(x['prediction'],x['clocks'],round(x['projected_at_1GHz'],2))
                          for x in sample['tokens']])
    if a.complete:
        require(set(tests)=={'p-short','w-short','w-long','f-short','f-long','r-short','r-long'},'missing trial')
        for trial in ('short','long'):
            for field in ('tokens','profile','trace','counters','head_sha256'):
                require(tests['r-'+trial][field]==tests['f-'+trial][field],
                        trial+' retiming changed '+field)
    for trial in ('short','long'):
        group=[x for x in tests.values() if x['scenario']==trial]
        for t in group[1:]:
            for field in ('rank0_residuals','counters'):
                require(group[0][field]==t[field],trial+' changed '+field)

if __name__=='__main__':
    main()
