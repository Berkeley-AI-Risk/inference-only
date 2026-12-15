"""Check the protected four-die RTL, summaries and optionally fresh native runs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
CARD=HERE.parent/'card'
EV=HERE/'evidence'
sys.path.insert(0,str(CARD/'scripts'))
from check import check
from receipt import validate

RTL='3eb6bd7530327f7e1db0b8ab20c2a4a29b1c31c07a0788a5819df88f3f354d7d'
HBM='7f133ef75414d2fe37b6f4e7a1212a09af5dae3b79a5be8dd7d8e7ceed1f6a76'
INSTALL='c7054c7287e398b62614d55b9e9ac912ca7f4a9e38b3cf826908b7ab1ac936db'
COLD=111035+4124
DEPTH=4096
VECTOR=119980
PACKETS=[1,8]+[8,8,24,8]*36+[1]
PROJ=[1213,512,3072,1536,34471]
BUFFERS=['position','rank','peak','any_over_2048','any_full','all_full',
         'wait_qkv','wait_o','wait_gate_up','wait_down','wait_vocabulary']


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok,message):
    if not ok:
        raise ValueError(message)


def pins():
    rtl=HERE/'rtl'
    require(sha(rtl/'sources.sha256')==RTL,'source manifest')
    entries=(rtl/'sources.sha256').read_text().splitlines()
    expected={'sources.sha256'}
    for entry in entries:
        digest,name=entry.split()
        require(Path(name).name==name and name not in expected and sha(rtl/name)==digest,name)
        expected.add(name)
    require(len(expected)==68 and {f.name for f in rtl.iterdir()}==expected,'source inventory')
    require(sha(HERE/'sim/q533_hbm.hpp')==HBM,'memory model')
    require(sha(HERE/'sim/restart.cpp')=='6407e9bd3bddb2458e2478e6badc4d367a85c9523b51c104ae1dcf8b4204027f' and
            sha(HERE/'sim/restart_vault.sv')=='41e4e667437c0ed1c8ff844a36262cb8dbf47ba3db8f90e6f3b0dcb95643bac4',
            'control build')
    for name,h in [('history','b6e3b618ba88d8b30b2fe7b0af27834534e1ab3084c13ce6e159486e856eda7b'),
                   ('peer','9b6a3579cc2ad7e724eb3ff74c0988417cfaf84733bd55fe115a346e5832ec61'),
                   ('stream','c4213a7f34a157e186e5c33e215841fdbcb782c2517f3af0d2aef27c33de4dc9')]:
        require(sha(EV/(name+'.txt'))==h,'component test '+name)
    require(sha(EV/'install.json')==INSTALL and json.loads((EV/'install.json').read_text())['rtl']==RTL,
            'factory binding')


def exchange(n):
    j=3*n-1
    return 1+27*(j//4)+j%4+26+300+26+50+2+1


def attention(p):
    return 2*26+2*120+26+75+128+1+(p+1)//2+(p+2)//2


MOVEMENT=36*(3*64+192+24)+64  # gathers plus 24 QKV copies per layer
OUTPUTS=[24,0,0,0,0]
KINDS=[2,3]+[4,5,6,7]*36+[2]
FIELDS=['position','rank','query_writes_outside_query','issue_during_codes',
        'constant_writes','sent','sent_before_done','accepted_for_sealing_before_done']


def tail(kind,packets):
    if kind<5:
        return exchange(packets)
    # The last local packet cannot seal until v_done, one edge before
    # EXCHANGE. Its stripe must accept two more rotations, then the final
    # seal, traversal, open, digest and comparison must all finish.
    return (2*packets//4)*27 + 26+300+26+50+2


EXCHANGES=sum(map(tail,KINDS,PACKETS))


def minimum(p):
    require(0<=p<=4095,'position')
    # Head service starts at first code. Q loading may hide completely.
    return VECTOR+(36*sum(PROJ[:4])+PROJ[-1])+MOVEMENT+EXCHANGES+36*(attention(p)-128)


def collect(b,mode):
    require(sha(b/'image/install.json')==INSTALL,'installation')
    out,err=b/(mode+'.log'),b/(mode+'.err')
    r=check(out,mode,profile=True)
    lines=err.read_text().splitlines()
    for i in range(4):
        require(lines[i].startswith(f'preload rank={i} clocks=111035 bytes=385744896 at '),'resident fill')
    require(lines[4].startswith('admitted 4124 seconds ') and lines[-1]=='PASS '+mode,'startup or exit')
    text=out.read_text()
    require(not any(label in text for label in ('%Warning','%Error','TRIP ')),'runtime diagnostic')
    def fields(label):
        return [list(map(int,row.split()[1:])) for row in text.splitlines() if row.startswith(label+' ')]
    require(sha(b/'sim/q533_hbm.hpp')==HBM,'compiled HBM model')
    r.update(design='overlap',agreements=fields('AGREED'),pairs=fields('PAIRS'),arms=fields('ARM'),
             overlap_fields=FIELDS,overlap=sorted(fields('OVERLAP')),depth=DEPTH,
             buffer_fields=BUFFERS,buffers=sorted(fields('BUFFER')),
             checkpoint='seeded 4095 previous positions and commitments on four dies' in lines,
             cold_start_clocks=COLD,rtl_manifest_sha256=RTL,hbm_sha256=HBM,
             install_sha256=INSTALL,
             stdout_sha256=sha(out),stderr_sha256=sha(err),binary_sha256=sha(b/'sim/obj/Vq533_card'))
    verify(r,mode)
    return r


def codes(stage):
    # The final write shares PSTART. Earlier codes are already in flight.
    return 191 if stage==3 else 63


def check_trace(r,p,v):
    tr=[a for a in r['trace'] if a[1]==p]
    x=[i for i,a in enumerate(tr) if a[4]==3]
    arms=[a for a in r['arms'] if a[1]==p]
    done=[clk for clk,pos in r['agreements'] if pos==p]
    require(len(x)==len(arms)==len(done)==len(KINDS),'exchange count')
    total=0
    for i,arm,tick,kind,n in zip(x,arms,done,KINDS,PACKETS):
        t,_,layer,_,_=tr[i]
        first=tr[i-1] if kind>=5 else tr[i]
        require(arm==[first[0],p,layer,kind,n] and
                (kind<5 or first[3:]==[kind-4,11]),'launch')
        require(t<tick<tr[i+1][0] and tick-arm[0]+1>=exchange(n) and
                tick-t+1>=tail(kind,n),'agreement before use')
        total+=tick-t+1
    require(total==v[3],'exchange tails')
    windows=[[] for _ in range(5)]
    att=[]
    vectors=0
    for (t,_,_,s,state),b in zip(tr,tr[1:]):
        d=b[0]-t
        if state==8:
            require(b[4]==11 and d==(1468,114,1468,242,1468)[s]+codes(s),'vector schedule')
            vectors+=d-codes(s)
        if state==11:
            windows[s].append(d+codes(s)-OUTPUTS[s])
        if state==15:
            att.append(d)
    require(vectors==VECTOR,'vector clocks')
    require(len(att)==36 and min(att)>=attention(p)-128 and sum(att)==v[4],'attention')
    require([len(w) for w in windows]==[36,36,36,36,1] and
            all(min(w)>=n for w,n in zip(windows,PROJ)) and
            sum(map(sum,windows))==v[0]+v[1]+v[6],'projection clocks')


def verify(r,mode):
    old=json.loads((CARD/'evidence'/('r-'+mode+'.json')).read_text())
    validate(old)
    require(r['design']=='overlap' and r['rtl_manifest_sha256']==RTL and r['hbm_sha256']==HBM,'design')
    for k in ('scenario','rank_layers_matched','rank0_residuals','head_sha256',
              'counter_fields','profile_fields','counters'):
        require(r[k]==old[k],k)
    require(r['install_sha256']==INSTALL and r['checkpoint']==(mode=='long') and
            r['depth']==DEPTH and r['buffer_fields']==BUFFERS and r['cold_start_clocks']==COLD,'trial')
    for k in ('binary','stdout','stderr'):
        require(re.fullmatch('[a-f0-9]{64}',r[k+'_sha256']),'hash')
    tr=r['trace']
    require([a[1:] for a in tr]==[a[1:] for a in old['trace']] and
            all(a[0]<b[0] for a,b in zip(tr,tr[1:])),'fixed program')
    require(len(r['tokens'])==len(old['tokens']) and r['overlap_fields']==FIELDS and
            len(r['buffers'])==len(r['pairs'])==len(r['overlap'])==len(r['profile'])==len(old['profile']),
            'coverage')
    for key in ('agreements','arms'):
        require(len(r[key])==147*len(r['tokens']) and
                all(a[0]<b[0] for a,b in zip(r[key],r[key][1:])),'collective order')
    start=4125
    for i,t in enumerate(r['tokens']):
        for k in ('input','prediction','position'):
            require(t[k]==old['tokens'][i][k],k)
        n,p=t['clocks'],t['position']
        require(n>=minimum(p) and t['tokens_s_MHz']==1e6/n and t['projected_at_1GHz']==1e9/n,'rate')
        events=[a for a in tr if a[1]==p]
        require(events[0][0]>start and events[-1][0]==start+n-1,'STEP interval')
        profiles=r['profile'][4*i:4*i+4]
        for rank,row in enumerate(profiles):
            j=4*i+rank
            v=row['clocks']
            require(row['position']==p and row['rank']==rank and len(v)==10 and min(v)>=0 and
                    v[0]==230976 and v[5]==VECTOR and v[7]==MOVEMENT and
                    v[3]>=EXCHANGES and v[4]>=36*(attention(p)-128) and
                    v[8]==2 and sum(v)==n,'profile')
            pos,die,q,mac,rom,tx,early,seals=r['overlap'][j]
            require((pos,die)==(p,rank) and q==36*128 and rom==73*64+36*6 and
                    0<mac<=36*(3*63+191)+63 and tx==3*sum(PACKETS) and
                    0<early<=seals<=36*(7+23+7),'overlap counts')
            pos,die,peak,over,full,all_full,*wait=r['buffers'][j]
            require((pos,die)==(p,rank) and len(wait)==5 and min(wait)>=0 and
                    sum(wait)==v[1] and 0<=all_full<=full<=over<n and 0<peak<=DEPTH and
                    (peak==DEPTH)==(full>0) and (peak>2048)==(over>0),'buffer accounting')
            step,die,reads,run,peak,replies,contests,misses=r['pairs'][j]
            require((step,die)==(i,rank) and reads==72*(p+1) and replies==2*reads+144 and
                    0<peak<=512 and peak%2==0 and 0<run<=reads and min(contests,misses)>=0,
                    'history checks')
            if mode=='long':
                require(run>1 and contests>0,'paired service under contention')
        require(min(row['clocks'][9] for row in profiles)==0,'skew')
        v=profiles[0]['clocks']
        require(v[2]==events[0][0]-start-1,'embedding')
        start+=n+1
        check_trace(r,p,v)


MODES=('bad-grant','por','bad-page','bad-weight','bad-address','bad-kv',
       'stale-kv','clear','revoke','duplicate','+repeat')


def verify_controls(data):
    if (data['rtl']!=RTL or data['hbm']!=HBM or set(data['cases'])!=set(MODES) or
            data['driver']!='6407e9bd3bddb2458e2478e6badc4d367a85c9523b51c104ae1dcf8b4204027f' or
            data['vault']!='41e4e667437c0ed1c8ff844a36262cb8dbf47ba3db8f90e6f3b0dcb95643bac4'):
        raise ValueError('controls fixture')
    for mode in MODES:
        row=data['cases'][mode]
        for h in [data['binary'],row['stdout'],row['stderr']]:
            if not re.fullmatch('[0-9a-f]{64}',h):
                raise ValueError('digest')
        fields=row['verdict'].split()
        if fields[:2]!=['PASS',mode]:
            raise ValueError('verdict')
        if mode=='+repeat':
            if fields[2:]!=['quiet=4200','locked=1']:
                raise ValueError('repeated sample')
            continue
        if mode=='bad-grant':
            if len(fields)!=2:
                raise ValueError('bad grant')
            continue
        times={k:int(v) for k,v in (f.split('=') for f in fields[2:])}
        tick=times['injection']
        blocked=times['blocked']
        last=times['page_complete']
        if not (4125<tick<blocked and times['quiet']>=4096 and
                times['rejected_old_grant']==int(mode in ('por','clear'))):
            raise ValueError('withdrawal or restart')
        if mode in ('bad-page','bad-weight'):
            if not tick<=last<blocked<=last+128:
                raise ValueError('page fault latency')
        elif last or blocked>tick+1025:
            raise ValueError('unexpected injection interval')


def run(b):
    target=b/'restart-sim/obj/Vq533_card'
    folder=b/'restart-tests'
    folder.mkdir()
    data=dict(rtl=RTL,hbm=HBM,binary=sha(target),driver=sha(b/'restart-sim/card.cpp'),
              vault=sha(b/'restart-sim/vault.sv'),cases={})
    for mode in MODES:
        out,err=folder/(mode+'.out'),folder/(mode+'.err')
        with out.open('xb') as stdout,err.open('xb') as stderr:
            subprocess.run([target,mode,b/'short.bin',b/'ref'],cwd=b/'image',
                           check=True,stdout=stdout,stderr=stderr)
        log=err.read_text().splitlines()
        verdict=log[-1]
        trace=out.read_text()
        if (verdict.split()[:2]!=['PASS',mode] or
                re.search(r'^(TOKEN|SCORES|PROFILE|OVERLAP|%Error|%Warning)',trace,re.M)):
            raise ValueError(mode)
        print(verdict,flush=True)
        data['cases'][mode]=dict(stdout=sha(out),stderr=sha(err),verdict=verdict)
    verify_controls(data)
    (b/'controls.json').write_text(json.dumps(data,indent=2)+'\n')


def rejections(folder,binary):
    for name,reason in (('reject','incorrect weight root'),('history-reject','upper sibling commitment')):
        rows=(folder/(name+'.txt')).read_text().splitlines()
        expected=(EV/(name+'.txt')).read_text().splitlines()[0]
        require(rows[0].startswith('PASS '+reason) and rows[0]==expected,'fault record')
        ids=dict(x.split() for x in rows[1:])
        require(ids['binary']==binary and all(re.fullmatch('[a-f0-9]{64}',ids[k])
                                              for k in ('stdout','stderr')),'fault hashes')


def compare(a,b):
    # Digest of tool output, wall time and executable layout can vary across builds.
    ignore={'binary_sha256','stdout_sha256','stderr_sha256'}
    require(set(a)==set(b),'receipt fields')
    for key in a.keys()-ignore:
        require(a[key]==b[key],'replay disagreement in '+key)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument('--controls',type=Path,help='exercise all ten controls and the repetition check')
    mode.add_argument('--collect',type=Path,help='verify complete fresh simulation logs')
    args=p.parse_args()
    pins()
    if args.controls:
        run(args.controls.resolve())
        return
    fresh=args.collect.resolve() if args.collect else None
    if fresh:
        (fresh/'receipts').mkdir()
    ref=json.loads((EV/'controls.json').read_text())
    verify_controls(ref)
    if fresh:
        rerun=json.loads((fresh/'controls.json').read_text())
        verify_controls(rerun)
        for m in MODES:
            require(ref['cases'][m]['verdict']==rerun['cases'][m]['verdict'],m)
    binary=None
    for scenario in ('short','long'):
        path=EV/(scenario+'.json')
        recorded=json.loads(path.read_text())
        verify(recorded,scenario)
        if fresh:
            data=collect(fresh,scenario)
            compare(recorded,data)
            (fresh/'receipts'/path.name).write_text(json.dumps(data,separators=(',',':'))+'\n')
        else:
            data=recorded
        if binary:
            require(binary==data['binary_sha256'],'one simulation build')
        binary=data['binary_sha256']
        for t in data['tokens']:
            print('position',t['position'],'output',t['prediction'],'clocks',t['clocks'],
                  'tokens/s/MHz',round(t['tokens_s_MHz'],5))
    rejections(fresh or EV,binary)
    print('PASS full card, predictions, vocabulary, residuals, traffic, latency and controls')


if __name__=='__main__':
    main()
