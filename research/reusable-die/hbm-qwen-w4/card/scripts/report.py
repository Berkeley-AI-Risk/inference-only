"""Render the comparison tables from checked card receipts without weights."""
from pathlib import Path
import argparse
import json
from receipt import HERE, validate, require

ORDER=('p-short','w-short','f-short','r-short','w-long','f-long','r-long')
TITLES=dict(p='Serial',w='Wide',f='Prefetch',r='Retimed prefetch')
NAMES=['Matrix issue', 'Ready activation waiting on verified weights', 'Embedding',
       'Collective exchange', 'Exposed attention', 'Vector command',
       'Other projection work', 'Local movement', 'Command and commit', 'Wait for other dies']
GOAL=2228

def table(source):
    trials={k: json.loads((source/(k+'.json')).read_text()) for k in ORDER}
    for k,trial in trials.items():
        require(k==trial['design']+'-'+trial['scenario'],'wrong input')
        validate(trial)
    for name in ('short','long'):
        for field in ['tokens','counters','trace','profile','rank0_residuals','head_sha256']:
            require(trials['f-'+name][field]==trials['r-'+name][field],field+' changed')
        group=[t for k,t in trials.items() if k.endswith(name)]
        for sample in group[1:]:
            for field in ['counters','rank0_residuals']:
                require(group[0][field]==sample[field],field+' changed')
    print('## Measured clocks and projections\n')
    print('| Design | Position | Input → output | STEP clocks | Tokens/s/MHz | At 1 GHz (tokens/s) | Share of 2,228 |')
    print('| --- | ---: | ---: | ---: | ---: | ---: | ---: |')
    for tag,trial in trials.items():
        title=TITLES[trial['design']]
        for x in trial['tokens']:
            rate=x['projected_at_1GHz']
            print(f"| [{title}](evidence/{tag}.json) | {x['position']:,} | {x['input']} → {x['prediction']} | "
                  f"{x['clocks']:,} | {x['tokens_s_MHz']:.5f} | {rate:,.2f} | {100*rate/GOAL:.1f}% |")
    print('\n## Changes at the same workload and clock\n')
    print('| Position | From → to | Clocks saved | Rate gain |')
    print('| ---: | --- | ---: | ---: |')
    for before,after in [('p-short','w-short'),('w-short','f-short'),('p-short','r-short'),
                         ('w-long','r-long'),('f-short','r-short'),('f-long','r-long')]:
        x,y=trials[before]['tokens'][-1],trials[after]['tokens'][-1]
        require(x['position']==y['position'],'unmatched comparison')
        print(f"| {x['position']:,} | {TITLES[before[0]]} → {TITLES[after[0]]} | "
              f"{x['clocks']-y['clocks']:,} | {(x['clocks']/y['clocks']-1)*100:.2f}% |")
    print('\n## Where the retimed design spends its clocks\n')
    print('| Die 0 activity | Position 0 | Position 1 | Position 4,095 |')
    print('| --- | ---: | ---: | ---: |')
    columns=[r['clocks'] for k in ('r-short','r-long') for r in trials[k]['profile'] if r['rank']==0]
    for i,label in enumerate(NAMES):
        print('| '+label+' | '+' | '.join(f'{r[i]:,}' for r in columns)+' |')
    print('| **Total** | '+' | '.join(f'**{sum(r):,}**' for r in columns)+' |')
    print('\n## Exposed attention interval on die 0\n')
    print('| Design at position 4,095 | First layer | Mean of layers 2 to 36 | All 36 |')
    print('| --- | ---: | ---: | ---: |')
    for k in ('w-long','r-long'):
        trace=trials[k]['trace']
        spans=[b[0]-a[0] for a,b in zip(trace,trace[1:]) if a[4]==15]
        require(len(spans)==36,'missing attention')
        if k=='r-long':
            require(sum(spans)==columns[-1][4],'attention phase difference')
        print(f"| {TITLES[k[0]]} | {spans[0]:,} | {sum(spans[1:])/35:,.1f} | {sum(spans):,} |")

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,default=HERE/'evidence')
    table(p.parse_args().source)
