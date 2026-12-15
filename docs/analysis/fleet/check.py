#!/usr/bin/env python3
"""A synthetic capacity ledger and a separate, deliberately unrated board case."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DEMO = ROOT / 'demos/simplestories-v2-5m'
GUARD = ROOT / 'evidence/simplestories-tang-reset-guard'
RELEASE = DEMO / 'prebuilt/kv-protected-reset-guarded/RELEASE.json'
SCENARIOS = ('covert', 'overt')


def require(ok, why):
    if not ok:
        raise ValueError(why)


def pinned(path, expected):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == expected, 'Different evidence: ' + path.name)
    return data


def board():
    """Link the public source, bitstream, measurement and GPU reference. No rating conversion."""
    build = json.loads(pinned(RELEASE, '148eb1a9d3c488cdf9c683ccbccd4c9a6665cd00f64c5710653f2dce9698ddd8'))
    pinned(RELEASE.parent / build['image_relative_path'], build['image']['sha256'])
    pinned(DEMO / build['model']['path'], build['model']['sha256'])
    pinned(GUARD / 'kv-read-reset.patch', '253457e6878b8675a1292d32e7045d6343dcede2db16c5ca1ca606138b115af9')
    with TemporaryDirectory() as scratch:
        subprocess.run([sys.executable, '-I', '-S', '-B', str(GUARD / 'stage-source.py'),
                        str(Path(scratch) / 'inputs')], check=True, stdout=subprocess.DEVNULL)
    capture = json.loads(pinned(GUARD / 'COMMON.json', 'a13a4773363b57006452615ef36abfeaf9a3636e70623944b6e833274330fbff'))
    rows = json.loads((ROOT / 'benchmarks/fpga-speed/selection.json').read_bytes())['rows']
    row, = [r for r in rows if r['id'] == 'simplestories-kv-protected']
    require(row['identity'] == capture['identity'] and ROOT / row['source'] == GUARD / 'COMMON.json'
            and ROOT / row['artifact'] == RELEASE.parent / build['image_relative_path'],
            'Mismatched board selection')
    tokens = json.loads((DEMO / 'tests/reference-cases.json').read_bytes())['around128']
    runpy.run_path(str(GUARD / 'check_speed.py'))['verify'](ROOT, capture, tokens)
    seconds = [trial['cached_command_seconds'][-1] for trial in capture['cases']]
    reference = runpy.run_path(str(ROOT / 'tools/qwen_h100_results.py'))['reference_measurements'](ROOT)
    require(sha256(reference['selection_raw']).hexdigest() ==
            '17f503551ad97568f8b0c3eee5bb6cfad713cce8ba47b6ae059fdd93dd2e800b',
            'Changed reference selection')
    # There is no transfer of a synthetic rating to the measured configuration.
    return {'image': build['image']['sha256'], 'context128_per_second': 2 / sum(seconds),
            'parent_per_second': reference['rates']['small_fixed'],
            'licensed_inference': None, 'physical_training': {s: None for s in SCENARIOS},
            'status': 'unrated'}


def quantity(value):
    require(type(value) is str, 'Use exact numeric strings for H100e and factors')
    q = Fraction(value)
    require(q >= 0, 'Negative capacity')
    return q


def per_device(row, scenario):
    """Accept one joint bound for the whole device. Route entries cannot be stacked."""
    require(set(row) == {'inference', *SCENARIOS}, 'Expected one device rating per scenario')
    entry = row[scenario]
    if row['inference'] is None or entry is None:
        return None
    require(type(entry) is dict and set(entry) == {'training', 'factor'},
            'Overlapping route estimates need a joint bound before aggregation')
    if None in entry.values():
        return None
    inference, training, factor = map(quantity, (row['inference'], entry['training'], entry['factor']))
    require(inference > 0 and training == inference * factor, 'Inconsistent H100e and factor')
    return inference, training, factor


def total(devices):
    if any(row is None for row in devices):
        return None
    inference = sum(i for i, t, f in devices)
    training = sum(t for i, t, f in devices)
    weighted = sum(i * f for i, t, f in devices) / inference
    require(training == weighted * inference, 'Weighted cross-check failed')
    return training


def aggregate(fleet):
    require(fleet['schema'] == 'synthetic-fleet-v1' and fleet['units'] == 'H100e',
            'Only the synthetic H100e exercise is supported')
    seen = set()
    groups = defaultdict(list)
    for device in fleet['devices']:
        require(set(device) == {'id', 'operator', 'state', 'type'}
                and all(type(v) is str and v.strip() for v in device.values()), 'Incomplete device')
        require(device['id'] not in seen, 'Duplicate physical device')
        seen.add(device['id'])
        for scenario in SCENARIOS:
            item = per_device(fleet['assumed_ratings'][device['type']], scenario)
            for level in ('operator', 'state'):
                groups[level, device[level], scenario].append(item)
            groups['fleet', 'All', scenario].append(item)
    require(seen, 'Empty fleet')
    return {key: total(items) for key, items in groups.items()}


def display(value):
    return 'unrated' if value is None else f'{float(value):.3f}'


def table(fleet):
    values = aggregate(fleet)
    rows = ['| Group | Covert | Overt |', '| --- | ---: | ---: |']
    for kind, name in sorted({(k, n) for k, n, s in values}):
        cells = [display(values[kind, name, s]) for s in SCENARIOS]
        rows.append(f'| {kind} / {name} | ' + ' | '.join(cells) + ' |')
    return '\n'.join(rows)


if __name__ == '__main__':
    print(json.dumps(board(), indent=2))
    summary = table(json.loads((HERE / 'example.json').read_bytes()))
    require(summary in (HERE / 'README.md').read_text(), 'Published ledger differs')
    print(summary)
