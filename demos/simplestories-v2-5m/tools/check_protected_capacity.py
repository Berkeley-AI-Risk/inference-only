#!/usr/bin/env python3
"""Replay both protected context-128 budgets and check the plain-cache comparison."""
import hashlib
import importlib.util
import json
from pathlib import Path

DEMO = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('capacity', DEMO / 'tools/estimate_training_capacity.py')
capacity = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(capacity)

GUARDED = '0e9a17722a3e9ab1336e27bbe25b576bddbc4a2ca3c507286665a8aa9a76468f'
ORIGINAL = '90ac68150d0c297b666bc1963d05e32d1d2d0d7d69706593e58d48d5ab2e79e2'
SOURCE = 'evidence/simplestories-tang-reset-guard/COMMON.json'
COMMON_SHA = 'a13a4773363b57006452615ef36abfeaf9a3636e70623944b6e833274330fbff'
REFERENCE_SHA = 'cbe08afe99011bfedcc740c179b4715bb17172464d0ffc5230cf83582a3e65d4'
ORIGINAL_TRIALS = ('82f5fd0c459a861c2db9e9000e939f744ef4bb67a31772327bb99e07f3d97cf3',
                   '4905307e33c1bc5f8f4fde41dde5d660e9f5f10cefb2b27d22b26d205de0711c')
START = '<!-- protected-budget:start -->'
END = '<!-- protected-budget:end -->'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def checked_bytes(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, 'Evidence changed: ' + path.name)
    return data


def final_seconds(case, capture):
    events = capture['events']
    require(capture['trial'] == case['name'] and capture['prompt'] == 378
            and case['prompt_tokens'] == [378] and len(events) == 131
            and events[0]['tx'] == events[-1]['tx'] == 'a502000067'
            and events[1]['tx'] == 'a5007a0196'
            and all(e['tx'] == 'a5010000da' for e in events[2:-1]),
            'Expected CLEAR, APPEND 378, 128 dependent STEPs and CLEAR')
    last = events[-2]
    require(last['rx'] == '5a8155004d' and len(case['generated_tokens']) == 128
            and case['generated_tokens'] == case['expected_tokens']
            and case['generated_tokens'][-1] == 85, 'Wrong final STEP reply')
    elapsed = (last['validated_ns'] - last['start_ns']) / 1e9
    require(elapsed > 0 and elapsed == case['cached_command_seconds'][-1],
            'Final STEP interval differs from the capture summary')
    return elapsed


def guarded_trials(demo):
    root = demo.parents[1]
    rows = json.loads((root / 'benchmarks/fpga-speed/selection.json').read_bytes())['rows']
    row, = [r for r in rows if r['id'] == 'simplestories-kv-protected']
    common = json.loads(checked_bytes(root / SOURCE, COMMON_SHA))
    release = json.loads((demo / 'prebuilt/kv-protected-reset-guarded/RELEASE.json').read_bytes())
    require(row['source'] == SOURCE and row['format'] == 'canonical'
            and row['identity'] == common['identity'] == {
                'fpga_image_sha256': GUARDED, 'model_image_sha256': release['model']['sha256'],
                'clock_hz': 25_000_000}
            and row['cases'] == [c['name'] for c in common['cases']] == ['around1', 'around2']
            and row['prompt_tokens'] == [378] and release['image']['sha256'] == GUARDED
            and release['model']['path'] == 'assets/board1-real-semantic-image2048.bin'
            and release['original_image_sha256'] == ORIGINAL
            and row['artifact'] == 'demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/project/impl/pnr/shared_product.fs',
            'Selected protected benchmark or image changed')
    checked_bytes(root / row['artifact'], GUARDED)
    checked_bytes(demo / release['model']['path'], row['identity']['model_image_sha256'])
    return [final_seconds(c, json.loads(checked_bytes(
        (root / SOURCE).parent / c['raw_capture'], c['raw_capture_sha256']))) for c in common['cases']]


def protected_table(demo, baseline):
    reference = baseline['measured_reference']
    require(reference['member_sha256'] == REFERENCE_SHA
            and baseline['inputs']['selected_fpga_image_sha256'] == capacity.SELECTED_IMAGE,
            'Expected selected FP16 parent and plain-cache baseline')
    rate = capacity.positive(reference['aggregate_tokens_per_second'])
    require(json.loads((demo / 'prebuilt/kv-protected/BUILD.json').read_bytes())['image_sha256']
            == ORIGINAL, 'Original protected image changed')
    folder = demo / 'benchmarks/fpga-speed/captures/protected-common-speed-20261026-r1'
    original = [json.loads(checked_bytes(folder / f'trial-{n}.json', digest))['cached_command_seconds'][-1]
                for n, digest in enumerate(ORIGINAL_TRIALS, 1)]
    lines = [f'FP16 parent reference **R = {rate:,.3f} evaluations/s** (rounded).', '',
             '| Protected greedy image | Final STEP 1 (s) | Final STEP 2 (s) | F (evaluations/s) | T at φ = 0.001 (ops/s) |',
             '| --- | ---: | ---: | ---: | ---: |']
    for label, (a, b) in [('Reset-guarded `0e9a1772`', guarded_trials(demo)),
                          ('Original `90ac6815`', original)]:
        f = 2 / (a + b)
        budget = 0.001 * capacity.H100_DENSE_FLOPS * f / rate
        lines.append(f'| {label} | {a:.9f} | {b:.9f} | {f:.5f} | {budget:,.2f} |')
    return '\n'.join(lines)


def check(demo=DEMO):
    baseline = capacity.estimate(demo)
    require(baseline == json.loads((demo / 'evidence/training-capacity-estimates.json').read_bytes()),
            'Baseline estimates changed')
    capacity.check_document(demo, baseline)
    table = protected_table(demo, baseline)
    document = (demo / 'TRAINING-CAPACITY.md').read_text()
    _, heading, baseline_text = document.partition('## Plain-cache baseline')
    require(heading and f'`{capacity.SELECTED_IMAGE}`' in baseline_text.strip().split('\n\n', 1)[0],
            'Wrong plain-cache image in the baseline description')
    capacity.check_block(document, START, END, table)
    return table


if __name__ == '__main__':
    print(check())
    print("Plain-cache baseline verified:", capacity.SELECTED_IMAGE)
