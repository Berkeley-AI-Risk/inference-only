#!/usr/bin/env python3
"""Check the K/V-protected comparison against two accepted H100 reference pairs."""
import importlib.util
import json
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('h100', ROOT / 'tools/qwen_h100_results.py')
h100 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(h100)

STRICT = {
    'qwen_fixed': {
        'member': 'results/ctx128-b2048-graph-fp16-repeat/result.json',
        'sha256': '3ed0e26d2eb2ba51bb26750d344f69f7ff6fe27ce3ec24a1c06cd610dd4240df'},
    'small_fixed': {
        'member': 'results/small-ctx128-b32768-graph-fp16/result.json',
        'sha256': '17903a2af204da014407f798f21af32de5afb312ae8fc241b6bbc20545a513bc'}}
START = '<!-- reference-sensitivity:start -->'
END = '<!-- reference-sensitivity:end -->'


def strict_rates(result, evidence):
    """Cross-check member, acceptance policy and host-wall samples in the verified archive."""
    receipt = json.loads((evidence / 'REMOTE-ARCHIVE.json').read_bytes())
    rates = []
    with tarfile.open(evidence / 'raw-evidence.tar.gz') as archive:
        inventory = json.load(archive.extractfile(receipt['inventory']))
        for role, entry in STRICT.items():
            case, rate = h100.checked_case(archive, inventory, entry, role)
            policy = case['checks']['optimized']
            h100.require(policy['strict_greedy'] and policy['greedy_mismatch_count'] == 0
                         and case['workload']['mode'] == 'graph', 'Expected strict greedy graph')
            found = [row for row in result['all_cases'] if row['member'] == entry['member']]
            h100.require(len(found) == 1 and found[0]['status'] == 'pass'
                         and found[0]['model'] == h100.MODELS[role]
                         and found[0]['workload'] == case['workload']
                         and found[0]['rate'] == rate, 'Missing or inconsistent strict case for ' + role)
            if role == 'qwen_fixed':
                h100.require(entry['member'].endswith('-repeat/result.json')
                             and case['workload']['seed'] == 20261026,
                             'Expected Qwen strict-greedy repeat')
            else:
                repeats = [row for row in result['all_cases']
                           if row['member'] == 'results/small-ctx128-b32768-graph-fp16-repeat/result.json']
                h100.require(not entry['member'].endswith('-repeat/result.json')
                             and case['workload']['seed'] == 20261022 and not repeats,
                             'Expected single initial SimpleStories strict-greedy run')
            rates.append(rate)
    return rates


def table(result, comparison, strict):
    selected = [result['references'][role]['rate'] for role in STRICT]
    gaps = []
    lines = ['| H100 pair | Qwen eval/s | SimpleStories eval/s | Scheduled dynamic work | SimpleStories explicit tokens | Qwen explicit tokens |',
             '| --- | ---: | ---: | ---: | ---: | ---: |']
    for label, rates, note in [
        ('Selected compiled graph', selected, ''),
        ('Strict-greedy graph', strict, '; Qwen repeat, SimpleStories initial run'),
    ]:
        columns = [label, *(f'{v:,.3f}' for v in rates)]
        row = comparison['dynamic']
        q = row['qwen'] * rates[0] / selected[0]
        s = row['small'] * rates[1] / selected[1]
        matched = comparison['matched']['qwen'] * rates[0] / selected[0]
        gaps.append(100 * (1 - matched / s))
        columns.append(f'{q:.6f} vs {s:.6f} ({100 * (1 - q / s):.2f}%{note})')
        for key, i in (('small', 1), ('qwen', 0)):
            tokens = comparison['tokens'][key] * rates[i] / selected[i]
            columns.append(h100.ceiling_text(tokens))
        lines.append('| ' + ' | '.join(columns) + ' |')
    lines.extend(['', 'The percentages use each model’s own count. Qwen includes more kinds of',
                  'operation, which narrows the gap. Counting both the SimpleStories way,',
                  f'Qwen’s value is {gaps[0]:.1f}% lower with the selected pair and {gaps[1]:.1f}% lower with the strict pair.'])
    return '\n'.join(lines)


def check(root=ROOT):
    evidence = root / h100.EVIDENCE
    actual = h100.analyze(root)
    h100.check_recorded(root, evidence, actual)
    comparison = h100.protected_comparison(root, actual['references'])
    h100.check_documents(root, comparison)
    expected = table(actual, comparison, strict_rates(actual, evidence))
    text = (root / 'TRAINING-CAPACITY.md').read_text()
    h100.require(text.count(START) == text.count(END) == 1 and text.index(START) < text.index(END)
                 and text.split(START)[1].split(END)[0].strip() == expected,
                 'Reference sensitivity table changed')
    return expected


if __name__ == '__main__':
    print(check())
