#!/usr/bin/env python3
"""Check the plain-cache comparison against two accepted H100 reference pairs."""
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
            rates.append(rate)
    return rates


def table(result, strict):
    selected = [result['references'][role]['rate'] for role in STRICT]
    lines = ['| H100 pair | Qwen eval/s | SimpleStories eval/s | Scheduled work | Every-cycle runtime units |',
             '| --- | ---: | ---: | ---: | ---: |']
    for label, rates in [('Selected compiled graph', selected), ('Strict-greedy graph', strict)]:
        columns = [label, *(f'{v:,.3f}' for v in rates)]
        for key in ('named_schedule', 'all_named_runtime_units_every_cycle'):
            row = result['fixed_context_conditional_comparison'][key]
            # phi = T * R / (989e12 * F). Only the reference rate R changes here.
            q = row['qwen_phi_proxy'] * rates[0] / selected[0]
            s = row['simplestories_phi_proxy'] * rates[1] / selected[1]
            columns.append(f'{q:.6f} vs {s:.6f} ({100 * (1 - q / s):.2f}%)')
        lines.append('| ' + ' | '.join(columns) + ' |')
    return '\n'.join(lines)


def check(root=ROOT):
    evidence = root / h100.EVIDENCE
    actual = h100.analyze(root)
    h100.require(actual == json.loads((evidence / 'computed-results.json').read_bytes()),
                 'Saved comparison does not reproduce')
    h100.check_documents(root, actual)
    expected = table(actual, strict_rates(actual, evidence))
    text = (root / 'TRAINING-CAPACITY.md').read_text()
    h100.require(text.count(START) == text.count(END) == 1 and text.index(START) < text.index(END)
                 and text.split(START)[1].split(END)[0].strip() == expected,
                 'Reference sensitivity table changed')
    return expected


if __name__ == '__main__':
    print(check())
