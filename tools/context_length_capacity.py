#!/usr/bin/env python3
"""Verify longer-context dynamic-work comparisons and 127-step linear extrapolations.

Standard library only. No GPU/model execution, network access or file writes.
"""
import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path, PurePosixPath
import statistics
import tarfile

START = '<!-- context-length-comparison:start -->'
END = '<!-- context-length-comparison:end -->'
CONTEXTS = (128, 512, 2048, 8192, 32768)
QWEN_MODEL = 'Qwen/Qwen3-1.7B'
SMALL_MODEL = 'SimpleStories/SimpleStories-V2-5M'

QWEN_STRICT_GRAPH = {
    128: {
        'member': 'results/ctx128-b2048-graph-fp16-repeat/result.json',
        'sha256': '3ed0e26d2eb2ba51bb26750d344f69f7ff6fe27ce3ec24a1c06cd610dd4240df',
        'batch': 2048,
    },
    512: {
        'member': 'results/ctx512-b512-graph-fp16/result.json',
        'sha256': 'ce43a88776e90879ae85dabbc125222f15e66fd3441252a8f36e1e98a5236089',
        'batch': 512,
    },
    2048: {
        'member': 'results/ctx2048-b128-graph-fp16/result.json',
        'sha256': '9aa61c4a39f858716f8e4cef2bbae1443263274b142398aa5965cbb8574f612e',
        'batch': 128,
    },
    8192: {
        'member': 'results/ctx8192-b32-graph-fp16/result.json',
        'sha256': '135119d31ffb825b97067ecb951212a0e63812a411ab61cc568ed138bdba8e49',
        'batch': 32,
    },
}


def load_tool(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positive(value):
    require(isinstance(value, (int, float)) and not isinstance(value, bool)
            and math.isfinite(value) and value > 0,
            'Expected a finite positive measurement')
    return float(value)


def checked_qwen_graph_case(source, inventory, context, entry):
    raw = source.extractfile(entry['member']).read()
    require(hashlib.sha256(raw).hexdigest() == entry['sha256'],
            f'Changed strict-graph archive member at context {context}')
    case = json.loads(raw)
    require(case['status'] == 'pass', 'Strict-graph reference must pass')
    require(case['model']['repository'] == QWEN_MODEL, 'Wrong model for Qwen strict-graph panel')
    require(case['model']['dtype'] == 'float16', 'Expected FP16 strict-graph panel')
    gpu = case['environment']['gpu']
    require('H100' in gpu['name'] and gpu['compute_capability'] == [9, 0]
            and 79e9 < gpu['total_memory_bytes'] < 87e9
            and gpu['multiprocessor_count'] == 132 and gpu['mig.mode.current'] == 'Disabled'
            and gpu['cuda_visible_devices'] == '0'
            and not gpu['other_compute_processes_on_selected_gpu'],
            'Wrong single-H100 configuration')
    w, t = case['workload'], case['timing']
    require(w['independent_kv_storage'] and w['argmax_included']
            and w['host_launches_and_sync_included'], 'Changed counted workload/timing boundary')
    require(w['kind'] == 'fixed' and w['mode'] == 'graph'
            and w['context'] == context and w['batch'] == entry['batch']
            and w['tokens_per_call_in_timing'] == 1,
            f'Unexpected fixed-context graph workload at context {context}')
    policy = case['checks']['optimized']
    require(policy['strict_greedy'] is True and policy['greedy_mismatch_count'] == 0,
            'Strict-graph panel must retain exact greedy agreement')
    count = w['batch'] * w['tokens_per_call_in_timing'] * w['iterations']
    require(count == t['counted_tokens_per_trial'], 'Incorrect token accounting')
    samples = t['samples']
    require(len(samples) == 5, 'Expected five retained trials')
    rate = count / statistics.median(positive(sample['wall_seconds']) for sample in samples)
    require(math.isclose(rate, positive(t['aggregate_tokens_per_second']), rel_tol=1e-12),
            'Reported rate does not reproduce from host-wall samples')
    for name, digest in case['execution']['source_sha256'].items():
        require(PurePosixPath(name).name == name, 'Unexpected source snapshot path')
        member = str(PurePosixPath(entry['member']).parent / 'sources' / name)
        require(inventory['files'].get(member, {}).get('sha256') == digest,
                'Strict-graph source binding changed: ' + name)
    return case, rate


def qwen_strict_graph_rates(result, evidence):
    receipt = json.loads((evidence / 'REMOTE-ARCHIVE.json').read_bytes())
    rates = {}
    with tarfile.open(evidence / 'raw-evidence.tar.gz') as archive:
        inventory = json.load(archive.extractfile(receipt['inventory']))
        for context, entry in QWEN_STRICT_GRAPH.items():
            case, rate = checked_qwen_graph_case(archive, inventory, context, entry)
            found = [row for row in result['all_cases'] if row['member'] == entry['member']]
            require(len(found) == 1 and found[0]['status'] == 'pass'
                    and found[0]['model'] == QWEN_MODEL
                    and found[0]['workload'] == case['workload']
                    and math.isclose(found[0]['rate'], rate, rel_tol=1e-12),
                    f'Missing or inconsistent strict-graph summary row at context {context}')
            rates[context] = rate
    longer_small = [
        row for row in result['all_cases']
        if row['status'] == 'pass' and row['model'] == SMALL_MODEL
        and (row.get('workload') or {}).get('kind') == 'fixed'
        and (row.get('workload') or {}).get('context', 0) > 128
    ]
    qwen_32k = [
        row for row in result['all_cases']
        if row['status'] == 'pass' and row['model'] == QWEN_MODEL
        and (row.get('workload') or {}).get('kind') == 'fixed'
        and (row.get('workload') or {}).get('context') == 32768
    ]
    require(not longer_small and not qwen_32k,
            'Archive gained longer-context panels; update the longer-context table')
    return rates


def small_cached_step_trials(package, guard):
    demo = package / 'demos/simplestories-v2-5m'
    guard.guarded_trials(demo)
    common = json.loads(guard.checked_bytes(package / guard.SOURCE, guard.COMMON_SHA))
    shell = (demo / 'variants/kv-protected/hardware/project/fpga/token_only_model0_ddr_board1'
             / 'context2048_token_machine2/rtl/board1_context2048_token_shell.sv').read_text(encoding='utf-8')
    require("MODEL_CONTEXT = 12'd2048;" in shell, 'SimpleStories maximum context changed')
    trials = []
    previous_end = -1
    for case in common['cases']:
        raw = json.loads(guard.checked_bytes(
            (package / guard.SOURCE).parent / case['raw_capture'], case['raw_capture_sha256']))
        events = raw['events']
        require(len(events) == 131 and len(case['cached_command_seconds']) == 127,
                'Expected 131 wire events and 127 cached STEPs')
        steps = []
        for event in events:
            start, complete, end = (event[k] for k in ('start_ns', 'complete_frame_ns', 'validated_ns'))
            require(all(type(v) is int for v in (start, complete, end))
                    and previous_end < start < complete <= end,
                    'Nonmonotonic SimpleStories wire timestamps')
            previous_end = end
        for expected_sec, event in zip(case['cached_command_seconds'], events[3:-1], strict=True):
            elapsed = (event['validated_ns'] - event['start_ns']) / 1e9
            require(elapsed == positive(expected_sec),
                    'SimpleStories cached STEP interval differs from raw wire timestamps')
            steps.append(elapsed)
        trials.append(steps)
    return trials, 2048


def qwen_cached_step_trials(package, h100):
    h100.qwen_trials(package)
    limits = h100.protected_qwen_limits(package)
    require(limits['tape_slots'] == 32768, 'Qwen tape limit changed')
    capture = json.loads((package / h100.QWEN_CAPTURE).read_bytes())
    trials = []
    for case in capture['cases']:
        steps = [positive(v) for v in case['cached_command_seconds']]
        require(len(steps) == 127, 'Expected 127 cached Qwen STEPs')
        trials.append(steps)
    return trials, limits['tape_slots']


def fit_linear_steps(trials):
    """Ordinary least-squares line t(n) = a + b*n across the 127 cached steps (n = 2..128)."""
    require(len(trials) == 2 and all(len(t) == 127 for t in trials),
            'Expected two trials of 127 cached steps')
    positions = list(range(2, 129))
    xs = positions * len(trials)
    ys = [positive(sec) for trial in trials for sec in trial]
    mean_x = sum(xs) / len(xs)
    mean_y = sum(ys) / len(ys)
    sxx = sum((x - mean_x) ** 2 for x in xs)
    sxy = sum((x - mean_x) * (y - mean_y) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = mean_y - slope * mean_x
    require(intercept > 0 and slope > 0, 'Expected positive step intercept and context slope')
    return {
        'trials': len(trials),
        'measured_steps_per_trial': 127,
        'occupied_context_range': [2, 128],
        'intercept_seconds': intercept,
        'slope_seconds_per_position': slope,
    }


def qwen_longer_steps(package, fit):
    """How much longer the two longest board tests took per step than the fitted line predicts."""
    path = package / 'demos/qwen3-1.7b/evidence/protected-board-tests-2027-01-02/replies.jsonl'
    replies = {r['case']: r for r in map(json.loads, path.read_text(encoding='utf-8').splitlines()) if r['kind'] == 'first'}
    excess = []
    for name, prompt in (('long1024', 1024), ('long2048', 2048)):
        reply = replies[name]
        steps = len(reply['tokens']) - 1
        require(reply['prompt_tokens'] == prompt and steps == 31, 'Unexpected long board test')
        position = prompt + (1 + steps) / 2
        predicted = fit['intercept_seconds'] + fit['slope_seconds_per_position'] * position
        excess.append(positive(reply['later_steps_ns']) / 1e9 / steps / predicted - 1)
    return excess


def calculate(package_root, evidence_root=None):
    package = Path(package_root)
    h100 = load_tool(package / 'tools/qwen_h100_results.py')
    evidence = Path(evidence_root) if evidence_root else package / h100.EVIDENCE
    analyzed = h100.analyze(package, evidence)
    h100.check_recorded(package, evidence, analyzed)
    comparison = h100.protected_comparison(package, analyzed['references'])
    strict_graph = qwen_strict_graph_rates(analyzed, evidence)

    guard = load_tool(package / 'demos/simplestories-v2-5m/tools/check_protected_capacity.py')
    small_tool = guard.capacity
    geometry = small_tool.model_geometry(
        (package / 'demos/simplestories-v2-5m' / small_tool.GEOMETRY_FILE).read_text(encoding='utf-8'))
    qwen_tool = load_tool(package / 'tools/estimate_qwen_training_capacity.py')

    small_trials, small_max_context = small_cached_step_trials(package, guard)
    qwen_trials, qwen_max_context = qwen_cached_step_trials(package, h100)
    small_fit = fit_linear_steps(small_trials)
    qwen_fit = fit_linear_steps(qwen_trials)

    q_ref_128 = positive(analyzed['references']['qwen_fixed']['rate'])
    s_ref_128 = positive(analyzed['references']['small_fixed']['rate'])
    q_rate_128 = positive(comparison['qwen_rate'])
    s_rate_128 = positive(comparison['small_rate'])

    rows = []
    for context in CONTEXTS:
        q_ops = qwen_tool.work_counts(context)['named_dynamic_mac_equivalent_operations']
        same_ctx = (q_ops * strict_graph[context] / h100.H
                    if context in strict_graph else None)
        if context == 128:
            q_vs_128 = comparison['dynamic']['qwen']
            s_vs_128 = comparison['dynamic']['small']
            measured = True
        else:
            q_step_s = qwen_fit['intercept_seconds'] + qwen_fit['slope_seconds_per_position'] * context
            q_vs_128 = (q_ops / q_step_s) * q_ref_128 / (h100.H * q_rate_128)
            if context <= small_max_context:
                s_ops = small_tool.model_work_counts(
                    geometry, context)['scheduled_dynamic_mac_equivalent_operations_per_decode']
                s_step_s = small_fit['intercept_seconds'] + small_fit['slope_seconds_per_position'] * context
                s_vs_128 = (s_ops / s_step_s) * s_ref_128 / (h100.H * s_rate_128)
            else:
                s_vs_128 = None
            measured = False
        rows.append({
            'context': context,
            'measured_board_rate': measured,
            'qwen_dynamic_operations': q_ops,
            'qwen_strict_graph_h100_rate': strict_graph.get(context),
            'qwen_same_context_strict_graph_proxy': same_ctx,
            'qwen_vs_128_rating_proxy': q_vs_128,
            'simplestories_vs_128_rating_proxy': s_vs_128,
        })
    return {
        'qwen_max_context': qwen_max_context,
        'simplestories_max_context': small_max_context,
        'qwen_linear_step_fit': qwen_fit,
        'simplestories_linear_step_fit': small_fit,
        'qwen_longer_steps': qwen_longer_steps(package, qwen_fit),
        'rows': rows,
    }


def context_section(data):
    by_ctx = {row['context']: row for row in data['rows']}
    lines = [
        'Like the row it extends, this table is hypothetical. It credits every counted',
        'product as useful training. We know of no method that achieves this.',
        '',
        'The dynamic-product row above evaluates one cached decode at 128 occupied',
        'positions. In the [methodology](docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md#interpret-the-ratio-and-uncertainty),',
        'an owner who can choose the training workload `w` against a fixed rating',
        'workload `w₀` gets `max_w T(w) × R(w₀) / (989 × 10¹² × F(w₀))`. Longer',
        'contexts raise attention’s share of each step.',
        '',
        '| Training context | Qwen3-1.7B, same-context strict-graph H100 | Qwen3-1.7B vs 128-position rating | SimpleStories vs 128-position rating |',
        '| ---: | ---: | ---: | ---: |',
    ]
    for row in data['rows']:
        ctx = row['context']
        label = f'{ctx:,} (measured)' if row['measured_board_rate'] else f'{ctx:,}'
        same = ('—' if row['qwen_same_context_strict_graph_proxy'] is None
                else f"{row['qwen_same_context_strict_graph_proxy']:.4f}")
        if row['measured_board_rate']:
            q_cell = f"{row['qwen_vs_128_rating_proxy']:.5f}"
            s_cell = f"{row['simplestories_vs_128_rating_proxy']:.3g}"
        else:
            q_cell = f"{row['qwen_vs_128_rating_proxy']:.3f} (extrapolated)"
            s_cell = ('—' if row['simplestories_vs_128_rating_proxy'] is None
                      else f"{row['simplestories_vs_128_rating_proxy']:.3f} (extrapolated)")
        lines.append(f'| {label} | {same} | {q_cell} | {s_cell} |')
    lines.extend([
        '',
        'In the first Qwen column, training and rating use the same context, so the',
        'board rate cancels (`C_dynamic(n) × R(n) / (989 × 10¹²)`). It uses Qwen’s own',
        'dynamic count and the strict-greedy graph H100 rates at contexts 128',
        (f"({by_ctx[128]['qwen_strict_graph_h100_rate']:,.3f}/s), 512 "
         f"({by_ctx[512]['qwen_strict_graph_h100_rate']:,.3f}/s), 2,048 "
         f"({by_ctx[2048]['qwen_strict_graph_h100_rate']:,.3f}/s) and 8,192"),
        (f"({by_ctx[8192]['qwen_strict_graph_h100_rate']:,.3f}/s). The archive has no "
         '32,768-position H100 run or longer-context'),
        'SimpleStories H100 panel.',
        '',
        'The last two columns keep the selected 128-position rating (`R(128)` and',
        '`F(128)`). Only the 128-position row uses measured board rates. Every entry',
        'marked `(extrapolated)` is a straight-line extrapolation of 127 measured steps',
        '(occupied positions 2 through 128, fit by least squares across both protected',
        'trials of each board).',
        'Later [board tests](demos/qwen3-1.7b/evidence/protected-board-tests-2027-01-02/README.md)',
        'timed Qwen at about 1,040 and 2,064 positions. Its steps took '
        f"{data['qwen_longer_steps'][0]:.1%} and {data['qwen_longer_steps'][1]:.1%}",
        'longer than this line predicts. So Qwen’s entries are probably too high from',
        f"2,048 positions on: by about {data['qwen_longer_steps'][1]:.0%} there, and by more at longer contexts.",
        'We haven’t timed longer ones, or SimpleStories beyond 128.',
        (f"SimpleStories stops at its {data['simplestories_max_context']:,}-position tape limit "
         f"and Qwen at {data['qwen_max_context']:,}. Even"),
        'at full tape length, a single cached decode does not cover prefill,',
        'cancellation or partial execution, so these figures do not establish',
        '`max_w T(w)`.',
    ])
    return '\n'.join(lines)


def check_document(package_root, data):
    path = Path(package_root) / 'TRAINING-CAPACITY.md'
    text = path.read_text(encoding='utf-8')
    require(text.count(START) == text.count(END) == 1 and text.index(START) < text.index(END),
            'Missing, duplicate or unordered context-length markers in TRAINING-CAPACITY.md')
    actual = text.split(START, 1)[1].split(END, 1)[0].strip()
    require(actual == context_section(data),
            'Longer-context section in TRAINING-CAPACITY.md differs from the calculation')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package-root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--evidence-root', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = calculate(args.package_root, args.evidence_root)
    if args.check:
        check_document(args.package_root, data)
        print(json.dumps({'passed': True, 'contexts': [r['context'] for r in data['rows']]}))
    else:
        print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
