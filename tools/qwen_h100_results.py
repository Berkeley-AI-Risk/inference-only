#!/usr/bin/env python3
"""Verify saved H100 evidence and reproduce conditional comparison arithmetic.

Standard library only. No GPU/model execution, network access or file writes.
"""
import argparse
import csv
import hashlib
import importlib.util
import json
import math
from pathlib import Path, PurePosixPath
import statistics
import tarfile

EVIDENCE = 'evidence/qwen-h100-2026-10-25'
MODELS = {'qwen_fixed': 'Qwen/Qwen3-1.7B',
          'qwen_primary': 'Qwen/Qwen3-1.7B',
          'small_fixed': 'SimpleStories/SimpleStories-V2-5M'}
H = 989_000_000_000_000
SUMMARY_START = '<!-- capacity-comparison-summary:start -->'
SUMMARY_END = '<!-- capacity-comparison-summary:end -->'
TABLE_START = '<!-- capacity-comparison-table:start -->'
TABLE_END = '<!-- capacity-comparison-table:end -->'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positive(value):
    require(isinstance(value, (int, float)) and math.isfinite(value) and value > 0,
            'Expected a finite positive measurement')
    return value


def checked_case(source, inventory, entry, role):
    raw = source.extractfile(entry['member']).read()
    require(hashlib.sha256(raw).hexdigest() == entry['sha256'], 'Selected case identity changed')
    case = json.loads(raw)
    require(case['status'] == 'pass', 'Selected reference must pass its stated policy')
    require(case['model']['repository'] == MODELS[role], 'Wrong model for reference role')
    require(case['model']['dtype'] == 'float16', 'This recorded comparison uses FP16')
    gpu = case['environment']['gpu']
    require('H100' in gpu['name'] and gpu['compute_capability'] == [9, 0]
            and 79e9 < gpu['total_memory_bytes'] < 87e9
            and gpu['multiprocessor_count'] == 132 and gpu['mig.mode.current'] == 'Disabled'
            and gpu['cuda_visible_devices'] == '0'
            and not gpu['other_compute_processes_on_selected_gpu'], 'Wrong single-H100 configuration')
    w, t = case['workload'], case['timing']
    require(w['independent_kv_storage'] and w['argmax_included']
            and w['host_launches_and_sync_included'], 'Changed counted workload/timing boundary')
    if role == 'qwen_primary':
        require(w['kind'] == 'continuation' and w['prompt'] == 'single_token'
                and w['tokens_per_call_in_timing'] == 127, 'Wrong one-token continuation workload')
        require(case['checks']['optimized']['greedy_mismatch_count'] == 0,
                'Primary continuation must retain exact trajectory agreement')
    else:
        require(w['kind'] == 'fixed' and w['context'] == 128
                and w['tokens_per_call_in_timing'] == 1, 'Fixed and growing contexts cannot be substituted')
    count = w['batch'] * w['tokens_per_call_in_timing'] * w['iterations']
    require(count == t['counted_tokens_per_trial'], 'Incorrect token accounting')
    samples = t['samples']
    require(len(samples) == 5, 'Expected five retained trials')
    rate = count / statistics.median(positive(s['wall_seconds']) for s in samples)
    require(math.isclose(rate, positive(t['aggregate_tokens_per_second']), rel_tol=1e-12),
            'Reported rate does not reproduce from host-wall samples')
    for name, digest in case['execution']['source_sha256'].items():
        require(PurePosixPath(name).name == name, 'Unexpected source snapshot path')
        member = str(PurePosixPath(entry['member']).parent / 'sources' / name)
        require(inventory['files'].get(member, {}).get('sha256') == digest,
                'Selected case source binding changed: ' + name)
    return case, rate


def reference_measurements(package_root, evidence_root=None):
    """Verify the common archive and selection without invoking a calculator.

    Both model assessments use this evidence boundary. Keeping it separate
    from comparison arithmetic avoids a circular dependency on either model.
    """
    package = Path(package_root)
    evidence = Path(evidence_root) if evidence_root else package / EVIDENCE
    selection_raw = (evidence / 'SELECTED-REFERENCES.json').read_bytes()
    selection = json.loads(selection_raw)
    require(set(selection['cases']) == set(MODELS), 'Missing or extra reference role')
    receipt = json.loads((evidence / 'REMOTE-ARCHIVE.json').read_text())
    archive = evidence / 'raw-evidence.tar.gz'
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == receipt['sha256'],
            'Raw archive differs from independently recorded remote identity')
    with tarfile.open(archive) as source:
        members = source.getmembers()
        require(len({m.name for m in members}) == len(members), 'Duplicate archive member')
        for m in members:
            path = PurePosixPath(m.name)
            require(m.isfile() and not path.is_absolute() and '..' not in path.parts
                    and str(path) == m.name, 'Unsafe archive path/type')
        inventory = json.load(source.extractfile(receipt['inventory']))
        require({m.name for m in members} == set(inventory['files']) | {receipt['inventory']},
                'Archive membership differs from remote inventory')
        for name, expected in inventory['files'].items():
            raw = source.extractfile(name).read()
            require(len(raw) == expected['bytes'] and hashlib.sha256(raw).hexdigest() == expected['sha256'],
                    'Changed archived evidence: ' + name)
        cases, rates = {}, {}
        for role, entry in selection['cases'].items():
            cases[role], rates[role] = checked_case(source, inventory, entry, role)
        all_cases = []
        for m in members:
            if m.name.startswith('results/') and m.name.endswith('/result.json'):
                case = json.load(source.extractfile(m))
                all_cases.append({'member': m.name, 'status': case['status'], 'error': case.get('error'),
                                  'model': case.get('model', {}).get('repository'),
                                  'workload': case.get('workload'),
                                  'rate': case.get('timing', {}).get('aggregate_tokens_per_second')})
    return dict(selection_raw=selection_raw, selection=selection, receipt=receipt,
                inventory=inventory, cases=cases, rates=rates, all_cases=all_cases)


def analyze(package_root, evidence_root=None):
    package = Path(package_root)
    measured = reference_measurements(package, evidence_root)
    selection_raw, selection, receipt, inventory, cases, rates, all_cases = (
        measured[key] for key in ('selection_raw', 'selection', 'receipt', 'inventory',
                                 'cases', 'rates', 'all_cases'))
    spec = importlib.util.spec_from_file_location('qwen_capacity',
                Path(__file__).with_name('estimate_qwen_training_capacity.py'))
    capacity = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(capacity)
    baseline = capacity.estimate(package)
    q_coefficients = baseline['phi_proxy_coefficient_per_reference_tps']
    q = {name: value * rates['qwen_fixed'] for name, value in q_coefficients.items()
         if name != 'named_schedule_story_continuation'}
    small_spec = importlib.util.spec_from_file_location('simplestories_capacity',
                package / 'demos/simplestories-v2-5m/tools/estimate_training_capacity.py')
    small_capacity = importlib.util.module_from_spec(small_spec)
    small_spec.loader.exec_module(small_capacity)
    small_package = package / 'demos/simplestories-v2-5m'
    small_inputs = small_capacity.estimate(small_package)
    require(small_inputs['measured_reference']['member_sha256'] == selection['cases']['small_fixed']['sha256']
            and small_inputs['measured_reference']['archive_sha256'] == receipt['sha256']
            and small_inputs['measured_reference']['aggregate_tokens_per_second'] == rates['small_fixed'],
            'SimpleStories and cross-model calculations selected different references')
    fs = positive(small_inputs['inputs']['fpga_inference_rate_proxy'])
    require(small_inputs['inputs']['fpga_context_positions'] ==128
            and small_inputs['inputs']['measured_single_step_repetitions'] ==2,
            'Changed selected SimpleStories paired fixed-context workload')
    small_metrics_raw = (small_package / small_capacity.METRICS_FILE).read_bytes()
    rs = rates['small_fixed']
    credited = small_inputs['scenarios']
    small = {
        'named_schedule_context128': credited['fixed_schedule_dynamic_work_allowance']['operations_per_decode_credited'] * rs / H,
        'named167_every_cycle': credited['dynamic_lanes_full_credit']['operation_rate_proxy'] * rs / (H * fs),
        'all692_every_cycle': credited['all_mapped_multipliers_full_credit']['operation_rate_proxy'] * rs / (H * fs),
        'matrix_schedule_context128': credited['weight_enforcement_failure_fixed_schedule']['operations_per_decode_credited'] * rs / H}
    comparison = {}
    for label, key in [('named_schedule', 'named_schedule_context128'),
                       ('all_named_runtime_units_every_cycle', 'named167_every_cycle'),
                       ('all_functional_multipliers_every_cycle', 'all692_every_cycle'),
                       ('replace_accepted_weights_same_schedule', 'matrix_schedule_context128')]:
        comparison[label] = {'qwen_phi_proxy': q[key], 'simplestories_phi_proxy': small[key],
                             'qwen_divided_by_simplestories': q[key] / small[key]}
    references = {}
    for role, case in cases.items():
        check = case['checks']['optimized']
        references[role] = {'rate': rates[role], 'batch': case['workload']['batch'],
                            'mode': case['workload']['mode'], 'dtype': case['model']['dtype'],
                            'main_greedy_disagreements': check['greedy_mismatch_count'],
                            'main_greedy_comparisons': check['token_comparisons'],
                            'member': selection['cases'][role]['member'],
                            'sha256': selection['cases'][role]['sha256']}
    speed_spec = importlib.util.spec_from_file_location('common_fpga_speed',
                Path(__file__).with_name('fpga_speed_benchmark.py'))
    speed = importlib.util.module_from_spec(speed_spec)
    speed_spec.loader.exec_module(speed)
    matched = next(row for row in speed.calculate(package)['rows'] if row['id'] == 'qwen3-1.7b')
    matched_record = ({'source': 'benchmarks/fpga-speed/results.json',
                       'identity': matched['identity'], 'rate': matched['rate']}
                      if matched['complete'] else None)
    primary_named_mean = sum(capacity.work_counts(n)['named_dynamic_mac_equivalent_operations']
                             for n in range(2, 129)) / 127
    return {'schema': 'qwen-h100-conditional-comparison-v1',
            'selection_sha256': hashlib.sha256(selection_raw).hexdigest(),
            'archive_sha256': receipt['sha256'], 'verified_payload_files': len(inventory['files']),
            'case_counts': {'total': len(all_cases), 'pass': sum(c['status'] == 'pass' for c in all_cases),
                            'failed': sum(c['status'] == 'failed' for c in all_cases)},
            'references': references, 'fixed_context_conditional_comparison': comparison,
            'qwen_fixed_context_phi_proxy': q,
            'qwen_one_token_named_schedule': {'mean_ops_per_cached_token': primary_named_mean,
                                             'conditional_phi_proxy': primary_named_mean * rates['qwen_primary'] / H,
                                             'matching_128_output_fpga_measurement_pending': not matched['complete'],
                                             'matching_fpga_measurement': matched_record},
            'small_fpga_context128_single_step_tps': fs,
            'small_fpga_metrics_sha256': hashlib.sha256(small_metrics_raw).hexdigest(),
            'small_fpga_image_sha256': small_inputs['inputs']['selected_fpga_image_sha256'],
            'small_fixed_context_step_repetitions': small_inputs['inputs']['measured_single_step_repetitions'],
            'small_structural_counts': {key: small_inputs['inputs'][key] for key in ('mapped_multiplier_primitives', 'dynamic_multiplier_instances')},
            'small_capacity_source_sha256': small_inputs['source_sha256'],
            'qwen_fpga_measured_rates': baseline['fpga_measured_rates'],
            'all_cases': all_cases,
            'limitations': ['Achieved parent-model FP16 reference scores, not proven maxima or licensed ratings.',
                            'The conditional arithmetic access is hypothetical; no useful training attack is demonstrated.',
                            'FPGA fixed-context intervals are host-timed STEPs; SimpleStories pools two matching intervals. These are not peak ratings.',
                            'Compiled scores use the explicit logit-tolerance policy and retain greedy disagreements.',
                            'The upstream floating-point parents differ from the FPGA numerical functions.']}


SMALL = 'demos/simplestories-v2-5m'
QWEN_CAPTURE = 'demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json'
QWEN_SHA = '082a5bd3377212627fc9004df40c7b0fee6ef6261a4651553a50a52bd12953c7'


def load_tool(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_recorded(package, evidence, result):
    demo = package / SMALL
    small = load_tool(demo / 'tools/estimate_training_capacity.py')
    require(result == small.recorded_result(demo, evidence),
            'Saved conditional calculations differ from the evidence')


def qwen_trials(package):
    rows = json.loads((package / 'benchmarks/fpga-speed/selection.json').read_bytes())['rows']
    row, = [r for r in rows if r['id'] == 'qwen3-1.7b-protected']
    data = (package / QWEN_CAPTURE).read_bytes()
    require(row['source'] == QWEN_CAPTURE and hashlib.sha256(data).hexdigest() == QWEN_SHA,
            'Expected the protected Qwen capture')
    capture = json.loads(data)
    review = json.loads((package / row['evidence_review']).read_bytes())
    # Includes checkpoint and model identity, both raw logs and all STEP intervals.
    load_tool(package / 'tools/qwen_common_speed_evidence.py').verify(package, row, capture, review)
    require(row['cases'] == [c['name'] for c in capture['cases']] == ['trial-1', 'trial-2']
            and all(len(c['generated_tokens']) == 128 and c['prompt_tokens'] == [9707]
                    for c in capture['cases']), 'Expected two context-128 final STEPs')
    return [positive(case['cached_command_seconds'][-1]) for case in capture['cases']]


def protected_comparison(package, references):
    """Use measured final STEPs, model-level counts and only the guarded G50 inventory."""
    demo = package / SMALL
    guard = load_tool(demo / 'tools/check_protected_capacity.py')
    small = guard.capacity
    s_times = guard.guarded_trials(demo)
    q_times = qwen_trials(package)
    s_rate, q_rate = 2 / sum(s_times), 2 / sum(q_times)
    s_ref, q_ref = [positive(references[k]['rate']) for k in ('small_fixed', 'qwen_fixed')]
    geometry = small.model_geometry((demo / small.GEOMETRY_FILE).read_text())
    s = small.model_work_counts(geometry, 128)
    q = load_tool(package / 'tools/estimate_qwen_training_capacity.py').work_counts(128)

    folder = package / 'evidence/simplestories-g50-multiplier-inventory'
    inventory = load_tool(folder / 'check_inventory.py')
    with (folder / 'inventory.csv').open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    details = json.loads((folder / 'profiles.json').read_bytes())
    inventory.check_tables(rows, details)
    require(details['sha256']['shared_product.fs'] == guard.GUARDED,
            'Multiplier inventory and timed image differ')
    clock = json.loads((package / guard.SOURCE).read_bytes())['identity']['clock_hz']
    project = demo / 'variants/kv-protected/hardware/project'
    uart = (project / 'uart_core.sv').read_text()
    require('.CLKS_PER_BIT(217)' in uart and clock == 25_000_000, 'Protected UART changed')
    for name in ('around1', 'around2'):
        log = package / Path(guard.SOURCE).parent / 'wire' / (name + '.json')
        events = json.loads(log.read_bytes())['events']
        require(len(events) == 131 and all(len(bytes.fromhex(e['rx'])) == 5 for e in events),
                'Protected reply length changed')
    tx = (project / 'fpga/token_only_model0_mac_uart0/rtl/fixed_uart_tx.sv').read_text()
    require("shift_q <= {1'b1, byte_i, 1'b0};" in tx and "bit_q == 4'd9" in tx,
            'Protected UART framing changed')
    shell = (project / 'fpga/token_only_model0_ddr_board1/context2048_token_machine2'
             / 'rtl/board1_context2048_token_shell.sv').read_text()
    require("TAPE_CAPACITY = 12'd2049;" in shell and "MODEL_CONTEXT = 12'd2048;" in shell,
            'Protected tape geometry changed')
    # Every completed APPEND or STEP takes a five-byte reply on the same 8N1 TX.
    wire = small.token_channel_ceiling(2049, clock / (217 * 10 * 5))

    def scheduled(s_count, q_count):
        return {'small_ops': s_count, 'qwen_ops': q_count,
                'small': small.proxy_residual_training_factor(s_count * s_rate, s_rate, s_ref),
                'qwen': small.proxy_residual_training_factor(q_count * q_rate, q_rate, q_ref)}

    def every_cycle(count):
        return {'instances': count,
                'small': small.proxy_residual_training_factor(count * 2 * clock, s_rate, s_ref)}

    return {'small_seconds': s_times, 'qwen_seconds': q_times,
            'small_rate': s_rate, 'qwen_rate': q_rate,
            'tokens': {'ops_per_second': wire,
                       'small': small.proxy_residual_training_factor(wire, s_rate, s_ref)},
            'dynamic': scheduled(s['scheduled_dynamic_mac_equivalent_operations_per_decode'],
                                 q['named_dynamic_mac_equivalent_operations']),
            'matched': scheduled(s['scheduled_dynamic_mac_equivalent_operations_per_decode'],
                                 q['attention_gate_square_operations']),
            'matrix': scheduled(s['dominant_matrix_operations_per_decode'], q['matrix_operations']),
            'signals': every_cycle(details['signal_on_both']),
            'all': every_cycle(details['instances'])}


def comparison_summary(result):
    a, b = result['small_seconds']
    c, d = result['qwen_seconds']
    dynamic = result['dynamic']
    return (
        f"**FPGA board timings.** At 128 positions we pool the last STEP from two runs of each K/V-protected image.\n"
        f"SimpleStories on Tang Mega took {a:.9f} and {b:.9f} s ({result['small_rate']:.5f} evaluations/s).\n"
        f"Qwen3-1.7B on AWS F2 took {c:.9f} and {d:.9f} s ({result['qwen_rate']:.5f} evaluations/s).\n"
        f"One decode counts {dynamic['small_ops']:,} dynamic operations for SimpleStories "
        f"and {dynamic['qwen_ops']:,} for Qwen.\n"
        f"Both counts include attention, feed-forward gate products and normalization squares.\n"
        f"Qwen’s count also includes normalization and projection output rescaling and softmax scaling.\n"
        f"Using the SimpleStories rule, Qwen has {result['matched']['qwen_ops']:,} operations per decode."
    )


def comparison_table(result, level=3):
    # Only the explicit-matrix ceiling is rounded up. Other entries are scenarios.
    tokens = math.ceil(result['tokens']['small'] * 1e7) / 1e7
    signals, all_blocks = result['signals'], result['all']
    heading = '#' * level
    header = '| Access assumption | SimpleStories `φ_proxy` | Qwen3-1.7B `φ_proxy` |\n| --- | ---: | ---: |'
    lines = [heading + ' What ordinary tokens allow', '', header,
             f'| Send both matrices as tokens and read their product back as tokens | {tokens:.7f} | — |',
             '', 'This ceiling covers one method. It assumes correct products and ignores inference time.',
             'It does not bound every computation a prompt could express. We have no corresponding',
             'token rate bound for Qwen’s PCIe interface.', '',
             heading + ' Rates with no known method', '',
             'We know of no method that achieves these rates. They show what would be at stake if the protections failed. They are not estimates of what an owner can do, and not knowing a method does not prove that none exists.',
             '', header]
    for key, label in [('dynamic', 'Use every counted dynamic product in a normal decode for training (each model’s own count)'),
                       ('matrix', 'Get the chip to accept other weights and use all its scheduled matrix arithmetic for training')]:
        row = result[key]
        precision = 5 if key == 'dynamic' else 3
        lines.append(f"| {label} | {row['small']:.3g} | {row['qwen']:.{precision}f} |")
    lines.extend([
        f"| One useful multiply–accumulate per clock on each of the {signals['instances']} blocks with signals on both inputs | {signals['small']:.3g} | — |",
        f"| One useful multiply–accumulate per clock on all {all_blocks['instances']} multiplier blocks | {all_blocks['small']:.3g} | — |",
        '', 'The preliminary SimpleStories inventory counts wiring. Some blocks share inputs,',
        f"and {all_blocks['instances'] - signals['instances']} have at least one input tied to a constant. Neither count establishes",
        'control of the operands or access to the results. There is no published multiplier',
        'inventory for the protected Qwen image, so we omit its per-clock estimates.'])
    return '\n'.join(lines)


def check_documents(package, result):
    for name in ('TRAINING-CAPACITY.md', 'docs/benchmarks/H100-BENCHMARK.md'):
        text = (Path(package) / name).read_text(encoding='utf-8')
        for start, end, expected in ((SUMMARY_START, SUMMARY_END, comparison_summary(result)),
                                     (TABLE_START, TABLE_END, comparison_table(result, 4 if name.startswith('docs/') else 3))):
            require(text.count(start) == text.count(end) == 1 and text.index(start) < text.index(end),
                    'Missing, duplicate or unordered comparison markers in ' + name)
            require(text.split(start, 1)[1].split(end, 1)[0].strip() == expected,
                    'Comparison prose/table differs from the calculation in ' + name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--package-root', type=Path, default=Path(__file__).resolve().parents[1])
    p.add_argument('--evidence-root', type=Path)
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    result = analyze(args.package_root, args.evidence_root)
    comparison = protected_comparison(args.package_root, result['references'])
    if args.check:
        evidence = args.evidence_root or args.package_root / EVIDENCE
        check_recorded(args.package_root, evidence, result)
        check_documents(args.package_root, comparison)
        print(json.dumps({'passed': True, 'verified_payload_files': result['verified_payload_files'],
                          'case_counts': result['case_counts'], 'references': result['references']}))
    else:
        print(json.dumps(comparison, indent=2))


if __name__ == '__main__':
    main()
