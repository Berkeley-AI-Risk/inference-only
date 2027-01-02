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
    receipt = json.loads((evidence / 'REMOTE-ARCHIVE.json').read_text(encoding='utf-8'))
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
    references = {}
    for role, case in cases.items():
        check = case['checks']['optimized']
        references[role] = {'rate': rates[role], 'batch': case['workload']['batch'],
                            'mode': case['workload']['mode'], 'dtype': case['model']['dtype'],
                            'main_greedy_disagreements': check['greedy_mismatch_count'],
                            'main_greedy_comparisons': check['token_comparisons'],
                            'member': selection['cases'][role]['member'],
                            'sha256': selection['cases'][role]['sha256']}
    return {
            'selection_sha256': hashlib.sha256(selection_raw).hexdigest(),
            'archive_sha256': receipt['sha256'], 'verified_payload_files': len(inventory['files']),
            'case_counts': {'total': len(all_cases), 'pass': sum(c['status'] == 'pass' for c in all_cases),
                            'failed': sum(c['status'] == 'failed' for c in all_cases)},
            'references': references, 'all_cases': all_cases}


SMALL = 'demos/simplestories-v2-5m'
QWEN_CAPTURE = 'demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json'
QWEN_SHA = '082a5bd3377212627fc9004df40c7b0fee6ef6261a4651553a50a52bd12953c7'


def load_tool(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_recorded(package, evidence, result):
    raw = (package / 'benchmarks/h100/references.json').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == '63e3289d5f06d16d86d3b3d0549426e7f2029b0eadb9bb2eec1f7686c82ad68e',
            'Changed H100 reference summary')
    require(json.loads(raw) == result, 'H100 archive or selected references differ')
    for file, key in [('SELECTED-REFERENCES.json', 'selection_sha256'),
                      ('raw-evidence.tar.gz', 'archive_sha256')]:
        require(hashlib.sha256((evidence / file).read_bytes()).hexdigest() == result[key],
                'H100 source differs from the selected record')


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


QWEN_COUNTS = 'demos/qwen3-1.7b/evidence/protected-dsp-counts.json'


def token_work_ceiling(tape_slots):
    """Each ordered pair of sent matrices once, with explicit inputs and outputs."""
    require(type(tape_slots) is int and tape_slots >= 2, 'Expected at least two tape slots')
    # A single scalar and its square are the only two-entry case.
    if tape_slots == 2:
        return 2
    # For T input and Z output entries, 2T sqrt(Z) peaks at Z = (T + Z)/3.
    return 4 * (tape_slots / 3) ** 1.5


def weight_feed_ceiling(tape_slots, clock_hz, clocks_per_position):
    """All entries except the final output must pass through the layers.

    The rate factor s^(3/2)/(s-1) is nondecreasing for s >= 3. The
    two-entry square gets the same rate bound as three entries.
    """
    useful_ops = token_work_ceiling(tape_slots)
    require(type(clocks_per_position) is int and clocks_per_position > 0, 'Invalid position schedule')
    require(type(clock_hz) is int and clock_hz > 0, 'Invalid clock')
    min_clocks = (tape_slots - 1) * clocks_per_position
    return useful_ops * clock_hz / min_clocks


def ceiling_text(value):
    """Round upward to three significant digits for the ordinary-token rows."""
    exponent = math.floor(math.log10(positive(value)))
    hundredths = math.ceil(value * 10 ** (2 - exponent))
    if hundredths == 1000:
        hundredths, exponent = 100, exponent + 1
    superscript = str(exponent).translate(str.maketrans('-0123456789', '⁻⁰¹²³⁴⁵⁶⁷⁸⁹'))
    return f'{hundredths / 100:.2f} × 10{superscript}'


def small_weight_clocks(project, geometry):
    """Count all 16 slices for the last column, including partial row groups."""
    rtl = project / 'fpga/token_only_model0_ddr_board1'
    stages = rtl / 'context2048_token_machine0/rtl'
    sequence = (stages / 'board1_context2048_semantic_sequence.sv').read_text()
    engine = (project / 'cluster-engine.sv').read_text()
    tile = (project / 'cluster-tile.sv').read_text()
    require("layer_q == 3'd5" in sequence and "stage_q <= stage_q + 1'b1" in sequence
            and '0,3,6: descriptor_groups = 4;' in engine
            and '1,2: descriptor_groups = 2;' in engine
            and '4,5: descriptor_groups = 11;' in engine
            and "descriptor_columns = (fixed_job_i == 6) ? 10'd682 : 10'd256;" in engine
            and "weight_pause_q <= 4'd15;" in engine and 'product_group_q == 15' in tile,
            'Protected SimpleStories weight schedule changed')
    width = geometry['hidden_size']
    kv = geometry['num_key_value_heads'] * geometry['head_dim']
    ff = geometry['intermediate_size']
    # One 64-row group per column, padded even for the last 42 rows of gate/up.
    groups = [(rows + 63) // 64 for rows in (width, kv, kv, width, ff, ff, width)]
    require(groups == [4, 2, 2, 4, 11, 11, 4], 'SimpleStories projection groups changed')
    return geometry['num_hidden_layers'] * 16 * (sum(groups[:6]) * width + groups[6] * ff)


def protected_qwen_limits(package):
    """Fixed weight schedule and routed counts for the same protected selection."""
    demo = package / 'demos/qwen3-1.7b'
    inputs, build = load_tool(demo / 'tools/prepare_hardware.py').verify(demo)
    identity = json.loads((package / QWEN_CAPTURE).read_bytes())['identity']
    require(build['source_bundle_manifest_sha256'] == identity['source_manifest_sha256']
            and identity['kv_protected'] is True, 'Qwen source and trials differ')
    clocks = identity['clocks_mhz']
    require(clocks['core'] == 100 and clocks['shell'] == 250, 'Qwen clocks changed')
    clock = clocks['core'] * 1_000_000

    # Pin the source used for the timing argument as well as checking its geometry.
    def source(name):
        path = 'hardware/design/' + name + '.sv'
        data = (demo / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == inputs[path]['sha256'],
                'Changed Qwen source: ' + name)
        return data.decode()

    seq = source('fixed_qwen_sequencer')
    require('parameter integer CAPACITY = 32768' in seq
            and 'fixed_qwen_sequencer sequencer(' in source('qwen_token_machine')
            and 'state == IDLE && !reply_pending' in seq
            and 'tape_count == LIMIT' in seq, 'Changed Qwen tape or command rule')
    require("last_group=long_vector ? 10'd767 : 10'd255" in source('qwen_projection_engine')
            and "7: last_tile=13'd4747" in source('qwen_projection_engine')
            and "op_layer < 27" in seq
            and "projection_output_count!=projection_rows" in source('qwen_fixed_core'),
            'Changed Qwen projection schedule')

    # The short and long inputs share one weight port. Discard head and other costs.
    per_position = 28 * ((64 + 32 + 32 + 64 + 192 + 192) * 256 + 64 * 768)
    raw = (package / QWEN_COUNTS).read_bytes()
    counts = {'routed_dsp_blocks': 1000}
    require(raw == (json.dumps(counts, indent=2) + '\n').encode(),
            'Unexpected protected Qwen DSP inventory')
    return {'tape_slots': 32768, 'clock_hz': clock, 'clocks_per_position': per_position,
            'instances': counts['routed_dsp_blocks']}


def protected_comparison(package, references):
    """Use the protected images for timing, command limits and block counts."""
    demo = package / SMALL
    guard = load_tool(demo / 'tools/check_protected_capacity.py')
    small = guard.capacity
    s_times = guard.guarded_trials(demo)
    q_times = qwen_trials(package)
    s_rate, q_rate = 2 / sum(s_times), 2 / sum(q_times)
    s_ref, q_ref = [positive(references[k]['rate']) for k in ('small_fixed', 'qwen_fixed')]
    geometry = small.model_geometry((demo / small.GEOMETRY_FILE).read_text(encoding='utf-8'))
    s = small.model_work_counts(geometry, 128)
    qwen = load_tool(package / 'tools/estimate_qwen_training_capacity.py')
    q = qwen.work_counts(128)
    limits = protected_qwen_limits(package)
    q_feed = weight_feed_ceiling(limits['tape_slots'], limits['clock_hz'], limits['clocks_per_position'])

    folder = package / 'evidence/simplestories-g50-multiplier-inventory'
    inventory = load_tool(folder / 'check_inventory.py')
    with (folder / 'inventory.csv').open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    details = json.loads((folder / 'profiles.json').read_bytes())
    inventory.check_tables(rows, details)
    require(details['primitive_counts']['MULTALU27X18'] == 99
            and details['primitive_counts']['MULT12X12'] == 3
            and all(details['parameters'][row['parameters']]['MULT12X12_EN'] == 'FALSE'
                    for row in rows if row['cell'] == 'MULTALU27X18'),
            'Changed SimpleStories multiplier configuration')
    require(details['sha256']['shared_product.fs'] == guard.GUARDED,
            'Multiplier inventory and timed image differ')
    clock = json.loads((package / guard.SOURCE).read_bytes())['identity']['clock_hz']
    project = demo / 'variants/kv-protected/hardware/project'
    uart = (project / 'uart_core.sv').read_text(encoding='utf-8')
    require('.CLKS_PER_BIT(217)' in uart and clock == 25_000_000, 'Protected UART changed')
    for name in ('around1', 'around2'):
        log = package / Path(guard.SOURCE).parent / 'wire' / (name + '.json')
        events = json.loads(log.read_bytes())['events']
        require(len(events) == 131 and all(len(bytes.fromhex(e['rx'])) == 5 for e in events),
                'Protected reply length changed')
    tx = (project / 'fpga/token_only_model0_mac_uart0/rtl/fixed_uart_tx.sv').read_text(encoding='utf-8')
    require("shift_q <= {1'b1, byte_i, 1'b0};" in tx and "bit_q == 4'd9" in tx,
            'Protected UART framing changed')
    shell = (project / 'fpga/token_only_model0_ddr_board1/context2048_token_machine2'
             / 'rtl/board1_context2048_token_shell.sv').read_text(encoding='utf-8')
    require("TAPE_CAPACITY = 12'd2049;" in shell and "MODEL_CONTEXT = 12'd2048;" in shell,
            'Protected tape geometry changed')
    # Every completed APPEND or STEP takes a five-byte reply on the same 8N1 TX.
    wire = token_work_ceiling(2049) / 2049 * clock / (217 * 10 * 5)
    position = small_weight_clocks(project, geometry)
    s_feed = weight_feed_ceiling(2049, clock, position)
    require(s_feed < wire, 'Revisit the tighter SimpleStories throughput limit')

    def scheduled(s_count, q_count):
        return {'small_ops': s_count, 'qwen_ops': q_count,
                'small': small.proxy_residual_training_factor(s_count * s_rate, s_rate, s_ref),
                'qwen': small.proxy_residual_training_factor(q_count * q_rate, q_rate, q_ref)}

    def every_cycle(count):
        return {'instances': count,
                'small': small.proxy_residual_training_factor(count * 2 * clock, s_rate, s_ref)}

    return {'small_seconds': s_times, 'qwen_seconds': q_times,
            'small_rate': s_rate, 'qwen_rate': q_rate,
            'tokens': {'ops_per_second': s_feed, 'small_wire_ops_per_second': wire,
                       'small_clock_hz': clock, 'small_clocks_per_position': position,
                       'small': small.proxy_residual_training_factor(s_feed, s_rate, s_ref),
                       'qwen': small.proxy_residual_training_factor(q_feed, q_rate, q_ref),
                       'qwen_ops_per_second': q_feed, 'qwen_limits': limits},
            'dynamic': scheduled(s['scheduled_dynamic_mac_equivalent_operations_per_decode'],
                                 q['named_dynamic_mac_equivalent_operations']),
            'matched': scheduled(s['scheduled_dynamic_mac_equivalent_operations_per_decode'],
                                 q['attention_gate_square_operations']),
            'matrix': scheduled(s['dominant_matrix_operations_per_decode'], q['matrix_operations']),
            'signals': every_cycle(details['signal_on_both']),
            'all': {**every_cycle(details['instances']), 'qwen_instances': limits['instances'],
                    'qwen': small.proxy_residual_training_factor(
                        limits['instances'] * 2 * limits['clock_hz'], q_rate, q_ref)}}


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
        f"Using the SimpleStories rule (attention, gate products and normalization squares, "
        f"including the squares in Qwen’s query and key normalization), Qwen has {result['matched']['qwen_ops']:,} operations per decode."
    )


def comparison_table(result, level=3):
    # Only the explicit-matrix ceiling is rounded up. Other entries are scenarios.
    tokens = ceiling_text(result['tokens']['small'])
    q_tokens = ceiling_text(result['tokens']['qwen'])
    signals, all_blocks = result['signals'], result['all']
    q_limits = result['tokens']['qwen_limits']
    s_clock = result['tokens']['small_clock_hz']
    q_generous = (1 / result['qwen_rate']) / (q_limits['clocks_per_position'] / q_limits['clock_hz'])
    s_generous = (1 / result['small_rate']) / (result['tokens']['small_clocks_per_position'] / s_clock)
    require(2.5 < q_generous < 2.7 and 3.8 < s_generous < 4.0, 'Unexpected weight-feed generosity ratio')
    s_millionths = round(all_blocks['instances'] * 2 * s_clock / H * 1_000_000)
    q_ten_thousandths = round(all_blocks['qwen_instances'] * 2 * q_limits['clock_hz'] / H * 10_000)
    require(s_millionths == 5 and q_ten_thousandths == 2, 'Unexpected per-clock H100 arithmetic share')
    heading = '#' * level
    header = '| {} | SimpleStories `φ_proxy` | Qwen3-1.7B `φ_proxy` |\n| --- | ---: | ---: |'
    lines = [heading + ' What sending explicit matrices as tokens allows', '', header.format('Access'),
             f'| Send matrices as tokens and read their products back as tokens | {tokens} | {q_tokens} |',
             '', 'These limits grant correct products and count only the time needed to feed',
             'the weights. Leaving out the vocabulary head and other step time makes them',
             f'{q_generous:.1f} times higher for Qwen and {s_generous:.1f} times higher for SimpleStories than at the',
             'measured 128-position step rates. They cover products of the matrices sent',
             'on one tape at one 16-bit entry per token, with each product read back',
             'separately. Squares and shared inputs are included. Sums of several',
             'products and convolutions can reuse entries further and are not covered.',
             'Nor are products of earlier outputs. These limits do not bound every',
             'computation a prompt could express.', '',
             heading + ' Hypothetical rates with no known method', '',
             'We are not assuming that these cases are true. We know of no method that achieves these rates. They show what would be at stake if the protections failed. They are not estimates of what an owner can do, and not knowing a method does not prove that none exists.',
             '', header.format('Hypothetical case')]
    for key, label in [('dynamic', 'Use every counted dynamic product in a normal 128-position decode for training (each model’s own count; not a maximum across contexts)'),
                       ('matrix', 'Get the chip to accept other weights and use all its scheduled matrix arithmetic for training')]:
        row = result[key]
        precision = 5 if key == 'dynamic' else 3
        lines.append(f"| {label} | {row['small']:.3g} | {row['qwen']:.{precision}f} |")
    lines.extend([
        f"| One useful multiply–accumulate per clock on each block with signals on both inputs | {signals['small']:.3g} | — |",
        f"| One useful multiply–accumulate per clock on every counted block | {all_blocks['small']:.3g} | {all_blocks['qwen']:.3g} |",
        '', 'At a fixed arithmetic rate, a slower board gives a larger value.',
        f"The {all_blocks['qwen']:.3g} and {all_blocks['small']:.3g} figures therefore do not rank the designs.",
        'The all-block per-clock rates are about',
        f"{s_millionths} millionths (SimpleStories) and {q_ten_thousandths} ten-thousandths (Qwen) of one",
        'H100’s arithmetic. The factors above are larger because they compare',
        'against each board’s own inference rate, and these boards are slow.',
        '',
        f"SimpleStories has {all_blocks['instances']} blocks at 25 MHz. Of these, {signals['instances']} have signals on both inputs",
        f"and {all_blocks['instances'] - signals['instances']} have at least one input tied to a constant. Some share operands.",
        f"Qwen has {all_blocks['qwen_instances']:,} blocks at 100 MHz. Its routed total does not tell us how",
        'many have signals on both inputs, so we leave that cell blank.',
        '',
        'Blocks also differ in how useful they could be. Of the 27, 16 compute',
        'attention, where both inputs come from values computed as the chip runs.',
        'Four multiply by model weights. As long as the chip accepts only approved',
        'weights, those four can apply no others, which makes them much less useful',
        'for training a different model. The other seven handle embedding,',
        'normalization, scaling, an elementwise product and addressing. The Qwen',
        'count cannot be split this way.',
        '',
        'The first two rows of the table follow the same distinction. The first',
        'counts only products of two values computed at run time. The second',
        'includes products with model weights and requires the check on weights to',
        'fail. Both rows evaluate one cached decode at 128 positions.',
        '',
        'For both designs we grant two useful operations per counted block per clock,',
        'even for blocks used as adders or as part of a wider product. We give no',
        'extra credit for packed products or for multipliers in ordinary logic.',
        'Block counts alone cannot establish control of operands or access to results.'])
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
