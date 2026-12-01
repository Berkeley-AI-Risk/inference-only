#!/usr/bin/env python3
"""Recompute one common FPGA generation benchmark from immutable captures.

Standard library only. No hardware, network, model inference or file writes.
"""
import argparse
import gzip
import hashlib
import importlib.util
import json
import math
import runpy
from datetime import datetime, timedelta
from pathlib import Path, PurePosixPath

SELECTION = 'benchmarks/fpga-speed/selection.json'
RESULTS = 'benchmarks/fpga-speed/results.json'
BOUNDARY = 'generation_loop_validated_reply'
TLM26_FIVE_LAYER = 'tlm26-moe-five-layer-external-kv'
TLM26_RELEASE = 'demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz'
PROTOCOL = 'one-token-128-host-v2'
MODEL = 'demos/simplestories-v2-5m'
COMBINED_F2 = 'simplestories-combined-sawic-f2'
F2_EVIDENCE = 'evidence/' + COMBINED_F2
SEEDED_F2 = 'simplestories-guarded-seeded-sawic-f2'
SEEDED_F2_CAPTURE = f'evidence/{SEEDED_F2}/checked-token-replies.json'
START, END = '<!-- COMMON-FPGA-SPEED:START -->', '<!-- COMMON-FPGA-SPEED:END -->'


def need(value, message):
    if not value:
        raise ValueError(message)


def positive(value):
    need(type(value) in (int, float) and math.isfinite(value) and value > 0, 'Invalid positive timing')
    return value


def trial(prompt, tokens, expected, arrivals, cached_commands, first_step,
          identity, *, decoding='greedy', temperature=0, clear_before=True,
          stop_at_eos=False, boundary=BOUNDARY, feedback_dependent=True, capture_sha256=None,
          profile='greedy', seed=None):
    need(len(prompt) == 1 and all(type(x) is int and x >= 0 for x in prompt), 'Expected one input token')
    need(len(tokens) == len(expected) == 128, 'Expected exactly 128 outputs and reference IDs')
    need(all(type(x) is int and x >= 0 for x in tokens + expected), 'Invalid token IDs')
    need(tokens == expected, 'Recorded outputs differ from numerical reference IDs')
    if profile == 'greedy':
        need(decoding == 'greedy' and type(temperature) in (int, float) and temperature == 0,
             'Greedy profile requires temperature 0')
    else:
        need(profile == 'seeded-temperature1' and decoding == 'seeded-sampling'
             and type(temperature) in (int, float) and temperature == 1,
             'Unsupported sampled decoding profile')
        need(isinstance(seed, str) and seed.startswith('0x') and len(seed) == 34
             and all(x in '0123456789abcdef' for x in seed[2:]), 'Missing fixed public sampling seed')
    need(clear_before is True and stop_at_eos is False and feedback_dependent is True,
         'CLEAR, feedback or full-output policy changed')
    need(boundary == BOUNDARY, 'Different timestamp boundary cannot be substituted')
    need(len(arrivals) == 128 and len(cached_commands) == 127, 'Missing receipt or command timings')
    need(all(type(t) in (int, float) and math.isfinite(t) and t >= 0 for t in arrivals), 'Invalid reply timestamps')
    need(all(b > a for a, b in zip(arrivals, arrivals[1:])), 'Nonmonotonic reply timestamps')
    elapsed = arrivals[-1] - arrivals[0]
    command_time = math.fsum(positive(x) for x in cached_commands)
    need(elapsed + 1e-6 >= command_time, 'Reply interval shorter than counted command durations')
    need(isinstance(identity, dict) and identity, 'Missing model/image/clock identity')
    if capture_sha256 is not None:
        need(isinstance(capture_sha256, str) and len(capture_sha256) == 64
             and all(x in '0123456789abcdef' for x in capture_sha256), 'Invalid capture identity')
    result = {'capture_sha256': capture_sha256, 'prompt_tokens': prompt, 'generated_outputs': 128, 'cached_outputs': 127,
            'cached_host_seconds': positive(elapsed), 'cached_command_seconds': command_time,
            'first_step_seconds': positive(first_step), 'identity': identity, 'timestamp_boundary': boundary,
            'greedy': profile == 'greedy', 'clear_before': True, 'stop_at_eos': False}
    if profile != 'greedy':
        result.update(decoding=decoding, temperature=temperature, seed=seed)
    return result


def pool(trials, *, boundary=BOUNDARY):
    need(len(trials) == 2, 'Exactly two complete trials are required')
    need(trials[0]['identity'] == trials[1]['identity'], 'Mixed image/model/clock identities')
    need(trials[0]['prompt_tokens'] == trials[1]['prompt_tokens'], 'Mixed prompt IDs')
    need(all(x['timestamp_boundary'] == boundary and x['cached_outputs'] == 127
             and x['generated_outputs'] == 128 for x in trials), 'Mixed boundaries or output counts')
    captures = [x.get('capture_sha256') for x in trials]
    need(not all(captures) or captures[0] != captures[1], 'A capture cannot count twice')
    modes = {(x.get('decoding', 'greedy'), x.get('temperature', 0)) for x in trials}
    need(len(modes) == 1, 'Mixed decoding modes or temperatures')
    mode = next(iter(modes))
    need(mode in {('greedy', 0), ('seeded-sampling', 1)}, 'Unsupported trial decoding mode')
    if mode == ('seeded-sampling', 1):
        need(bool(trials[0].get('seed')) and trials[0]['seed'] == trials[1].get('seed'),
             'Mixed sampling seeds')
    need(all(x['greedy'] == (mode == ('greedy', 0)) and x['clear_before']
             and x['stop_at_eos'] is False for x in trials), 'Changed trial policy')
    wall = math.fsum(positive(x['cached_host_seconds']) for x in trials)
    command = math.fsum(x['cached_command_seconds'] for x in trials)
    return {'counted_cached_outputs': 254, 'cached_host_seconds': wall,
            'cached_tokens_per_second': 254 / wall,
            'command_only_diagnostic_tokens_per_second': 254 / command,
            'first_step_seconds': [x['first_step_seconds'] for x in trials]}


def read_sources(root, selection):
    result = {}
    for name, expected in selection['sources'].items():
        path = PurePosixPath(name)
        need(not path.is_absolute() and '..' not in path.parts and str(path) == name, 'Unsafe source path')
        raw = (root / name).read_bytes()
        need({'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()} == expected,
             'Changed benchmark source: ' + name)
        result[name] = json.loads(raw)
    return result


def selected_trials(row, sources, reference):
    need(len(row['cases']) == len(set(row['cases'])), 'A selected case cannot count twice')
    kind = row['format']
    if kind == 'pending':
        need(not row['cases'], 'Pending row cannot contain unvalidated cases')
        return []
    source = sources[row['source']]
    result = []
    for name in row['cases']:
        if kind == 'tang_board':
            data = source['variants'][row['variant']] if row['variant'] else source
            case = next(c for c in data['cases'] if c['label'] == name)
            need(data['image_sha256'] == case['image_sha256'] == row['identity']['fpga_image_sha256'],
                 'Selected FPGA image differs')
            need(case['prompt_tokens'] == 1 and case['final_clear_acknowledged'] is True,
                 'Prompt length or CLEAR evidence changed')
            result.append(trial(row['prompt_tokens'], case['long_generated_tokens'], reference,
                case['reply_elapsed_seconds'], case['cached_decode_seconds'],
                case['first_step_seconds'], row['identity'], capture_sha256=case['private_uart_sha256']))
        elif kind == 'seeded_timing':
            sampled = row.get('decoding') == 'seeded-sampling'
            code = 2 if sampled else 0
            need(f'-t{code}-' in name and source['image_sha256'] == row['identity']['fpga_image_sha256'],
                 'Wrong temperature or selected seeded image')
            case = source['cases'][name]['summary']
            options = {}
            expected = reference
            if sampled:
                golden = sources[row['reference_source']]
                need(row['temperature'] == 1 and golden['temperature'] == '1'
                     and golden['prompt_tokens'] == row['prompt_tokens']
                     and golden['model_image_sha256'] == source['model_image_sha256'],
                     'Wrong sampled temperature, prompt or numerical reference')
                expected = golden['generated_tokens']
                options = dict(profile='seeded-temperature1', decoding='seeded-sampling',
                               temperature=1, seed=golden['seed'])
            result.append(trial(row['prompt_tokens'], case['generated_tokens'], expected,
                case['step_arrival_elapsed_seconds'], case['cached_step_seconds'],
                case['first_step_seconds'], row['identity'],
                capture_sha256=source['cases'][name]['source_raw']['sha256'], **options))
        elif kind == 'canonical':
            need(source['schema'] == 'fpga-common-speed-capture-v1'
                 and source['protocol'] == 'greedy-one-token-128-host-v1'
                 and source['identity'] == row['identity'], 'Changed canonical capture contract')
            case = next(c for c in source['cases'] if c['name'] == name)
            need(case['prompt_tokens'] == row['prompt_tokens'], 'Canonical prompt differs from selected workload')
            need(case['raw_capture_sha256'] is not None, 'Missing canonical raw capture identity')
            result.append(trial(case['prompt_tokens'], case['generated_tokens'], case['expected_tokens'],
                case['reply_elapsed_seconds'], case['cached_command_seconds'], case['first_step_seconds'],
                source['identity'], decoding=case['decoding'], temperature=case['temperature'],
                clear_before=case['clear_before'], stop_at_eos=case['stop_at_eos'],
                boundary=source['timestamp_boundary'], feedback_dependent=case['feedback_dependent'],
                capture_sha256=case['raw_capture_sha256']))
        elif kind == 'qwen_rows':
            need(source['image_sha256'] == row['identity']['model_image_sha256']
                 and source['checkpoint_sha256'] == row['identity']['checkpoint_sha256'], 'Changed Qwen identity')
            case = next(c for campaign in source['campaigns'] for c in campaign['cases'] if c['name'] == name)
            rows = case['rows']
            need(case['prompt_tokens'] == row['prompt_tokens'] and [r['index'] for r in rows] == list(range(len(rows))),
                 'Prompt or output ordering changed')
            result.append(trial(case['prompt_tokens'], [r['token'] for r in rows], case['expected_tokens'],
                [r['generation_elapsed_ns'] / 1e9 for r in rows],
                [r['step_ns'] / 1e9 for r in rows[1:]], rows[0]['step_ns'] / 1e9, row['identity'],
                capture_sha256=case['raw_capture_sha256']))
        else:
            raise ValueError('Unknown capture format')
    return result


def verify_sampled_wire(root, row, sources):
    """Replay actual mode/seed, prompt, CLEAR and returned IDs from pinned frames."""
    source = sources[row['source']]
    golden = sources[row['reference_source']]
    need(golden['schema'] == 'seeded-exact-model-golden-v1' and golden['output_count'] == 128
         and golden['stop_at_eos'] is False, 'Wrong sampled golden scope')
    need(row['cases'] == ['matched128/around128-t2-run1', 'matched128/around128-t2-run2'],
         'Sampled profile requires both complete temperature-1 trials')
    setting = None
    campaigns = set()
    for name in row['cases']:
        case = source['cases'][name]
        campaigns.add(case['source_campaign']['sha256'])
        pin = case['selected_events']; path = PurePosixPath(pin['path'])
        need(not path.is_absolute() and '..' not in path.parts, 'Unsafe sampled event path')
        # Event paths inside the immutable SimpleStories capture are relative
        # to its model package, as they were at collection time.
        raw = (root / MODEL / path).read_bytes()
        need(len(raw) == pin['bytes'] and hashlib.sha256(raw).hexdigest() == pin['sha256'],
             'Changed sampled event capture')
        need(pin['uncompressed_bytes'] < 1024 * 1024, 'Oversized sampled event capture')
        data = gzip.decompress(raw)
        need(len(data) == pin['uncompressed_bytes']
             and hashlib.sha256(data).hexdigest() == pin['uncompressed_sha256'], 'Changed sampled raw frames')
        events = [json.loads(line) for line in data.decode().splitlines()]
        need(len(events) == pin['events'], 'Changed sampled event count')
        tx = [x for x in events if x['event'] == 'tx_attempt']
        rx = [x for x in events if x['event'] == 'raw_rx']
        need(tx[0]['operation'] == 'initial-clear' and tx[0]['frame_hex'] == 'a502000067'
             and rx[0]['operation'] == 'initial-clear' and rx[0]['frame_hex'] == '5a820000bd',
             'Missing sampled pretrial CLEAR')
        for event in tx:
            if event['operation'] == 'settings':
                frame = bytes.fromhex(event['frame_hex'])
                need(len(frame) == 20 and frame[:2] == bytes.fromhex('a503'), 'Malformed sampled settings')
                setting = (frame[2], int.from_bytes(frame[3:19], 'little'))
                need(any(x['operation'] == 'settings' and x['frame_hex'] == '5a830200fc' for x in rx),
                     'Sampled settings were not acknowledged')
        need(setting == (2, int(golden['seed'], 16)), 'Captured sampling temperature or seed differs')
        prompts = [x for x in tx if x['operation'].startswith('prompt-')]
        need(len(prompts) == 1 and int.from_bytes(bytes.fromhex(prompts[0]['frame_hex'])[2:4], 'little')
             == row['prompt_tokens'][0], 'Different sampled prompt')
        outputs = [x for x in rx if x['role'] == 'main']
        need([x['operation'] for x in outputs] == [f'long-step-{i}' for i in range(1, 129)]
             and all(bytes.fromhex(x['frame_hex'])[:2] == bytes.fromhex('5a81') for x in outputs),
             'Missing or reordered sampled output frames')
        need([int.from_bytes(bytes.fromhex(x['frame_hex'])[2:4], 'little') for x in outputs]
             == case['summary']['generated_tokens'] == golden['generated_tokens'],
             'Sampled raw/reference outputs differ')
    need(len(campaigns) == 1, 'Sampled settings cannot be inherited across different campaigns')


def seeded_uart_trials(root, row, sources):
    """Compute a seeded pair directly from ordered UART frames and host timestamps."""
    capture, golden = sources[row['source']], sources[row['reference_source']]
    identity = row['identity']
    need(capture['schema'] == 'seeded-tang-common-speed-uart-v1'
         and capture['timestamp_boundary'] == BOUNDARY and capture['identity'] == identity,
         'Changed seeded UART capture contract')
    expected = golden['generated_tokens']
    need(golden['schema'] == 'seeded-exact-model-golden-v1'
         and golden['output_count'] == len(expected) == 128 and golden['stop_at_eos'] is False
         and golden['temperature'] == '1' and golden['prompt_tokens'] == row['prompt_tokens']
         and golden['model_image_sha256'] == identity['model_image_sha256'],
         'Wrong seeded UART numerical reference')
    need(row['cases'] == ['trial_1', 'trial_2'] and set(capture['trials']) == set(row['cases']),
         'Expected two separate seeded UART trials')
    codec = runpy.run_path(str(root / MODEL / 'host-app/sampling_protocol.py'))['codec']
    clear = (codec.encode_legacy(2), 0x82, 0)
    prompt = (codec.encode_legacy(0, row['prompt_tokens'][0]), 0x80, 0)
    settings = (codec.encode_settings(2, int(golden['seed'], 16)), 0x83, 2)
    step = codec.encode_legacy(1)
    trials = []
    for index, name in enumerate(row['cases']):
        rows = capture['trials'][name]
        actions = [clear] + ([] if index else [settings]) + [prompt]
        actions.extend((step, 0x81, token) for token in expected)
        actions.append(clear)
        need(len(rows) == len(actions) and rows[0]['tx_ns'] == 0, 'Incomplete seeded UART command tape')
        replies, arrivals, durations = [], [], []
        previous = 0
        for event, (tx, kind, operand) in zip(rows, actions):
            start, end = event['tx_ns'], event['reply_ns']
            need(type(start) is int and type(end) is int and previous <= start < end,
                 'Invalid seeded UART host timestamps')
            previous = end
            need(bytes.fromhex(event['tx']) == tx, 'Changed seeded UART request')
            response = codec.decode_response(bytes.fromhex(event['rx']))
            need((response.kind, response.operand) == (kind, operand), 'Changed seeded UART reply')
            if kind == 0x81:
                replies.append(response.operand)
                arrivals.append(end / 1e9)
                durations.append((end - start) / 1e9)
        digest = hashlib.sha256(json.dumps(rows, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        trials.append(trial(row['prompt_tokens'], replies, expected, arrivals, durations[1:], durations[0],
                            identity, profile='seeded-temperature1', decoding='seeded-sampling',
                            temperature=1, seed=golden['seed'], capture_sha256=digest))
    return trials


def tlm26_uart_trials(root, row, sources):
    """Check the five-layer release capture, then use the common validated boundary."""
    capture = sources[TLM26_RELEASE + '/READER-CAPTURE.json']
    image = sources[TLM26_RELEASE + '/IMAGE.json']
    identity = row['identity']
    assets = image['files']
    golden = sources['benchmarks/fpga-speed/tlm26-overlap-r2-50mhz-v1/golden.json']
    need(row['id'] == TLM26_FIVE_LAYER and row['source'] == TLM26_RELEASE + '/READER-CAPTURE.json'
         and row['cases'] == ['trial_1', 'trial_2'] and row['prompt_tokens'] == [1]
         and identity['timestamp_boundary'] == BOUNDARY, 'Wrong selected TLM26 benchmark')
    need(image['hardware']['kv_cache'] == 'authenticated external DDR on layers 0 through 4'
         and image['hardware']['core_clock_hz'] == identity['core_clock_mhz'] * 1_000_000 == 50_000_000
         and image['hardware']['first_return_hold_cycles'] == identity['first_return_hold_cycles'] == 0
         and assets['tlm26.fs']['sha256'] == identity['fpga_image_sha256']
         and assets['model.bin']['sha256'] == golden['staged_int16_image_sha256'] == identity['model_sha256']
         and image['model']['checkpoint_sha256'] == golden['checkpoint_sha256'] == identity['checkpoint_sha256'],
         'TLM26 image, model, clock or hold changed')
    reader = root / 'demos/tlm26-moe/scripts/run_prebuilt.py'
    need(hashlib.sha256(reader.read_bytes()).hexdigest() == capture['reader_sha256'],
         'TLM26 capture uses a different reader')
    check = runpy.run_path(str(root / 'demos/tlm26-moe/scripts/check_prebuilt_benchmark.py'))
    short, expected = check['expected_workloads']()
    summary = check['check_capture'](capture, assets, short, expected,
                                     capacity=check['capacity_workload'](expected))
    observation = image['observation']
    need(summary['validated_ns']['pooled_cached_tokens_per_second'] == observation['generation_loop_validated_reply_tps']
         and summary['complete_frame_ns']['pooled_cached_tokens_per_second'] == observation['complete_uart_frame_receipt_tps'],
         'TLM26 checked times differ from the release receipt')
    trials = []
    for events in capture['trials']:
        steps = events[2:-1]
        tokens = [int.from_bytes(bytes.fromhex(event['rx'])[2:4], 'little') for event in steps]
        arrivals = [event['validated_ns'] / 1e9 for event in steps]
        elapsed = [(event['validated_ns'] - event['start_ns']) / 1e9 for event in steps]
        digest = hashlib.sha256(json.dumps(events, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        trials.append(trial([1], tokens, expected, arrivals, elapsed[1:], elapsed[0],
                            identity, capture_sha256=digest))
    return trials

def combined_f2_utc_row(sources, reference):
    timing = sources[F2_EVIDENCE + '/around128-reply-times.json']
    board = sources[F2_EVIDENCE + '/two-pass-wire-summary.json']
    trials = timing['trials']
    cases = [c for c in board['cases'] if c['name'] == 'around128']
    need(timing['clock'] == 'host_utc' and timing['case'] == 'around128'
         and timing['timestamp_boundary'] == 'packed_result_logged_before_reference_comparison',
         'Unexpected F2 timestamp boundary')
    need(all(timing[k] == board[k] for k in ('routed_checkpoint_sha256', 'model_A_container_sha256'))
         and board['routed_clock_MHz']['core'] == 75, 'F2 image, model or clock differs')
    need([t['pass_number'] for t in trials] == [1, 2] == [c['pass_number'] for c in cases],
         'Expected two distinct around128 passes')
    durations = []
    previous_id = 0
    previous_time = None
    for t, case in zip(trials, cases):
        replies = t['replies']
        need(case['clear_acks'] == 1 and case['appended_tokens'] == reference['prompt_tokens'] == [378]
             and len(replies) == 128 and all(r['status'] == 0 for r in replies)
             and [r['token'] for r in replies] == case['generated_tokens'] == reference['generated_tokens'],
             'F2 prompt, CLEAR, status or output tokens differ')
        clear_id = t['clear_command_id']
        need(clear_id > previous_id and [r['command_id'] for r in replies] == list(range(clear_id + 2, clear_id + 130)),
             'F2 commands repeat or are out of sequence')
        times = [datetime.fromisoformat(r['utc']) for r in replies]
        need(all(v.utcoffset() == timedelta(0) for v in times)
             and all(b > a for a, b in zip(times, times[1:]))
             and (previous_time is None or times[0] > previous_time), 'F2 UTC reply times are out of order')
        durations.append((times[-1] - times[0]).total_seconds())
        previous_id, previous_time = replies[-1]['command_id'], times[-1]
    elapsed = math.fsum(durations)
    return {'id': COMBINED_F2, 'identity': {'core_clock_mhz': board['routed_clock_MHz']['core'],
            'routed_checkpoint_sha256': board['routed_checkpoint_sha256']},
            'attention_cache': 'Protected K/V', 'complete': True,
            'package_status': '[Board measured](' + F2_EVIDENCE + '/README.md#cached-generation-on-aws-f2) · private FPGA image',
            'timestamp_boundary': timing['timestamp_boundary'], 'clock': timing['clock'],
            'trial_cached_seconds': durations,
            'rate': {'counted_cached_outputs': 254, 'cached_host_seconds': elapsed,
                     'cached_tokens_per_second': 254 / elapsed}}


def seeded_f2_row(sources, pins):
    capture = sources[SEEDED_F2_CAPTURE]
    need(capture['platform'] == 'AWS F2' and capture['model'] == 'SimpleStories-V2-5M signed model A'
         and capture['routed_core_MHz'] == 75 and capture['prompt_tokens'] == [378]
         and capture['timing_unit'] == 'nanoseconds elapsed from host trial STEP start to each checked token reply',
         'Unexpected seeded F2 identity or timing boundary')
    trials = capture['trials']
    need([(t['temperature_code'], t['repetition']) for t in trials] == [(2, 1), (2, 2), (0, 1)],
         'Expected two fixed-seed trials and one greedy control')
    intervals_ns = []
    for t in trials:
        code = t['temperature_code']
        name = f'around128-t{code}-seed-a.json'
        path = f'{MODEL}/reference/seeded-sampling/goldens/{name}'
        golden = sources[path]
        need(t['reference'] == name and t['reference_sha256'] == pins[path]['sha256']
             and golden['seed'] == '0x99aabbccddeeff001122334455667788'
             and golden['temperature'] == ('1' if code == 2 else '0')
             and golden['prompt_tokens'] == capture['prompt_tokens']
             and len(t['tokens']) == 128 and all(type(v) is int for v in t['tokens'])
             and t['tokens'] == golden['generated_tokens'], 'Seeded F2 reference or token mismatch')
        arrivals = t['checked_elapsed_ns']
        need(len(arrivals) == 128 and all(type(v) is int and v > 0 for v in arrivals)
             and all(a < b for a, b in zip(arrivals, arrivals[1:])), 'Invalid seeded F2 reply times')
        intervals_ns.append(arrivals[-1] - arrivals[0])
    need(trials[0]['checked_elapsed_ns'] != trials[1]['checked_elapsed_ns'], 'Duplicate timed run')
    elapsed = sum(intervals_ns[:2]) / 1e9
    return {'id': SEEDED_F2, 'identity': {'core_clock_mhz': capture['routed_core_MHz'],
            'capture_sha256': pins[SEEDED_F2_CAPTURE]['sha256']},
            'attention_cache': 'Protected K/V', 'complete': True,
            'package_status': f'[Board measured](evidence/{SEEDED_F2}/README.md) · private FPGA image',
            'timestamp_boundary': 'checked_token_reply', 'clock': 'host_monotonic_ns',
            'trial_cached_seconds': [v / 1e9 for v in intervals_ns[:2]],
            'greedy_control_cached_seconds': intervals_ns[2] / 1e9,
            'rate': {'counted_cached_outputs': 254, 'cached_host_seconds': elapsed,
                     'cached_tokens_per_second': 254 / elapsed}}


def calculate(root):
    root = Path(root)
    selection = json.loads((root / SELECTION).read_text())
    need(selection['protocol'] == PROTOCOL
         and selection['timestamp_boundary'] == BOUNDARY
         and (selection['repetitions'], selection['generated_outputs'], selection['cached_outputs_per_trial']) == (2, 128, 127),
         'Changed benchmark protocol')
    sources = read_sources(root, selection)
    reference = sources[MODEL+'/tests/reference-cases.json']['around128']
    need(reference['prompt_tokens'] == [378], 'Changed SimpleStories input')
    manifest = json.loads((root / 'MANIFEST.json').read_text())
    rows = []
    for row in selection['rows']:
        if row.get('decoding') == 'seeded-sampling':
            need(row['format'] in ('seeded_timing', 'seeded_uart') and row['temperature'] == 1,
                 'Unsupported sampled row')
            if row['format'] == 'seeded_timing':
                verify_sampled_wire(root, row, sources)
        if row['id'].startswith('qwen') and row['format'] == 'canonical':
            need(row.get('evidence_review') in sources, 'Missing Qwen raw evidence review')
            spec = importlib.util.spec_from_file_location('qwen_common_speed_evidence',
                root / 'tools/qwen_common_speed_evidence.py')
            verifier = importlib.util.module_from_spec(spec); spec.loader.exec_module(verifier)
            verifier.verify(root, row, sources[row['source']], sources[row['evidence_review']])
        if row['id'] == 'simplestories-kv-protected':
            path = root / 'evidence/simplestories-tang-reset-guard/check_speed.py'
            spec = importlib.util.spec_from_file_location('guarded_greedy_speed', path)
            verifier = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(verifier)
            verifier.verify(root, sources[row['source']], reference)
        if row['id'] == 'simplestories-signed-update':
            target = root / MODEL / 'variants/signed-update/tang'
            spec = importlib.util.spec_from_file_location('signed_update_speed_evidence',
                target / 'tools/check_common_speed.py')
            verifier = importlib.util.module_from_spec(spec); spec.loader.exec_module(verifier)
            need(row.get('evidence_review') in sources, 'Missing S-AWIC raw evidence review')
            checked = verifier.verify(target, (root / row['source']).parent)
            need(checked == sources[row['evidence_review']], 'S-AWIC raw evidence review differs')
        if row['id'] == 'simplestories-home-authorization':
            target = root / MODEL / 'variants/home-authorization'
            spec = importlib.util.spec_from_file_location('home_authorization_evidence',
                target / 'tools/check_evidence.py')
            verifier = importlib.util.module_from_spec(spec); spec.loader.exec_module(verifier)
            need(row.get('evidence_review') in sources, 'Missing home-authorization evidence review')
            checked = verifier.verify(target, (root / row['source']).parent)
            need(checked == sources[row['evidence_review']], 'Home-authorization evidence differs')
        if row.get('artifact'):
            need(manifest['files'][row['artifact']]['sha256'] == row['identity']['fpga_image_sha256'],
                 'Benchmark does not describe the selected published FPGA image')
        if row['id'] == 'tlm26-moe':
            physical, route = sources[row['source']], sources[row['route_source']]
            need(physical['bitstream_sha256'] == route['programming_files']['tlm26.fs']
                 == row['identity']['fpga_image_sha256']
                 and physical['source_checkpoint_sha256'] == row['identity']['checkpoint_sha256']
                 and route['requested_clock_mhz']['semantic'] == row['identity']['core_clock_mhz'],
                 'TLM26 board image or configured clock differs')
        if row['format'] == 'tlm26_uart':
            trials = tlm26_uart_trials(root, row, sources)
        elif row['format'] == 'seeded_uart':
            trials = seeded_uart_trials(root, row, sources)
        else:
            trials = selected_trials(row, sources, reference['generated_tokens'])
        need(len(trials) <= 2, 'Unexpected repetition count')
        complete = len(trials) == 2
        need(complete or bool(row.get('missing')), 'Incomplete benchmark must identify missing evidence')
        rows.append({'id': row['id'], 'label': row['label'], 'package_status': row['status'],
                     'identity': row['identity'], 'eligible_trials': len(trials), 'complete': complete,
                     'rate': pool(trials) if complete else None, 'missing': None if complete else row['missing'],
                     'trials': trials,
                     **({'attention_cache': row['attention_cache']} if 'attention_cache' in row else {})})
    return {'schema': 'fpga-common-speed-results-v1', 'protocol': selection['protocol'],
            'timestamp_boundary': BOUNDARY, 'complete_rows': sum(x['complete'] for x in rows),
            'total_rows': len(rows), 'rows': rows, 'source_sha256': selection['sources'],
            'supplemental_rows': [combined_f2_utc_row(sources, reference), seeded_f2_row(sources, selection['sources'])],
            'scope': 'Recomputed recorded output/timing evidence; no fresh hardware or numerical-model replay.'}


def inference_clock_mhz(row):
    identity = row['identity']
    if 'clock_hz' in identity:
        return identity['clock_hz'] / 1_000_000
    if 'core_clock_mhz' in identity:
        return identity['core_clock_mhz']
    return identity['clocks_mhz']['core']


def model_tables(result):
    plain_ddr = 'Unverified external DDR'
    # Older SimpleStories records describe K/V in their long display labels.
    # Supply that column here for them. Other rows carry attention_cache.
    groups = {
        'SimpleStories-V2-5M': [
            ('simplestories-baseline', 'F-AWIC, baseline', plain_ddr),
            ('simplestories-kv-protected', 'F-AWIC, protected K/V (reset-guarded greedy)', None),
            ('simplestories-encrypted', 'F-AWIC, encrypted weights and protected K/V', 'Authenticated and encrypted in external DDR'),
            ('simplestories-seeded-sampling', 'F-AWIC, seeded sampling (temperature 1)', plain_ddr),
            ('simplestories-protected-seeded-sampling', 'F-AWIC, protected K/V and seeded sampling (temperature 1)', None),
            ('simplestories-signed-update', 'S-AWIC, signed updates', plain_ddr),
            ('simplestories-home-authorization', 'S-AWIC, periodic reauthorization', plain_ddr),
            (COMBINED_F2, 'S-AWIC, signed updates and periodic reauthorization (greedy)', None),
            (SEEDED_F2, 'S-AWIC, signed updates and periodic reauthorization (reset-guarded, seeded sampling at temperature 1)', None),
        ],
        'TLM26 (top-2-of-8 MoE) on Tang Mega 138K': [
            ('tlm26-moe-overlap-r2-50mhz', 'F-AWIC, overlapped schedule', None),
            (TLM26_FIVE_LAYER, 'F-AWIC, protected K/V', None),
        ],
        'Qwen3-1.7B on AWS F2': [
            ('qwen3-1.7b', 'F-AWIC', None),
            ('qwen3-1.7b-protected', 'F-AWIC, protected K/V', None),
        ],
        'Qwen3-8B on AWS F2': [('qwen3-8b', 'F-AWIC', None)],
    }
    rows = {row['id']: row for row in result['rows'] + result['supplemental_rows']}
    tables = []
    for heading, group in groups.items():
        multiple_platforms = heading == 'SimpleStories-V2-5M'
        links = 'Release or evidence' if multiple_platforms or heading.startswith('TLM26 ') else 'Release'
        board_header = ' Platform |' if multiple_platforms else ''
        board_rule = ' --- |' if multiple_platforms else ''
        lines = [f'### {heading}', '',
                 f'|{board_header} Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | {links} |',
                 f'|{board_rule} --- | --- | ---: | ---: | ---: | --- |']
        for row_id, label, older_cache in group:
            row = rows[row_id]
            cache = row.get('attention_cache', older_cache)
            need(cache, 'Missing K/V description for ' + row_id)
            clock = inference_clock_mhz(row)
            speed = per_mhz = '—'
            if row['complete']:
                rate = row['rate']['cached_tokens_per_second']
                speed = f'{rate:.2f}'
                per_mhz = f'{rate / clock:.3g}'
            status = row['package_status'].replace('; ', ' · ')
            board_cell = ''
            if multiple_platforms:
                platform = 'AWS F2' if row_id in (COMBINED_F2, SEEDED_F2) else 'Tang Mega 138K'
                board_cell = f' {platform} |'
            lines.append(f'|{board_cell} {label} | {cache} | {clock:g} | {speed} | {per_mhz} | {status} |')
        tables.append('\n'.join(lines))
    return tables


def table(result):
    return '\n\n'.join(model_tables(result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--table', action='store_true')
    args = parser.parse_args()
    result = calculate(args.package)
    if args.check:
        need(result == json.loads((args.package / RESULTS).read_text()), 'Saved benchmark calculations differ')
        readme = (args.package / 'README.md').read_text()
        expected = model_tables(result)
        need(readme.count(START) == readme.count(END) == len(expected), 'Missing benchmark table markers')
        actual = [part.split(END, 1)[0].strip() for part in readme.split(START)[1:]]
        need(actual == expected, 'Overview common benchmark differs')
        print(json.dumps({'passed': True, 'complete_rows': result['complete_rows'], 'total_rows': result['total_rows'],
                          'hardware_access': False, 'network_access': False}))
    elif args.table:
        print(table(result))
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
