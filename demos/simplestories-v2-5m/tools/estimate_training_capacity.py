#!/usr/bin/env python3
"""Check model work counts, parent reference and protected context-128 budgets offline."""
import argparse
import ast
import hashlib
import importlib.util
import json
import math
from pathlib import Path

H100_DENSE_FLOPS = 989e12
REFERENCE_FILE = 'evidence/h100/h100-compiled-fp16-repeat/ctx128-batch32768-float16-compile-graph.json'
SHARED_HELPER = '../../tools/qwen_h100_results.py'
GEOMETRY_FILE = 'reference/reference/model.py'


def positive(value):
    value = float(value)
    if not math.isfinite(value) or value <= 0:
        raise ValueError('Rates and capacities must be finite and positive')
    return value


def token_channel_ceiling(tape_slots, combined_tokens_per_second):
    """Paper's explicit-matrix, 16-bit-per-token communication model only."""
    return (2.0 / 3.0) * math.sqrt(positive(tape_slots) / 3.0) * positive(combined_tokens_per_second)


def proxy_residual_training_factor(operation_rate, fpga_tps, reference_tps):
    """One H100-equivalent reference; not a certified licensed rating."""
    return positive(operation_rate) / H100_DENSE_FLOPS * positive(reference_tps) / positive(fpga_tps)


def model_geometry(source):
    """Read pinned dataclass constants without importing NumPy or model code."""
    expected = {'num_hidden_layers': 6, 'hidden_size': 256, 'intermediate_size': 682,
                'num_attention_heads': 4, 'num_key_value_heads': 2,
                'head_dim': 64, 'vocab_size': 4019}
    classes = [node for node in ast.parse(source).body
               if isinstance(node, ast.ClassDef) and node.name == 'SimpleStoriesConfig']
    if len(classes) != 1:
        raise ValueError('Expected the pinned model configuration')
    found = {node.target.id: ast.literal_eval(node.value) for node in classes[0].body
             if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name)
             and node.target.id in expected}
    if found != expected:
        raise ValueError('Model geometry changed; re-audit the work-count model')
    return found


def model_work_counts(geometry, context):
    """Model-level useful work, not a mapped RTL instruction/traffic census."""
    if type(context) is not int or not 1 <= context <= 2048:
        raise ValueError('Expected an integer context between 1 and 2048')
    layers, dim, ff = (geometry[key] for key in
                       ('num_hidden_layers', 'hidden_size', 'intermediate_size'))
    q_heads, kv_heads, head_dim, vocab = (geometry[key] for key in
                                        ('num_attention_heads', 'num_key_value_heads', 'head_dim', 'vocab_size'))
    # Q/O, K/V and gate/up/down projections, then one tied vocabulary head.
    # The input embedding is a lookup, not a second vocabulary matmul.
    projection_macs = layers * (2 * dim * dim + 2 * dim * kv_heads * head_dim + 3 * dim * ff) + dim * vocab
    attention_macs = 2 * layers * q_heads * head_dim * context
    gate_products = layers * ff
    norm_squares = (2 * layers + 1) * dim
    return {
        'context_positions': context,
        'projection_and_head_macs': projection_macs,
        'attention_macs': attention_macs,
        'gate_products': gate_products,
        'normalization_squares': norm_squares,
        'dominant_matrix_operations_per_decode': 2 * (projection_macs + attention_macs),
        'scheduled_dynamic_mac_equivalent_operations_per_decode': 2 * (attention_macs + gate_products + norm_squares),
        'minimum_fp16_kv_bytes_per_decode': 2 * layers * kv_heads * head_dim * context * 2,
        'scope': 'Logical model work for one cached decode; not a complete RTL execution count. Matrix count omits nonlinearities, normalization, rotary operations, padding and implementation overhead. Dynamic count grants a full MAC to each gate product and square.',
    }


def load_tool(path):
    spec = importlib.util.spec_from_file_location('calculation', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def estimate(package):
    package = Path(package)
    shared = load_tool(package / SHARED_HELPER)
    references = shared.analyze(package.parents[1])
    shared.check_recorded(package.parents[1], package.parents[1] / shared.EVIDENCE, references)
    record = references['references']['small_fixed']
    geometry = model_geometry((package / GEOMETRY_FILE).read_text(encoding='utf-8'))
    counts = model_work_counts(geometry, 128)
    case = json.loads((package / REFERENCE_FILE).read_bytes())
    if counts['projection_and_head_macs'] + counts['normalization_squares'] != case['model']['parameters']:
        raise ValueError('Tied model parameter census changed')
    return {'inputs': {'model_geometry': geometry},
            'model_work_counts': counts,
            'measured_reference': {'aggregate_tokens_per_second': positive(record['rate']),
                                   'archive_sha256': references['archive_sha256'],
                                   'member_sha256': record['sha256'], 'batch': record['batch'],
                                   'greedy_disagreements': record['main_greedy_disagreements']}}

def check_block(text, start, end, expected):
    if text.count(start) != 1 or text.count(end) != 1 or text.index(start) >= text.index(end):
        raise ValueError('Missing, duplicate or unordered capacity block: ' + start)
    if text.split(start, 1)[1].split(end, 1)[0].strip() != expected:
        raise ValueError('Capacity prose/table differs from the calculation: ' + start)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = estimate(args.package)
    if args.check:
        guard = load_tool(args.package / 'tools/check_protected_capacity.py')
        guard.check(args.package)
    print(json.dumps(data, indent=2))
