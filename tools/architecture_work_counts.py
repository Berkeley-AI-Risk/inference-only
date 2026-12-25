#!/usr/bin/env python3
"""Useful matrix-work counts, not hardware throughput or training-access bounds.

Standard full causal GQA + SwiGLU only, with identical layer geometry and
equal-length independent sequences. Zero routed_experts selects a dense FFN.
Source dimensions and counting limitations: docs/analysis/ARCHITECTURE-DEPENDENT-CAPACITY.md.
No network, model inference, solver, vendor tool or hardware access.
"""
import argparse
import runpy
from pathlib import Path

TINY = dict(num_hidden_layers=6, hidden_size=256, intermediate_size=682,
            num_attention_heads=4, num_key_value_heads=2, head_dim=64, vocab_size=4019)
LLAMA_405B = dict(num_hidden_layers=126, hidden_size=16384, intermediate_size=53248,
                 num_attention_heads=128, num_key_value_heads=8, head_dim=128, vocab_size=128256)
# Eight-K/V-head configuration: The Llama 3 Herd of Models, Table 3, and
# meta-llama/llama-models@0e0b8c519242d5833d8c11bffc1232b77ad7f301/models/sku_list.py.
CONTEXTS = (128, 2048, 8192, 32768, 131072)
START = '<!-- architecture-work-table:start -->'
END = '<!-- architecture-work-table:end -->'
WORKLOAD_START = '<!-- architecture-workload-table:start -->'
WORKLOAD_END = '<!-- architecture-workload-table:end -->'
SUMMARY_START = '<!-- architecture-summary:start -->'
SUMMARY_END = '<!-- architecture-summary:end -->'
REFERENCE_START = '<!-- architecture-reference:start -->'
REFERENCE_END = '<!-- architecture-reference:end -->'


def integer(value, minimum, name):
    if type(value) is not int or value < minimum:
        raise ValueError(f'{name} must be an integer >= {minimum}')
    return value


def work_counts(geometry, *, batch=1, new_tokens=1, cached_tokens=0,
                logit_positions=1, routed_experts=0, active_experts=1):
    """Return logical useful work, excluding padding and masked-out products.

    Final normalization is counted only at logit_positions. Other nonlinear
    work is not complete; the named scalar products/squares receive the same
    two-operation allowance as TRAINING-CAPACITY.md, not a measured training rate.
    """
    if not isinstance(geometry, dict) or set(geometry) != set(TINY):
        raise ValueError('Expected the seven documented model-geometry fields')
    for name, value in geometry.items():
        integer(value, 1, name)
    for name, value in (('batch', batch), ('new_tokens', new_tokens), ('active_experts', active_experts)):
        integer(value, 1, name)
    for name, value in (('cached_tokens', cached_tokens), ('logit_positions', logit_positions),
                        ('routed_experts', routed_experts)):
        integer(value, 0, name)
    if logit_positions > new_tokens:
        raise ValueError('Logit positions must be among the newly processed positions')
    if active_experts > (routed_experts or 1):
        raise ValueError('Active experts exceed available experts (dense uses one)')
    layers, d, f = (geometry[k] for k in ('num_hidden_layers', 'hidden_size', 'intermediate_size'))
    hq, hkv, h, vocab = (geometry[k] for k in
        ('num_attention_heads', 'num_key_value_heads', 'head_dim', 'vocab_size'))
    if hq % hkv:
        raise ValueError('Standard GQA requires query heads divisible by K/V heads')
    pairs = new_tokens * cached_tokens + new_tokens * (new_tokens + 1) // 2
    fixed_macs = 2*d*(hq+hkv)*h + 3*active_experts*d*f + d*routed_experts
    attention = 4*batch*layers*hq*h*pairs
    fixed = 2*batch*(new_tokens*layers*fixed_macs + logit_positions*d*vocab)
    gates = batch*layers*new_tokens*active_experts*f
    squares = batch*(2*layers*new_tokens + logit_positions)*d
    mixing = batch*layers*new_tokens*active_experts*d if routed_experts else 0
    named_extra = 2*(gates+squares+mixing)
    return {
        'query_key_pairs_per_sequence': pairs,
        'fixed_matrix_macs_per_layer_position': fixed_macs,
        'attention_matrix_operations': attention,
        'fixed_matrix_operations': fixed,
        'matrix_operations': attention+fixed,
        'attention_fraction': attention/(attention+fixed),
        'gate_products': gates,
        'normalization_squares': squares,
        'expert_mix_products': mixing,
        'named_dynamic_mac_equivalent_operations': attention+named_extra,
        'matrix_plus_named_extra_operations': attention+fixed+named_extra,
    }


def percent(fraction):
    value = 100*fraction
    return f'{value:.3f}%' if round(value, 3) < 1 else f'{value:.2f}%'


def llama_table():
    rows = ['| Context/prompt length | Decode attention share | Causal prefill attention share |',
            '| ---: | ---: | ---: |']
    for context in CONTEXTS:
        decode = work_counts(LLAMA_405B, cached_tokens=context-1)
        prefill = work_counts(LLAMA_405B, new_tokens=context)
        rows.append(f'| {context:,} | {percent(decode["attention_fraction"])} | '
                    f'{percent(prefill["attention_fraction"])} |')
    return '\n'.join(rows)


def guarded_inputs(package):
    model = Path(package) / 'demos/simplestories-v2-5m'
    guard = runpy.run_path(str(model / 'tools/check_protected_capacity.py'))
    capacity = guard['capacity']
    result = capacity.estimate(model)
    if result['inputs']['model_geometry'] != TINY:
        raise ValueError('SimpleStories model geometry differs')
    seconds = sum(guard['guarded_trials'](model)) / 2
    return seconds, result['measured_reference']['aggregate_tokens_per_second'], capacity.H100_DENSE_FLOPS


def recorded_workload_comparison(package):
    seconds, reference, rating = guarded_inputs(package)
    count = work_counts(TINY, cached_tokens=127)
    dynamic = count['named_dynamic_mac_equivalent_operations']
    return [dict(label='Reset-guarded, final STEP at 128 positions', new_tokens=1, cached_tokens=127,
                 credited_dynamic_operations=dynamic, seconds=seconds,
                 credited_operations_per_second=dynamic / seconds,
                 conditional_proxy=dynamic * reference / rating)]


def recorded_workload_table(package):
    rows = ['| Recorded workload | Credited dynamic operations | Time (s) | Credited rate (million/s) | Proxy using the 128-position inference comparison |',
            '| --- | ---: | ---: | ---: | ---: |']
    for row in recorded_workload_comparison(package):
        rows.append(f'| {row["label"]} | {row["credited_dynamic_operations"]:,} | '
                    f'{row["seconds"]:.4f} | {row["credited_operations_per_second"]/1e6:.3f} | '
                    f'{row["conditional_proxy"]:.6f} |')
    return '\n'.join(rows)


def check_table(text, start, end, expected):
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError('Missing or duplicate architecture table markers: ' + start)
    if text.index(end) < text.index(start):
        raise ValueError('Architecture table markers are out of order: ' + start)
    recorded = text.split(start, 1)[1].split(end, 1)[0].strip()
    if recorded != expected:
        raise ValueError('Architecture table differs from the calculation: ' + start)


def capacity_facts(package):
    _, reference, rating = guarded_inputs(package)
    counts = work_counts(TINY, cached_tokens=127)
    dynamic = counts['named_dynamic_mac_equivalent_operations']
    total = counts['matrix_plus_named_extra_operations']
    return dict(dynamic=dynamic, matrix=counts['matrix_operations'], total=total,
                rho=dynamic/total, eta=total*reference/rating,
                matrix_eta=counts['matrix_operations']*reference/rating,
                proxy=dynamic*reference/rating, reference=reference)


def summary_text(package):
    f = capacity_facts(package)
    return (
        f"At 128 positions, the conditional proxy for the reset-guarded image is about\n"
        f"**{100*f['rho']:.2g}% credited dynamic work × {100*f['eta']:.3g}% reference arithmetic efficiency ≈ {f['proxy']:.2g}**."
    )


def reference_text(package):
    f = capacity_facts(package)
    return (
        '```text\n'
        f"C_dynamic  = {f['dynamic']:,}\n"
        f"C_total    = {f['matrix']:,} matrix operations + {f['total']-f['matrix']:,} other credited operations\n"
        f"           = {f['total']:,}\n"
        f"rho        = {f['rho']:.8f}\n"
        f"eta_ref    = {f['eta']:.8f}\n"
        f"φ_schedule = {f['proxy']:.9f}\n"
        '```\n\n'
        f"These use the selected H100 reference, about **{f['reference']/1e6:.3g} million evaluations/s**,\n"
        f"and the 989e12 operations/s reference rating. The matrix-only and expanded\n"
        f"useful-work efficiencies both round to **{100*f['eta']:.3g}%**. This bookkeeping\n"
        f"does not change the measurement or the\n"
        f"scheduled proxy. Product/square credits remain hypothetical allowances.\n\n"
        f"The proxy combines roughly **{100*f['rho']:.2g}% credited dynamic work with {100*f['eta']:.3g}%\n"
        f"effective reference arithmetic throughput**. It is not an architecture-only\n"
        f"number. A faster reference increases it. GPU/FPGA numerical and timing\n"
        f"differences still apply."
    )


def check_document(path, *, package=None):
    package = package or Path(__file__).resolve().parents[1]
    text = path.read_text(encoding='utf-8')
    check_table(text, START, END, llama_table())
    check_table(text, WORKLOAD_START, WORKLOAD_END, recorded_workload_table(package))
    for start, end, expected in (
        (SUMMARY_START, SUMMARY_END, summary_text(package)),
        (REFERENCE_START, REFERENCE_END, reference_text(package)),
    ):
        check_table(text, start, end, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package', type=Path, default=Path(__file__).resolve().parents[1],
                        help='Release containing the document and saved measurements')
    parser.add_argument('--check', action='store_true', help='Compare the documented tables and arithmetic')
    args = parser.parse_args()
    try:
        if args.check:
            check_document(args.package / 'docs/analysis/ARCHITECTURE-DEPENDENT-CAPACITY.md', package=args.package)
            print('Architecture-work tables match the calculations. No hardware accessed.')
        else:
            print(llama_table())
            print('\n' + recorded_workload_table(args.package))
            print('\nUseful work counts and conditional interval estimates; not measured training rates or certified residual training factors.')
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
