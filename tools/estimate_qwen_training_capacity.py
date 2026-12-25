#!/usr/bin/env python3
"""Qwen3-1.7B model work per decode. See qwen_h100_results.py for measured rates."""
import argparse
import json
import math
def positive(value):
    value = float(value)
    if not math.isfinite(value) or value <= 0:
        raise ValueError("Rate must be finite and positive")
    return value


def work_counts(context):
    if type(context) is not int or not 1 <= context <= 32768:
        raise ValueError("Context must be an integer in 1..32768")
    layers, width, ffn, q, kv, head, vocab = 28, 2048, 6144, 16, 8, 128, 151936
    projection_macs = layers * (2 * width * q * head + 2 * width * kv * head
                               + 3 * width * ffn) + vocab * width
    attention_macs = 2 * layers * q * head * context
    gate = layers * ffn
    norm_elements = (2 * layers + 1) * width + layers * (q + kv) * head
    projection_rows = layers * (2 * q * head + 2 * kv * head
                               + 2 * ffn + width) + vocab
    softmax_products = layers * q * context
    return {
        "context_including_current_input": context,
        "fixed_projection_and_head_macs": projection_macs,
        "attention_operations": 2 * attention_macs,
        "attention_gate_square_operations": 2 * (attention_macs + gate + norm_elements),
        "matrix_operations": 2 * (projection_macs + attention_macs),
        "named_dynamic_mac_equivalent_operations": 2 * (
            attention_macs + gate + 2 * norm_elements + projection_rows + softmax_products),
        "attention_share_of_matrix_work": attention_macs / (projection_macs + attention_macs),
        "kv_bytes_per_sequence": 2 * layers * kv * head * context * 2,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--context', type=int, default=128)
    print(json.dumps(work_counts(parser.parse_args().context), indent=2))
