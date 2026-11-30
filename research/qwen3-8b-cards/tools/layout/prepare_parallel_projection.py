"""Specialize static projection shards from the hardware-qualified 8B source.

Component experiment only. No public ABI, numerical format, authentication
algorithm or frozen baseline is changed. Memory/authentication integration
remains required before this can be a working faster FPGA.
"""
from datetime import datetime, timezone
import difflib
import hashlib
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
PARENT = HERE/'inputs/address-parent'
PARENT_SHA = 'ba12911533d5d8a48fdccd93b2baeae2394063526e2b4cea4b50da476ccdbb9a'
RTL = ['private_dot8_accumulator.sv', 'qwen_fp32_mul_stage.sv',
       'qwen_projection_scale.sv', 'qwen_projection_tile32_overlap.sv',
       'qwen_exact_activation_pipeline.sv', 'qwen_activation_quantizer.sv']


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def replace(source, old, new, count=1):
    if source.count(old) != count:
        raise ValueError('Unexpected source anchor count: '+old)
    return source.replace(old, new)


def shard(source):
    source = replace(source, 'module qwen_projection_engine (',
        'module qwen_projection_shard #(\n'
        '    parameter integer TILE_STRIDE=1,\n'
        '    parameter integer TILE_OFFSET=0\n'
        ') (')
    source = replace(source, '    reg [12:0] last_tile;',
        '    // Static disjoint output-tile ownership; no numerical changes.\n'
        '    initial if(!(TILE_STRIDE==1 || TILE_STRIDE==2 || TILE_STRIDE==4)\n'
        '        || TILE_OFFSET<0 || TILE_OFFSET>=TILE_STRIDE)\n'
        '        $fatal(1,"Invalid static projection shard");\n'
        '    reg [12:0] matrix_last_tile;\n'
        '    wire [12:0] last_tile=matrix_last_tile-13\'(TILE_STRIDE-1-TILE_OFFSET);')
    source = replace(source, 'last_tile=13\'d', 'matrix_last_tile=13\'d', 4)
    source = replace(source, "input_tile+13'd1", "input_tile+13'(TILE_STRIDE)")
    source = replace(source, ' tile<=0;', " tile<=13'(TILE_OFFSET);", 2)
    source = replace(source, 'input_tile<=0;', "input_tile<=13'(TILE_OFFSET);", 2)
    source = replace(source, "input_tile<=input_tile+1'b1;",
                     "input_tile<=input_tile+13'(TILE_STRIDE);")
    return replace(source, "else tile<=tile+1'b1;", "else tile<=tile+13'(TILE_STRIDE);")


def early_first_request(source):
    """Overlap only the first authenticated fetch with activation quantization.

    The existing one-tile scale register holds the first scales until the
    activation codes and their scale are complete. The arithmetic, subsequent
    tile schedule, authenticated provider, abort contract and host API do not
    change. This is an optional experiment, never the default frozen build.
    """
    source = replace(source,
        "    wire lookahead_request=state==RUN && tile_input_done",
        "    // PRIVATE_FIRST_TILE_PREFETCH: fixed model data may be fetched\n"
        "    // while activations are quantized; no multiply/output may start\n"
        "    // until the complete activation codes and scale are committed.\n"
        "    wire first_request=state==QUANTIZE && !next_request_accepted;\n"
        "    wire first_request_take=first_request && memory_request_ready\n"
        "        && alive && !memory_error;\n"
        "    wire lookahead_request=state==RUN && tile_input_done")
    source = replace(source,
        "assign memory_request_valid=(state==REQUEST || lookahead_request)",
        "assign memory_request_valid=(state==REQUEST || lookahead_request || first_request)")
    source = replace(source,
        "    assign scales_ready=((state==SCALES && selected_start_ready)\n"
        "        || (state==RUN && next_request_accepted && !next_scales_valid))",
        "    assign scales_ready=((state==SCALES && selected_start_ready && !next_scales_valid)\n"
        "        || ((state==RUN || state==QUANTIZE)\n"
        "            && next_request_accepted && !next_scales_valid))")
    source = replace(source,
        "    wire lookahead_scale_take=state==RUN && scales_valid && scales_ready;",
        "    wire lookahead_scale_take=state==RUN && scales_valid && scales_ready;\n"
        "    wire first_scale_take=state==QUANTIZE && scales_valid && scales_ready;")
    source = replace(source,
        "&& ((state==SCALES && scales_valid) || (state==RUN && next_scales_valid));",
        "&& ((state==SCALES && (scales_valid || next_scales_valid))\n"
        "            || (state==RUN && next_scales_valid));")
    source = replace(source,
        "if(lookahead_scale_take) next_scales<=row_scales;",
        "if(lookahead_scale_take || first_scale_take) next_scales<=row_scales;")
    source = replace(source,
        "                QUANTIZE: if(quant_valid) begin\n"
        "                    if(quant_failed) begin state<=ABORTING; report_error_after_abort<=1; end\n"
        "                    else if(quant_index==last_element) begin vector_scale<=quant_scale; state<=REQUEST; end\n"
        "                end",
        "                QUANTIZE: begin\n"
        "                    if(first_request_take) next_request_accepted<=1;\n"
        "                    if(first_scale_take) next_scales_valid<=1;\n"
        "                    if(quant_valid) begin\n"
        "                        if(quant_failed) begin state<=ABORTING; report_error_after_abort<=1; end\n"
        "                        else if(quant_index==last_element) begin\n"
        "                            vector_scale<=quant_scale;\n"
        "                            state<=(next_request_accepted || first_request_take) ? SCALES : REQUEST;\n"
        "                        end\n"
        "                    end\n"
        "                end")
    return source


def prepare():
    if digest(PARENT/'GENERATED.json') != PARENT_SHA:
        raise ValueError('Hardware-qualified source manifest changed')
    parent = json.loads((PARENT/'GENERATED.json').read_text())
    names = [*RTL, 'qwen_projection_engine.sv']
    for name in names:
        if digest(PARENT/'design'/name) != parent['files']['design/'+name]['sha256']:
            raise ValueError('Frozen RTL changed: '+name)
    output = HERE/'runs'/('parallel-projection-'+datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ'))
    output.mkdir()
    for name in names:
        shutil.copy2(PARENT/'design'/name, output/name)
    original = (output/'qwen_projection_engine.sv').read_text()
    changed = shard(original)
    (output/'qwen_projection_shard.sv').write_text(changed)
    wrapper = HERE/'rtl/qwen_parallel_projection.sv'
    shutil.copy2(wrapper, output/wrapper.name)
    shutil.copy2(Path(__file__), output/Path(__file__).name)
    (output/'SHARD.diff').write_text(''.join(difflib.unified_diff(
        original.splitlines(True), changed.splitlines(True),
        fromfile='hardware-qualified/qwen_projection_engine.sv', tofile='candidate/qwen_projection_shard.sv')))
    record = dict(schema='private-qwen8b-parallel-projection-source-v1',
        scope=__doc__, parent=str(PARENT.relative_to(HERE)), parent_manifest_sha256=PARENT_SHA,
        numerics_changed=False, authenticated_memory_integrated=False,
        fpga_qualified=False, asic_qualified=False,
        files={p.name: dict(bytes=p.stat().st_size, sha256=digest(p))
               for p in sorted(output.iterdir()) if p.is_file()})
    (output/'GENERATED.json').write_text(json.dumps(record, indent=2)+'\n')
    return output


if __name__ == '__main__':
    print(prepare())
