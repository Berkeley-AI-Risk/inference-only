"""Focused four-state post-wipe checks. Supply the public root and staged card sources."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def inspection():
    # Explicit state inventory. Hierarchical access exists only in this test.
    groups = []
    memories = []

    def check(path, fields):
        groups.append([path + '.' + field for field in fields.split()])

    def fp(path):
        check(path, '''invalid_reg nan_reg inf_reg zero_reg sign_reg exponent_reg
              significand_reg error_reg result out_error''')

    check('av', 'position length valid_pipe first_pipe last_pipe second_pipe failed lanes[0].sum')
    check('qk', 'valid score out_error dot_reg dot_error')
    fp('qk.scale')
    for lane in range(128):
        fp(f'qk.products[{lane}].multiply')
    for node in range(1, 128):
        fp(f'qk.reduction[{node}].add')
    check('sm', '''length load_count prob_read_count maximum arrival_count tracked_maximum
          pending_maximum pending_score pending_second pending_valid pending_nonfinite
          pending_new_maximum exp_read_pair sample_pair score_sample_valid distance_valid
          provisional_fault sum_bits carry_bits low_sum exact_total denominator inverse
          probability_valid output_probability probability_error divide_reset_n_q''')
    for field, count in [('distance_pair', 2), ('exp_pair', 9), ('probability_index', 4)]:
        check('sm', ' '.join(f'{field}[{i}]' for i in range(count)))
    check('sm.divide.divSqrtRecFNToRaw', '''cycleNum sqrtOp_Z majorExc_Z isNaN_Z isInf_Z
          isZero_Z sign_Z sExp_Z fractB_Z roundingMode_Z rem_Z notZeroRem_Z sigX_Z''')
    for k in range(2):
        bank = f'sm.exp_bank[{k}]'
        fp(f'av.lanes[0].mult[{k}].multiply')
        fp(f'sm.scale[{k}].multiply')
        fp(bank + '.distance')
        for unit in ('multiply_log', 'interpolate', 'correct'):
            fp(bank + '.exponential.' + unit)
        check(bank + '.exponential', '''valid bad clipped result out_error fixed2 error2 error3
              coefficient3 residual3 power3 power4 power5 power6 power7 base4 base5''')
        check(bank + '.score_store', 'pending pending_address pending_data selected')
        check(bank + '.exp_store', 'selected')
        for store in ['score_store', 'exp_store']:
            for i in range(8):
                tile = f'{bank}.{store}.blocks[{i}].ram'
                check(tile, 'rd_out')
                memories.append(tile + '.mem')

    print(f'Inspecting {sum(map(len, groups))} register fields and {len(memories)*2048} '
          '39-bit words per scan', flush=True)
    for group in groups:
        word = '{' + ','.join(group) + '}'
        yield f"always @(posedge poison) {word} = '1;"
        yield f'''always @(negedge poison) if ($time && {word} !== '1)
            $fatal(1,"failed deposit in group starting at {group[0]}");
            always @(posedge inspect) if ({word} !== '0)
            $fatal(1,"nonzero or unknown in group starting at {group[0]}");'''
    for memory in memories:
        yield f'''always @(posedge fill) for (integer j=0;j<2048;j=j+1) {memory}[j]='1;
            always @(negedge fill) if ($time) for (integer j=0;j<2048;j=j+1)
                if ({memory}[j] !== '1) $fatal(1,"failed deposit {memory}[%0d]",j);
            always @(posedge inspect_memory) for (integer j=0;j<2048;j=j+1)
                if ({memory}[j] !== '0) $fatal(1,"dirty {memory}[%0d]",j);'''


def run(public, staged, path):
    inputs = [staged / line.split()[1] for line in (HERE / 'inputs.sha256').read_text().splitlines()]
    for f in sorted(set([*inputs, *staged.glob('*.v'), *staged.glob('*.vi')])):
        shutil.copyfile(f, path / f.name)
    for line in (HERE / 'outputs.sha256').read_text().splitlines():
        digest, name = line.split()
        if hashlib.sha256((path / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'unexpected hardened source {name}')
    rom = public / 'research/qwen3-8b-cards/inputs/c65-reference/runtime-on16/softmax-exp2.hex'
    if hashlib.sha256(rom.read_bytes()).hexdigest() != '62ee2c08919cf96f1fcfe13522ec7f6761b18910a8c674050360ecdb0c70a414':
        raise ValueError('unexpected ROM')
    shutil.copyfile(rom, path / rom.name)
    (path / 'inspect.svh').write_text('\n'.join(inspection()) + '\n')

    # Icarus 13 mishandles these two genvar indices and rejects an
    # enum-valued conditional. Only adapt this disposable simulation.
    for name, old, new in [
        ('store.sv', 'begin : blocks', 'begin : blocks localparam int IX=i;'),
        ('store.sv', 'assign words[i]', 'assign words[IX]'),
        ('store.sv', ']==i', ']==IX'),
        ('qwen_softmax.sv', 'assign probability_word[bank]',
         'localparam int IX=bank; assign probability_word[IX]'),
        ('qwen_av128_pair.sv', 'state<=context_length==0 || context_length>32768 ? RESULT : FEED;',
         'if(context_length==0 || context_length>32768)state<=RESULT;else state<=FEED;'),
    ]:
        f = path / name
        text = f.read_text()
        if text.count(old) != 1:
            raise ValueError(old)
        f.write_text(text.replace(old, new))
    files = sorted(f.name for f in path.iterdir() if f.suffix in {'.sv', '.v'})
    subprocess.run(['iverilog', '-g2012', '-s', 'tb', '-I.', '-o', 'sim', HERE / 'tb.sv', *files],
                   cwd=path, check=True)
    subprocess.run(['vvp', 'sim'], cwd=path, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('public', type=Path)
    parser.add_argument('staged', type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix='attention-') as directory:
        run(args.public, args.staged, Path(directory))
