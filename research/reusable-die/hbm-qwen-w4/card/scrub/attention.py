"""Complete the rank wipe after build.stage has adapted the attention sources."""
from hashlib import sha256
from pathlib import Path
import re


def harden(directory):
    """Check the entire input set, construct edits in memory, then update staged RTL."""
    root = Path(directory)
    src = {}
    for line in Path(__file__).with_name('inputs.sha256').read_text().splitlines():
        expected, name = line.split()
        raw = (root / name).read_bytes()
        text = raw.decode()
        if (name == 'qwen_attention_pair.sv' and
                sha256(raw).hexdigest() == '9a0509478d420e2c156508f7fa0b2f10e21d2446655533b3c30ad40c0d6a57ef'):
            # Accept the earlier staging order too. Move the declaration before first use.
            decl = '    reg [15:0] probability_produced;\n'
            use = '    wire probability_second='
            text = text.replace(decl, '').replace(use, decl + use)
        if sha256(text.encode()).hexdigest() != expected:
            raise ValueError(f'unexpected pre-scrub source {name}')
        src[name] = text

    def patch(name, old, new, n=1):
        if src[name].count(old) != n:
            raise ValueError(f'{name} expected {n} matches for {old!r}')
        src[name] = src[name].replace(old, new)

    # One trusted address source feeds every 2048-row tile. rst_n is the
    # session reset. "clear" also serves ordinary intra-session flushes.
    rank = 'rank_attention.sv'
    patch(rank, 'input logic clk, rst_n,', 'input logic clk, por_n, rst_n,')
    patch(rank, '    logic report_error;', '''    logic report_error;
    wire [10:0] sweep;
    q533_attention_sweep scrub(.clk(clk), .por_n(por_n), .rst_n(rst_n), .sweep(sweep));''')
    patch(rank, '.clk(clk), .rst_n(rst_n),', '.clk(clk), .sweep(sweep), .rst_n(rst_n),')
    src[rank] += '''
module q533_attention_sweep(
    input logic clk, por_n, rst_n,
    output logic [10:0] sweep
);
    always_ff @(posedge clk) begin
        if (!por_n || rst_n) sweep <= 0;
        else sweep <= sweep + 1'b1;
    end
endmodule
'''
    pair = 'qwen_attention_pair.sv'
    sm = 'qwen_softmax.sv'
    for name in [pair, sm]:
        patch(name, 'input wire clk,', 'input wire clk, input wire [10:0] sweep,')
    patch(pair, 'softmax(.clk(clk),', 'softmax(.clk(clk),.sweep(sweep),')
    patch(sm, '.wipe(!rst_n),', '.wipe(!rst_n),.sweep(sweep),', 2)

    score = 'overlap_score_store.sv'
    for name in ['store.sv', score, 'ram_model.sv']:
        patch(name, 'input wipe,' if name == 'ram_model.sv' else 'input wire wipe,',
              'input wire wipe, input wire [10:0] sweep,')
        if name != 'ram_model.sv':
            patch(name, '.wipe(wipe),', '.wipe(wipe),.sweep(sweep),')
    patch('ram_model.sv', """    reg [10:0] sweep;
    always @(posedge clk) if(!wipe) sweep<=0; else sweep<=sweep+1'b1;
""", '')
    patch('store.sv', 'if(rd) selected', 'if(wipe) selected<=0; else if(rd) selected')
    patch(score, '        if (rd) selected', '''        if (wipe) begin
            selected <= 0;
            pending <= 0;
            pending_address <= 0;
            pending_data <= 0;
        end else begin
        if (rd) selected''')
    patch(score, '`endif\n    end', '`endif\n        end\n    end')

    # The FP stages may stall forever after a fault. Clocking zeros through
    # their inputs would neither clear stalled outputs nor raw operands.
    for op, enable in [('add', 'if(advance)'), ('mul', 'if (advance)')]:
        name = f'qwen_fp32_{op}_stage.sv'
        patch(name, 'input wire clk,', 'input wire clk, rst_n,')
        patch(name, enable + ' begin', '''if (!rst_n) begin
        invalid_reg<=0; nan_reg<=0; inf_reg<=0; zero_reg<=0; sign_reg<=0;
        exponent_reg<=0; significand_reg<=0; error_reg<=0; result<=0; out_error<=0;
    end else if (advance) begin''')
    av, qk, exp = 'qwen_av128_pair.sv', 'qwen_qk_dot128.sv', 'qwen_exp_negative.sv'
    # The legacy stream16 library module isn't instantiated but must parse.
    for name, count in [(av, 1), (qk, 3), (sm, 2), (exp, 3), ('qwen_av_stream16.sv', 2)]:
        src[name], seen = re.subn(r'(qwen_fp32_(?:mul|add)_stage \w+\(\.clk\(clk\),)\.advance',
                                  r'\1.rst_n(rst_n),.advance', src[name])
        if seen != count:
            raise ValueError(f'{name} found {seen} FP stage instances instead of {count}')
    patch(av, 'if(live && valid_pipe[1]) sum', 'if(!rst_n) sum<=0; else if(live && valid_pipe[1]) sum')
    patch(qk, 'valid<=0;score<=0;', 'valid<=0;dot_reg<=0;dot_error<=0;score<=0;')
    patch(exp, 'valid<=0;bad<=0;clipped<=0;result<=0;out_error<=0;end',
          '''valid<=0;bad<=0;clipped<=0;result<=0;out_error<=0;
            fixed2<=0;error2<=0;error3<=0;coefficient3<=0;residual3<=0;
            power3<=0;power4<=0;power5<=0;power6<=0;power7<=0;base4<=0;base5<=0;
        end''')
    patch(sm, 'if(arrival && alive) begin', '''if(!rst_n) begin
            tracked_maximum<=0;pending_maximum<=0;pending_score<=0;
            pending_second<=0;pending_nonfinite<=0;pending_new_maximum<=0;
        end else if(arrival && alive) begin''')
    patch(sm, 'output_probability<=0;probability_error<=0;provisional_fault<=0;',
          '''output_probability<=0;probability_error<=0;provisional_fault<=0;
            sample_pair<=0;
            for(i=0;i<2;i=i+1)distance_pair[i]<=0;
            for(i=0;i<9;i=i+1)exp_pair[i]<=0;
            for(i=0;i<4;i=i+1)probability_index[i]<=0;''')

    # Retain the registered asynchronous reset of the HardFloat controller.
    # Synchronously scrub the other flops on the next edge of that reset.
    div = 'divSqrtRecFN_small.v'
    for first, assignments in [
        ('if (entering) begin', '''sqrtOp_Z<=0; majorExc_Z<=0; isNaN_Z<=0; isInf_Z<=0;
            isZero_Z<=0; sign_Z<=0; sExp_Z<=0; fractB_Z<=0; roundingMode_Z<=0;'''),
        ('if (entering_normalCase || (cycleNum > 2)) begin',
         'rem_Z<=0; notZeroRem_Z<=0; sigX_Z<=0;')
    ]:
        start = src[div].index('        ' + first)
        end = src[div].index('\n    end\n', start)
        old = src[div][start:end]
        nested = '\n'.join(('    ' if line.startswith(' ') else '') + line for line in old.splitlines())
        patch(div, old, f'''        if (!nReset) begin
            {assignments}
        end else begin
{nested}
        end''')

    for name, text in src.items():
        (root / name).write_text(text)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='disposable staging directory')
    harden(parser.parse_args().directory)
