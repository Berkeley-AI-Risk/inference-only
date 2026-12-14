"""Shared, fail-closed RTL variant selection for raw export and compiled simulation."""
from pathlib import Path
import hashlib
import sys
import subprocess
from tempfile import TemporaryDirectory

R = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(R/'vector'), str(R/'scrub'), str(R/'physical')]
import sources as vec


def patch(text, before, after):
    if text.count(before) != 1:
        raise ValueError(before)
    return text.replace(before, after)


def pinned(public):
    for row in (R/'scripts/public.sha256').read_text().splitlines():
        digest, path = row.split()
        if hashlib.sha256((public/path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"source mismatch {path}")


def vector_sources(public, out, dual, retime=False):
    sources = vec.sources(public)
    if not dual:
        if retime:
            raise ValueError('retimed card requires paired Q/K')
        return sources
    # The patcher requires an empty output path. Stage inside a fresh directory.
    import shutil
    out.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=out) as work:
        staged = Path(work)/'dual'
        subprocess.run([sys.executable,'-B',str(R/'vector/experimental/stage.py'),
                        str(staged),str(public),'--dual-qk'],check=True)
        changed = {p.name for p in staged.iterdir()}
        if changed != {'q533_vector.sv','q533_fp.sv','qwen_exact_activation_pipeline.sv'}:
            raise ValueError('unexpected vector patch set')
        if retime:
            subprocess.run([sys.executable,'-B',str(R/'vector/experimental/retime.py'),
                            str(staged)],check=True)
            changed.add('q533_norm.sv')
        for name in changed:
            shutil.copyfile(staged/name, out/name)
    return [out/f.name if f.name in changed else f for f in sources]


def configure(f, stripes, gate, window, legacy):
    text = f.read_text()
    if legacy and f.name=='q533_service.sv':
        # Reconstruct the previously measured service precisely.
        text=text[:text.index('    // Admission restarts')]+text[text.index('    wire live=permit'):]
        text=patch(text,'.session,.erase_idx(),','.session,.erase_idx,')
        text=patch(text,'if(clear || (grant_valid && grant_ready)) sticky','if(clear) sticky')
        if hashlib.sha256(text.encode()).hexdigest() != '815fa6307ff8fabfb1537072d3b04182465193b104ba51dd2f2fb8ffa2ab9412':
            raise ValueError('unrecognized baseline service')
    if f.name=='q533_die.sv' and stripes!=1:
        text=patch(text,'q533_exchange peer(',f'q533_exchange_striped #(.PIPELINES({stripes})) peer(')
    if f.name=='q533_hbm.sv' and window:
        from window import candidate
        text=candidate(text)
    if f.name=='q533_history.sv':
        prefix = ''
        clock = '.clk,'
        if gate:
            # Request sampled on the falling edge. Keep the clock open during POR
            # and the whole wipe, including the first qualified cold edge.
            prefix = """logic awake;
    always_ff @(negedge clk) awake<=!rst_n || wipe || state==QUERY || state==LAUNCH || reading || state==WAIT_AT;
    """
            clock = '.clk(clk && awake),' if legacy else '.clk(clk && (awake || !rst_n)),'
        text=patch(text,'rank_attention attention(.clk,',
                   prefix+'rank_attention attention('+clock+('' if legacy else '.por_n(rst_n),'))
    return text
