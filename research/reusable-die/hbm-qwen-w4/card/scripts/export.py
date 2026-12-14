"""Assemble self-contained synthesizable RTL, without monitor or DPI wrappers."""
from pathlib import Path
import argparse,re,sys,hashlib,shutil
from build import stage
from variants import R, patch, vector_sources, configure
def export(public,dest,stripes,openers,gate,window,legacy,dual_qk,prefetch,retime):
    dest.mkdir()
    stage(public, dest,legacy)
    # Attention and the released die use different reset interfaces for
    # three names. Namespace the attention cells without changing the logic.
    names=r'\b(divSqrtRecFNToRaw_small|divSqrtRecFN_small|qwen_fp32_mul_stage)\b'
    for f in list(dest.iterdir()):
        text=f.read_text()
        if re.search(names,text):
            out=f.with_name(re.sub(names,r'w4_\1',f.name))
            out.write_text(re.sub(names,r'w4_\1',text))
            if out!=f: f.unlink()
    for f in vector_sources(public,dest,dual_qk,retime):
        if f.parent==dest: continue
        out=dest/f.name
        if out.exists() and out.read_bytes()!=f.read_bytes():
            raise ValueError('public module collision '+f.name)
        shutil.copyfile(f,out)
    for f in (R/'rtl').glob('*.sv'):
        if prefetch and f.name=='q533_history.sv':
            f=R/'prefetch'/f.name
        text=configure(f,stripes,gate,window,legacy)
        if f.name=='q533_card.sv':
            text=patch(text,'int OPENERS=1',f'int OPENERS={openers}')
        (dest/f.name).write_text(text)
    for n in ['memory/q533_hbm.sv','memory/q533_embedding.sv','transport/q533_admission.sv',
              'transport/w4_record.sv','transport/q533_fabric.sv',
              'transport/striped/q533_exchange_striped.sv' if stripes!=1 else 'transport/q533_exchange.sv']:
        f=R/n
        text=configure(f,stripes,gate,window,legacy)
        (dest/f.name).write_text(text)
    # ROMs and ciphertext are generated separately, never put them in Git.
    rom=public/'research/qwen3-8b-cards/inputs/c65-reference/runtime-on16/softmax-exp2.hex'
    shutil.copyfile(rom,dest/rom.name)
    first=['qwen_aes256_math.sv','qwen_gcm_math.sv','vocabulary_winner.sv','qwen_zeroize.sv']
    order=first+sorted(f.name for f in dest.iterdir() if f.suffix in ('.v','.sv') and f.name not in first)
    (dest/'sources.f').write_text('\n'.join(order)+'\n')
    (dest/'sources.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n' for f in sorted(dest.iterdir())))
    print(len(order),'design files',hashlib.sha256((dest/'sources.sha256').read_bytes()).hexdigest())
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('public',type=Path);parser.add_argument('dest',type=Path)
    parser.add_argument('--stripes',type=int,choices=[1,4,8,27],default=1)
    parser.add_argument('--openers',type=int,choices=range(1,28),default=1)
    parser.add_argument('--gate',action='store_true')
    parser.add_argument('--prefetch',action='store_true')
    parser.add_argument('--window',action='store_true')
    parser.add_argument('--legacy',action='store_true')
    parser.add_argument('--retime',action='store_true')
    parser.add_argument('--dual-qk',action='store_true')
    export(**vars(parser.parse_args()))
