"""Build the pinned SHA3-256 page banks for the four-die W8 fixture."""
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CARD = HERE.parents[1] / 'card'
RTL = HERE.parent / 'rtl'
APPROVED = 'b834dd5d04fe5d589792e5b418896928a135fefc427b4fabdbc70f31642691c2'
ROM_MANIFEST = 'c290566188049b05356ac072b731c2f835f7c4867ce26a03544fef9c0210b645'
PAGES = 3609
EMBED = 75968


def digest(file):
    h = hashlib.sha256()
    with file.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def approved(image):
    # Never take the trust anchor or the list of authorized files from the host image.
    anchor = CARD / 'evidence/image.json'
    raw = anchor.read_bytes()
    if hashlib.sha256(raw).hexdigest() != APPROVED:
        raise ValueError('changed offline approval')
    config = json.loads(raw)
    for name, expected in config['outputs'].items():
        if digest(image / name) != expected:
            raise ValueError('unapproved ' + name)
    return config


def provision(image, target):
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    config = approved(image)
    aad = b'NDIE-IMMUTABLE-PAGE-v1\0' + bytes.fromhex(config['model'] + config['layout'])
    keys = (image / 'keys.hex').read_text().split()
    with TemporaryDirectory(dir=target.parent) as tmp:
        out = Path(tmp) / 'rom'
        out.mkdir()
        for rank in range(4):
            aes = AESGCM(bytes.fromhex(keys[rank]))

            def entry(index, data, tag):
                iv = index.to_bytes(12, 'big')
                raw = aes.decrypt(iv, data + tag[::-1], aad + iv)
                if len(raw) != 4096:
                    raise ValueError('unexpected plaintext width')
                # The first byte returned by SHA3 is at bits 7:0 in the RTL.
                return hashlib.sha3_256(raw).digest()[::-1].hex() + '\n'

            with (image / f'rank{rank}.bin').open('rb') as f:
                for lane in range(128):
                    pages = f.read(PAGES * 4096)
                    tags = f.read(903 * 64)
                    with (out / f'w{rank}_{lane}.hex').open('x') as rom:
                        for page in range(PAGES):
                            rom.write(entry(lane << 24 | page,
                                            pages[4096*page:4096*(page+1)],
                                            tags[16*page:16*(page+1)]))
                with (out / f'e{rank}.hex').open('x') as rom:
                    for page in range(EMBED):
                        rom.write(entry(0x80000000 + page, f.read(4096), f.read(64)[:16]))
                if f.read(1):
                    raise ValueError('trailing data')
            print('verified rank', rank, 128 * PAGES + EMBED, 'pages', flush=True)
        # The second pin covers the generated ROM bytes, including file names.
        # A changed fixture during preparation cannot silently become a new approval.
        package = ''.join(f'{digest(p)}  {p.name}\n' for p in sorted(out.glob('*.hex')))
        seal = hashlib.sha256(package.encode()).hexdigest()
        print('SHA256 of ROM manifest', seal, flush=True)
        if seal != ROM_MANIFEST:
            raise ValueError('ROM commitment mismatch')
        (out / 'roots.sha256').write_text(package)
        out.rename(target)


def files(root, manifest, pin):
    ref = root / manifest
    data = ref.read_bytes()
    if hashlib.sha256(data).hexdigest() != pin:
        raise ValueError('wrong approval for ' + manifest)
    names = set()
    for row in data.decode().splitlines():
        expected, name = row.split('  ')
        if digest(root/name) != expected:
            raise ValueError('wrong content ' + name)
        names.add(name)
    if {x.name for x in root.iterdir()} != names | {manifest}:
        raise ValueError('unexpected file in ' + str(root))
    return names
