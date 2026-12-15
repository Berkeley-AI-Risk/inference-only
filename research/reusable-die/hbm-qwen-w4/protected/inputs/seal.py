"""Check each approved page and its SHA3 digest before sealing it for simulation."""
from hashlib import sha256, sha3_256

from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from roots import files, approved, ROM_MANIFEST, PAGES, EMBED, digest

HDL = '3eb6bd7530327f7e1db0b8ab20c2a4a29b1c31c07a0788a5819df88f3f354d7d'


def page(engine, provider, rank, addr, prefix, data, tag, root):
    iv = addr.to_bytes(12, 'big')
    aad = prefix + iv
    raw = engine.decrypt(iv, data+tag[::-1], aad)
    if len(raw) != 4096 or sha3_256(raw).digest()[::-1].hex() != root:
        raise ValueError('page outside immutable commitment')
    record = provider.seal(rank, iv, raw, aad)
    if (len(record) != 4112 or record == data+tag[::-1] or
            not provider.verify(rank, iv, record, aad, raw)):
        raise ValueError('simulation slot verification failed')
    return record[:4096], record[4096:][::-1]


def reseal(rtl, image, rom, provider):
    """Stream all four images to provider.write(rank, chunk) in card order.

    The test provider binds the measurement to four synthetic slots. A second
    pass compares the full output stream against the files used by the simulator.
    """
    files(rtl, 'sources.sha256', HDL)
    files(rom, 'roots.sha256', ROM_MANIFEST)
    config = approved(image)
    keys = (image/'keys.hex').read_text().split()
    prefix = b'NDIE-IMMUTABLE-PAGE-v1\0'+bytes.fromhex(config['model']+config['layout'])
    constants = {k: v for k, v in config['outputs'].items()
                 if k.endswith('.hex') and k != 'keys.hex'}
    if set(constants) != {'constants.hex', 'silu-bf16.hex'} | {f'scales{i}.hex' for i in range(4)}:
        raise ValueError('immutable tables')
    manifest = dict(rtl=HDL, roots=ROM_MANIFEST, model=config['model'],
                    layout=config['layout'], tables=constants, shards={})
    # Cache only the pinned hashes. Recheck the actual ROM bytes as read.
    pins = (rom/'roots.sha256').read_bytes()
    if sha256(pins).hexdigest() != ROM_MANIFEST:
        raise ValueError('ROM pin')
    expected = {name: h for h, name in (s.split() for s in pins.decode().splitlines())}

    def roots(name, count):
        contents = (rom/name).read_bytes()
        if sha256(contents).hexdigest() != expected[name]:
            raise ValueError(name)
        values = contents.decode().splitlines()
        if len(values) != count:
            raise ValueError('ROM length')
        return values

    try:
        public_id, handles = provider.begin(HDL, ROM_MANIFEST, config['model'], config['layout'])
        if (not isinstance(public_id, bytes) or len(public_id) != 16 or
                public_id in (bytes(16), bytes([255])*16, bytes.fromhex('513533332d57342d44454d4f00000001')) or
                len(handles) != 4 or len(set(handles)) != 4):
            raise ValueError('card or rank identity')
        manifest['card'] = public_id.hex()
        for r in range(4):
            sha = sha256()
            old = AESGCM(bytes.fromhex(keys[r]))

            def emit(chunk):
                provider.write(r, chunk)
                sha.update(chunk)

            with (image/f'rank{r}.bin').open('rb') as f:
                for lane in range(128):
                    data = f.read(PAGES*4096)
                    tags = f.read(903*64)
                    new_tags = bytearray()
                    for i, root in enumerate(roots(f'w{r}_{lane}.hex', PAGES)):
                        c, t = page(old, provider, r, lane<<24 | i, prefix,
                                    data[4096*i:4096*(i+1)], tags[i*16:i*16+16], root)
                        emit(c)
                        new_tags.extend(t)
                    emit(bytes(new_tags).ljust(903*64, b'\0'))
                for i, root in enumerate(roots(f'e{r}.hex', EMBED)):
                    c, t = page(old, provider, r, 0x80000000+i, prefix,
                                f.read(4096), f.read(64)[:16], root)
                    emit(c+t+bytes(48))
                if f.read(1):
                    raise ValueError('trailing input')
            manifest['shards'][f'rank{r}.bin'] = sha.hexdigest()
        for name, h in constants.items():
            if digest(image/name) != h:
                raise ValueError('changed table '+name)
        provider.finish(manifest)
    except BaseException:
        provider.abort()
        raise
    return manifest
