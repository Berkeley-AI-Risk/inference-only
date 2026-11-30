"""Independent model of the GCM arm's peer-frame and K/V-record cryptography (internal review).

Written from the design contract (DESIGN.md), not from the RTL, using pyca/cryptography. Byte zero
of every RTL port is the most significant byte, so each 32-byte flit is a byte string in wire order.
"""
from functools import lru_cache
import struct

from cryptography.hazmat.primitives.ciphers.aead import AESGCM


@lru_cache(maxsize=None)
def link_key(master, sender, receiver, tape, generation):
    """Traffic key of the directed link sender->receiver for one bound session.

    One-word AES-256-GCM seal of 32 zero bytes under the master peer key; the KDF nonce is
    "PK" || sender || receiver || tape || generation (32-bit, big-endian) || 3 zero bytes.
    The associated data is 16 zero bytes, and the tag is discarded.
    """
    nonce = bytes([0x50, 0x4B, sender, receiver, tape]) + generation.to_bytes(4, "big") + bytes(3)
    return AESGCM(master).encrypt(nonce, bytes(32), bytes(16))[:32]


def frame_nonce(sequence, position, layer, stage, phase, origin, byte_offset):
    """{job sequence[31:0], tape+position[15:0], layer, stage, phase, origin, byte offset[15:0]}."""
    return struct.pack(">IHBBBBH", sequence, position, layer, stage, phase, origin, byte_offset)


def open_frame(master, header, tag, body, *, sender, receiver, generation, position, layer, stage,
               phase, origin, byte_offset, sequence):
    """Return the plaintext of one sealed frame, or raise if the tag does not verify."""
    key = link_key(master, sender, receiver, position >> 15, generation)
    nonce = frame_nonce(sequence, position, layer, stage, phase, origin, byte_offset)
    return AESGCM(key).decrypt(nonce, body + tag, header)


def record_nonce(generation, tape_rank, layer, position):
    """{"KV", generation[31:0], tape+rank, layer, position[15:0], 16'h0}."""
    return b"KV" + struct.pack(">IBBH", generation, tape_rank, layer, position) + bytes(2)


def open_record(record_key, header, packet, generation, tape_rank, layer, position):
    """packet: 576 record bytes, {header,16 zero}, 512 ciphertext, {tag,16 zero}. Returns plaintext."""
    if packet[:16] != header or packet[16:32] != bytes(16) or packet[560:576] != bytes(16):
        raise ValueError("record framing")
    nonce = record_nonce(generation, tape_rank, layer, position)
    return AESGCM(record_key).decrypt(nonce, packet[32:544] + packet[544:560], header)
