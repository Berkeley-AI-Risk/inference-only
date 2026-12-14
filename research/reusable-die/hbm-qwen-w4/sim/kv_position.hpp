#pragma once

// Map request sequence to its logical K/V position. Only K streams 0 and 1
// rotate in the current-key-first build. Return queues keep request sequence.
inline int kv_position(int stream, int sequence, int length) {
#ifdef CURRENT_KEY_FIRST
    if (stream<2) return sequence==0 ? length-1 : sequence-1;
#endif
    return sequence;
}
