#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
archive=$1/inputs/c65-reference
mkdir -p "$2"
dest=$(cd "$2" && pwd)
local_mode=${3:-synchronous}
top=decoder_layer_schedule
defines=
cd "$archive"
shasum -a 256 -c "$here/../ffn/sources.sha256"
set -- "$here/decoder_layer_schedule.sv" "$here/../ffn/ffn_sequence.sv" "$here/../ffn/ffn_residual.sv" \
    "$here/../ffn/ffn_exchange.sv" "$here/../gather_group.sv" "$here/../gather_rank.sv" "$here/../gather_lane.sv" \
    "$here/../../memory-fabric/validation/full-decoder/peer_auth.sv"
for unit in qwen_silu_rom.sv qwen_bf16_elementwise.sv qwen_sha256_pipeline.sv HardFloat_primitives.v \
    HardFloat_specialize.v HardFloat_rawFN.v isSigNaNRecFN.v recFNToFN.v fNToRecFN.v addRecFN.v mulRecFN.v; do
    set -- "$@" "$archive/source/$unit"
done
case "$local_mode" in
    synchronous) ;;
    compute-dies|compute-prefill) top=die_layers_tb; defines=-DSEPARATE_COMPUTE_DIES
        set -- "$here/../attention/vocabulary_winner.sv" "$here/../attention/winner_collective.sv" "$@" \
            "$here/../die/die_exchange.sv" "$here/../die/die_layer.sv" "$here/../die/die_layers_tb.sv" "$here/../die/memory/qwen_peer_link_guard.sv" ;;
    independent|independent-token) set -- "$@" -GINDEPENDENT_DIES=1 "$here/../die/die_exchange.sv" "$here/../die/die_exchange_group.sv" ;;
    *) echo "Expected synchronous, independent or independent-token" >&2; exit 2 ;;
esac
if [ "$local_mode" = independent-token ]; then
    set -- "$here/../attention/vocabulary_winner.sv" "$here/../attention/winner_collective.sv" "$@" -GTOKEN_HEAD=1
fi
verilator --cc --exe --build -CFLAGS "-std=c++17 $defines" -j 6 -O2 -Wno-fatal --Mdir "$dest" --top-module "$top" \
    "-I$archive/source" "$@" "$here/test_layer_replay.cpp"
cd "$archive/runtime-on16"
if [ "$local_mode" = compute-prefill ]; then
    "$dest/V$top" final-prefix > "$dest/final-prefix.log" &
    prefix_pid=$!
    "$dest/V$top" final-prefix-clear > "$dest/final-prefix-clear.log" &
    clear_pid=$!
    "$dest/V$top" final-link-clear > "$dest/final-link-clear.log" &
    link_pid=$!
    status=0
    "$dest/V$top" final-head > "$dest/final-head.log" || status=$?
    wait "$prefix_pid" || status=$?
    wait "$clear_pid" || status=$?
    wait "$link_pid" || status=$?
    cat "$dest/final-link-clear.log" "$dest/final-prefix-clear.log" "$dest/final-prefix.log" "$dest/final-head.log"
    exit "$status"
elif [ "$local_mode" = compute-dies ]; then
    "$dest/V$top" independent-token
elif [ "$local_mode" != synchronous ]; then
    "$dest/Vdecoder_layer_schedule" "$local_mode"
else
    "$dest/Vdecoder_layer_schedule"
fi
