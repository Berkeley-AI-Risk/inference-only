#!/bin/sh
# Step 0 of the 16x4 bring-up (internal review): the synthetic 36-layer controller replay of
# research/reusable-die/integrated/kv/test_layer_replay.sh in its compute-dies mode, on this
# packet's shape-generic sources. It builds die_layers_tb (the real die_layer, die_exchange, gather
# ring, winner_collective, ffn_sequence and ffn_residual of every rank behind the peer link guard)
# with test_layer_replay.cpp, feeds synthetic matrix replies, runs 36 layers and checks every
# residual word and the published token. No model image, banks, K/V or attention.
# usage: test_layer_replay.sh OUT_DIR [RANKS] [MODE]     (RANKS 8 or 16, MODE default independent-token)
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
rtl=$here/../../rtl
mkdir -p "$1"
dest=$(cd "$1" && pwd)
ranks=${2:-8}
mode=${3:-independent-token}
cd "$rtl"
verilator --cc --exe --build -CFLAGS "-std=c++17 -DSEPARATE_COMPUTE_DIES -DCARD_RANKS=$ranks" -j 8 -O2 -Wno-fatal \
    -DQWEN_CARD_RANKS="$ranks" --Mdir "$dest" --top-module die_layers_tb -I. \
    qwen_card_shape.sv vocabulary_winner.sv winner_collective.sv ffn_sequence.sv ffn_residual.sv \
    gather_rank.sv gather_lane.sv peer_auth.sv qwen_silu_rom.sv qwen_bf16_elementwise.sv qwen_sha256_pipeline.sv \
    HardFloat_primitives.v HardFloat_specialize.v HardFloat_rawFN.v isSigNaNRecFN.v recFNToFN.v fNToRecFN.v \
    addRecFN.v mulRecFN.v die_exchange.sv die_layer.sv "$here/../die/die_layers_tb.sv" \
    "$here/../die/memory/qwen_peer_link_guard.sv" "$here/test_layer_replay.cpp"
"$dest/Vdie_layers_tb" "$mode"
