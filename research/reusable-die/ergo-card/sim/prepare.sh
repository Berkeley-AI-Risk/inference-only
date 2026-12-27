#!/usr/bin/env bash
# Set up the two-layer simulation with public test keys. See ../README.md.
set -euo pipefail
umask 077
TB=$(cd "$(dirname "$0")" && pwd)
DIE=$(cd "$TB/../../ergo-die" && pwd)
HF="$DIE/copied/hardened"
W=${1:?expected NEW_WORK_DIR IMAGE_DIR SIGMOID_TABLE}
IMG=${2:?missing image directory}
LUT=${3:?missing sigmoid table}
[[ $W = /* && $W != *[[:space:]:]* && $IMG = /* && $LUT = /* ]] || {
    echo "Use absolute paths and omit spaces and colons from the work path." >&2
    exit 2
}
mkdir "$W"
cd "$W"
mkdir run ident ident/src
python3 -B "$DIE/sim/token_shapes.py" --layers 2 --tokens 0 --ctx 4096 --ap 4 > run.cfg
python3 -B "$DIE/sim/sched_rom.py" run.cfg > run/sched.hex 2> sched.params
param() { grep -o "$1=[0-9]*" "$2" | cut -d= -f2; }
SW=$(param SCHED_WORDS sched.params)
LO=$(param KV_LO sched.params)
HI=$(param KV_HI sched.params)
cp "$DIE/sim/ids8.txt" run/ids.txt
cp "$HF/softmax-exp2.hex" run/
cp "$LUT" run/sigmoid_q32.hex
cp run.cfg run/sched.hex run/softmax-exp2.hex run/sigmoid_q32.hex ident/
echo "$LO $HI" > ident/fence.txt
identity=$(python3 -ISB "$DIE/sim/ergo_identity.py" --target card --images "$IMG" \
    --layers 2 --build ident --index-suffix .img.idx)
MODEL=${identity%% *}
[[ $MODEL =~ ^[0-9a-f]{64}$ ]]

# Fixed public fixture. The controls deliberately include a different page under
# the same test key. Never use these keys, salts or images for deployment.
MASTER=$(python3 -ISB -c 'print(bytes(range(0xa0, 0xc0)).hex())')
SALT=$(python3 -ISB -c 'print("5a17" * 16)')
for r in {0..7}; do
    python3 -B "$DIE/sim/seal_image.py" "$IMG/die$r.img" "sealed$r" --rank "$r" \
        --master "$MASTER" --salt "$SALT" --model "$MODEL" --tag "$MODEL" \
        --layout "auto:$W/run/sched.hex:$LO:$HI:4096:0:1:12288" \
        --roots-per-block 1024 --pad-to-block --build-word 4 \
        --ledger "$W/ledger$r.txt" --new-ledger --no-range-cert > "seal$r.log"
    mkdir "run/rank$r"
    for file in "die$r.sealed" "die$r.sealed.idx" "die$r.manifest" roots.hex root-block-digests.hex; do
        test -s "sealed$r/$file"
        ln -s "../../sealed$r/$file" "run/rank$r/$file"
    done
    for file in sched.hex softmax-exp2.hex sigmoid_q32.hex; do
        ln -s "../$file" "run/rank$r/$file"
    done
    layout=$(awk '$1 == "LAYOUT" {print $2}' "sealed$r/die$r.manifest")
    [[ $layout =~ ^[0-9a-f]{64}$ ]]
    table="sealed$r/roots.params"
    pages=$(param ROOT_PAGES "$table")
    split=$(param ROOT_SPLIT "$table")
    high=$(param ROOT_HI_BASE "$table")
    if (( r == 0 )); then
        LAYOUT=$layout
        RP=$pages
        RS=$split
        RH=$high
    fi
    [[ $layout = "$LAYOUT" && $pages = "$RP" && $split = "$RS" && $high = "$RH" ]] || {
        echo "Rank $r has a different layout or fingerprint table shape." >&2
        exit 1
    }
done
python3 -B "$TB/tamper_page.py" sealed3/die3.sealed 3 1 0
ln -s ../../sealed3/die3.sealed.tampered run/rank3/die3.sealed.tampered

# Generate the two sides of the simulator interface from one die header.
mkdir src
cp "$HF"/*.v "$HF"/*.vi "$HF"/*.sv "$HF"/*.svh "$DIE"/rtl/*.sv "$DIE"/rtl/*.svh \
    "$DIE/sim/ergo_live_authority_sim.sv" "$TB/../rtl/ergo_card.sv" "$TB/card_board.sv" "$TB/tb_card.cpp" src/
python3 -ISB "$DIE/sim/patch_gather_lane.py" src > patch.log
python3 -ISB "$TB/gen_split.py" src src
cp "$TB/link_identity_runtime.sv" src/link_identity.sv
python3 -ISB "$TB/specialize.py" src/ergo_attention.sv 4
OW=$(grep -o 'OBSW = [0-9]*' src/cb_obs_w.svh | cut -d' ' -f3)
printf '#define N_LANES 128\n#define KV_LO %su\n#define KV_HI %su\n' "$LO" "$HI" > src/cb_sizes.h
cat > src/cb_board_params.svh <<EOF
    parameter int N_LANES = 128, parameter int ROOT_PAGES = $RP, parameter int ROOTS_PER_BLOCK = 1024,
    parameter logic [255:0] MODEL = 256'h$MODEL, parameter logic [255:0] LAYOUT = 256'h$LAYOUT,
    parameter longint PIN_ERASE_AT = 64'd16384, parameter longint PIN_RUN_AT = 64'd655360, localparam int OBSW = $OW,
EOF
{
    echo "        .N_LANES(N_LANES), .AP(4), .ACH(8), .LAYERS(2), .CTX_MAX(4096), .MAXCTX(4096), .KV_LO($LO), .KV_HI($HI), .VOCAB(262144),"
    echo "        .MODEL(MODEL), .LAYOUT(LAYOUT), .LINK_EMULATION(1), .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .ROOT_SPLIT($RS), .ROOT_HI_BASE($RH),"
    for r in {0..7}; do
        echo "        .DIGEST_FILE_$r(\"rank$r/root-block-digests.hex\"),"
    done
    echo "        .LINK_UNITS(16), .SCHED_WORDS($SW), .PIN_ERASE_AT(PIN_ERASE_AT), .PIN_RUN_AT(PIN_RUN_AT)"
} > src/cb_card_params.svh
cat > gflags.txt <<EOF
-GN_LANES=128 -GAP=4 -GACH=8 -GLAYERS=2 -GCTX_MAX=4096 -GMAXCTX=4096 -GKV_LO=$LO -GKV_HI=$HI -GVOCAB=262144
-GMODEL=256'h$MODEL -GLAYOUT=256'h$LAYOUT -GLINK_EMULATION=1 -GLINK_POSITION=0
-GROOT_PAGES=$RP -GROOTS_PER_BLOCK=1024 -GROOT_SPLIT=$RS -GROOT_HI_BASE=$RH
-GLINK_UNITS=16 -GSCHED_WORDS=$SW -GPIN_ERASE_AT=16384 -GPIN_RUN_AT=655360
EOF
