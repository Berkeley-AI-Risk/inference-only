#!/usr/bin/env bash
# Hierarchical Verilator build on Linux x86-64. Usage: bash build_card.sh WORK [JOBS]
set -euo pipefail
cd "${1:?expected work directory from prepare.sh}"
jobs=${2:-2}
[[ $jobs =~ ^[1-9][0-9]*$ ]]
test -s gflags.txt
test -s src/cb_sizes.h
mkdir v-die v-board
hf=(HardFloat_primitives.v HardFloat_rawFN.v fNToRecFN.v recFNToFN.v recFNToRecFN.v addRecFN.v mulRecFN.v
     divSqrtRecFN_small.v HardFloat_specialize.v isSigNaNRecFN.v qwen_fp32_add_stage.sv
     qwen_fp32_mul_stage.sv qwen_exp_negative.sv)
ctl=(qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv
     lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv
     ergo_mlkem_keccak1600.sv ergo_mlkem_ntt.sv ergo_mlkem1024_seq.sv ergo_lka2_eph.sv ergo_link_pqc.sv
     kv_entropy_source.sv kv_record_key.sv kv_aes256_pipe.sv awic_root_block_verifier.sv
     awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv ergo_wkey_kdf.sv
     gather_lane.sv gather_rank.sv ergo_controls.sv ergo_fault_counter.sv)
rtl=(ergo_lane_mac.sv ergo_stream_lane.sv ergo_page_open.sv ergo_stream_lane_open.sv ergo_kv_digest.sv
     ergo_kv_ao_guard.sv ergo_attention.sv ergo_kv_record.sv ergo_kv_path.sv moe_elem.sv moe_vec.sv
     moe_router.sv ergo_vec_blk.sv ergo_rope.sv ergo_qk_prep.sv ergo_head_reduce.sv ergo_vec.sv
     link_bind_hash.sv link_share_bind.sv link_share_bind_ov.sv link_session_gen.sv ergo_gather_seq.sv
     ergo_page_audit.sv ergo_layout_bind.sv ergo_die.sv ergo_die_dp.sv ergo_die_top.sv)
run_verilator() {
    local log=$1
    shift
    verilator "$@" 2>&1 | tee "$log"
    if grep -q USERFATAL "$log"; then
        echo "A parameter check failed. See $log." >&2
        exit 1
    fi
}
common=(--cc -O3 --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC
        -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-DECLFILENAME
        -Wno-GENUNNAMED -Wno-VARHIDDEN -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET --output-groups 640 -Isrc)
compile_model() {
    local dir=$1 model=$2 makefile=V$2.mk
    if [[ -f "$dir/V${model}_hier.mk" ]]; then makefile=V${model}_hier.mk; fi
    make -C "$dir" -f "$makefile" -j "$jobs" OPT_FAST=-O1 OPT_SLOW=-O0 CXX=clang++ LINK=clang++ \
        CFG_CXXFLAGS_PCH_I=-include-pch CFG_GCH_IF_CLANG=.gch
}

cat > hier.vlt <<'EOF'
`verilator_config
hier_block -module "ergo_attn_dot128"
hier_block -module "ergo_attn_av_head"
hier_block -module "router_lane"
hier_block -module "ergo_lane_s1"
EOF
# gflags.txt contains only the generated -G options. Keep the Verilog apostrophes.
mapfile -t params < <(tr ' ' '\n' < gflags.txt)
run_verilator die.log "${common[@]}" --top-module cb_die -Mdir v-die --prefix Vcb_die "${params[@]}" \
    -GSCHED_FILE='"sched.hex"' -GEXP_ROM_FILE='"softmax-exp2.hex"' -GLUT='"sigmoid_q32.hex"' \
    -GDIGEST_FILE='"root-block-digests.hex"' --hierarchical hier.vlt \
    "${ctl[@]/#/src/}" "${hf[@]/#/src/}" "${rtl[@]/#/src/}" src/cb_die.sv
compile_model v-die cb_die

# The socket and the C++ driver need exactly the die model's packed bus widths.
si=$(grep -o 'VL_INW(&si,[0-9]*' v-die/Vcb_die.h | cut -d, -f2)
so=$(grep -o 'VL_OUTW(&so,[0-9]*' v-die/Vcb_die.h | cut -d, -f2)
[[ $si =~ ^[0-9]+$ && $so =~ ^[0-9]+$ ]]
printf '#define SI_BITS %d\n#define SO_BITS %d\n' "$((si+1))" "$((so+1))" >> src/cb_sizes.h
run_verilator board.log "${common[@]}" --top-module card_board -Mdir v-board --prefix Vcard_board \
    +define+SI_BITS=$((si+1)) +define+SO_BITS=$((so+1)) "${ctl[@]/#/src/}" "${hf[@]/#/src/}" \
    src/ergo_live_authority_sim.sv src/socket_ergo_die_top.sv src/ergo_card.sv src/card_board.sv
compile_model v-board card_board

vr=$(verilator --getenv VERILATOR_ROOT)
cxx=(clang++ -std=c++17 -O2 -march=native -pthread)
"${cxx[@]}" -I"$vr/include" -I"$vr/include/vltstd" -Isrc -Iv-die -Iv-board \
    -DVM_COVERAGE=0 -DVM_SC=0 -DVM_TIMING=0 -DVM_TRACE=0 -DVM_TRACE_FST=0 -DVM_TRACE_VCD=0 \
    -c src/tb_card.cpp -o tb-card.o
mapfile -t libs < <(find -L v-die -name '*.a' | sort)
"${cxx[@]}" tb-card.o -Wl,--start-group v-board/*card_board*.a "${libs[@]}" -Wl,--end-group -o card -latomic
