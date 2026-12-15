#!/bin/sh
# Build the S8 eight-real-die Verilator simulation ( the card integration, the design team).
#
#   sh sim/build_card_s8.sh DIE_DIR BUILD_DIR [LAYERS] [verilator -G overrides...]
#
# Top: sim/ergo_card_s8_tb.sv wrapping the unmodified synthesizable rtl/ergo_card.sv (8 real ergo_die_top instances).
# Testbench: sim/tb_card_s8.cpp.
#
# On Linux x86_64, the full 8-die x 128-lane model generates ~60 GB of C++ (~5.1 GB of .text), exceeding the 2 GB
# x86_64 32-bit PC-relative relocation limit of a single monolithic ELF image. This script therefore:
#   1. Re-balances VM_CLASSES_FAST, VM_CLASSES_SLOW and VM_SUPPORT_SLOW into byte-sized unity wrappers
#      (GROUP_MAX_MB, default 32 MB), eliminating multi-GB single-core stragglers and 8,000+ tiny Syms processes.
#   2. Compiles with -fPIC (using Clang + /dev/shm precompiled headers when GCCROOT + clang++ are available).
#   3. Links the compiled model objects in parallel into <= SHARD_MAX_MB (default 300 MB) shared-library shards
#      (libvergo_shard_*.so, each well under 2 GB) and links Vergo_card_s8_tb against them with $ORIGIN RPATH and
#      --export-dynamic.
#
# Environment:
#   ERGO_IMAGES        input directory containing the indexed rank image(s)
#   ERGO_INDEX_SUFFIX  index suffix after die{rank}, default .img.idx
#   ERGO_EXPECT        optional preselected model digest, required for comparison to a prior build
#   STEP=identity      stage inputs and generate identity.json without compiling
#   STEP          all (default) | verilate | make
#   SAVABLE       0 (default) | 1 (--savable for --save/--restore checkpoints)
#   JOBS          make jobs (default 8)
#   THREADS       Verilator --threads (default 8; 1 for single-threaded)
#   OGROUPS       --output-groups passed to Verilator (default 1280)
#   SPLIT         --output-split (default 20000)
#   SPLITF        --output-split-cfuncs (default 4000)
#   GROUP_MAX_MB  byte-balanced C++ unity wrapper cap in MB (default 32)
#   SHARD_MAX_MB  max .o bytes per linked .so shard on Linux (default 300)
#   OPT_FAST      default -O1
#   OPT_SLOW      default -O0
#   OPT_GLOBAL    default -O1
#   GCCROOT       optional GCC toolchain prefix on Linux for clang++ --gcc-toolchain=$GCCROOT
#   PY            Python 3 executable (default: python3)
#   LUT           path to sigmoid_q32.hex (see REPLAY.md)
#   OSSL          OpenSSL 3 prefix (auto-detected on macOS brew or Linux /usr)
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
DIE=$1; B=$2; LAYERS=${3:-2}
[ $# -ge 3 ] && shift 3 || shift 2
[ -d "$DIE/rtl" ] || { echo "missing DIE_DIR/rtl: $DIE"; exit 2; }
[ -n "$B" ] || { echo "usage: sh sim/build_card_s8.sh DIE_DIR BUILD_DIR [LAYERS] [-G...]"; exit 2; }

PY=${PY:-python3}
: "${LUT:?Set LUT to the generated sigmoid_q32.hex}"
STEP=${STEP:-all}
SAVABLE=${SAVABLE:-0}
JOBS=${JOBS:-8}
THREADS=${THREADS:-8}
OGROUPS=${OGROUPS:-1280}
SPLIT=${SPLIT:-20000}
SPLITF=${SPLITF:-4000}
GROUP_MAX_MB=${GROUP_MAX_MB:-32}
SHARD_MAX_MB=${SHARD_MAX_MB:-300}
OPT_FAST=${OPT_FAST:--O1}
OPT_SLOW=${OPT_SLOW:--O0}
OPT_GLOBAL=${OPT_GLOBAL:--O1}
OS_NAME=$(uname -s)

if [ -z "${OSSL:-}" ]; then
  if command -v brew >/dev/null 2>&1 && brew --prefix openssl@3 >/dev/null 2>&1; then
    OSSL=$(brew --prefix openssl@3)
  elif [ -d /opt/homebrew/opt/openssl@3 ]; then
    OSSL=/opt/homebrew/opt/openssl@3
  else
    OSSL=/usr
  fi
fi


SAV=""; SAVDEF=""
if [ "$SAVABLE" = 1 ]; then SAV="--savable"; SAVDEF="-DTB_SAVABLE=1"; fi
THRARG=""
if [ "$THREADS" -gt 1 ]; then THRARG="--threads $THREADS"; fi

mkdir -p "$B/src"
B=$(cd "$B" && pwd)

CFLAGS="-std=c++17 -I$B/src $SAVDEF"
[ "$OS_NAME" = Linux ] && CFLAGS="$CFLAGS -fPIC"
LDFLAGS="-lcrypto"
if [ "$OSSL" != "/usr" ]; then
  CFLAGS="$CFLAGS -I$OSSL/include"
  LDFLAGS="-L$OSSL/lib $LDFLAGS"
fi

if [ "$STEP" != make ]; then
  cp "$DIE"/copied/hardened/*.v "$DIE"/copied/hardened/*.vi "$DIE"/copied/hardened/*.sv \
     "$HERE/../../../qwen3-8b-cards/rtl/card/rtl/link_emulation_identity.svh" \
     "$DIE"/rtl/*.sv "$DIE"/rtl/*.svh \
     "$HERE/../rtl/ergo_card.sv" "$HERE/ergo_card_s8_tb.sv" "$HERE/tb_card_s8.cpp" \
     "$HERE/lint_card.vlt" "$B/src/"
  cp "$DIE/copied/hardened/softmax-exp2.hex" "$LUT" "$B/"
  # Record the actual attention parallelism in run.cfg before binding it.
  ap=2
  APARG=-GAP=2
  for arg do
    case "$arg" in
      -GAP=*)
        [ -n "$APARG" ] || { echo "Duplicate AP" >&2; exit 2; }
        ap=${arg#-GAP=}
        APARG=""
        case "$ap" in 0*|''|*[!0-9]*) echo "Expected positive decimal AP" >&2; exit 2 ;; esac ;;
    esac
  done
  "$PY" -B "$DIE/sim/token_shapes.py" --layers "$LAYERS" --tokens 0 --ap "$ap" > "$B/run.cfg"
  "$PY" -B "$DIE/sim/sched_rom.py" "$B/run.cfg" > "$B/sched.hex" 2> "$B/sched.params"
  SW=$(grep -o "SCHED_WORDS=[0-9]*" "$B/sched.params")
  LO=$(grep -o "KV_LO=[0-9]*" "$B/sched.params")
  HI=$(grep -o "KV_HI=[0-9]*" "$B/sched.params")
  CTX=$(awk '$1 == "ctx_max" {print $2}' "$B/run.cfg")
  PG=$(awk '$1 == "page" {print $2}' "$B/run.cfg")
  [ "$PG" = 68 ] || { echo "unexpected page beats $PG"; exit 2; }
  echo "${LO#KV_LO=} ${HI#KV_HI=}" > "$B/fence.txt"
  # Image, rank, schedule and layout agree between the sealer and the compiled RTL.
  : "${ERGO_IMAGES:?Set ERGO_IMAGES to the indexed input directory (see REPLAY.md)}"
  rank=0
  for arg do
    case "$arg" in
      -GREAL=*) echo "Card requires all eight ranks" >&2; exit 2 ;;
      -GMODEL*|-GLAYOUT*|-GLAYERS=*|-GKV_LO=*|-GKV_HI=*|-GSCHED_*|-GLUT=*|-GEXP_ROM_FILE=*|-GCTX_MAX=*|-GN_LANES=*|-GDIGEST_FILE=*)
        echo "Cannot override a bound input: $arg" >&2; exit 2 ;;
    esac
  done
  cp "$DIE/sim/ergo_identity.h" "$B/src/"
  grep -q 'verify_ergo_input(' "$B/src/tb_card_s8.cpp" || { echo "Snapshot predates identity checks" >&2; exit 2; }
  identifiers=$("$PY" -I -S -B "$DIE/sim/ergo_identity.py" --target card --rank "$rank" \
    --images "$ERGO_IMAGES" --layers "$LAYERS" --build "$B" \
    --index-suffix "${ERGO_INDEX_SUFFIX:-.img.idx}" ${ERGO_EXPECT:+--expect "$ERGO_EXPECT"})
  MODEL_HEX=${identifiers%% *}
  LAYOUT_HEX=${identifiers#* }
  "$PY" -B "$DIE/sim/gen_controls_vectors.py" "$B/src" "$MODEL_HEX" > /dev/null
  echo "Ergo fixture MODEL=$MODEL_HEX LAYOUT=$LAYOUT_HEX"
  if [ "$STEP" = identity ]; then exit 0; fi

  case " $* " in *" -GLINK_UNITS="*) LUARG="" ;; *) LUARG="-GLINK_UNITS=16" ;; esac
  case " $* " in *" -GBARRIER="*) BARARG="" ;; *) BARARG="-GBARRIER=1" ;; esac

  HFV="HardFloat_primitives.v HardFloat_rawFN.v fNToRecFN.v recFNToFN.v recFNToRecFN.v addRecFN.v mulRecFN.v divSqrtRecFN_small.v HardFloat_specialize.v isSigNaNRecFN.v qwen_fp32_add_stage.sv qwen_fp32_mul_stage.sv qwen_exp_negative.sv"
  CTL="qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv link_key_agreement.sv kv_entropy_source.sv kv_record_key.sv kv_aes256_pipe.sv awic_root_block_verifier.sv awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv qwen_rank_weight_key_gate.sv gather_lane.sv gather_rank.sv ergo_controls.sv"
  RTL="ergo_lane_mac.sv ergo_stream_lane.sv ergo_page_open.sv ergo_stream_lane_open.sv ergo_attention.sv ergo_kv_record.sv ergo_kv_path.sv moe_elem.sv moe_vec.sv moe_router.sv ergo_vec_blk.sv ergo_rope.sv ergo_qk_prep.sv ergo_head_reduce.sv ergo_vec.sv ergo_gather_seq.sv ergo_die.sv ergo_die_dp.sv ergo_die_top.sv ergo_card.sv ergo_card_s8_tb.sv"
  SRCS=""; for f in $CTL $HFV $RTL; do SRCS="$SRCS src/$f"; done

  cat > "$B/src/s8_build_defs.h" <<EOF
#pragma once
#define MODEL_HEX "$MODEL_HEX"
#define LAYOUT_HEX "$LAYOUT_HEX"
#define PAGE_DEF $PG
EOF

  date -u +%Y-%m-%dT%H:%M:%SZ > "$B/verilate-started-utc.txt"
  ( cd "$B" && verilator --cc --exe -O3 ${VFLAGS--fno-inline -fno-dfg} $THRARG $SAV \
    --x-assign fast --x-initial fast -Wno-fatal -Werror-UNOPTFLAT \
    -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM \
    -Wno-DECLFILENAME -Wno-GENUNNAMED -Wno-VARHIDDEN -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET -Wno-CMPCONST -Isrc \
    --top-module ergo_card_s8_tb -GN_LANES=128 -GLAYERS=$LAYERS -GCTX_MAX=$CTX -GMAXCTX=4096 -G$SW -G$LO -G$HI \
    -GSCHED_FILE='"sched.hex"' -GEXP_ROM_FILE='"softmax-exp2.hex"' -GLUT='"sigmoid_q32.hex"' \
    -GMODEL="256'h$MODEL_HEX" -GLAYOUT="256'h$LAYOUT_HEX" $APARG $LUARG $BARARG "$@" \
    --output-split "$SPLIT" --output-split-cfuncs "$SPLITF" --output-groups "$OGROUPS" \
    -Mdir . src/lint_card.vlt $SRCS src/tb_card_s8.cpp \
    -CFLAGS "$CFLAGS" -LDFLAGS "$LDFLAGS" > build.log 2>&1 ) || { grep -E "%Error|error:" -A3 "$B/build.log" | head -60; exit 1; }
  if grep -q "USERFATAL" "$B/build.log"; then grep -A2 "USERFATAL" "$B/build.log" | head -8; echo "parameter check failed"; exit 1; fi
  date -u +%Y-%m-%dT%H:%M:%SZ > "$B/verilate-finished-utc.txt"
  echo "verilated $B (LAYERS=$LAYERS THREADS=$THREADS $SW $LO $HI ctx $CTX $APARG $LUARG $BARARG $*)"
fi

if [ "$STEP" != verilate ]; then
  cd "$B"
  # Re-balance Verilator's file-count unity wrappers by byte size (default 32 MB/unit) across VM_CLASSES_FAST,
  # VM_CLASSES_SLOW and VM_SUPPORT_SLOW so multi-hundred-MB __024root__*.cpp shards do not pile onto 1 core and
  # 8,000+ tiny __Syms__ctor/__dtor files do not spawn 8,000 separate PCH loads.
  "$PY" -B - "$GROUP_MAX_MB" <<'PY'
import os, re, shutil, sys
from concurrent.futures import ThreadPoolExecutor
max_bytes = int(sys.argv[1]) * 1024 * 1024
mk = "Vergo_card_s8_tb_classes.mk"
orig = mk + ".orig"
if not os.path.exists(orig):
    shutil.copy2(mk, orig)
text = open(orig).read()

def read_wrapper(cpp):
    return re.findall(r'^#include\s+"([^"]+)"', open(cpp).read(), re.M)

def regroup(var_name, tag):
    pat = re.compile(rf"(^{var_name}\s*\+=\s*\\\n(?:[ \t]+[^\n]+\n)+)", re.M)
    m = pat.search(text)
    if not m:
        return None, 0, 0
    stems = []
    for ln in m.group(1).splitlines()[1:]:
        s = ln.replace("\\", "").strip()
        if s:
            stems.append(s)
    if not stems:
        return None, 0, 0
    wrappers = [st + ".cpp" for st in stems if "_vm_classes_" in st and os.path.exists(st + ".cpp")]
    with ThreadPoolExecutor(max_workers=16) as ex:
        wmap = dict(zip(wrappers, ex.map(read_wrapper, wrappers))) if wrappers else {}
    members = []
    for st in stems:
        cpp = st + ".cpp"
        if cpp in wmap:
            assert wmap[cpp], f"empty wrapper {cpp}"
            members.extend(wmap[cpp])
        else:
            members.append(cpp)
    assert len(members) == len(set(members)), f"duplicate member in {var_name}"
    with ThreadPoolExecutor(max_workers=16) as ex:
        sizes = list(ex.map(os.path.getsize, members))
    bins, cur, cur_sz = [], [], 0
    for cpp, sz in zip(members, sizes):
        if cur and cur_sz + sz > max_bytes:
            bins.append(cur)
            cur, cur_sz = [], 0
        cur.append(cpp)
        cur_sz += sz
    if cur:
        bins.append(cur)
    new_stems, flat_check = [], []
    for idx, b in enumerate(bins):
        flat_check.extend(b)
        if len(b) == 1:
            assert b[0].endswith(".cpp")
            new_stems.append(b[0][:-4])
        else:
            wst = f"Vergo_card_s8_tb_bgrp_{tag}_{idx}"
            open(wst + ".cpp", "w").write("// Verilated byte-balanced wrapper\n" + "".join(f'#include "{x}"\n' for x in b))
            new_stems.append(wst)
    assert flat_check == members
    blk = f"{var_name} += \\\n" + " \\\n".join(f"  {s}" for s in new_stems) + "\n"
    return (m.group(1), blk), len(members), len(new_stems)

out = text
for vn, tg in (("VM_CLASSES_FAST", "fast"), ("VM_CLASSES_SLOW", "slow"), ("VM_SUPPORT_SLOW", "supslow")):
    rep, n_mem, n_grp = regroup(vn, tg)
    if rep:
        out = out.replace(rep[0], rep[1], 1)
        print(f"regrouped {vn}: {n_mem} files -> {n_grp} byte-balanced units (<= {sys.argv[1]} MB)")
open(mk, "w").write(out)
PY

  date -u +%Y-%m-%dT%H:%M:%SZ > make-started-utc.txt
  if [ "$OS_NAME" = Linux ]; then
    PCH_TMP=""
    cleanup_pch() { [ -n "$PCH_TMP" ] && rm -rf "$PCH_TMP" || true; }
    trap cleanup_pch EXIT

    cat > Vergo_card_s8_tb_objs.mk <<'EOF'
include Vergo_card_s8_tb.mk
ergo_main_objs: $(VK_USER_OBJS) $(VK_GLOBAL_OBJS)
ergo_pch_all: $(VK_PCH_H).fast.gch $(VK_PCH_H).slow.gch
ergo_model_objs: $(VK_OBJS)
EOF

    if [ -n "${GCCROOT:-}" ] && command -v clang++ >/dev/null 2>&1; then
      CXX_BIN="clang++ --gcc-toolchain=$GCCROOT -fPIC"
      LINK_BIN="clang++ --gcc-toolchain=$GCCROOT -Wl,--no-relax"
      if command -v ld.lld >/dev/null 2>&1; then LINK_BIN="clang++ --gcc-toolchain=$GCCROOT -fuse-ld=lld -Wl,--no-relax"; fi
      CLANG_NOWARN="-fPIC -faligned-new -fbracket-depth=4096 -fcf-protection=none -Xclang -fno-pch-timestamp -Xclang -fno-validate-pch -Qunused-arguments -Wno-bool-operation -Wno-c++11-narrowing -Wno-constant-logical-operand -Wno-int-in-bool-context -Wno-non-pod-varargs -Wno-parentheses-equality -Wno-shadow -Wno-sign-compare -Wno-tautological-bitwise-compare -Wno-tautological-compare -Wno-uninitialized -Wno-unused-but-set-parameter -Wno-unused-but-set-variable -Wno-unused-parameter -Wno-unused-variable"
      rm -f ./*.gch
      if [ -d /dev/shm ] && [ -w /dev/shm ]; then
        SHM_FREE=$(df -Pk /dev/shm 2>/dev/null | awk 'END {print $4+0}')
        if [ "${SHM_FREE:-0}" -gt 8000000 ]; then
          PCH_TMP=$(mktemp -d /dev/shm/ergo-pch.XXXXXX)
        fi
      fi
      make -f Vergo_card_s8_tb_objs.mk OPT_FAST="$OPT_FAST" OPT_SLOW="$OPT_SLOW" OPT_GLOBAL="$OPT_GLOBAL" \
        CXX="$CXX_BIN" LINK="$LINK_BIN" CFG_CXXFLAGS_PCH_I=-include-pch CFG_GCH_IF_CLANG=.gch \
        CFG_CXXFLAGS_NO_UNUSED="$CLANG_NOWARN" -j 4 ergo_main_objs > make-tb.log 2>&1 \
        || { grep -E "error:" -A3 make-tb.log | head -40; echo "bench compile failed (make-tb.log)"; exit 1; }
      make -f Vergo_card_s8_tb_objs.mk OPT_FAST="$OPT_FAST" OPT_SLOW="$OPT_SLOW" OPT_GLOBAL="$OPT_GLOBAL" \
        CXX="$CXX_BIN" LINK="$LINK_BIN" CFG_CXXFLAGS_PCH_I=-include-pch CFG_GCH_IF_CLANG=.gch \
        CFG_CXXFLAGS_NO_UNUSED="$CLANG_NOWARN" -j 2 ergo_pch_all > make.log 2>&1 \
        || { grep -E "error:|\*\*\*" -A3 make.log | head -40; echo "PCH build failed (make.log)"; exit 1; }
      if [ -n "$PCH_TMP" ]; then
        mv Vergo_card_s8_tb__pch.h.fast.gch "$PCH_TMP/"
        mv Vergo_card_s8_tb__pch.h.slow.gch "$PCH_TMP/"
        ln -s "$PCH_TMP/Vergo_card_s8_tb__pch.h.fast.gch" Vergo_card_s8_tb__pch.h.fast.gch
        ln -s "$PCH_TMP/Vergo_card_s8_tb__pch.h.slow.gch" Vergo_card_s8_tb__pch.h.slow.gch
      fi
      make -f Vergo_card_s8_tb_objs.mk OPT_FAST="$OPT_FAST" OPT_SLOW="$OPT_SLOW" OPT_GLOBAL="$OPT_GLOBAL" \
        CXX="$CXX_BIN" LINK="$LINK_BIN" CFG_CXXFLAGS_PCH_I=-include-pch CFG_GCH_IF_CLANG=.gch \
        CFG_CXXFLAGS_NO_UNUSED="$CLANG_NOWARN" -j "$JOBS" ergo_model_objs >> make.log 2>&1 \
        || { grep -E "error:|\*\*\*" -A3 make.log | head -40; echo "make failed (make.log)"; exit 1; }
      rm -f ./*.gch
      cleanup_pch; PCH_TMP=""
    else
      CXX_BIN="${CXX:-g++} -fPIC"
      LINK_BIN="${CXX:-g++} -Wl,--no-relax"
      make -f Vergo_card_s8_tb_objs.mk OPT_FAST="$OPT_FAST" OPT_SLOW="$OPT_SLOW" OPT_GLOBAL="$OPT_GLOBAL" \
        CXX="$CXX_BIN" LINK="$LINK_BIN" -j 4 ergo_main_objs > make-tb.log 2>&1 \
        || { grep -E "error:" -A3 make-tb.log | head -40; echo "bench compile failed (make-tb.log)"; exit 1; }
      make -f Vergo_card_s8_tb_objs.mk OPT_FAST="$OPT_FAST" OPT_SLOW="$OPT_SLOW" OPT_GLOBAL="$OPT_GLOBAL" \
        CXX="$CXX_BIN" LINK="$LINK_BIN" -j "$JOBS" ergo_model_objs > make.log 2>&1 \
        || { grep -E "error:|\*\*\*" -A3 make.log | head -40; echo "make failed (make.log)"; exit 1; }
    fi

    # Link model .o files into <= SHARD_MAX_MB shared libraries and link main executable against them.
    "$PY" -B - "$SHARD_MAX_MB" "$JOBS" "$LINK_BIN" "$LDFLAGS" <<'PY' >> make.log 2>&1 || { tail -n 40 make.log; echo "sharded link failed (make.log)"; exit 1; }
import glob, os, re, shlex, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

max_shard_bytes = int(sys.argv[1]) * 1024 * 1024
jobs = max(1, min(16, int(sys.argv[2])))
link_cmd = shlex.split(sys.argv[3])
user_ldflags = shlex.split(sys.argv[4])

for old_so in glob.glob("libvergo_shard_*.so"):
    os.remove(old_so)

mk = open("Vergo_card_s8_tb_classes.mk").read()
objs = []
for vn in ("VM_CLASSES_FAST", "VM_CLASSES_SLOW", "VM_SUPPORT_FAST", "VM_SUPPORT_SLOW"):
    m = re.search(rf"^{vn}\s*\+=\s*\\\n((?:[ \t]+[^\n]+\n)+)", mk, re.M)
    if m:
        for ln in m.group(1).splitlines():
            s = ln.replace("\\", "").strip()
            if s:
                objs.append(s + ".o")
assert objs, "no model objects found in Vergo_card_s8_tb_classes.mk"

with ThreadPoolExecutor(max_workers=16) as ex:
    sizes = list(ex.map(os.path.getsize, objs))

shards, cur, cur_sz = [], [], 0
for obj, sz in zip(objs, sizes):
    if cur and cur_sz + sz > max_shard_bytes:
        shards.append(cur)
        cur, cur_sz = [], 0
    cur.append(obj)
    cur_sz += sz
if cur:
    shards.append(cur)

print(f"linking {len(objs)} model objects ({sum(sizes)/(1024*1024):.1f} MB) into {len(shards)} shared-library shards (<= {sys.argv[1]} MB/shard)", flush=True)

def build_shard(item):
    idx, member_objs = item
    rsp = f"vergo_shard_{idx}.rsp"
    soname = f"libvergo_shard_{idx}.so"
    so = f"./{soname}"
    open(rsp, "w").write("\n".join(member_objs) + "\n")
    p = subprocess.run(link_cmd + ["-shared", "-fPIC", f"-Wl,-soname,{soname}", "-o", so, f"@{rsp}"], capture_output=True, text=True)
    os.remove(rsp)
    if p.returncode != 0:
        raise RuntimeError(f"shard {idx} failed:\n{p.stdout}\n{p.stderr}")
    return so

with ThreadPoolExecutor(max_workers=jobs) as ex:
    so_files = list(ex.map(build_shard, enumerate(shards)))

main_objs = [o for o in ("tb_card_s8.o", "verilated.o", "verilated_dpi.o", "verilated_threads.o") if os.path.exists(o)]
all_rsp = "vergo_shards_all.rsp"
open(all_rsp, "w").write("\n".join(so_files) + "\n")
cmd = link_cmd + [
    "-fPIC", "-Wl,--export-dynamic", "-Wl,-rpath,$ORIGIN", "-Wl,--no-as-needed"
] + main_objs + [f"@{all_rsp}"] + user_ldflags + ["-pthread", "-lpthread", "-latomic", "-o", "Vergo_card_s8_tb"]
p = subprocess.run(cmd, capture_output=True, text=True)
os.remove(all_rsp)
if p.returncode != 0:
    raise RuntimeError(f"executable link failed:\n{p.stdout}\n{p.stderr}")
print(f"linked Vergo_card_s8_tb against {len(so_files)} shared-library shards", flush=True)
PY
  else
    MK="make -f Vergo_card_s8_tb.mk OPT_FAST=$OPT_FAST OPT_SLOW=$OPT_SLOW OPT_GLOBAL=$OPT_GLOBAL"
    $MK tb_card_s8.o > make-tb.log 2>&1 || { grep -E "error:" -A3 make-tb.log | head -40; echo "bench compile failed (make-tb.log)"; exit 1; }
    $MK -j "$JOBS" > make.log 2>&1 || { grep -E "error:|\*\*\*" -A3 make.log | head -40; echo "make failed (make.log)"; exit 1; }
  fi
  date -u +%Y-%m-%dT%H:%M:%SZ > make-finished-utc.txt
  echo "built $B/Vergo_card_s8_tb"
fi
