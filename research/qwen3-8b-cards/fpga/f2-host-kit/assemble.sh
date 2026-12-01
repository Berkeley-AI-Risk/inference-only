#!/bin/bash
# assemble.sh <z2sc|s16c|z2s16> <card_folder> <dest>
# Lay out the F2 host kit of this folder in <dest> (a new directory) the way the release runs had it, and add
# the native reference traces the checkers compare against, from <card_folder>/evidence/. Nothing is built or
# run here; see README.md for the build and run commands on an f2.12xlarge.
#   z2sc:  <dest>/base/host/                 host program (host/)
#          <dest>/z2sc/                      the eight-bank pair kit (z2sc-pair/), with
#          <dest>/z2sc/addon-k3/refs-labelled/       from evidence/native-refs/addon-k3/refs-labelled/
#   s16c:  <dest>/base/host/                 host program (host/)
#          <dest>/s16c/                      the four-bank pair kit (s16c-pair/), with
#          <dest>/s16c/addon-k3/refs-labelled/       from evidence/16x4/native-refs/refs-labelled/
#   z2s16: <dest>/whole16/                   host program, the four-bank whole-die kit (z2s16-whole/), with
#          <dest>/whole16/addon-s16/refs-labelled/   from evidence/16x4/native-refs/refs-labelled/
# The kit holds one of s16c-pair/ and z2s16-whole/, whichever ran on F2.
# Then it checks every file against the kit's own hash lists (*-pair/SHA256SUMS, addon-s16/refs.sha256).
set -euo pipefail
SHAPE=${1:?z2sc, s16c or z2s16}; CARD=$(cd "${2:?card folder (research/qwen3-8b-cards)}" && pwd); DEST=${3:?new destination directory}
K=$(cd "$(dirname "$0")" && pwd)
[[ -e $DEST ]] && { echo "$DEST exists; give a new directory" >&2; exit 2; }
sumcheck(){ if command -v sha256sum > /dev/null; then sha256sum -c --quiet "$1"; else shasum -a 256 -c --quiet "$1"; fi; }
case $SHAPE in
z2sc)
  mkdir -p "$DEST/base/host" "$DEST/z2sc/addon-k3/refs-labelled"
  cp "$K"/host/* "$DEST/base/host/"
  cp -R "$K"/z2sc-pair/. "$DEST/z2sc/"
  cp "$CARD"/evidence/native-refs/addon-k3/refs-labelled/* "$DEST/z2sc/addon-k3/refs-labelled/"
  ( cd "$DEST/z2sc" && sumcheck SHA256SUMS )
  echo "ASSEMBLED z2sc in $DEST: build with z2sc/build_o.sh, run with z2sc/run_pair_o.sh (README.md)" ;;
s16c)
  [[ -d $K/s16c-pair ]] || { echo "this kit has no s16c-pair/ (the 16x4 die ran as z2s16)" >&2; exit 2; }
  mkdir -p "$DEST/base/host" "$DEST/s16c/addon-k3/refs-labelled"
  cp "$K"/host/* "$DEST/base/host/"
  cp -R "$K"/s16c-pair/. "$DEST/s16c/"
  cp "$CARD"/evidence/16x4/native-refs/refs-labelled/* "$DEST/s16c/addon-k3/refs-labelled/"
  ( cd "$DEST/s16c" && sumcheck SHA256SUMS )
  echo "ASSEMBLED s16c in $DEST: build with s16c/build_o.sh, run with s16c/run_pair_o.sh (README.md)" ;;
z2s16)
  [[ -d $K/z2s16-whole ]] || { echo "this kit has no z2s16-whole/ (the 16x4 die ran as the s16c pair)" >&2; exit 2; }
  mkdir -p "$DEST/whole16/addon-s16/refs-labelled"
  cp "$K"/host/main.cpp "$K"/host/f2_backend.cpp "$K"/host/regs.h "$K"/host/trained_memory.cpp "$DEST/whole16/"
  cp -R "$K"/z2s16-whole/. "$DEST/whole16/"
  cp "$CARD"/evidence/16x4/native-refs/refs-labelled/* "$DEST/whole16/addon-s16/refs-labelled/"
  ( cd "$DEST/whole16/addon-s16" && sumcheck refs.sha256 )
  echo "ASSEMBLED z2s16 in $DEST: build with whole16/build-f2-whole.sh, run with whole16/run_whole_o.sh (README.md)" ;;
*) echo "unknown shape $SHAPE (z2sc, s16c or z2s16)" >&2; exit 2 ;;
esac
