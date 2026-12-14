#!/bin/sh
# Fetch the exact public geometry, RC and Liberty data for the layout replay.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
base=https://raw.githubusercontent.com/The-OpenROAD-Project/OpenROAD-flow-scripts/122fe36e0a435d654791eea9ac736360b24ab3b3/flow/platforms/asap7
out=${1:?pass an output directory}
mkdir -p "$out/tech" "$out/lib"
for path in lef/asap7_tech_1x_201209.lef lef/asap7sc7p5t_28_R_1x_220121a.lef \
            openRoad/make_tracks.tcl setRC.tcl rcx_patterns.rules; do
    curl -fsSL "$base/$path" -o "$out/tech/${path##*/}"
done
while read -r digest name; do
    case "$name" in
        *SEQ*) curl -fsSL "$base/lib/NLDM/$name" -o "$out/lib/$name" ;;
        *) curl -fsSL "$base/lib/NLDM/$name.gz" -o "$out/lib/$name.gz"
           gzip -df "$out/lib/$name.gz" ;;
    esac
done < "$here/lib.sha256"
(cd "$out/lib" && shasum -a 256 -c "$here/lib.sha256")
(cd "$out/tech" && shasum -a 256 -c "$here/tech.sha256")
