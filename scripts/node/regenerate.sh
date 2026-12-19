#!/usr/bin/env bash
# Regenerates the node-failure modules (node connectivity, node-removal walk, count tables and the
# per-graph theorem files) into a scratch folder, so that they can be compared with the committed
# ones. Usage: bash scripts/node/regenerate.sh [out folder, default /tmp/node_regen]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUT="${1:-/tmp/node_regen}"
D="$ROOT/scripts/node"
mkdir -p "$OUT/default" "$OUT/small"
python3 "$D/gen_nodecut.py" "$ROOT" "$OUT/default" petersen ico
python3 "$D/gen_nodecount.py" "$ROOT" "$OUT/default" petersen | tee "$OUT/petersen.log"
NC_CHUNK=250 NC_FILE_ROWS=14000 python3 "$D/gen_nodecount.py" "$ROOT" "$OUT/small" ico | tee "$OUT/ico.log"
cnt() { grep -o 'counts: \[.*' "$1" | sed -n "$2p" | tr -d 'counts:[] '; }
python3 "$D/gen_nodecount_graph.py" "$OUT/default" petersen "$(cnt "$OUT/petersen.log" 1)" "$(cnt "$OUT/petersen.log" 2)"
mkdir -p "$OUT/small/ReliabilityCount/Icosidodecahedron"
python3 "$D/gen_nodecount_graph.py" "$OUT/small" ico "$(cnt "$OUT/ico.log" 1)" "$(cnt "$OUT/ico.log" 2)"
cp -R "$OUT/small/ReliabilityCount/." "$OUT/default/ReliabilityCount/"
status=0
for f in $(cd "$OUT/default" && find ReliabilityCount -name '*.lean'); do
  if cmp -s "$OUT/default/$f" "$ROOT/$f"; then echo "same      $f"; else echo "DIFFERENT $f"; status=1; fi
done
exit $status
