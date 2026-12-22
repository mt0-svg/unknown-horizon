#!/bin/bash
# Writes, or checks, the definitions of the Comparator challenges: for R = UnknownHorizon and R = HorizonPrices,
# R/Challenge/X.lean is R/X.lean, for every X = Defs*, its imports of R pointing to the copies. The copies import
# Mathlib and one another, and those of HorizonPrices also the definitions UnknownHorizon/Defs*.lean; the modules
# R/Challenge*.lean state the theorems over them.
# Usage, from any directory: code/formal-proof/challenge.sh [--write]
#   prints `CHALLENGE OK` (exit 0), or the differences and `CHALLENGE DIFFERS` (exit 1); --write writes the copies.
set -eu
cd "$(dirname "$0")/../.."
copy() { sed "s/^public import $1\.Defs/public import $1.Challenge.Defs/" "$2"; }
ok=1
for r in UnknownHorizon HorizonPrices; do
  for f in "$r"/Defs*.lean; do
    c=$r/Challenge/${f##*/}
    if [ "${1:-}" = --write ]; then mkdir -p "$r/Challenge"; copy "$r" "$f" > "$c"; echo "wrote $c"
    else diff <(copy "$r" "$f") "$c" || ok=0; fi
  done
  allowed="Mathlib|$r\.Challenge\."
  [ "$r" = UnknownHorizon ] || allowed="$allowed|UnknownHorizon\.Defs"
  for c in "$r"/Challenge/*.lean "$r"/Challenge*.lean; do
    if grep -E '^public import' "$c" | grep -vE "^public import ($allowed)"; then echo "$c imports another module"; ok=0; fi
  done
done
if [ $ok = 1 ]; then echo "CHALLENGE OK"; else echo "CHALLENGE DIFFERS"; exit 1; fi
