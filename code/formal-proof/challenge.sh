#!/bin/bash
# Writes, or checks, the definitions of the Comparator challenges: UnknownHorizon/Challenge/X.lean is
# UnknownHorizon/X.lean, for X = Defs, DefsSup, DefsGeneral, DefsPrices, its imports of the package pointing to the
# copies. The copies import Mathlib and one another only; the modules UnknownHorizon/Challenge*.lean state the
# theorems over them.
# Usage, from any directory: code/formal-proof/challenge.sh [--write]
#   prints `CHALLENGE OK` (exit 0), or the differences and `CHALLENGE DIFFERS` (exit 1); --write writes the copies.
set -eu
cd "$(dirname "$0")/../.."
copy() { sed 's/^public import UnknownHorizon\.Defs/public import UnknownHorizon.Challenge.Defs/' "$1"; }
ok=1
for f in UnknownHorizon/Defs*.lean; do
  c=UnknownHorizon/Challenge/${f##*/}
  if [ "${1:-}" = --write ]; then mkdir -p UnknownHorizon/Challenge; copy "$f" > "$c"; echo "wrote $c"
  else diff <(copy "$f") "$c" || ok=0; fi
done
for c in UnknownHorizon/Challenge/*.lean UnknownHorizon/Challenge*.lean; do
  if grep -E '^public import' "$c" | grep -vE '^public import (Mathlib|UnknownHorizon\.Challenge\.)'; then echo "$c imports another module"; ok=0; fi
done
if [ $ok = 1 ]; then echo "CHALLENGE OK"; else echo "CHALLENGE DIFFERS"; exit 1; fi
