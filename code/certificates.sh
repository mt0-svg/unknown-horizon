#!/bin/bash
# Writes the data of the certificates again and compares them with the files of the Lean package: the two flows
# (HorizonPrices/Experts/Flow/Cert4.lean, Cert5.lean) from code/flows/, the ten trees and the polynomial
# (HorizonPrices/Upper/Four/Cert.lean, Step*.lean, Low.lean, Edge.lean) from code/polynomial/. The Lean kernel checks
# these files; the proof does not rest on this script.
# Usage, from any directory: code/certificates.sh [--write]
#   prints one line per file, `same` or `DIFFERS` (exit 1 if any differs); --write copies the new files into the package.
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --quiet --release --locked --manifest-path code/Cargo.toml
bin=code/target/release
new=$(mktemp -d); trap 'rm -rf "$new"' EXIT
ok=1
same() { # NEW FILE
  if [ "$write" = 1 ]; then cp "$1" "$2"; fi
  if cmp -s "$1" "$2"; then echo "same $2"; else echo "DIFFERS $2"; ok=0; fi
}
write=0; [ "${1:-}" != --write ] || write=1
for k in 4 5; do
  "$bin/flow-lean" "code/flows/flow$k.txt" "cert$k" > "$new/Cert$k.lean" 2> /dev/null
  same "$new/Cert$k.lean" "HorizonPrices/Experts/Flow/Cert$k.lean"
done
"$bin/polynomial-trees" code/polynomial/four.txt "$new/four.tree" > /dev/null
same "$new/four.tree" code/polynomial/four.tree
mkdir "$new/four"
"$bin/polynomial-lean" code/polynomial/four.txt code/polynomial/four.tree "$new/four"
for f in "$new"/four/*.lean; do same "$f" "HorizonPrices/Upper/Four/${f##*/}"; done
[ $ok = 1 ]
