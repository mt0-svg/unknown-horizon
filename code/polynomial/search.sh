#!/bin/bash
# The search that found the polynomial of Section 14: degree 16, gaps at most 5/3, bound 99999/100000, unit 2^-46. A linear
# program in floating point gives a polynomial with the largest room at finitely many points; the exact check returns the
# points where it fails, and the program runs again with them, at most 15 times.
# Usage, from any directory: code/polynomial/search.sh OUTFILE      (OUTFILE.points holds the points found)
set -euo pipefail
out=$(realpath -m "$1"); cd "$(dirname "$0")/../.."
cargo build --quiet --release --locked --manifest-path code/Cargo.toml
bin=code/target/release
: > "$out.points"
for i in {1..15}; do
  "$bin/polynomial-search" 4 16 5/3 20 99999/100000 46 "$out" "$out.points"
  if "$bin/polynomial-check" "$out" "$out.points" | tail -1 | grep ACCEPTED; then exit 0; fi
done
echo "not accepted after 15 passes"; exit 1
