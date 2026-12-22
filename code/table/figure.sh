#!/usr/bin/env bash
# Writes the data of the figure of the introduction, sec-01-data.tex of the paper, from table.out.
# Usage: figure.sh TABLE.OUT > sec-01-data.tex
set -euo pipefail
awk '
  /^# figure, left/ {part = 1; next}
  /^# figure, right/ {part = 2; next}
  /^2 experts|^3 experts/ {k = $1; point[k] = $3; known[k] = $5}
  /^4 experts|^5 experts/ {k = $1; low[k] = $3; high[k] = $5; sub(/,$/, "", high[k]); known[k] = $7}
  part == 1 {left = left sprintf("%s %s %s\n", $1, $2, $3)}
  part == 2 && $1 >= 6 {low[$1] = $2; high[$1] = $3}
  END {
    print "% Data of the figure of the introduction, written from table.out by figure.sh."
    printf "\\pgfplotstableread{\np price known\n%s}\\lpdata\n", left
    printf "\\pgfplotstableread{\nk price\n"; for (k = 2; k <= 3; k++) print k, point[k]
    print "}\\exactdata"
    printf "\\pgfplotstableread{\nk middle half\n"; for (k = 4; k <= 10; k++) printf "%d %.8f %.8f\n", k, (low[k] + high[k]) / 2, (high[k] - low[k]) / 2
    print "}\\intervaldata"
    printf "\\pgfplotstableread{\nk known\n"; for (k = 2; k <= 5; k++) print k, known[k]
    print "}\\knowndata"
  }' "$1"
