#!/usr/bin/env bash
# Writes STATEMENTS.md, and the list alignment.statements of formalization.yaml, from the \leanmap{declarations}{...}
# next to the \label of each numbered statement of paper/sec-*.tex and the numbers of paper/main.aux (build the
# paper first); the files are those that declare them. Fails if a numbered statement has no map or a declaration is missing.
# Usage, from any directory: paper/statement_map.sh
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f paper/main.aux ] || { echo "no paper/main.aux: build the paper first" >&2; exit 1; }
order=$(sed -n 's/^\\input{\(sec-[^}]*\)}.*/paper\/\1.tex/p' paper/main.tex)
map=$(mktemp); trap 'rm -f "$map"' EXIT
cat $order | grep -oE '\\begin\{(theorem|lemma|proposition|corollary|definition)\}\\label\{[^}]*\}(\\leanmap\{[^}]*\}\{[^}]*\})?' \
  | while IFS= read -r l; do
      kind=$(sed -E 's/^\\begin\{([a-z]+)\}.*/\1/' <<< "$l"); label=$(sed -E 's/^[^}]*\}\\label\{([^}]*)\}.*/\1/' <<< "$l")
      num=$(sed -nE "s/^\\\\newlabel\{$label\}\{\{([^}]*)\}.*/\1/p" paper/main.aux)
      decls=$(sed -nE 's/.*\\leanmap\{([^}]*)\}\{([^}]*)\}$/\1/p' <<< "$l"); files=
      [ -n "$num" ] || { echo "no number for $label" >&2; exit 1; }
      [ -n "$decls" ] || { echo "${kind^} $num ($label): no Lean declaration" >&2; exit 1; }
      for d in ${decls//,/ }; do
        s=${d#UnknownHorizon.}
        f=$(grep -rlE --include="*.lean" --exclude-dir=Challenge --exclude='Challenge*.lean' "^(noncomputable )?(theorem|def|abbrev|structure|inductive) ${s//./\\.}( |$)" UnknownHorizon) || { echo "${kind^} $num: $d is not declared" >&2; exit 1; }
        [ "$(wc -l <<< "$f")" = 1 ] || { echo "$d is declared in several files" >&2; exit 1; }
        case ", $files," in *", $f,"*) ;; *) files=${files:+$files, }$f ;; esac
      done
      printf '%s\t%s\t%s\n' "${kind^} $num" "$decls" "$files"
    done > "$map"
{
  printf '# From the paper to the proof\n\nThe Lean declarations behind each numbered statement of the paper, all proved, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. `paper/statement_map.sh` writes this table from the TeX source. The rounds are numbered from 0 in Lean and from 1 in the paper.\n\n| Paper | Lean | File |\n| --- | --- | --- |\n'
  awk -F'\t' '{ gsub(/, /, "`, `", $2); gsub(/, /, "`, `", $3); printf "| %s | `%s` | `%s` |\n", $1, $2, $3 }' "$map"
} > STATEMENTS.md
sed -i '/^  statements:$/,$d' formalization.yaml
{
  echo '  statements:'
  awk -F'\t' 'function q(s,   n, a, i, r) { n = split(s, a, /, */); r = "\"" a[1] "\""; for (i = 2; i <= n; i++) r = r ", \"" a[i] "\""; return n > 1 ? "[" r "]" : r }
    { printf "    - source: \"%s\"\n      lean: %s\n      module: %s\n      status: proved\n", $1, q($2), q($3) }' "$map"
} >> formalization.yaml
echo "$(wc -l < "$map") statements"
