#!/usr/bin/env bash
# Writes STATEMENTS.md, and the list alignment.statements of formalization.yaml, from the \leanmap{declarations}{...}
# next to the \label of each numbered statement of paper/sec-*.tex and the numbers of paper/main.aux (build the
# paper first); the files are those that declare them. A number of the text below is written @label@. Fails if a
# numbered statement has no map or a declaration is missing.
# Usage, from any directory: paper/statement_map.sh
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f paper/main.aux ] || { echo "no paper/main.aux: build the paper first" >&2; exit 1; }
number() { # LABEL
  local n
  n=$(sed -nE "s/^\\\\newlabel\{$1\}\{\{([^}]*)\}.*/\1/p" paper/main.aux)
  [ -n "$n" ] || { echo "no number for $1" >&2; return 1; }
  echo "$n"
}
order=$(sed -n 's/^\\input{\(sec-[^}]*\)}.*/paper\/\1.tex/p' paper/main.tex)
map=$(mktemp); trap 'rm -f "$map"' EXIT
cat $order | grep -oE '\\begin\{(theorem|lemma|proposition|corollary|definition)\}(\[\{.*\}\])?\\label\{[^}]*\}(\\leanmap\{[^}]*\}\{[^}]*\})?' \
  | sed -E 's/\[\{.*\}\](\\label)/\1/' \
  | while IFS= read -r l; do
      kind=$(sed -E 's/^\\begin\{([a-z]+)\}.*/\1/' <<< "$l"); label=$(sed -E 's/^[^}]*\}\\label\{([^}]*)\}.*/\1/' <<< "$l")
      num=$(number "$label")
      decls=$(sed -nE 's/.*\\leanmap\{([^}]*)\}\{([^}]*)\}$/\1/p' <<< "$l"); files=
      [ -n "$decls" ] || { echo "${kind^} $num ($label): no Lean declaration" >&2; exit 1; }
      for d in ${decls//,/ }; do
        r=${d%%.*}; s=${d#*.}; ns=
        case $s in Flow.*|Four.*) ns=${s%%.*}; s=${s#*.} ;; esac  # the two namespaces inside HorizonPrices
        f=$(grep -rlE --include="*.lean" --exclude-dir=Challenge --exclude='Challenge*.lean' "^(noncomputable )?(theorem|def|abbrev|structure|inductive) ${s//./\\.}( |$)" "$r" | { [ -z "$ns" ] && cat || xargs grep -l "^namespace HorizonPrices\.$ns\$"; }) || { echo "${kind^} $num: $d is not declared" >&2; exit 1; }
        [ "$(wc -l <<< "$f")" = 1 ] || { echo "$d is declared in several files" >&2; exit 1; }
        case ", $files," in *", $f,"*) ;; *) files=${files:+$files, }$f ;; esac
      done
      printf '%s\t%s\t%s\n' "${kind^} $num" "$decls" "$files"
    done > "$map"
head='# From the paper to the proof

The Lean declarations behind each numbered statement of the paper, all proved, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. `paper/statement_map.sh` writes this table from the TeX source. The rounds are numbered from 0 in Lean and from 1 in the paper.

The declarations of the theorems, propositions and corollaries state all of them. For Theorem @thm:main@(g), they give the two explicit bounds of Theorem @thm:many@, from which the form with $`O`$ follows, and the limit. Those of sixteen lemmas state less than the text, or state it in another form. The part that the text adds is:

- Lemma @lem:compare@: the general form. `comparison` is the case of the walk `z ± 1` on the integers, `le_of_exit` that of any two successors and a constant `ϑ`. The text uses these two cases only;
- Lemma @lem:value@(e): the bound of `√W′ - √W` by `(W′ - W)/(2√W)`;
- Lemma @lem:round@: the two declarations put together, the first for the point `x`, the second for the inequality;
- Lemma @lem:ray@: the last claim, the case `b = γ`;
- Lemma @lem:mD@(a): the continuity of `m_D″`;
- Lemma @lem:small@: the case of the two functions `N(S ± t g)` (the declaration is for two functions with their properties);
- Lemmas @lem:radial@(c) and @lem:sym@(b): the second of the two inequalities behind the equality, which is the first one for the inverse;
- Lemma @lem:below@: the last claim, the case `y = 0`;
- Lemma @lem:elldual@: the formula of the isometry (the declaration says that there is one);
- Lemma @lem:log@: the signs `ε`, `ε′` (the declaration writes the half sum without them, and it is the same for every choice);
- Lemma @lem:onestep@: the symmetry of the second derivative (the declaration has a bound for each order of its arguments);
- Lemma @lem:contact@(a): the sign of the right side;
- Lemma @lem:excess@(a) and (c): the scores that are not integers in decreasing order, which the two adversaries do not use;
- Lemma @lem:cut@: the equality of the two sets (the declaration has its consequence for the sign of a polynomial);
- Lemma @lem:walks@: that the steps are in `{-1, 1}^k` (the declaration bounds the mean of the square function by `√t`, which is what the proof of Proposition @prop:manyn@ uses).

| Paper | Lean | File |
| --- | --- | --- |'
for l in $(grep -oE '@[a-zA-Z:]+@' <<< "$head" | tr -d @ | sort -u); do n=$(number "$l"); head=${head//@$l@/$n}; done
{
  printf '%s\n' "$head"
  awk -F'\t' '{ gsub(/, /, "`, `", $2); gsub(/, /, "`, `", $3); printf "| %s | `%s` | `%s` |\n", $1, $2, $3 }' "$map"
} > STATEMENTS.md
sed -i '/^  statements:$/,$d' formalization.yaml
{
  echo '  statements:'
  awk -F'\t' 'function q(s,   n, a, i, r) { n = split(s, a, /, */); r = "\"" a[1] "\""; for (i = 2; i <= n; i++) r = r ", \"" a[i] "\""; return n > 1 ? "[" r "]" : r }
    { printf "    - source: \"%s\"\n      lean: %s\n      module: %s\n      status: proved\n", $1, q($2), q($3) }' "$map"
} >> formalization.yaml
echo "$(wc -l < "$map") statements"
