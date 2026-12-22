<h1 align="center">The price of an unknown horizon</h1>

<p align="center">
  <a href="https://github.com/mt0-svg/unknown-horizon/releases/latest/download/unknown-horizon.pdf"><img alt="Paper" src="https://img.shields.io/badge/Paper-PDF-b31b1b"></a>
  <a href="https://doi.org/10.5281/zenodo.25512915"><img alt="DOI" src="https://zenodo.org/badge/DOI/10.5281/zenodo.25512915.svg"></a>
  <a href="https://mt0-svg.github.io/unknown-horizon/run.html"><img alt="Lean Proved" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Funknown-horizon%2Fbadges%2Flean.json"></a>
  <a href="https://mt0-svg.github.io/unknown-horizon/run.html"><img alt="Lean Comparator" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Funknown-horizon%2Fbadges%2Fcomparator.json"></a>
  <a href="https://mt0-svg.github.io/unknown-horizon/run.html"><img alt="Computation Certificates" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Funknown-horizon%2Fbadges%2Fcertificates.json"></a>
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-Apache%202.0-blue"></a>
</p>

<p align="center"><i>This is AI-generated research: the results, proofs and code were found and written by AI.<br>Credit goes to all the humans whose work it builds on.</i></p>

## The result

In online linear optimization on a convex set, with losses of range at most $`2`$, the price of an unknown horizon is the least $`C`$ for which some learner has regret at most $`C\sqrt T+o(\sqrt T)`$ at every time $`T`$. It is the best constant of a martingale inequality, reached by one learner. For bounded convex sets of $`\mathbb R^d`$ with at least two points, it is least exactly when the closure is an ellipsoid, where it is $`\gamma=1.3069\ldots`$, twice the price that Harvey, Liaw, Perkins and Randhawa found for two experts. For the unit ball of $`\ell_p`$ it is the root of an explicit equation if $`1<p\le2`$, and infinite otherwise. With costs in $`[0,1]`$, the price is $`\frac{2\gamma}3`$ for three experts and, by finite certificates, between $`0.99`$ and $`1`$ for four. Polynomial potentials give bounds arbitrarily close to the price of $`k`$ experts. The proofs are formalized in Lean 4.

```lean
-- K is a set in E, the losses form G, and `B g x` is what the point x pays for the loss g
theorem UnknownHorizon.bodyPrice_eq_martingaleConst_sup (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) :
    bodyPrice B K = martingaleConst (supOn B K) (halfRange B K)

theorem UnknownHorizon.K1_ellipsoid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {K : Set X} (hc : Convex ℝ K) (hb : Bornology.IsBounded K) (hn : K.Nontrivial) :
    bodyPrice (topDualPairing ℝ X) K = (gamma : EReal) ↔ IsEllipsoid (closure K)

theorem UnknownHorizon.N1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    (gamma : EReal) ≤ price X ∧ (price X = (gamma : EReal) ↔ Parallelogram X)

theorem HorizonPrices.price_ell {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) :
    price (Ell p) = (omega (1 / (p.toReal - 1)) : EReal)

theorem HorizonPrices.price_ell_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ 2 < p) : price (Ell p) = ⊤

theorem UnknownHorizon.expertPrice_three : expertPrice 3 = ((2 * gamma / 3 : ℝ) : EReal)

theorem HorizonPrices.expertPrice_eq_iff {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k = ((gamma * (k - 1) / k : ℝ) : EReal) ↔ k ≤ 3

theorem HorizonPrices.expertPrice_four_gt : ((99 / 100 : ℝ) : EReal) < expertPrice 4

theorem HorizonPrices.expertPrice_four_lt_one : expertPrice 4 < 1

theorem HorizonPrices.expertPrice_eq_iInf_polyPotential {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k = ⨅ (p : MvPolynomial (Fin k) ℚ) (R : ℚ) (P : ℚ) (_ : PolyPotential p R P), ((P : ℝ) : EReal)
```

`gamma` is the constant $`\gamma`$. `bodyPrice` is the price of a convex set, `price` that of the unit ball of a normed space and `expertPrice` that of $`k`$ experts. `martingaleConst` is the best constant of the martingale inequality, `Parallelogram` the parallelogram identity, `Ell p` the space $`\ell_p`$ and `omega D` the root of its equation, with $`D=1/(p-1)`$. `PolyPotential p R P` says that the polynomial `p` satisfies, on the vectors with gaps at most `R`, the inequalities that give a learner with the bound `P`. The definitions are in the six files `UnknownHorizon/Defs*.lean` and `HorizonPrices/Defs*.lean`.

## What is checked

**Lean 4.** Every theorem of the paper is proved, with no hypothesis beyond those of its statement, no `sorry` and no axiom other than `propext`, `Classical.choice` and `Quot.sound`. [`STATEMENTS.md`](STATEMENTS.md) gives the Lean declarations of each numbered statement, and lists the fifteen lemmas whose declarations state less than the text, with what the text adds. The badge Lean Proved counts the hypotheses of six theorems whose statement sets no condition, and the axioms of the 95 theorems below.

Eight Comparator configurations cover 95 theorems. Each compares the proofs with a module that states the theorems over the definitions alone, and nanoda, a kernel written separately, replays every declaration they depend on:

| Configuration | Statements | Theorems |
| --- | --- | --- |
| `config.json` | the constant, the explicit learner, normed spaces (`UnknownHorizon/Challenge.lean`) | 21 |
| `config-general.json` | convex bodies, the martingale theorem, experts (`UnknownHorizon/ChallengeGeneral.lean`) | 31 |
| `config-prices.json` | the prices of experts and of a triangle, the comparison with an ellipsoid (`UnknownHorizon/ChallengePrices.lean`) | 5 |
| `config-sup.json` | the plane with the sup norm (`UnknownHorizon/ChallengeSup.lean`) | 12 |
| `config-lp.json` | the spaces $`\ell_p`$ (`HorizonPrices/Challenge.lean`) | 14 |
| `config-experts.json` | lower bounds for four experts and more (`HorizonPrices/ChallengeExperts.lean`) | 5 |
| `config-upper.json` | upper bounds for the experts (`HorizonPrices/ChallengeUpper.lean`) | 5 |
| `config-poly.json` | the bounds that polynomials give (`HorizonPrices/ChallengePoly.lean`) | 2 |

**Certificates.** The bounds for four and five experts rest on data found by programs: two flows (Section 13 of the paper) and one polynomial with ten trees (Section 14). The data are written in Lean files, and the kernel evaluates their checks, so the proofs do not trust the programs. `code/` holds the programs and the data. In CI, `code/certificates.sh` writes the Lean files of the data again and compares them with those of the package.

## Layout

| Path | Content |
| --- | --- |
| `UnknownHorizon/Defs*.lean`, `HorizonPrices/Defs*.lean` | the definitions |
| `UnknownHorizon/General/` | the martingale theorem, convex bodies, comparison with an ellipsoid, experts (Sections 2, 4, 5 and 9) |
| `UnknownHorizon/Gamma.lean`, `Kummer.lean`, `OneVar.lean` | the constant and the functions of one variable (Section 3) |
| `UnknownHorizon/Upper/` | one round and the sum over the rounds, inner product spaces, smooth norms (Section 5) |
| `UnknownHorizon/Lower/`, `Duality.lean`, `Price.lean`, `Main.lean` | the lower bound for normed spaces and the characterization of inner product spaces |
| `UnknownHorizon/Prices.lean`, `Triangle.lean` | the prices as numbers |
| `UnknownHorizon/Sup/` | the plane with the sup norm (Section 10) |
| `HorizonPrices/Lp/` | the spaces $`\ell_p`$ (Sections 6 to 8) |
| `HorizonPrices/Experts/` | the lower bound for four experts and more (Section 11), and the flows for four and five experts in `Flow/` (Section 13) |
| `HorizonPrices/Upper/` | the learner of a potential, the upper bound for three experts and more, the theorem on polynomials in `Poly/` (Section 12), and the polynomial for four experts in `Four/` (Section 14) |
| `Challenge*.lean`, `Challenge/`, `Solution.lean` and `All.lean` of each root, `config*.json` | the statements with `sorry`, the modules that prove them, and the Comparator configurations |
| `paper/` | the TeX source and the script that writes `STATEMENTS.md` |
| `code/flows/`, `code/polynomial/` | the programs that wrote the certificates, and their data ([`code/README.md`](code/README.md)) |
| `code/formal-proof/` | the build script of CI, the axiom check and the facts of the badges |

## Check and reuse

Fast check, with the build of the release:

```sh
lake exe cache get          # Mathlib, from its cache
lake build :release         # this package, from the release archive
lake build --no-build       # nothing left to build
rm -rf .lake/build/{lib/lean,ir}/{UnknownHorizon,HorizonPrices}/Challenge*
# then Comparator, as the job comparator of .github/workflows/ci.yml runs it
```

Full check, from source, then Comparator:

```sh
lake exe cache get
lake build
lake env lean code/formal-proof/main_axioms.lean
```

The data of the certificates (Rust):

```sh
code/certificates.sh
```

As a dependency (Lean and Mathlib `v4.34.1`):

```toml
[[require]]
name = "unknown-horizon"
git = "https://github.com/mt0-svg/unknown-horizon"
rev = "v2.0.0"
```

then `lake update unknown-horizon`, `lake exe cache get` and `lake build`, which downloads the build archive of the release.

## Built on

- [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the formalization.
- [Comparator](https://github.com/leanprover/comparator), [landrun](https://github.com/Zouuup/landrun) and [nanoda](https://github.com/ammkrn/nanoda_lib): the check of the statements and the replay of the proofs in CI.
- [Clarabel](https://github.com/oxfordcontrol/Clarabel.rs) and [num-bigint](https://github.com/rust-num/num-bigint): the linear programs and the integer arithmetic of the programs of `code/`.

## Citation

```bibtex
@misc{unknown-horizon,
  title     = {The price of an unknown horizon},
  author    = {{mt0-svg}},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25512915},
  url       = {https://doi.org/10.5281/zenodo.25512915}
}
```

## Contact

Questions and corrections: [open an issue](https://github.com/mt0-svg/unknown-horizon/issues/new/choose).

## License

Apache 2.0 (`LICENSE`, `NOTICE`); the class files in `paper/` keep the LaTeX Project Public License.
