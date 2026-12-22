<h1 align="center">The price of an unknown horizon</h1>

<p align="center">
  <a href="https://github.com/mt0-svg/unknown-horizon/releases/latest/download/unknown-horizon.pdf"><img alt="Paper" src="https://img.shields.io/badge/Paper-PDF-b31b1b"></a>
  <a href="https://doi.org/10.5281/zenodo.25512915"><img alt="DOI" src="https://zenodo.org/badge/DOI/10.5281/zenodo.25512915.svg"></a>
  <a href="https://mt0-svg.github.io/unknown-horizon/run.html"><img alt="Lean Proved" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Funknown-horizon%2Fbadges%2Flean.json"></a>
  <a href="https://mt0-svg.github.io/unknown-horizon/run.html"><img alt="Lean Comparator" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Funknown-horizon%2Fbadges%2Fcomparator.json"></a>
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-Apache%202.0-blue"></a>
</p>

<p align="center"><i>This is AI-generated research: the results, proofs and code were found and written by AI.<br>Credit goes to all the humans whose work it builds on.</i></p>

## The result

Not knowing when the game stops costs a learner a larger constant in front of $`\sqrt T`$. In online linear optimization on a convex set, with losses of range at most $`2`$, the price of an unknown horizon is the least constant that one learner can have in front of $`\sqrt T`$ at every time $`T`$, up to $`o(\sqrt T)`$. On Euclidean balls it is $`1.3069\ldots`$, twice that of Harvey et al. for two experts. No compact convex set of $`\mathbb R^d`$ with at least two points has a lower price, and only ellipsoids have this one. On the unit ball of the sequence space $`\ell_p`$ it is the root of an explicit equation if $`1<p\le2`$, and infinite otherwise. With costs in $`[0,1]`$, half the range, it is $`0.8712\ldots`$ for three experts and between $`0.99`$ and $`1`$ for four. On every convex set, adversaries who draw the sign of each loss with a fair coin are enough to force the price. All theorems are proved in Lean 4.

The constant in front of $`\sqrt T`$, when the learner knows $`T`$ and when it does not:

| | $`T`$ unknown | $`T`$ known | ratio |
| :-- | :-: | :-: | :-: |
| Euclidean ball | $`\gamma\approx1.307`$ | 1 | $`\gamma\approx1.307`$ |
| $`\ell_{1.5}`$ ball | $`\approx1.578`$ | $`\sqrt2\approx1.414`$ | $`\approx1.116`$ |
| $`\ell_{1.1}`$ ball | $`\approx3.225`$ | $`\sqrt{10}\approx3.162`$ | $`\approx1.020`$ |
| 2 experts | $`\gamma/2\approx0.653`$ | $`1/\sqrt{2\pi}\approx0.399`$ | $`\gamma\sqrt{\pi/2}\approx1.638`$ |
| 3 experts | $`2\gamma/3\approx0.871`$ | $`2\sqrt{2/\pi}/3\approx0.532`$ | $`\gamma\sqrt{\pi/2}\approx1.638`$ |
| 4 experts | 0.99 to 1 | $`\sqrt{\pi/8}\approx0.627`$ | 1.57 to 1.60 |
| $`k`$ experts, $`k\to\infty`$ | $`\sim\sqrt{\frac12\log k}`$ | $`\sim\sqrt{\frac12\log k}`$ | 1 |

Here $`\gamma`$ is the positive root of $`\gamma\int_0^\gamma e^{u^2/2}\,du=e^{\gamma^2/2}`$, and $`\approx`$ marks a value rounded to three decimals. The Euclidean ball has dimension at least 3 and the $`\ell_p`$ balls infinite dimension, with losses of range at most 2. The costs of the experts are in $`[0,1]`$. The value for two experts is due to Harvey, Liaw, Perkins and Randhawa, the limit for many experts to Cai et al., and the values for a known $`T`$ to earlier work that the paper cites.

The main theorems in Lean:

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

theorem HorizonPrices.expertPrice_four_gt : ((99 / 100 : ℝ) : EReal) < expertPrice 4

theorem HorizonPrices.expertPrice_four_lt_one : expertPrice 4 < 1

theorem HorizonPrices.expertPrice_tendsto :
    Tendsto (fun k : ℕ => expertPrice k / ((√(log k / 2) : ℝ) : EReal)) atTop (𝓝 1)
```

`bodyPrice` is the price of a convex set, `price` that of the unit ball of a normed space and `expertPrice` that of $`k`$ experts. `martingaleConst` is the least constant in the martingale inequality, `Parallelogram` the parallelogram identity, `Ell p` the space $`\ell_p`$, `gamma` the number $`\gamma`$ and `omega D` the root that gives the price of $`\ell_p`$ for $`D=1/(p-1)`$. The definitions are in the six files `UnknownHorizon/Defs*.lean` and `HorizonPrices/Defs*.lean`.

## What is checked

Every theorem of the paper is proved in Lean 4, with no hypothesis beyond those of its statement, no `sorry` and no axiom other than `propext`, `Classical.choice` and `Quot.sound`. [`STATEMENTS.md`](STATEMENTS.md) gives the Lean declarations of each numbered statement, and lists the lemmas whose declarations state less than the text, with what the text adds. The badge Lean Proved counts the hypotheses of six theorems whose statement sets no condition, and the axioms of the 103 theorems below.

Eight Comparator configurations cover 103 theorems. Each compares the proofs with a module that states the theorems over the definitions alone, and nanoda, a kernel written separately, replays every declaration they depend on:

| Configuration | Statements | Theorems |
| --- | --- | --- |
| `config.json` | the constant, the explicit learner, normed spaces (`UnknownHorizon/Challenge.lean`) | 21 |
| `config-general.json` | convex sets, the martingale theorem, experts (`UnknownHorizon/ChallengeGeneral.lean`) | 32 |
| `config-prices.json` | the prices of experts and of a triangle, the comparison with an ellipsoid (`UnknownHorizon/ChallengePrices.lean`) | 5 |
| `config-sup.json` | the plane with the sup norm (`UnknownHorizon/ChallengeSup.lean`) | 12 |
| `config-lp.json` | the spaces $`\ell_p`$ and $`\ell_p^n`$ (`HorizonPrices/Challenge.lean`) | 18 |
| `config-experts.json` | lower bounds for four experts and more, many experts (`HorizonPrices/ChallengeExperts.lean`) | 8 |
| `config-upper.json` | upper bounds for the experts (`HorizonPrices/ChallengeUpper.lean`) | 5 |
| `config-poly.json` | the bounds that polynomials give (`HorizonPrices/ChallengePoly.lean`) | 2 |

## Layout

| Path | Content |
| --- | --- |
| `UnknownHorizon/` | the definitions (`Defs*.lean`), the martingale theorem, convex sets and three experts (`General/`), the constant and the explicit learner, normed spaces, the plane with the sup norm (`Sup/`): Sections 2 to 5, 9 and 10 of the paper |
| `HorizonPrices/` | the spaces $`\ell_p`$ (`Lp/`, Sections 6 to 8), four experts and more from below (`Experts/`, Sections 11 and 13), many experts (`Experts/`, Section 15) and from above (`Upper/`, Sections 12 and 14) |
| `Challenge*.lean`, `Challenge/`, `Solution.lean` and `All.lean` of each root, `config*.json` | the statements with `sorry`, the modules that prove them, and the Comparator configurations |
| `paper/` | the TeX source and the script that writes `STATEMENTS.md` |
| `code/` | the programs that found the adversaries and the polynomial for four and five experts, and the numbers of the table ([`code/README.md`](code/README.md)); the build script and the axiom check of CI (`formal-proof/`) |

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

As a dependency (Lean and Mathlib `v4.34.1`):

```toml
[[require]]
name = "unknown-horizon"
git = "https://github.com/mt0-svg/unknown-horizon"
rev = "v2.2.0"
```

then `lake update unknown-horizon`, `lake exe cache get` and `lake build`, which downloads the build archive of the release.

## Built on

- [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the formalization.
- [Comparator](https://github.com/leanprover/comparator), [landrun](https://github.com/Zouuup/landrun) and [nanoda](https://github.com/ammkrn/nanoda_lib): the check of the statements and the replay of the proofs in CI.
- [Clarabel](https://github.com/oxfordcontrol/Clarabel.rs) and [num-bigint](https://github.com/rust-num/num-bigint): the linear programs and the integer arithmetic of the programs of `code/`.
- [PARI/GP](https://pari.math.u-bordeaux.fr): the numbers of the table and of the figure.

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
