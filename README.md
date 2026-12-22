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

Not knowing when the game stops costs a learner a larger constant in front of $`\sqrt T`$. In online linear optimization on a convex set, with losses of range at most $`2`$, the price of an unknown horizon is the least $`C`$ for which some learner has regret at most $`C\sqrt T+o(\sqrt T)`$ at every time $`T`$. On Euclidean balls it is $`\gamma=1.3069\ldots`$, twice that of Harvey et al. for two experts. No compact convex set of $`\mathbb R^d`$ with at least two points has a lower price, and only ellipsoids have this one. On the unit ball of the sequence space $`\ell_p`$ it is the root of an explicit equation if $`1<p\le2`$, and infinite otherwise. With costs in $`[0,1]`$, half the range, it is $`\frac{2\gamma}3`$ for three experts and between $`0.99`$ and $`1`$ for four. It is always the best constant of a martingale inequality. All theorems are proved in Lean 4.

The constant in front of $`\sqrt T`$. With the horizon unknown it is the price; the last column divides it by the constant for a known horizon.

| The learner plays in | horizon unknown | horizon known | what not knowing costs |
| --- | --- | --- | --- |
| ***Linear losses of range at most 2*** | | | |
| Euclidean ball, ellipsoid | $`\gamma=1.3069\ldots`$ | $`1`$, if $`d\ge3`$ | × 1.3069…, if $`d\ge3`$ |
| $`\ell_p`$ ball, infinite dimension, $`1<p\le2`$ | $`\omega(1/(p-1))`$ | $`1/\sqrt{p-1}`$ | between $`1`$ and $`\gamma`$ |
| $`\ell_p`$, $`p=2`$ | 1.3069… | 1 | × 1.3069… |
| $`\ell_p`$, $`p=1.5`$ | 1.5777… | 1.4142… | × 1.1156… |
| $`\ell_p`$, $`p=1.25`$ | 2.1050… | 2 | × 1.0525… |
| $`\ell_p`$, $`p=1.1`$ | 3.2253… | 3.1622… | × 1.0199… |
| $`\ell_p`$, $`p\to1`$ | tends to $`+\infty`$ | tends to $`+\infty`$ | tends to 1 |
| $`\ell_p`$ ball, infinite dimension, $`p=1`$ or $`p>2`$ | $`+\infty`$ | $`+\infty`$ | |
| ***Experts, with costs in [0,1]*** (range at most 1: double these constants to compare them with those above) | | | |
| 2 experts (Harvey et al.) | $`\gamma/2=0.6534\ldots`$ | 0.3989… | × 1.6379… |
| 3 experts | $`2\gamma/3=0.8712\ldots`$ | 0.5319… | × 1.6379… |
| 4 experts | between 0.99 and 1 | 0.6266… | between 1.57 and 1.60 |
| 5 experts | between 1.065 and 1.114 | 0.6921… | between 1.53 and 1.61 |
| $`k\to\infty`$ experts (limit: Cai et al.) | $`\sim\sqrt{(\log k)/2}`$ | $`\sim\sqrt{(\log k)/2}`$ | tends to 1 |

Here $`\gamma`$ is the positive root of the first equation, and $`\omega(D)`$ the root $`y>\sqrt{D-1}`$ of the second, which is the first one for $`D=1`$:

```math
y\int_0^ye^{u^2/2}\,du=e^{y^2/2},\qquad\int_{\sqrt{D-1}}^ye^{u^2/2}\,du=\frac{e^{y^2/2}}y-\frac{\sqrt{D-1}\;e^{(D-1)/2}}D .
```

An interval ($`d=1`$) has twice the constants of two experts. In dimension $`n`$ the price of the unit ball of $`\ell_p`$ is finite (for $`p=1`$ and $`n=2`$, the square, it is $`1.7236\ldots`$) and tends to that of the table as $`n`$ grows. The values with a known horizon are earlier results, quoted with their sources in the paper; the value $`+\infty`$ for $`p=1`$ and $`p>2`$ also has a direct proof there.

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

`bodyPrice` is the price of a convex set, `price` that of the unit ball of a normed space and `expertPrice` that of $`k`$ experts. `martingaleConst` is the best constant of the martingale inequality, `Parallelogram` the parallelogram identity, `Ell p` the space $`\ell_p`$ and `omega D` the number $`\omega(D)`$. The definitions are in the six files `UnknownHorizon/Defs*.lean` and `HorizonPrices/Defs*.lean`.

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
rev = "v2.1.0"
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
