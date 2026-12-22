<h1 align="center">The price of an unknown horizon on a convex body</h1>

<p align="center">
  <a href="https://github.com/mt0-svg/unknown-horizon/releases/latest/download/unknown-horizon.pdf"><img alt="Paper" src="https://img.shields.io/badge/Paper-PDF-b31b1b"></a>
  <a href="https://doi.org/10.5281/zenodo.25512915"><img alt="DOI" src="https://zenodo.org/badge/DOI/10.5281/zenodo.25512915.svg"></a>
  <a href="https://mt0-svg.github.io/unknown-horizon/run.html"><img alt="Lean Proved" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Funknown-horizon%2Fbadges%2Flean.json"></a>
  <a href="https://mt0-svg.github.io/unknown-horizon/run.html"><img alt="Lean Comparator" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Funknown-horizon%2Fbadges%2Fcomparator.json"></a>
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-Apache%202.0-blue"></a>
</p>

<p align="center"><i>This is AI-generated research: the results, proofs and code were found and written by AI.<br>Credit goes to all the humans whose work it builds on.</i></p>

## The result

In online linear optimization on a convex set, with losses of range at most $`2`$, the price of an unknown horizon is the least $`C`$ for which some learner has regret at most $`C\sqrt T+o(\sqrt T)`$ at every time $`T`$. We prove that it is the best constant of a martingale inequality, reached by one learner. For a bounded convex set of $`\mathbb R^d`$ with at least two points, it is at least $`\gamma=1.3069\ldots`$, the constant that Harvey, Liaw, Perkins and Randhawa found for two experts, and it is $`\gamma`$ exactly when the closure of the set is an ellipsoid. The unit ball of a nonzero normed space has price $`\gamma`$ exactly when the norm comes from an inner product. Three experts with costs in $`[0,1]`$ have price $`\frac{2\gamma}3`$. On the Euclidean ball one explicit learner has regret at most $`\gamma\sqrt{V_T}`$ plus a logarithm, with $`V_T`$ the sum of the squared norms of the losses. The proofs are formalized in Lean 4.

```lean
-- K is a set in E, the losses form G, and `B g x` is what the point x pays for the loss g
theorem UnknownHorizon.bodyPrice_eq_martingaleConst (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) :
    bodyPrice B K = martingaleConst (fun S => -infOn B K S) (halfRange B K)

theorem UnknownHorizon.K1_ellipsoid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {K : Set X} (hc : Convex ℝ K) (hb : Bornology.IsBounded K) (hn : K.Nontrivial) :
    bodyPrice (topDualPairing ℝ X) K = (gamma : EReal) ↔ IsEllipsoid (closure K)

theorem UnknownHorizon.N1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    (gamma : EReal) ≤ price X ∧ (price X = (gamma : EReal) ↔ Parallelogram X)

theorem UnknownHorizon.expertPrice_three : expertPrice 3 = ((2 * gamma / 3 : ℝ) : EReal)

theorem UnknownHorizon.U1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (ballLearner H).InBall ∧
      ∀ g : ℕ → H, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regretInner (ballLearner H) g T
          ≤ gamma * √(1 + energy g T) + 2 * gamma ^ 2 / 3 * log (1 + energy g T) - c
```

`gamma` is the constant $`\gamma`$. `bodyPrice` is the price of a convex set, `price` that of the unit ball of a normed space and `expertPrice` that of $`k`$ experts. `martingaleConst` is the best constant of the martingale inequality, `Parallelogram` the parallelogram identity, `ballLearner` the explicit learner and `energy` the sum $`V_T`$. The definitions are in the four files `UnknownHorizon/Defs*.lean`.

## What is checked

**Lean 4.** Every numbered statement of the paper is proved, with no hypothesis beyond those of the statement, no `sorry` and no axiom other than `propext`, `Classical.choice` and `Quot.sound`. [`STATEMENTS.md`](STATEMENTS.md) gives the Lean declarations of each statement. Four Comparator configurations cover 65 theorems. Each compares the proofs with a module that states the theorems over a copy of the definitions and imports only Mathlib, and nanoda, a kernel written separately, replays every declaration they depend on:

| Configuration | Statements | Theorems |
| --- | --- | --- |
| `config.json` | the constant, the explicit learner, normed spaces (`Challenge.lean`) | 20 |
| `config-general.json` | convex bodies, the martingale theorem, experts (`ChallengeGeneral.lean`) | 28 |
| `config-prices.json` | the prices of experts and of a triangle, the comparison with an ellipsoid (`ChallengePrices.lean`) | 5 |
| `config-sup.json` | the plane with the sup norm (`ChallengeSup.lean`) | 12 |

The proof uses no computation outside Lean.

## Layout

| Path | Content |
| --- | --- |
| `UnknownHorizon/Defs.lean`, `DefsSup.lean`, `DefsGeneral.lean`, `DefsPrices.lean` | the definitions |
| `UnknownHorizon/General/` | the martingale theorem, convex bodies, comparison with an ellipsoid, experts (Sections 2, 4, 5 and 6) |
| `UnknownHorizon/Gamma.lean`, `Kummer.lean`, `OneVar.lean` | the constant and the functions of one variable (Section 3) |
| `UnknownHorizon/Upper/` | one round and the sum over the rounds, inner product spaces, smooth norms (Section 5) |
| `UnknownHorizon/Lower/`, `Duality.lean`, `Price.lean`, `Main.lean` | the lower bound for normed spaces and the characterization of inner product spaces |
| `UnknownHorizon/Sup/` | the plane with the sup norm (Section 7) |
| `UnknownHorizon/Prices.lean`, `Triangle.lean`, `All.lean` | the prices as numbers, and the module that imports every proof |
| `UnknownHorizon/Challenge*.lean`, `UnknownHorizon/Challenge/`, `UnknownHorizon/Solution.lean`, `config*.json` | the statements with `sorry`, the module that proves them, and the Comparator configurations |
| `paper/` | the TeX source and the script that writes `STATEMENTS.md` |
| `code/formal-proof/` | the build script of CI, the axiom check and the facts of the badges |

## Check and reuse

Fast check, with the build of the release:

```sh
lake exe cache get          # Mathlib, from its cache
lake build :release         # this package, from the release archive
lake build --no-build       # nothing left to build
rm -rf .lake/build/lib/lean/UnknownHorizon/Challenge* .lake/build/ir/UnknownHorizon/Challenge*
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
rev = "v1.0.0"
```

then `lake update unknown-horizon`, `lake exe cache get` and `lake build`, which downloads the build archive of the release.

## Built on

- [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the formalization.
- [Comparator](https://github.com/leanprover/comparator), [landrun](https://github.com/Zouuup/landrun) and [nanoda](https://github.com/ammkrn/nanoda_lib): the check of the statements and the replay of the proofs in CI.

## Citation

```bibtex
@misc{unknown-horizon,
  title     = {The price of an unknown horizon on a convex body},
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
