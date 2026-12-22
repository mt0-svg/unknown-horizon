/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsPrices
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-!
# The statements: upper bounds for the experts

The theorems of `config-upper.json`, each with a `sorry` proof, over the definitions `UnknownHorizon/Defs*.lean`.
Comparator checks that `HorizonPrices.Solution` proves them. Nothing imports this module, and the warnings
`declaration uses sorry` are expected.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset UnknownHorizon

namespace HorizonPrices

/-- **A potential gives a learner**: a function `f` of class `C²` that does not change when a constant is added to its
argument, with three inequalities on the vectors with gaps at most `R`, gives one learner with regret at most
`P √T + O(log T)` for every `T`. -/
theorem experts_upper_of_potential {k : ℕ} (hk : 1 ≤ k) {f : (Fin k → ℝ) → ℝ} {R P : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 2 f) (hc : ∀ (y : Fin k → ℝ) (c : ℝ), f (fun i => y i + c) = f y)
    (h1 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ A : Finset (Fin k),
      fderiv ℝ (fderiv ℝ f) y (fun i => if i ∈ A then 1 else 0) (fun i => if i ∈ A then 1 else 0) ≤ fderiv ℝ f y y - f y)
    (h2 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i, (∑ j, y j) / k - y i - P ≤ f y)
    (h3 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i j, y i - y j = R → 1 / k < fderiv ℝ f y (Pi.single i 1)) :
    ∃ (K : ℝ) (p : Learner (Fin k → ℝ) (Fin k → ℝ)),
      (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤ P * √T + K * (1 + log (1 + T)) := sorry

/-- Under the same conditions the price of `k` experts is at most `P`. -/
theorem expertPrice_le_of_potential {k : ℕ} (hk : 1 ≤ k) {f : (Fin k → ℝ) → ℝ} {R P : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 2 f) (hc : ∀ (y : Fin k → ℝ) (c : ℝ), f (fun i => y i + c) = f y)
    (h1 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ A : Finset (Fin k),
      fderiv ℝ (fderiv ℝ f) y (fun i => if i ∈ A then 1 else 0) (fun i => if i ∈ A then 1 else 0) ≤ fderiv ℝ f y y - f y)
    (h2 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i, (∑ j, y j) / k - y i - P ≤ f y)
    (h3 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i j, y i - y j = R → 1 / k < fderiv ℝ f y (Pi.single i 1)) :
    expertPrice k ≤ (P : EReal) := sorry

/-- The price of four experts is below `1`. -/
theorem expertPrice_four_lt_one : expertPrice 4 < 1 := sorry

/-- For `k ≥ 3` the general upper bound `β_k / 2` is not the price. -/
theorem expertPrice_lt_beta {k : ℕ} (hk : 3 ≤ k) : expertPrice k < ((expertBeta k / 2 : ℝ) : EReal) := sorry

/-- The general upper bound `β_k / 2` is the price for two experts only. -/
theorem expertPrice_eq_beta_iff {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k = ((expertBeta k / 2 : ℝ) : EReal) ↔ k = 2 := sorry

end HorizonPrices
