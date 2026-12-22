/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsPrices
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# The statements: lower bounds for the experts, and many experts

The theorems of `config-experts.json`, each with a `sorry` proof, over the definitions `UnknownHorizon/Defs*.lean`.
Comparator checks that `HorizonPrices.Solution` proves them. Nothing imports this module, and the warnings
`declaration uses sorry` are expected.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter UnknownHorizon
open scoped Topology

namespace HorizonPrices

/-- The price of `k ≥ 4` experts is above `γ (k - 1) / k`, with the same gain for every `k`. -/
theorem expertPrice_gain {k : ℕ} (hk : 4 ≤ k) :
    ((gamma * (k - 1) / k + 1 / 50000 : ℝ) : EReal) ≤ expertPrice k := sorry

/-- The same gain against every learner, by one infinite sequence of costs in `[0, 1]`. -/
theorem experts_limsup_gain {k : ℕ} (hk : 4 ≤ k) (p : Learner (Fin k → ℝ) (Fin k → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) :
    ∃ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) ∧
      ((gamma * (k - 1) / k + 1 / 50000 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := sorry

/-- The general lower bound `γ (k - 1) / k` is the price for two and three experts only. -/
theorem expertPrice_eq_iff {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k = ((gamma * (k - 1) / k : ℝ) : EReal) ↔ k ≤ 3 := sorry

/-- The price of four experts is above `0.99`. -/
theorem expertPrice_four_gt : ((99 / 100 : ℝ) : EReal) < expertPrice 4 := sorry

/-- The price of five experts is above `1.065`. -/
theorem expertPrice_five_gt : ((1065 / 1000 : ℝ) : EReal) < expertPrice 5 := sorry

/-- Many experts, upper bound. -/
theorem expertPrice_le_sqrt_log {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k ≤ ((√(log (3 * k * (1 + log k)) / 2) : ℝ) : EReal) := sorry

/-- Many experts, lower bound. The left side is negative when `log k < 19`. -/
theorem sqrt_log_le_expertPrice {k : ℕ} (hk : 2 ≤ k) :
    ((√(log k / 2) * (1 - 5 * (1 + log (log k)) / log k) : ℝ) : EReal) ≤ expertPrice k := sorry

/-- The price of `k` experts divided by `√(log k / 2)` tends to `1`. -/
theorem expertPrice_tendsto :
    Tendsto (fun k : ℕ => expertPrice k / ((√(log k / 2) : ℝ) : EReal)) atTop (𝓝 1) := sorry

end HorizonPrices
