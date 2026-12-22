/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# Definitions for the spaces `ℓ_p`

The constant `ω(D)`, the space of sequences, and the price with a known horizon.
-/

open Real Finset Filter UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

/-- The equation of `ω(D)`, with `y₀ = √(D - 1)`: `∫_{y₀}^y exp(u²/2) du = exp(y²/2) / y - y₀ exp(y₀²/2) / D`. -/
def OmegaEq (D y : ℝ) : Prop :=
  ∫ u in √(D - 1)..y, exp (u ^ 2 / 2) =
    exp (y ^ 2 / 2) / y - √(D - 1) * exp (√(D - 1) ^ 2 / 2) / D

/-- `ω(D)`, the root of its equation beyond `√(D - 1)`, for `D ≥ 1` (existence and uniqueness: `omega_unique`). -/
noncomputable def omega (D : ℝ) : ℝ := sInf {y : ℝ | √(D - 1) < y ∧ OmegaEq D y}

/-- The space `ℓ_p` of real sequences, `1 ≤ p ≤ ∞`. -/
abbrev Ell (p : ℝ≥0∞) : Type := lp (fun _ : ℕ => ℝ) p

section Known

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The horizon is known: for each `T` some learner in the unit ball, chosen for this `T`, has `R_T ≤ C √T + r(T)`, with
one `r = o(√T)`. -/
def AchievesKnown (C : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] (fun T : ℕ => √(T : ℝ)) ∧
    ∀ T : ℕ, ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → regret x g T ≤ C * √T + r T

/-- The infimum of the constants achieved with a known horizon, `⊤` when there is none. -/
noncomputable def knownPrice : EReal := ⨅ (C : ℝ) (_ : AchievesKnown X C), (C : EReal)

end Known

end HorizonPrices
