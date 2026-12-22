/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Challenge.DefsGeneral
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-!
# The price of `k` experts, as one number

The definitions behind `UnknownHorizon.ChallengePrices`.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter

namespace UnknownHorizon

/-- Some learner in the simplex has `Reg_T ≤ C √T + o(√T)`, uniformly over the sequences of costs in `[0, 1]`. -/
def ExpertAchieves (k : ℕ) (C : ℝ) : Prop :=
  ∃ p : Learner (Fin k → ℝ) (Fin k → ℝ),
    (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
    ∃ r : ℕ → ℝ, r =o[atTop] (fun T : ℕ => √(T : ℝ)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ, expertRegret p ℓ T ≤ C * √T + r T

/-- The price of `k` experts, the infimum of the achieved constants, `⊤` when there is none. -/
noncomputable def expertPrice (k : ℕ) : EReal := ⨅ (C : ℝ) (_ : ExpertAchieves k C), (C : EReal)

end UnknownHorizon
