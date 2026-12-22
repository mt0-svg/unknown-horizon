/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Defs

@[expose] public section

/-!
# The price as an infimum

`le_price` turns a lower bound on every achieved constant into a bound on `price X`;
`price_characterization` assembles the characterization of inner product spaces from its three parts.
-/

open Real

namespace UnknownHorizon

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Achieves.mono {C C' : ℝ} (hC : Achieves X C) (h : C ≤ C') : Achieves X C' := by
  obtain ⟨x, hx, r, hr, hR⟩ := hC
  refine ⟨x, hx, r, hr, fun g hg T => (hR g hg T).trans ?_⟩
  have := mul_le_mul_of_nonneg_right h (sqrt_nonneg (T : ℝ))
  linarith

theorem le_price {b : ℝ} (h : ∀ C : ℝ, Achieves X C → b ≤ C) : (b : EReal) ≤ price X :=
  le_iInf₂ fun C hC => EReal.coe_le_coe_iff.2 (h C hC)

theorem price_le {C : ℝ} (hC : Achieves X C) : price X ≤ (C : EReal) :=
  iInf₂_le C hC

/-- The characterization, stated on the price, from its three parts. -/
theorem price_characterization {γ : ℝ} {P : Prop} (h1 : ∀ C : ℝ, Achieves X C → γ ≤ C)
    (h2 : P → Achieves X γ) (h3 : ¬ P → ∃ ε : ℝ, 0 < ε ∧ ¬ Achieves X (γ + ε)) :
    (γ : EReal) ≤ price X ∧ (price X = (γ : EReal) ↔ P) := by
  refine ⟨le_price h1, fun h => ?_, fun h => le_antisymm (price_le (h2 h)) (le_price h1)⟩
  by_contra hP
  obtain ⟨ε, hε, hA⟩ := h3 hP
  have h4 : ((γ + ε : ℝ) : EReal) ≤ price X := le_price fun C hC =>
    le_of_not_gt fun hlt => hA (hC.mono hlt.le)
  rw [h, EReal.coe_le_coe_iff] at h4
  linarith

end UnknownHorizon
