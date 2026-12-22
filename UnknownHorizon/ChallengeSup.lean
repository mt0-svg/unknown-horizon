/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Challenge.DefsSup
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-!
# The statements: the plane with the sup norm

The theorems of `config-sup.json`, each with a `sorry` proof, over a copy of the definitions in
`UnknownHorizon/Challenge/`. Comparator checks that `UnknownHorizon.Solution` proves them. Nothing imports this
module, and the warnings `declaration uses sorry` are expected.
-/

open Real Filter

namespace UnknownHorizon

/-! ## The constants `λ(a)` -/

/-- For `a > -1`, `λ(a)` is positive, and it is the only positive root of its equation. -/
theorem lam_unique {a : ℝ} (ha : -1 < a) :
    0 < lam a ∧ ∀ y : ℝ, 0 < y → (y * expInt y - exp (y ^ 2 / 2) = a ↔ y = lam a) := sorry

/-- `λ(0) = γ`. -/
theorem lam_zero : lam 0 = gamma := sorry

/-- The first decimals of `λ(1)`. -/
theorem lam_one_bounds : 1.72368 < lam 1 ∧ lam 1 < 1.72370 := sorry

/-! ## The price of the plane with the sup norm -/

/-- The price of the plane with the sup norm is `λ(1)`. -/
theorem price_sup_plane : price (Fin 2 → ℝ) = (lam 1 : EReal) := sorry

/-- The price of the plane with the norm `|x₁| + |x₂|` is `λ(1)`. -/
theorem price_l1_plane : price (L1Space 2) = (lam 1 : EReal) := sorry

/-- The two planes are isometric. -/
theorem isometry_sup_l1 : Nonempty ((Fin 2 → ℝ) ≃ₗᵢ[ℝ] L1Space 2) := sorry

/-- The price is at least `λ(1)` as soon as the dual
contains the plane, spanned by `f₁` and `f₂` with `‖a f₁ + b f₂‖ = |a| + |b|`. -/
theorem lam_one_le_price (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f₁ f₂ : StrongDual ℝ X) (hf : ∀ a b : ℝ, ‖a • f₁ + b • f₂‖ = |a| + |b|) :
    (lam 1 : EReal) ≤ price X := sorry

/-! ## The upper bound for `n` coordinates -/

/-- A learner of `ℓ¹` in dimension `n ≥ 1`, adaptive to `V_T = ∑ ‖g_t‖²`, where the dual
norm `‖g_t‖` is the largest coordinate. -/
theorem l1_upper (n : ℕ) [NeZero n] :
    ∃ x : Learner (StrongDual ℝ (L1Space n)) (L1Space n), x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ (L1Space n), (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regret x g T ≤ lam (n - 1) * √(1 + energy g T) + logConst n * log (1 + energy g T)
          - n / expInt (lam (n - 1)) := sorry

/-- The same upper bound, for the price. -/
theorem price_l1_le (n : ℕ) [NeZero n] : price (L1Space n) ≤ (lam (n - 1) : EReal) := sorry

/-! ## One infinite sequence, and the experts -/

/-- The lower bound for one learner and one infinite sequence, when the dual contains the plane spanned
by `f₁` and `f₂` with `‖a f₁ + b f₂‖ = |a| + |b|`: the losses are `± f₁` and `± f₂`. -/
theorem lam_one_le_limsup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f₁ f₂ : StrongDual ℝ X) (hf : ∀ a b : ℝ, ‖a • f₁ + b • f₂‖ = |a| + |b|)
    (x : Learner (StrongDual ℝ X) X) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, g t = f₁ ∨ g t = -f₁ ∨ g t = f₂ ∨ g t = -f₂) ∧
      (lam 1 : EReal) ≤ limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := sorry

/-- The same for the plane with the sup norm. -/
theorem sup_plane_limsup (x : Learner (StrongDual ℝ (Fin 2 → ℝ)) (Fin 2 → ℝ)) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ (Fin 2 → ℝ), (∀ t, ‖g t‖ = 1) ∧
      (lam 1 : EReal) ≤ limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := sorry

/-- For `k ≥ 4` experts and an unknown horizon, every learner in the simplex has a
sequence of costs in `{0, 1}` with `limsup Reg_T / √T ≥ λ(1) / 2`. -/
theorem experts_lower {k : ℕ} (hk : 4 ≤ k) (p : Learner (Fin k → ℝ) (Fin k → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) :
    ∃ ℓ : ℕ → Fin k → ℝ, (∀ t i, ℓ t i = 0 ∨ ℓ t i = 1) ∧
      ((lam 1 / 2 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := sorry

end UnknownHorizon
