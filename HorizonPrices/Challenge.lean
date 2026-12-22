/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Challenge.Defs

@[expose] public section

/-!
# The statements: the spaces `ℓ_p`

The theorems of `config-lp.json`, each with a `sorry` proof, over a copy in `HorizonPrices/Challenge/` of the
definitions `HorizonPrices/Defs*.lean`, and over the definitions `UnknownHorizon/Defs*.lean`.
Comparator checks that `HorizonPrices.Solution` proves them. Nothing imports this module, and the warnings
`declaration uses sorry` are expected.
-/

open Real Finset Filter MeasureTheory UnknownHorizon
open scoped ENNReal Topology

namespace HorizonPrices

/-! ## `ℓ_p` -/

/-- For `D ≥ 1`, `ω(D)` is beyond `√(D - 1)`, and there it is the only root of its equation. -/
theorem omega_unique {D : ℝ} (hD : 1 ≤ D) :
    √(D - 1) < omega D ∧ ∀ y : ℝ, √(D - 1) < y → (OmegaEq D y ↔ y = omega D) := sorry

/-- `ω(1) = γ`. -/
theorem omega_one : omega 1 = gamma := sorry

/-- The size of `ω(D)`. -/
theorem omega_bounds {D : ℝ} (hD : 1 < D) :
    √D < omega D ∧ omega D < √(D - 1) + log 2 / √(D - 1) := sorry

/-- A learner when the dual norm satisfies the inequality with the exponent `q ≥ 2`. -/
theorem smooth_q_upper {q : ℝ} (hq : 2 ≤ q) :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X],
      (∀ S g : StrongDual ℝ X,
        ((‖S + g‖ ^ q + ‖S - g‖ ^ q) / 2) ^ (2 / q) ≤ ‖S‖ ^ 2 + (q - 1) * ‖g‖ ^ 2) →
      ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
        ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
          regret x g T ≤ omega (q - 1) * √(1 + energy g T)
            + (4 * omega (q - 1) + 28) * (1 + energy g T) ^ (1 / 4 : ℝ) := sorry

/-- The same upper bound for the price, with the hypothesis on the norm of `X` itself. -/
theorem price_le_omega {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ} (h1 : 1 < p) (h2 : p ≤ 2)
    (hC : ∀ x y : X, ‖x‖ ^ 2 + (p - 1) * ‖y‖ ^ 2 ≤ ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ (2 / p)) :
    price X ≤ (omega (1 / (p - 1)) : EReal) := sorry

/-- The lower bound, when the dual contains `ℓ_q^n` isometrically for every `n`. -/
theorem omega_le_price {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (h2 : 2 < q) (hq : q ≠ ⊤)
    (hX : ∀ n : ℕ, Nonempty (PiLp q (fun _ : Fin n => ℝ) →ₗᵢ[ℝ] StrongDual ℝ X)) :
    (omega (q.toReal - 1) : EReal) ≤ price X := sorry

/-- **The price of `ℓ_p`**, for `1 < p ≤ 2`: it is `ω(1 / (p - 1))`. -/
theorem price_ell {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) :
    price (Ell p) = (omega (1 / (p.toReal - 1)) : EReal) := sorry

/-- **The price of `ℓ_p`**, for `p = 1` and `2 < p ≤ ∞`: it is infinite, no constant is achieved. -/
theorem price_ell_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ 2 < p) : price (Ell p) = ⊤ := sorry

/-- The price of `ℓ_p^n` is finite, for `1 ≤ p ≤ ∞`. -/
theorem price_ellFin_lt_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : price (PiLp p fun _ : Fin n => ℝ) < ⊤ := sorry

/-- The price of `ℓ_p^n` does not decrease with `n`, for `1 ≤ p ≤ ∞`. -/
theorem price_ellFin_mono (p : ℝ≥0∞) [Fact (1 ≤ p)] : Monotone fun n : ℕ => price (PiLp p fun _ : Fin n => ℝ) := sorry

/-- The price of `ℓ_p^n` tends to that of `ℓ_p` when `n` grows, for `1 ≤ p ≤ ∞`. The limit is `+∞` for `p = 1` and
`2 < p`. -/
theorem price_ellFin_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tendsto (fun n : ℕ => price (PiLp p fun _ : Fin n => ℝ)) atTop (𝓝 (price (Ell p))) := sorry

/-- `ℓ_p` with a known horizon `T`: a learner. -/
theorem ell_known_upper {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Learner (StrongDual ℝ (Ell p)) (Ell p), x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ (Ell p), (∀ t, ‖g t‖ ≤ 1) →
        regret x g T ≤ √(1 / (p.toReal - 1) * T) + ε := sorry

/-- `ℓ_p` with a known horizon `T`: no learner does better. The constant `A` depends on `p` only. -/
theorem ell_known_lower {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) :
    ∃ A : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ x : Learner (StrongDual ℝ (Ell p)) (Ell p), x.InBall →
      ∃ g : ℕ → StrongDual ℝ (Ell p), (∀ t, ‖g t‖ = 1) ∧
        √(1 / (p.toReal - 1) * T) - A * ((1 + log T) / √T) ≤ regret x g T := sorry

/-- With a known horizon the constant of `ℓ_p` is `1 / √(p - 1)`. -/
theorem knownPrice_ell {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) :
    knownPrice (Ell p) = ((1 / √(p.toReal - 1) : ℝ) : EReal) := sorry

/-- With a known horizon no constant is achieved in `ℓ_p`, for `p = 1` and `2 < p ≤ ∞`. -/
theorem knownPrice_ell_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ 2 < p) : knownPrice (Ell p) = ⊤ := sorry

/-- `ω(D) - γ` for `1 ≤ D ≤ 2`. -/
theorem omega_sub_gamma {D : ℝ} (h1 : 1 ≤ D) (h2 : D ≤ 2) :
    gamma ≤ omega D ∧ omega D - gamma ≤ (D - 1) ^ (3 / 2 : ℝ) := sorry

/-- The price of `ℓ_p` for `3/2 ≤ p ≤ 2`: an upper bound with the exponent `3/2` of the defect. -/
theorem ell_price_le_defect {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 3 / 2 ≤ p) (h2 : p ≤ 2) :
    price (Ell p) ≤ ((gamma + 10 * defect (Ell p) ^ (3 / 2 : ℝ) : ℝ) : EReal) := sorry

/-- The exponent `3/2` of the defect `κ` cannot be lowered: no lower bound `γ + a κ^θ` with `a > 0` and `θ < 3/2` holds for
all normed spaces. It fails for some `ℓ_p` with `1 < p < 2`. -/
theorem defect_exponent_optimal {a θ : ℝ} (ha : 0 < a) (hθ : θ < 3 / 2) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p < 2 ∧
      price (Ell p) < ((gamma + a * defect (Ell p) ^ θ : ℝ) : EReal) := sorry

end HorizonPrices
