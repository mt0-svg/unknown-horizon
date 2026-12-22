/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Challenge.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

/-!
# The statements: the explicit learner and normed spaces

The theorems of `config.json`, each with a `sorry` proof, over a copy of the definitions in
`UnknownHorizon/Challenge/`. Comparator checks that `UnknownHorizon.Solution` proves them. Nothing imports this
module, and the warnings `declaration uses sorry` are expected.
-/

open Real Finset Filter MeasureTheory
open scoped InnerProductSpace

namespace UnknownHorizon

/-! ## The constant -/

/-- `γ` is positive, and it is the only positive root of its equation. -/
theorem gamma_unique :
    0 < gamma ∧ ∀ y : ℝ, 0 < y → (y * expInt y = exp (y ^ 2 / 2) ↔ y = gamma) := sorry

/-- The equation of `γ` is that of the confluent hypergeometric function, for every real `y`. -/
theorem kummerM_eq (y : ℝ) :
    kummerM (-1 / 2) (1 / 2) (y ^ 2 / 2) = exp (y ^ 2 / 2) - y * expInt y := sorry

/-- `γ` is the positive root of `M(-1/2, 1/2, y²/2)`. -/
theorem gamma_kummer :
    0 < gamma ∧ ∀ y : ℝ, 0 < y → (kummerM (-1 / 2) (1 / 2) (y ^ 2 / 2) = 0 ↔ y = gamma) := sorry

/-- The first decimals of `γ`. -/
theorem gamma_bounds : 1.30692 < gamma ∧ gamma < 1.30694 := sorry

/-! ## The explicit learner in an inner product space -/

/-- `slope` is the derivative of `h`. -/
theorem hasDerivAt_h (y : ℝ) : HasDerivAt h (slope y) y := sorry

/-- **The regret of the explicit learner**: it plays in the unit ball and has `R_T ≤ γ √(1 + V_T) + (2 γ² / 3) log (1 + V_T) - c`. -/
theorem U1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (ballLearner H).InBall ∧
      ∀ g : ℕ → H, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regretInner (ballLearner H) g T
          ≤ gamma * √(1 + energy g T) + 2 * gamma ^ 2 / 3 * log (1 + energy g T) - c := sorry

/-- The same bound with `γ √(V_T)`. -/
theorem U1_energy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℕ → H) (hg : ∀ t, ‖g t‖ ≤ 1) (T : ℕ) :
    regretInner (ballLearner H) g T
      ≤ gamma * √(energy g T) + 2 * gamma ^ 2 / 3 * log (1 + energy g T) + gamma - c := sorry

/-! ## The lower bound in an inner product space -/

/-- **The lower bound in an inner product space**, for a deterministic learner. -/
theorem L1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : Learner H H) (hx : x.InBall) (e : H) (he : ‖e‖ = 1) :
    ∃ s : ℕ → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      (gamma : EReal) ≤ limsup (fun T : ℕ =>
        ((regretInner x (fun t => s t • e) T / √T : ℝ) : EReal)) atTop := sorry

/-- The lower bound for a randomized learner, with its expected regret. -/
theorem L1_randomized {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner H H) (hx : ∀ ω, (x ω).InBall) (e : H) (he : ‖e‖ = 1)
    (hmeas : ∀ (t : ℕ) (past : Fin t → H), AEMeasurable (fun ω => ⟪x ω t past, e⟫_ℝ) μ) :
    ∃ s : ℕ → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      (gamma : EReal) ≤ limsup (fun T : ℕ =>
        (((∫ ω, regretInner (x ω) (fun t => s t • e) T ∂μ) / √T : ℝ) : EReal)) atTop := sorry

/-- No learner has `R_T ≤ C √T (1 + o(1))` for every `T` and
every sequence with `C < γ`, in any dimension at least `1`. -/
theorem no_smaller_constant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    (x : Learner H H) (hx : x.InBall) {C : ℝ} (hC : C < gamma) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (nhds 0)) :
    ¬ ∀ g : ℕ → H, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
      regretInner x g T ≤ C * √T * (1 + r T) := sorry

/-! ## Normed spaces -/

section Normed

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The parallelogram identity says that the norm comes from an inner product. -/
theorem parallelogram_iff_inner :
    Parallelogram X ↔
      ∃ B : LinearMap.BilinForm ℝ X, B.IsSymm ∧ ∀ x : X, B x x = ‖x‖ ^ 2 := sorry

/-- No constant below `γ` is achieved. -/
theorem N1_lower [Nontrivial X] {C : ℝ} (hC : Achieves X C) : gamma ≤ C := sorry

/-- `γ` is achieved when the norm comes from an inner product. -/
theorem N1_inner (hX : Parallelogram X) : Achieves X gamma := sorry

/-- Otherwise some constant above `γ` is not achieved. -/
theorem N1_not_inner (hX : ¬ Parallelogram X) :
    ∃ ε : ℝ, 0 < ε ∧ ¬ Achieves X (gamma + ε) := sorry

/-- **The price characterizes inner product spaces**, stated on the price `C(X)` with values in `[-∞, ∞]`. -/
theorem N1 [Nontrivial X] :
    (gamma : EReal) ≤ price X ∧ (price X = (gamma : EReal) ↔ Parallelogram X) := sorry

/-- The gain `κ(X)^(3/2) / 19` outside inner product spaces, for the price. -/
theorem defect_le_price [Nontrivial X] :
    ((gamma + defect X ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) ≤ price X := sorry

variable {X}

/-- The same gain, for one deterministic learner and one infinite sequence. -/
theorem defect_le_limsup [Nontrivial X] (x : Learner (StrongDual ℝ X) X) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      ((gamma + defect X ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := sorry

/-- The same gain, for a randomized learner, with its expected regret. -/
theorem defect_le_limsup_randomized [Nontrivial X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner (StrongDual ℝ X) X) (hx : ∀ ω, (x ω).InBall)
    (hmeas : ∀ (t : ℕ) (past : Fin t → StrongDual ℝ X) (f : StrongDual ℝ X),
      AEMeasurable (fun ω => f (x ω t past)) μ) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      ((gamma + defect X ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => (((∫ ω, regret (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := sorry

/-- **Smooth dual norms**: a learner with `R_T ≤ γ √(D (1 + V_T))` and explicit lower-order terms. -/
theorem smooth_upper (D : ℝ)
    (hD : ∀ S g : StrongDual ℝ X, ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2) :
    ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regret x g T ≤ gamma * √(D * (1 + energy g T))
          + 2 * gamma ^ 2 / 3 * log (1 + energy g T) + 1 - c * √D := sorry

/-- Smooth dual norms, for the price. -/
theorem smooth_achieves (D : ℝ)
    (hD : ∀ S g : StrongDual ℝ X, ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2) :
    Achieves X (gamma * √D) := sorry

/-- Smooth dual norms: `C(X) ≤ γ √D`. No sign of `D` is needed: if some loss is not `0`, the hypothesis gives `D ≥ 1`,
and otherwise the price is at most `0`. -/
theorem price_le_smooth (D : ℝ)
    (hD : ∀ S g : StrongDual ℝ X, ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2) :
    price X ≤ ((gamma * √D : ℝ) : EReal) := sorry

end Normed

end UnknownHorizon
