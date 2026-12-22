/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# Definitions for the ball game with an unknown horizon

At each round the learner plays a point of the unit ball, then sees a loss `g` of norm at most `1`.
Rounds are counted from `0`: `g t` is the loss of round `t`, played after the `t` losses
`g 0, ..., g (t - 1)`.
-/

open Real Finset Filter
open scoped InnerProductSpace

namespace UnknownHorizon

/-! ## The constant -/

/-- `I(y) = ∫_0^y exp(u²/2) du`. -/
noncomputable def expInt (y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, exp (u ^ 2 / 2)

/-- The constant `γ = 1.30693...`: the positive root of `y ∫_0^y exp(u²/2) du = exp(y²/2)`
(existence and uniqueness: `gamma_unique`; root of the confluent hypergeometric function:
`gamma_kummer`). -/
noncomputable def gamma : ℝ := sInf {y : ℝ | 0 < y ∧ y * expInt y = exp (y ^ 2 / 2)}

/-- The confluent hypergeometric function `M(a, b, z) = ∑ (a)_n / (b)_n * z^n / n!`. -/
noncomputable def kummerM (a b z : ℝ) : ℝ :=
  ∑' n : ℕ, (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval b * (z ^ n / n.factorial)

/-- `c = γ exp(-γ²/2)`. -/
noncomputable def c : ℝ := gamma * exp (-(gamma ^ 2) / 2)

/-! ## Learners and their regret -/

/-- A learner with losses in `G` and plays in `X`: at round `t` it sees the `t` past losses. -/
abbrev Learner (G X : Type*) : Type _ := (t : ℕ) → (Fin t → G) → X

/-- The learner plays in the unit ball. -/
def Learner.InBall {G X : Type*} [NormedAddCommGroup X] (x : Learner G X) : Prop :=
  ∀ (t : ℕ) (past : Fin t → G), ‖x t past‖ ≤ 1

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Losses in an inner product space: `R_T = ∑_{t < T} ⟪x_t, g_t⟫ + ‖∑_{t < T} g_t‖`. -/
noncomputable def regretInner (x : Learner H H) (g : ℕ → H) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, ⟪x t (fun i => g i), g t⟫_ℝ + ‖∑ t ∈ range T, g t‖

end Inner

section Dual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Losses in the dual of a normed space: `R_T = ∑_{t < T} g_t(x_t) + ‖∑_{t < T} g_t‖`, with the
dual norm. -/
noncomputable def regret (x : Learner (StrongDual ℝ X) X) (g : ℕ → StrongDual ℝ X) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, g t (x t (fun i => g i)) + ‖∑ t ∈ range T, g t‖

end Dual

/-- `V_T = ∑_{t < T} ‖g_t‖²`. -/
noncomputable def energy {G : Type*} [NormedAddCommGroup G] (g : ℕ → G) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, ‖g t‖ ^ 2

/-! ## The explicit learner -/

/-- The potential in one variable: `h(y) = c (y ∫_0^y exp(u²/2) du - exp(y²/2))` up to `γ`,
`y - γ` beyond. -/
noncomputable def h (y : ℝ) : ℝ :=
  if y ≤ gamma then c * (y * expInt y - exp (y ^ 2 / 2)) else y - gamma

/-- The derivative of `h` (`hasDerivAt_h`): `c ∫_0^y exp(u²/2) du` up to `γ`, `1` beyond. -/
noncomputable def slope (y : ℝ) : ℝ := if y ≤ gamma then c * expInt y else 1

/-- The explicit learner: with `S` the sum of the past losses and `V` the sum of their squared
norms, it plays `- h'(‖S‖ / √(1 + V)) S / ‖S‖`, and `0` when `S = 0`. -/
noncomputable def ballLearner (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Learner H H := fun _ past =>
  -((slope (‖∑ i, past i‖ / √(1 + ∑ i, ‖past i‖ ^ 2)) / ‖∑ i, past i‖) • ∑ i, past i)

/-! ## The price of a normed space -/

section Price

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Some learner in the unit ball of `X` has `R_T ≤ C √T + o(√T)`, uniformly over the sequences of
losses in the unit ball of the dual. -/
def Achieves (C : ℝ) : Prop :=
  ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
    ∃ r : ℕ → ℝ, r =o[atTop] (fun T : ℕ => √(T : ℝ)) ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ, regret x g T ≤ C * √T + r T

/-- `C(X)`, the infimum of the achieved constants, `⊤` when there is none. -/
noncomputable def price : EReal := ⨅ (C : ℝ) (_ : Achieves X C), (C : EReal)

/-- The parallelogram identity. -/
def Parallelogram : Prop := ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2

/-- The defect `κ(X)` of the parallelogram identity. The quotient at `(0, 0)` is `0`, which does not
change the supremum when `X ≠ 0`; the quotients are at most `2`. -/
noncomputable def defect : ℝ :=
  (⨆ p : X × X, (‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2) / (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)) - 1

end Price

end UnknownHorizon
