/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Challenge.DefsGeneral
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The statements: convex bodies, the martingale theorem, experts

The theorems of `config-general.json`, each with a `sorry` proof, over a copy of the definitions in
`UnknownHorizon/Challenge/`. Comparator checks that `UnknownHorizon.Solution` proves them. Nothing imports this
module, and the warnings `declaration uses sorry` are expected.
-/

open Real Finset Filter MeasureTheory
open scoped ENNReal

namespace UnknownHorizon

/-! ## Bodies: the definitions are what they should be -/

section Body

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

/-- `N(g) ≤ a` means that the values of `g` on `K` differ by at most `2a`: the supremum and the infimum in `halfRange` are
true ones. -/
theorem halfRange_le_iff (hne : K.Nonempty) (hb : BoundedOn B K) (g : G) (a : ℝ) :
    halfRange B K g ≤ a ↔ ∀ x ∈ K, ∀ y ∈ K, B g x - B g y ≤ 2 * a := sorry

/-- `R_T ≤ a` means that no fixed point of `K` does better than the learner by more than `a`. -/
theorem bodyRegret_le_iff (hne : K.Nonempty) (hb : BoundedOn B K) (x : Learner G E) (g : ℕ → G) (T : ℕ) (a : ℝ) :
    bodyRegret B K x g T ≤ a ↔
      ∀ u ∈ K, ∑ t ∈ range T, (B (g t) (x t (fun i => g i)) - B (g t) u) ≤ a := sorry

end Body

/-- A bounded set with at least two points in a normed space, with the continuous linear forms as losses, satisfies the
hypotheses of the statements below. -/
theorem normed_body {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hb : Bornology.IsBounded K)
    (hn : K.Nontrivial) : BoundedOn (topDualPairing ℝ X) K ∧ NotConst (topDualPairing ℝ X) K := sorry

/-- On the unit ball of a normed space `N` is the dual norm and the middle of the range is `0`. -/
theorem halfRange_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : StrongDual ℝ X) :
    halfRange (topDualPairing ℝ X) (Metric.closedBall 0 1) f = ‖f‖ ∧
      midRange (topDualPairing ℝ X) (Metric.closedBall 0 1) f = 0 := sorry

/-- The price of the unit ball as a body is the price of the normed space. -/
theorem bodyPrice_ball (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    bodyPrice (topDualPairing ℝ X) (Metric.closedBall 0 1) = price X := sorry

/-! ## Bodies: the lower bound -/

section Body

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

/-- `α(K) = 0` if and only if the middle of the range is a linear form. -/
theorem asymmetry_eq_zero_iff (hne : K.Nonempty) (hb : BoundedOn B K) :
    asymmetry B K = 0 ↔ ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g, midRange B K g = ℓ g := sorry

/-- `κ(K) = 0` if and only if `N²` is a quadratic form. -/
theorem bodyDefect_eq_zero_iff (hb : BoundedOn B K) (hn : NotConst B K) :
    bodyDefect B K = 0 ↔
      ∃ Q : LinearMap.BilinForm ℝ G, Q.IsSymm ∧ ∀ g, Q g g = halfRange B K g ^ 2 := sorry

/-- The lower bound, for one deterministic learner and one infinite sequence of losses with `N(g_t) = 1`. `K` need not be
convex. -/
theorem body_limsup (hb : BoundedOn B K) (hn : NotConst B K) (x : Learner G E) (hx : x.InSet K) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      (bodyLower B K : EReal) ≤
        limsup (fun T : ℕ => ((bodyRegret B K x g T / √T : ℝ) : EReal)) atTop := sorry

/-- The lower bound, for a randomized learner, with its expected regret. The learner is drawn once and what it pays is
measurable in the draw. -/
theorem body_limsup_randomized (hb : BoundedOn B K) (hn : NotConst B K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner G E) (hx : ∀ ω, (x ω).InSet K)
    (hmeas : ∀ (t : ℕ) (past : Fin t → G) (f : G), AEMeasurable (fun ω => B f (x ω t past)) μ) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      (bodyLower B K : EReal) ≤
        limsup (fun T : ℕ => (((∫ ω, bodyRegret B K (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := sorry

/-- The lower bound, for the price. `K` need not be convex. -/
theorem bodyLower_le_price (hb : BoundedOn B K) (hn : NotConst B K) :
    (bodyLower B K : EReal) ≤ bodyPrice B K := sorry

/-! ## Bodies: the equality case -/

/-- The learner of the equality case, with its explicit bound. `K` is not assumed closed, nor any space complete. -/
theorem body_equality_learner (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K)
    (hO : ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g, midRange B K g = ℓ g)
    (hQ : ∃ Q : LinearMap.BilinForm ℝ G, Q.IsSymm ∧ ∀ g, Q g g = halfRange B K g ^ 2) :
    ∃ x : Learner G E, x.InSet K ∧
      ∀ g : ℕ → G, (∀ t, halfRange B K (g t) ≤ 1) → ∀ T : ℕ,
        bodyRegret B K x g T ≤ gamma * √(1 + bodyEnergy B K g T)
          + 2 * gamma ^ 2 / 3 * log (1 + bodyEnergy B K g T) + 1 - c := sorry

/-- **The bodies of least price**: the price is at least `γ`, with equality if and only if the middle of the range is
linear and `N²` is a quadratic form. By `asymmetry_eq_zero_iff` and `bodyDefect_eq_zero_iff` this means `α = κ = 0`. -/
theorem K1 (hc : Convex ℝ K) (hb : BoundedOn B K) (hn : NotConst B K) :
    (gamma : EReal) ≤ bodyPrice B K ∧
      (bodyPrice B K = (gamma : EReal) ↔
        (∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g, midRange B K g = ℓ g) ∧
          ∃ Q : LinearMap.BilinForm ℝ G, Q.IsSymm ∧ ∀ g, Q g g = halfRange B K g ^ 2) := sorry

end Body

/-- In finite dimension the price is `γ` if and only if the closure of `K` is an ellipsoid. `K` need not span the space,
and the ellipsoid has the dimension of `K`. -/
theorem K1_ellipsoid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hc : Convex ℝ K) (hb : Bornology.IsBounded K) (hn : K.Nontrivial) :
    bodyPrice (topDualPairing ℝ X) K = (gamma : EReal) ↔ IsEllipsoid (closure K) := sorry

/-- The price of a bounded convex set with at least two points is at least `γ`, in any normed space. -/
theorem bodyPrice_ge_gamma {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hc : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hn : K.Nontrivial) : (gamma : EReal) ≤ bodyPrice (topDualPairing ℝ X) K := sorry

/-! ## Bodies: comparison with an ellipsoid -/

/-- **Comparison with an ellipsoid**: `K` in a ball of radius `b` centred at a point `z` of `K`, of half width at least `a` in
every direction, for one Euclidean structure, given here on the losses by `|S| = ‖A S‖`.
`A` need not be injective, so `|·|` can vanish on the losses that are constant on `K`. `F` is any inner product space. -/
theorem body_upper {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hc : Convex ℝ K) (hK : IsCompact K) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : StrongDual ℝ X →ₗ[ℝ] F) {z : X} (hz : z ∈ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hball : ∀ S : StrongDual ℝ X, ∀ y ∈ K, S z - S y ≤ b * ‖A S‖)
    (hwidth : ∀ S : StrongDual ℝ X, a * ‖A S‖ ≤ halfRange (topDualPairing ℝ X) K S) :
    ∃ x : Learner (StrongDual ℝ X) X, x.InSet K ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, halfRange (topDualPairing ℝ X) K (g t) ≤ 1) → ∀ T : ℕ,
        bodyRegret (topDualPairing ℝ X) K x g T ≤
          b / a * (gamma * √(1 + bodyEnergy (topDualPairing ℝ X) K g T)
            + 2 * gamma ^ 2 / 3 * log (1 + bodyEnergy (topDualPairing ℝ X) K g T) - c) := sorry

/-! ## Bodies: experts with costs in `[0, 1]` -/

/-- `k ≥ 2` experts, lower bound `γ (k - 1) / k`; for `k = 2` it is the exact constant `γ / 2`, for
`k = 3` see `three_experts_upper`.
For `k ≥ 4` it is above the `λ(1) / 2` of `experts_lower`. A randomized learner is here its mean, a point of the simplex. -/
theorem experts_limsup {k : ℕ} (hk : 2 ≤ k) (p : Learner (Fin k → ℝ) (Fin k → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) :
    ∃ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) ∧
      ((gamma * (k - 1) / k : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := sorry

/-- Three experts, lower bound `2γ/3`, the case `k = 3` of `experts_limsup`. With
`three_experts_upper`, `2γ/3` is the exact constant. -/
theorem three_experts_lower (p : Learner (Fin 3 → ℝ) (Fin 3 → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin 3 → ℝ), p t past ∈ stdSimplex ℝ (Fin 3)) :
    ∃ ℓ : ℕ → Fin 3 → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) ∧
      ((2 * gamma / 3 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := sorry

/-- Three experts, upper bound: `body_upper` with `b / a = 4 / 3`, halved, and `V_T ≤ T`. -/
theorem three_experts_upper :
    ∃ p : Learner (Fin 3 → ℝ) (Fin 3 → ℝ),
      (∀ (t : ℕ) (past : Fin t → Fin 3 → ℝ), p t past ∈ stdSimplex ℝ (Fin 3)) ∧
      ∀ ℓ : ℕ → Fin 3 → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤
          2 * gamma / 3 * √(1 + T) + 4 * gamma ^ 2 / 9 * log (1 + T) - 2 * c / 3 := sorry

/-! ## The martingale theorem -/

section Body

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

/-- **The price is a martingale constant**: for every convex `K` it is the best constant in
`E H(f) ≤ C E (∑ N(d_k)²)^{1/2}` over the finite dyadic martingales.
Here `H(S) = - inf_K S`. All losses may be constant on `K` (both sides are then `0`). -/
theorem bodyPrice_eq_martingaleConst (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) :
    bodyPrice B K = martingaleConst (fun S => -infOn B K S) (halfRange B K) := sorry

/-- The same with `H(S) = sup_K S`: the two families of inequalities correspond under `f ↦ -f`. -/
theorem bodyPrice_eq_martingaleConst_sup (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) :
    bodyPrice B K = martingaleConst (supOn B K) (halfRange B K) := sorry

/-- A finite price satisfies the martingale inequality, for `K` convex or not. For `K` convex this says that the infimum
that defines `martingaleConst` is attained. -/
theorem bodyPrice_bounds (hne : K.Nonempty) (hb : BoundedOn B K) {C : ℝ} (hC : bodyPrice B K = (C : EReal)) :
    0 ≤ C ∧ ∀ t : FairTree G, t.mean (halfRange B K) (fun S _ => supOn B K S) 0 0
      ≤ C * t.mean (halfRange B K) (fun _ V => √V) 0 0 := sorry

/-- A finite price is reached by one learner, adaptive to `V_T`. -/
theorem bodyPrice_attained (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) {C : ℝ}
    (hC : bodyPrice B K = (C : EReal)) :
    ∃ x : Learner G E, x.InSet K ∧
      ∀ g : ℕ → G, (∀ t, halfRange B K (g t) ≤ 1) → ∀ T : ℕ,
        bodyRegret B K x g T ≤ C * √(1 + bodyEnergy B K g T)
          + (4 * C + 28) * (1 + bodyEnergy B K g T) ^ (1 / 4 : ℝ) := sorry

/-- The price is reached against every learner by one infinite sequence of losses with `N(g_t) = 1`; when the price is
infinite, so is the limsup. -/
theorem bodyPrice_le_limsup (hc : Convex ℝ K) (hb : BoundedOn B K) (hn : NotConst B K)
    (x : Learner G E) (hx : x.InSet K) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      bodyPrice B K ≤ limsup (fun T : ℕ => ((bodyRegret B K x g T / √T : ℝ) : EReal)) atTop := sorry

/-- The same for a randomized learner, drawn once, with its expected regret. -/
theorem bodyPrice_le_limsup_randomized (hc : Convex ℝ K) (hb : BoundedOn B K) (hn : NotConst B K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner G E) (hx : ∀ ω, (x ω).InSet K)
    (hmeas : ∀ (t : ℕ) (past : Fin t → G) (f : G), AEMeasurable (fun ω => B f (x ω t past)) μ) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      bodyPrice B K ≤
        limsup (fun T : ℕ => (((∫ ω, bodyRegret B K (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := sorry

end Body

/-- The price as a martingale constant, for the unit ball of a normed space: `H = N` is the dual norm. -/
theorem price_eq_martingaleConst (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    price X = martingaleConst (fun f : StrongDual ℝ X => ‖f‖) (fun f => ‖f‖) := sorry

/-- `bodyPrice_le_limsup` for the unit ball of a normed space. -/
theorem price_le_limsup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    (x : Learner (StrongDual ℝ X) X) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      price X ≤ limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := sorry

/-- The same for a randomized learner, with its expected regret. -/
theorem price_le_limsup_randomized {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner (StrongDual ℝ X) X) (hx : ∀ ω, (x ω).InBall)
    (hmeas : ∀ (t : ℕ) (past : Fin t → StrongDual ℝ X) (f : StrongDual ℝ X),
      AEMeasurable (fun ω => f (x ω t past)) μ) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      price X ≤ limsup (fun T : ℕ => (((∫ ω, regret (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := sorry

/-! ## An upper bound for `k` experts -/

/-- For `k ≥ 2`, `β_k` is positive, and it is the only positive root of its equation. -/
theorem expertBeta_unique {k : ℕ} (hk : 2 ≤ k) :
    0 < expertBeta k ∧ ∀ b : ℝ, 0 < b → (ExpertBetaEq k b ↔ b = expertBeta k) := sorry

/-- `β_2 = γ`, so the bound for two experts is the exact constant `γ / 2`. -/
theorem expertBeta_two : expertBeta 2 = gamma := sorry

/-- `β_k ≤ λ(k - 1)`. -/
theorem expertBeta_le {k : ℕ} (hk : 2 ≤ k) : expertBeta k ≤ lam (k - 1) := sorry

/-- `k ≥ 2` experts with costs in `[0, 1]`, upper bound `β_k / 2`. -/
theorem experts_upper_beta {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : Learner (Fin k → ℝ) (Fin k → ℝ),
      (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤
          (expertBeta k * √(1 + T) + expertConst k * log (1 + T)
            - k / (expInt (expertBeta k) + expInt (expertBeta k / (k - 1)))) / 2 := sorry

/-- The same bound without its negative term. -/
theorem experts_upper {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : Learner (Fin k → ℝ) (Fin k → ℝ),
      (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤ expertBeta k / 2 * √(1 + T) + expertConst k / 2 * log (1 + T) := sorry

end UnknownHorizon
