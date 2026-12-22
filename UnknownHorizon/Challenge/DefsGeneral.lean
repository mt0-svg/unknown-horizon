/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Challenge.DefsSup
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Definitions for convex bodies, experts and dyadic martingales

A body is a set `K` in a real vector space `E`. The losses form a real vector space `G`, and `B g x` is what the point
`x` pays for the loss `g`; `B` is bilinear. Two cases:

* `E` a normed space, `K` a bounded convex set, `G = StrongDual ℝ E`, `B = topDualPairing ℝ E`;
* `G` a normed space, `E = StrongDual ℝ G`, `K` its unit ball: the losses are the vectors of `G`.

A loss that is affine on `K` is linear on `K × {1}`, so nothing is lost with linear losses.
-/

open Real Finset Filter

namespace UnknownHorizon

/-! ## Bodies -/

/-- The learner plays in `K`. -/
def Learner.InSet {G E : Type*} (x : Learner G E) (K : Set E) : Prop :=
  ∀ (t : ℕ) (past : Fin t → G), x t past ∈ K

section Body

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]

variable (B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : Set E)

/-- Every loss is bounded on `K`. -/
def BoundedOn : Prop := ∀ g : G, ∃ M : ℝ, ∀ x ∈ K, |B g x| ≤ M

/-- Some loss is not constant on `K`. -/
def NotConst : Prop := ∃ g : G, ∃ x ∈ K, ∃ y ∈ K, B g x ≠ B g y

/-- `inf_K g`. A true infimum when `K` is not empty and the losses are bounded on `K`, which every statement assumes. -/
noncomputable def infOn (g : G) : ℝ := ⨅ x : K, B g x

/-- `sup_K g`, with the same remark. -/
noncomputable def supOn (g : G) : ℝ := ⨆ x : K, B g x

/-- `N(g) = (sup_K g - inf_K g) / 2`, the half range of a loss (`halfRange_le_iff`). -/
noncomputable def halfRange (g : G) : ℝ := (supOn B K g - infOn B K g) / 2

/-- `(sup_K g + inf_K g) / 2`, the middle of the range of a loss. -/
noncomputable def midRange (g : G) : ℝ := (supOn B K g + infOn B K g) / 2

/-- `R_T = ∑_{t < T} g_t(x_t) - inf_K ∑_{t < T} g_t` (`bodyRegret_le_iff`). -/
noncomputable def bodyRegret (x : Learner G E) (g : ℕ → G) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, B (g t) (x t (fun i => g i)) - infOn B K (∑ t ∈ range T, g t)

/-- `V_T = ∑_{t < T} N(g_t)²`. -/
noncomputable def bodyEnergy (g : ℕ → G) (T : ℕ) : ℝ := ∑ t ∈ range T, halfRange B K (g t) ^ 2

/-- Some learner in `K` has `R_T ≤ C √T + o(√T)`, uniformly over the sequences of losses with `N(g_t) ≤ 1`. -/
def BodyAchieves (C : ℝ) : Prop :=
  ∃ x : Learner G E, x.InSet K ∧
    ∃ r : ℕ → ℝ, r =o[atTop] (fun T : ℕ => √(T : ℝ)) ∧
      ∀ g : ℕ → G, (∀ t, halfRange B K (g t) ≤ 1) → ∀ T : ℕ, bodyRegret B K x g T ≤ C * √T + r T

/-- `C(K)`, the infimum of the achieved constants, `⊤` when there is none. -/
noncomputable def bodyPrice : EReal := ⨅ (C : ℝ) (_ : BodyAchieves B K C), (C : EReal)

/-- The defect `κ(K)` of the parallelogram identity for `N`. The quotient is `0` where `N(g) = N(g') = 0`, which does
not change the supremum when some loss is not constant; the quotients are at most `2`. -/
noncomputable def bodyDefect : ℝ :=
  (⨆ p : G × G, (halfRange B K (p.1 + p.2) ^ 2 + halfRange B K (p.1 - p.2) ^ 2)
    / (2 * halfRange B K p.1 ^ 2 + 2 * halfRange B K p.2 ^ 2)) - 1

/-- `α(K)`, the least `β ≥ 0` such that some linear form `ℓ` (the centre) has `|midRange - ℓ| ≤ β N`. The set is not
empty: `β = 1` and the value at a point of `K`. -/
noncomputable def asymmetry : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g : G, |midRange B K g - ℓ g| ≤ β * halfRange B K g}

/-- The lower bound of the price of a body: `max(γ (1 + α(K)), γ + κ(K)^{3/2} / 19)`. -/
noncomputable def bodyLower : ℝ :=
  max (gamma * (1 + asymmetry B K)) (gamma + bodyDefect B K ^ (3 / 2 : ℝ) / 19)

end Body

/-- An ellipsoid: the image of the closed unit ball of `ℝⁿ` by an injective affine map. Its dimension `n` can be
smaller than that of the space. -/
def IsEllipsoid {X : Type*} [AddCommGroup X] [Module ℝ X] (S : Set X) : Prop :=
  ∃ (n : ℕ) (A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] X),
    Function.Injective A ∧ S = A '' Metric.closedBall 0 1

/-! ## Experts, the upper bound -/

/-- The equation of `β_k`: `m(b) + (k - 1) m(b / (k - 1)) = 0`, with `m(y) = y ∫_0^y exp(u²/2) du - exp(y²/2)`. -/
def ExpertBetaEq (k : ℕ) (b : ℝ) : Prop :=
  b * expInt b - exp (b ^ 2 / 2)
    + (k - 1) * (b / (k - 1) * expInt (b / (k - 1)) - exp ((b / (k - 1)) ^ 2 / 2)) = 0

/-- `β_k`, the positive root of its equation, for `k ≥ 2` (existence and uniqueness: `expertBeta_unique`). -/
noncomputable def expertBeta (k : ℕ) : ℝ := sInf {b : ℝ | 0 < b ∧ ExpertBetaEq k b}

/-- The constant of the logarithm in `experts_upper_beta`, with `β = β_k` and `η = I(β) + I(β / (k - 1))`:
`(k / η) ((β + 1) exp((β + 1)² / 2) / 6 + β exp(β² / 2) / 2)`. -/
noncomputable def expertConst (k : ℕ) : ℝ :=
  k / (expInt (expertBeta k) + expInt (expertBeta k / (k - 1))) *
    ((expertBeta k + 1) * exp ((expertBeta k + 1) ^ 2 / 2) / 6
      + expertBeta k * exp (expertBeta k ^ 2 / 2) / 2)

/-! ## Dyadic martingales -/

/-- A finite dyadic martingale without its starting point: stop, or move by `± y` with probability `1/2` each, `y` of
any size, and go on with one tree after `+ y` and another after `- y`. -/
inductive FairTree (G : Type*) where
  | leaf : FairTree G
  | node (y : G) (plus minus : FairTree G) : FairTree G

/-- The mean of `φ(Z, τ)` over the leaves, for the martingale started at `S` with the clock at `V`: `Z` is the final
point and `τ` is `V` plus the sum of `N(y)²` over the steps on the path. -/
noncomputable def FairTree.mean {G : Type*} [AddCommGroup G] (N : G → ℝ) (φ : G → ℝ → ℝ) :
    FairTree G → G → ℝ → ℝ
  | .leaf, S, V => φ S V
  | .node y plus minus, S, V =>
      (plus.mean N φ (S + y) (V + N y ^ 2) + minus.mean N φ (S - y) (V + N y ^ 2)) / 2

/-- The best constant `C ≥ 0` in `E H(f) ≤ C E (∑ N(d_k)²)^{1/2}` over the finite dyadic martingales `f = ∑ d_k`, `⊤`
when there is none. -/
noncomputable def martingaleConst {G : Type*} [AddCommGroup G] (H N : G → ℝ) : EReal :=
  ⨅ (C : ℝ) (_ : 0 ≤ C ∧ ∀ t : FairTree G,
    t.mean N (fun S _ => H S) 0 0 ≤ C * t.mean N (fun _ V => √V) 0 0), (C : EReal)

end UnknownHorizon
