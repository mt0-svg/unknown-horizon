/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Challenge.DefsPrices
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The statements: prices

The theorems of `config-prices.json`, each with a `sorry` proof, over a copy of the definitions in
`UnknownHorizon/Challenge/`. Comparator checks that `UnknownHorizon.Solution` proves them. Nothing imports this
module, and the warnings `declaration uses sorry` are expected.
-/

namespace UnknownHorizon

/-- Comparison with an ellipsoid, for the price: `C(K) ≤ γ b / a`. The hypotheses are those of `body_upper`. -/
theorem bodyPrice_le_ellipsoid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hc : Convex ℝ K) (hK : IsCompact K) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : StrongDual ℝ X →ₗ[ℝ] F) {z : X} (hz : z ∈ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hball : ∀ S : StrongDual ℝ X, ∀ y ∈ K, S z - S y ≤ b * ‖A S‖)
    (hwidth : ∀ S : StrongDual ℝ X, a * ‖A S‖ ≤ halfRange (topDualPairing ℝ X) K S) :
    bodyPrice (topDualPairing ℝ X) K ≤ ((gamma * (b / a) : ℝ) : EReal) := sorry

/-- The price of `k ≥ 2` experts is between `γ (k - 1) / k` and `β_k / 2`. It is one
number, `expertPrice`, for `experts_limsup` and `experts_upper_beta`. -/
theorem expertPrice_bounds {k : ℕ} (hk : 2 ≤ k) :
    ((gamma * (k - 1) / k : ℝ) : EReal) ≤ expertPrice k ∧ expertPrice k ≤ ((expertBeta k / 2 : ℝ) : EReal) := sorry

/-- Two experts: `γ / 2`, both bounds of `expertPrice_bounds` for `k = 2`. -/
theorem expertPrice_two : expertPrice 2 = ((gamma / 2 : ℝ) : EReal) := sorry

/-- Three experts: `2 γ / 3`. -/
theorem expertPrice_three : expertPrice 3 = ((2 * gamma / 3 : ℝ) : EReal) := sorry

/-- The price of a triangle is `4 γ / 3`, whatever its shape, in any normed space of finite dimension. The
triangle is the convex hull of three affinely independent points. -/
theorem triangle_price {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (p : Fin 3 → X) (hp : AffineIndependent ℝ p) :
    bodyPrice (topDualPairing ℝ X) (convexHull ℝ (Set.range p)) = ((4 * gamma / 3 : ℝ) : EReal) := sorry

end UnknownHorizon
