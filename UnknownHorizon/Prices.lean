/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsPrices
public import UnknownHorizon.General.BodyEq
public import UnknownHorizon.General.BodyUpper
public import UnknownHorizon.General.ExpertsUpper
public import UnknownHorizon.General.Simplex

@[expose] public section

/-!
# Prices as numbers: comparison with an ellipsoid, and `k` experts

The learners and the sequences of losses are those of `body_upper`, `experts_limsup`, `experts_upper_beta` and `three_experts_upper`; here they become bounds for
`bodyPrice` and `expertPrice`.
-/

-- the statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter

namespace UnknownHorizon

/-- A sequence at most `C √T + o(√T)` has a limsup at most `C` after division by `√T`. -/
theorem limsup_le_of_littleO {a r : ℕ → ℝ} {C : ℝ} (hr : r =o[atTop] (fun T : ℕ => √(T : ℝ)))
    (h : ∀ T : ℕ, a T ≤ C * √T + r T) : limsup (fun T : ℕ => ((a T / √T : ℝ) : EReal)) atTop ≤ (C : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => limsup_le_of_le (by isBoundedDefault) ?_
  have hz' : 0 < z - C := sub_pos.2 (EReal.coe_lt_coe_iff.1 hz)
  filter_upwards [hr.def hz', eventually_ge_atTop 1] with T h1 h2
  have h3 : 0 < √(T : ℝ) := sqrt_pos.2 (by exact_mod_cast h2)
  rw [Real.norm_eq_abs, norm_of_nonneg h3.le] at h1
  rw [EReal.coe_le_coe_iff, div_le_iff₀ h3]
  linarith [h T, le_abs_self (r T)]

/-- **Comparison with an ellipsoid**, for the price. -/
theorem bodyPrice_le_ellipsoid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hc : Convex ℝ K) (hK : IsCompact K) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : StrongDual ℝ X →ₗ[ℝ] F) {z : X} (hz : z ∈ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hball : ∀ S : StrongDual ℝ X, ∀ y ∈ K, S z - S y ≤ b * ‖A S‖)
    (hwidth : ∀ S : StrongDual ℝ X, a * ‖A S‖ ≤ halfRange (topDualPairing ℝ X) K S) :
    bodyPrice (topDualPairing ℝ X) K ≤ ((gamma * (b / a) : ℝ) : EReal) := by
  obtain ⟨x, hx, h⟩ := body_upper hc hK A hz ha hb hball hwidth
  have hγ := gamma_pos
  have hbd : BoundedOn (topDualPairing ℝ X) K := fun g => by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn g.continuous.continuousOn
    exact ⟨M, fun y hy => hM y hy⟩
  refine iInf₂_le (gamma * (b / a)) (bodyAchieves_of_log ⟨z, hz⟩ hbd (A := b / a * (2 * gamma ^ 2 / 3))
    (a := -(b / a * c)) (by positivity) (by positivity) hx fun g hg T => (h g hg T).trans (le_of_eq ?_))
  ring

/-! ## Experts -/

/-- A learner with `Reg_T ≤ C √(1 + T) + A log(1 + T) + a` gives an upper bound of the price. -/
theorem expertPrice_le_of_log {k : ℕ} {C A a : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) {p : Learner (Fin k → ℝ) (Fin k → ℝ)}
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k))
    (h : ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
      expertRegret p ℓ T ≤ C * √(1 + T) + A * log (1 + T) + a) : expertPrice k ≤ (C : EReal) := by
  obtain ⟨r, hr, h1⟩ := exists_littleO hC hA a
  exact iInf₂_le C ⟨p, hp, r, hr, fun ℓ hℓ T => (h ℓ hℓ T).trans (h1 T T (Nat.cast_nonneg T) le_rfl)⟩

theorem expertPrice_bounds {k : ℕ} (hk : 2 ≤ k) :
    ((gamma * (k - 1) / k : ℝ) : EReal) ≤ expertPrice k ∧ expertPrice k ≤ ((expertBeta k / 2 : ℝ) : EReal) := by
  constructor
  · refine le_iInf₂ fun C hC => ?_
    obtain ⟨p, hp, r, hr, h⟩ := hC
    obtain ⟨ℓ, hℓ, h1⟩ := experts_limsup hk p hp
    exact h1.trans (limsup_le_of_littleO hr (h ℓ hℓ))
  · obtain ⟨p, hp, h⟩ := experts_upper_beta hk
    have h1 := (expertBeta_mem hk).1
    have h2 := slopeSum_pos hk
    have h3 : 0 ≤ expertConst k := by
      rw [expertConst_eq, coordConst]
      positivity
    refine expertPrice_le_of_log (A := expertConst k / 2)
      (a := -(k / (expInt (expertBeta k) + expInt (expertBeta k / (k - 1))) / 2)) (by positivity) (by positivity) hp
      fun ℓ hℓ T => (h ℓ hℓ T).trans (le_of_eq ?_)
    ring

theorem expertPrice_two : expertPrice 2 = ((gamma / 2 : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := expertPrice_bounds le_rfl
  rw [expertBeta_two] at h2
  refine le_antisymm h2 (le_trans (le_of_eq ?_) h1)
  congr 1
  push_cast
  ring

theorem expertPrice_three : expertPrice 3 = ((2 * gamma / 3 : ℝ) : EReal) := by
  have hγ := gamma_pos
  refine le_antisymm ?_ (le_trans (le_of_eq ?_) (expertPrice_bounds (by norm_num)).1)
  · obtain ⟨p, hp, h⟩ := three_experts_upper
    exact expertPrice_le_of_log (A := 4 * gamma ^ 2 / 9) (a := -(2 * c / 3)) (by positivity) (by positivity) hp
      fun ℓ hℓ T => (h ℓ hℓ T).trans (le_of_eq (by ring))
  · congr 1
    push_cast
    ring

end UnknownHorizon
