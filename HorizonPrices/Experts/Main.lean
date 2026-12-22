/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Price
public import HorizonPrices.Experts.Strict

@[expose] public section

/-!
# Four experts and more: the statements for every `k`

The lower bound with a gain for `k ≥ 4`, and the case of equality without it, for costs in `[0, 1]`.
The gain `1/50000` is the same for every `k ≥ 4`.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter UnknownHorizon

namespace HorizonPrices

/-- A constant that bounds the trees is at least `2 γ (k - 1) / k + 1/25000`. -/
theorem gain_le_of_trees {k : ℕ} (hk : 4 ≤ k) (C : ℝ) (hT : TreeBound (expGain k) (expRange k) C) :
    2 * (gamma * (k - 1) / k + 1 / 50000) ≤ C := by
  by_contra! h
  refine not_treeBound hk fun t => (hT t).trans (mul_le_mul_of_nonneg_right (h.le.trans (le_of_eq (by ring))) ?_)
  exact (t.mean_const (N := expRange k) 0 0 0).ge.trans (t.mean_mono (fun _ τ _ => sqrt_nonneg τ) 0)

theorem gain_pos {k : ℕ} (hk : 4 ≤ k) : 0 < gamma * (k - 1) / k + 1 / 50000 := by
  have hk1 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have := div_pos (mul_pos gamma_pos (by linarith : (0 : ℝ) < k - 1)) (by linarith : (0 : ℝ) < k)
  linarith

/-- `k ≥ 4` experts, against every learner: `γ (k - 1) / k + 1/50000` is reached by the limsup of `Reg_T / √T`. -/
theorem experts_limsup_gain {k : ℕ} (hk : 4 ≤ k) (p : Learner (Fin k → ℝ) (Fin k → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) :
    ∃ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) ∧
      ((gamma * (k - 1) / k + 1 / 50000 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop :=
  experts_limsup_of_trees (by omega) (gain_pos hk) (fun C _ hT => gain_le_of_trees hk C hT) p hp

/-- **The price of `k ≥ 4` experts**, with an explicit gain over `γ (k - 1) / k`. -/
theorem expertPrice_gain {k : ℕ} (hk : 4 ≤ k) : ((gamma * (k - 1) / k + 1 / 50000 : ℝ) : EReal) ≤ expertPrice k :=
  le_expertPrice_of_trees (by omega) (gain_pos hk) fun C _ hT => gain_le_of_trees hk C hT

/-- The strict form. -/
theorem expertPrice_gt {k : ℕ} (hk : 4 ≤ k) : ((gamma * (k - 1) / k : ℝ) : EReal) < expertPrice k :=
  (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le (expertPrice_gain hk)

/-- `γ (k - 1) / k` is the price for two and three experts only. -/
theorem expertPrice_eq_iff {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k = ((gamma * (k - 1) / k : ℝ) : EReal) ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra h3
    exact (expertPrice_gt (by omega : 4 ≤ k)).ne' h
  · intro h
    obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
    · rw [expertPrice_two]
      congr 1
      push_cast
      ring
    · rw [expertPrice_three]
      congr 1
      push_cast
      ring

end HorizonPrices
