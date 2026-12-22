/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Means of order `p` and `2` of two numbers
-/

open Real Set

namespace HorizonPrices

variable {a b : ℝ}

/-- The mean of order `p` is at most the mean of order `q ≥ p`. -/
theorem pow_mean_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a ^ p + b ^ p) / 2) ^ (q / p) ≤ (a ^ q + b ^ q) / 2 := by
  have h := (convexOn_rpow ((one_le_div hp).2 hpq)).2 (mem_Ici.2 (rpow_nonneg ha p)) (mem_Ici.2 (rpow_nonneg hb p))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : ∀ {x : ℝ}, 0 ≤ x → (x ^ p) ^ (q / p) = x ^ q := fun {x} hx => by
    rw [← rpow_mul hx, mul_div_cancel₀ _ hp.ne']
  simp only [smul_eq_mul, e ha, e hb] at h
  have e1 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
  rw [e1]
  linarith

/-- Order `2` against order `q ≥ 2`. -/
theorem sq_mean_le {q : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 + b ^ 2) / 2 ≤ ((a ^ q + b ^ q) / 2) ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  have h := pow_mean_le two_pos hq ha hb
  rw [rpow_two, rpow_two] at h
  have h1 := rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 2 / q)
  rwa [← rpow_mul (by positivity), show q / 2 * (2 / q) = 1 by field_simp, rpow_one] at h1

/-- Order `p ≤ 2` against order `2`. -/
theorem mean_sq_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a ^ p + b ^ p) / 2) ^ (2 / p) ≤ (a ^ 2 + b ^ 2) / 2 := by
  have h := pow_mean_le hp hp2 ha hb
  rwa [rpow_two, rpow_two] at h

end HorizonPrices
