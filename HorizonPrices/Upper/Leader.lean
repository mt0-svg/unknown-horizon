/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Gamma
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# The weight of the leader at the contact

With `W(y) = exp(y²/2)` and `m(y) = y I(y) - W(y)`: if `m(n t) + n m(t) = 0` with `n > 1` and `t > 0`, then `W(n t) > n W(t)`
(`leader_lt`). For `k` experts, `n = k - 1`, `n t = β_k`: one leader outweighs the `k - 1` others, for `k ≥ 3`. The proof uses
`I(y) ≤ 2 y W(y) / (1 + y²)` only.
-/

open Real UnknownHorizon

namespace HorizonPrices

theorem hasDerivAt_ratio (y : ℝ) :
    HasDerivAt (fun y => 2 * y * exp (y ^ 2 / 2) / (1 + y ^ 2) - expInt y)
      (exp (y ^ 2 / 2) * ((1 - y ^ 2) ^ 2 / (1 + y ^ 2) ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by simpa using (hasDerivAt_pow 2 y).const_add 1
  have h2 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  refine (((((hasDerivAt_id y).const_mul 2).fun_mul (hasDerivAt_exp_sq y)).fun_div h1 h2).fun_sub
    (hasDerivAt_expInt y)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem expInt_le_ratio {y : ℝ} (hy : 0 ≤ y) : expInt y ≤ 2 * y * exp (y ^ 2 / 2) / (1 + y ^ 2) := by
  have h : Monotone fun y => 2 * y * exp (y ^ 2 / 2) / (1 + y ^ 2) - expInt y :=
    monotone_of_deriv_nonneg (fun y => (hasDerivAt_ratio y).differentiableAt) fun y => by
      rw [(hasDerivAt_ratio y).deriv]
      positivity
  have h1 := h hy
  simp only [mul_zero, zero_mul, zero_div, expInt_zero, sub_zero] at h1
  linarith

theorem m_le_ratio {y : ℝ} (hy : 0 ≤ y) : m y * (1 + y ^ 2) ≤ exp (y ^ 2 / 2) * (y ^ 2 - 1) := by
  have h0 : 0 < 1 + y ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ h0).1 (expInt_le_ratio hy)) hy
  rw [m]
  linarith

theorem lt_exp_half {n : ℝ} (hn : 1 < n) : n < exp ((n ^ 2 - 1) / (2 * n)) := by
  have hn0 : 0 < n := by linarith
  have h1 : 0 ≤ n ^ 2 - 1 := by nlinarith
  refine lt_of_lt_of_le ?_ (quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (n ^ 2 - 1) / (2 * n)))
  have e : 1 + (n ^ 2 - 1) / (2 * n) + ((n ^ 2 - 1) / (2 * n)) ^ 2 / 2 = n + (n - 1) ^ 4 / (8 * n ^ 2) := by
    field_simp
    ring
  rw [e]
  have : 0 < n - 1 := by linarith
  exact lt_add_of_pos_right _ (by positivity)

/-- One leader outweighs `n` followers at the contact. -/
theorem leader_lt {n t : ℝ} (hn : 1 < n) (ht : 0 < t) (h : m (n * t) + n * m t = 0) :
    n * exp (t ^ 2 / 2) < exp ((n * t) ^ 2 / 2) := by
  by_contra hle
  rw [not_lt] at hle
  have hn0 : 0 < n := by linarith
  have hW := exp_pos (t ^ 2 / 2)
  -- the followers are close to the origin
  have h1 : n * t ^ 2 < 1 := by
    by_contra h1
    rw [not_lt] at h1
    have e : exp ((n * t) ^ 2 / 2) = exp ((n ^ 2 - 1) * t ^ 2 / 2) * exp (t ^ 2 / 2) := by
      rw [← exp_add]
      congr 1
      ring
    rw [e] at hle
    have h2 := le_of_mul_le_mul_right hle hW
    have h3 : (n ^ 2 - 1) / (2 * n) ≤ (n ^ 2 - 1) * t ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have h4 : 0 ≤ n ^ 2 - 1 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h1 h4
      linarith
    exact absurd ((lt_exp_half hn).trans_le (exp_le_exp.2 h3)) (not_lt.2 h2)
  set x := (n * t) ^ 2 with hx
  set y := t ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have hxy : x * y < 1 := by
    have e : x * y = (n * y) ^ 2 := by rw [hx, hy]; ring
    rw [e]
    exact pow_lt_one₀ (by positivity) h1 two_ne_zero
  have hy1 : y < 1 := by
    have : y ≤ n * y := le_mul_of_one_le_left hy0.le hn.le
    linarith
  have a1 := m_le_ratio (by positivity : 0 ≤ n * t)
  have a2 := m_le_ratio ht.le
  rw [← hx] at a1
  rw [← hy] at a2
  have hx0 : 0 ≤ x := by positivity
  have hmt : m t < 0 := by
    have h2 : exp (y / 2) * (y - 1) < 0 := mul_neg_of_pos_of_neg hW (by linarith)
    by_contra h3
    have := mul_nonneg (not_lt.1 h3) (by linarith : 0 ≤ 1 + y)
    linarith
  have hnt := mul_neg_of_pos_of_neg hn0 hmt
  rcases le_total x 1 with h2 | h2
  · have h3 : exp (x / 2) * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
    have h4 : m (n * t) ≤ 0 := by
      by_contra h5
      have := mul_pos (not_le.1 h5) (by linarith : 0 < 1 + x)
      linarith
    linarith
  · have h3 := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ x - 1)
    have h4 := mul_le_mul_of_nonneg_right (a1.trans h3) (by linarith : 0 ≤ 1 + y)
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 hn0.le) (by linarith : 0 ≤ 1 + x)
    have h6 : (m (n * t) + n * m t) * ((1 + x) * (1 + y)) ≤ n * exp (y / 2) * (2 * (x * y - 1)) := by linarith
    rw [h, zero_mul] at h6
    have h7 := mul_neg_of_pos_of_neg (mul_pos hn0 hW) (by linarith : 2 * (x * y - 1) < 0)
    linarith

end HorizonPrices
