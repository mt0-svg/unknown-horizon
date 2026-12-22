/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Gamma
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# `γ` and the confluent hypergeometric function

`-m(y) = exp(y²/2) - y I(y) = M(-1/2, 1/2, y²/2)`, and explicit bounds on `m` by partial sums of the
series, which give the first decimals of `γ` and the numbers used for the constant `1/19`.
-/

open Real Finset MeasureTheory
open scoped Nat Interval

namespace UnknownHorizon

/-- `(-1/2)_n / (1/2)_n = -1 / (2n - 1)`. -/
theorem pochhammer_ratio (n : ℕ) :
    (ascPochhammer ℝ n).eval (-1 / 2) / (ascPochhammer ℝ n).eval (1 / 2) = -1 / (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih]
    have h1 : (2 * (n : ℝ) - 1) ≠ 0 := by
      intro h
      have : (2 * n : ℝ) = (1 : ℕ) := by push_cast; linarith
      have : 2 * n = 1 := by exact_mod_cast this
      omega
    have h2 : (0 : ℝ) < 2 * n + 1 := by positivity
    have h3 : (1 / 2 + (n : ℝ)) ≠ 0 := by positivity
    have h4 : (2 * ((n + 1 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; linarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h3) h4]
    push_cast
    ring

theorem hasSum_exp (z : ℝ) : HasSum (fun n : ℕ => z ^ n / n !) (exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

/-- The power series of `I`. -/
theorem hasSum_expInt (y : ℝ) :
    HasSum (fun n : ℕ => y ^ (2 * n + 1) / (2 ^ n * n ! * (2 * n + 1))) (expInt y) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := y)
    (F := fun (n : ℕ) (u : ℝ) => (u ^ 2 / 2) ^ n / n !) (f := fun u => exp (u ^ 2 / 2))
    (fun n _ => (y ^ 2 / 2) ^ n / n !)
    (fun n => (by fun_prop : Continuous fun u : ℝ => (u ^ 2 / 2) ^ n / n !).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun u hu => by
      have h1 : u ^ 2 ≤ y ^ 2 := by
        rw [Set.mem_uIoc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      rw [norm_of_nonneg (by positivity)]
      gcongr)
    (Filter.Eventually.of_forall fun u _ => (hasSum_exp _).summable)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ => hasSum_exp _)
  refine h.congr_fun fun n => ?_
  have e : ∀ u : ℝ, (u ^ 2 / 2) ^ n / n ! = 1 / (2 ^ n * n !) * u ^ (2 * n) := fun u => by
    rw [div_pow, ← pow_mul]; field_simp
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  field_simp
  simp

/-- The power series of `m`. -/
theorem hasSum_m (y : ℝ) :
    HasSum (fun n : ℕ => (y ^ 2 / 2) ^ (n + 1) / ((n + 1)! * (2 * n + 1))) (m y + 1) := by
  have h1 := (hasSum_expInt y).mul_left y
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_exp (y ^ 2 / 2))
  have h3 := h1.sub h2
  have e : y * expInt y - (exp (y ^ 2 / 2) - ∑ i ∈ range 1, (y ^ 2 / 2) ^ i / i !) = m y + 1 := by
    simp [m]; ring
  rw [e] at h3
  refine h3.congr_fun fun n => ?_
  have e1 : y * (y ^ (2 * n + 1) / (2 ^ n * n ! * (2 * n + 1)))
      = (y ^ 2 / 2) ^ (n + 1) * 2 / (n ! * (2 * n + 1)) := by
    have : y ^ (2 * n + 1) * y = (y ^ 2) ^ (n + 1) := by rw [← pow_mul]; ring
    rw [div_pow, ← this]
    field_simp
    ring
  rw [e1, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The equation of `γ` is that of the confluent hypergeometric function, for every real `y`. -/
theorem kummerM_eq (y : ℝ) :
    kummerM (-1 / 2) (1 / 2) (y ^ 2 / 2) = exp (y ^ 2 / 2) - y * expInt y := by
  rw [kummerM]
  refine HasSum.tsum_eq ?_
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h := (hasSum_m y).neg
  have e : -(m y + 1) = exp (y ^ 2 / 2) - y * expInt y
      - ∑ i ∈ range 1, (ascPochhammer ℝ i).eval (-1 / 2) / (ascPochhammer ℝ i).eval (1 / 2) *
        ((y ^ 2 / 2) ^ i / i !) := by
    simp [m]
    ring
  rw [← e]
  refine h.congr_fun fun n => ?_
  rw [pochhammer_ratio]
  rw [show 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * n + 1 by push_cast; ring]
  field_simp

/-- `γ` is the positive root of `M(-1/2, 1/2, y²/2)`. -/
theorem gamma_kummer :
    0 < gamma ∧ ∀ y : ℝ, 0 < y → (kummerM (-1 / 2) (1 / 2) (y ^ 2 / 2) = 0 ↔ y = gamma) := by
  refine ⟨gamma_pos, fun y hy => ?_⟩
  rw [kummerM_eq, sub_eq_zero, eq_comm]
  exact gamma_unique.2 y hy

/-! ## Explicit bounds -/

/-- Lower bound of `m` by a partial sum. -/
theorem partial_le_m (y : ℝ) (N : ℕ) :
    -1 + ∑ n ∈ range N, (y ^ 2 / 2) ^ (n + 1) / ((n + 1)! * (2 * n + 1)) ≤ m y := by
  have := sum_le_hasSum (range N) (fun n _ => by positivity) (hasSum_m y)
  linarith

/-- Upper bound of `m` by a partial sum and the tail of the exponential. -/
theorem m_le_partial {y : ℝ} (hy : y ^ 2 / 2 ≤ 1) (N : ℕ) :
    m y ≤ -1 + ∑ n ∈ range N, (y ^ 2 / 2) ^ (n + 1) / ((n + 1)! * (2 * n + 1))
      + (y ^ 2 / 2) ^ (N + 1) * ((N + 1 : ℕ) + 1) / ((N + 1)! * (N + 1 : ℕ)) := by
  have h1 := (hasSum_nat_add_iff' N).2 (hasSum_m y)
  have h2 := (hasSum_nat_add_iff' (N + 1)).2 (hasSum_exp (y ^ 2 / 2))
  have h3 := hasSum_le (fun n => ?_) h1 h2
  · have h4 := exp_bound' (by positivity) hy (Nat.succ_pos N)
    simp only [Nat.succ_eq_add_one] at h4
    linarith
  · rw [show n + (N + 1) = n + N + 1 by ring]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    refine le_mul_of_one_le_right (by positivity) ?_
    have : (0 : ℝ) ≤ (n + N : ℕ) := Nat.cast_nonneg _
    linarith

/-- The first decimals of `γ`. -/
theorem gamma_bounds : 1.30692 < gamma ∧ gamma < 1.30694 := by
  constructor
  · rw [← m_neg_iff (by norm_num)]
    refine (m_le_partial (by norm_num) 9).trans_lt ?_
    norm_num [sum_range_succ, Nat.factorial]
  · rw [← m_pos_iff (by norm_num)]
    refine lt_of_lt_of_le ?_ (partial_le_m _ 9)
    norm_num [sum_range_succ, Nat.factorial]

/-- `1 + m(√2) < 1.2104`. -/
theorem m_sqrt_two_lt : m √2 < 0.2104 := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  refine (m_le_partial (by rw [h2]; norm_num) 7).trans_lt ?_
  rw [h2]
  norm_num [sum_range_succ, Nat.factorial]

theorem sqrt_two_gt : (1.41421 : ℝ) < √2 := by
  rw [lt_sqrt (by norm_num)]
  norm_num

/-- `β(√2) = (1 + m(√2)) / √2 < 0.856`. -/
theorem beta_sqrt_two_lt : (1 + m √2) / √2 < 0.856 := by
  rw [div_lt_iff₀ (by positivity)]
  have := m_sqrt_two_lt
  have := sqrt_two_gt
  linarith

/-- `I(√2) < 2.071`. -/
theorem expInt_sqrt_two_lt : expInt √2 < 2.071 := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have h1 : √2 * expInt √2 = m √2 + exp 1 := by rw [m, h2]; norm_num
  have h3 := m_sqrt_two_lt
  have h4 := exp_one_lt_d9
  have h5 := sqrt_two_gt
  by_contra h
  push Not at h
  have := mul_le_mul h5.le h (by norm_num) (sqrt_nonneg _)
  rw [h1] at this
  norm_num at this h3 h4
  linarith

/-- `m(y) ≤ -1 + y²` on `[0, 1]`. -/
theorem m_le_neg_one_add_sq {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : m y ≤ -1 + y ^ 2 := by
  have h := m_le_partial (y := y) (by nlinarith) 0
  norm_num at h
  linarith

end UnknownHorizon
