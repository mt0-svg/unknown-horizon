/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.ManyTree
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# Many experts: the price is asymptotic to `√(log k / 2)`

With `l = log k`, the price of `k ≥ 2` experts is between `√(l / 2) (1 - 5 (1 + log l) / l)` and
`√(log (3 k (1 + l)) / 2)`. The upper bound is `λ(k - 1) / 2`, with a lower bound of `m` by its series; the lower bound
is `tree_le_expertPrice` with `n = ⌈l^(3/2)⌉²`.
-/

open Real Finset Filter UnknownHorizon
open scoped Topology

namespace HorizonPrices

/-! ## The upper bound -/

theorem exp_le_m (y : ℝ) :
    exp (y ^ 2 / 2) - 1 - y ^ 2 / 2 + 3 * (y ^ 2 / 2) ^ 2 / 2 ≤ 2 * (y ^ 2 / 2) * (m y + 1) := by
  have h1 := ((hasSum_nat_add_iff' 1).2 (hasSum_m y)).mul_left (2 * (y ^ 2 / 2))
  have h2 := (hasSum_nat_add_iff' 3).2 (hasSum_exp (y ^ 2 / 2))
  have hx : 0 ≤ y ^ 2 / 2 := by positivity
  generalize y ^ 2 / 2 = x at *
  have h3 := hasSum_le (fun i => ?_) h2 h1
  · simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h3
    norm_num at h3
    linarith
  · have e : 2 * x * (x ^ (i + 1 + 1) / (((i + 1 + 1).factorial : ℝ) * (2 * (i + 1 : ℕ) + 1)))
        = x ^ (i + 3) / ((i + 2).factorial * ((2 * i + 3) / 2)) := by
      push_cast
      field_simp
      ring
    rw [e, Nat.factorial_succ (i + 2)]
    push_cast
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (by positivity)

/-- **Many experts, upper bound**, for every `k ≥ 2`. -/
theorem expertPrice_le_sqrt_log {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k ≤ ((√(log (3 * k * (1 + log k)) / 2) : ℝ) : EReal) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl : 1 / 2 < log k := by linarith [log_le_log two_pos hk2, log_two_gt_d9]
  obtain ⟨v, hv⟩ : ∃ v, v = 3 * (1 + log k) := ⟨_, rfl⟩
  have hv0 : 0 < v := by linarith
  have h1 : 1 ≤ log v := by
    rw [le_log_iff_exp_le hv0]
    linarith [exp_one_lt_d9]
  have h2 : 2 * log v ≤ 3 + log k := by
    have h3 := log_le_sub_one_of_pos (by positivity : 0 < v / 6)
    have h4 : log 6 = log 2 + log 3 := by
      rw [← log_mul two_ne_zero three_ne_zero]
      norm_num
    rw [log_div hv0.ne' (by norm_num), h4] at h3
    linarith [log_two_lt_d9, log_three_lt_d9]
  obtain ⟨x, hx⟩ : ∃ x, x = log (k * v) := ⟨_, rfl⟩
  have hx1 : x = log k + log v := by rw [hx, log_mul hk0.ne' hv0.ne']
  have hx2 : exp x = k * v := by rw [hx, exp_log (by positivity)]
  rw [show 3 * (k : ℝ) * (1 + log k) = k * v by rw [hv]; ring, ← hx]
  have hy : √(2 * x) ^ 2 / 2 = x := by
    rw [sq_sqrt (by linarith)]
    ring
  have h5 := exp_le_m √(2 * x)
  rw [hy, hx2] at h5
  have h6 : (k : ℝ) - 1 ≤ m √(2 * x) := by
    have h7 := mul_le_mul_of_nonneg_left (by linarith : 2 * x ≤ v) hk0.le
    have h8 : 0 ≤ (x - 3 / 2) * (x + 3 / 2) := mul_nonneg (by linarith) (by linarith)
    have h9 : x * (2 * k) ≤ x * (2 * (m √(2 * x) + 1)) := by nlinarith
    linarith [le_of_mul_le_mul_left h9 (by linarith)]
  have h7 : lam (k - 1) ≤ √(2 * x) := by
    by_contra h
    rw [not_le, lt_lam_iff (by linarith) (sqrt_nonneg _)] at h
    linarith
  refine (expertPrice_bounds hk).2.trans (EReal.coe_le_coe_iff.2 ?_)
  rw [show x / 2 = 2 * x / 2 ^ 2 by ring, sqrt_div (by linarith), sqrt_sq two_pos.le]
  linarith [expertBeta_le hk]

/-! ## The lower bound -/

/-- The numbers of the lower bound: `x² = l - 5 log l - 4`, `M ≈ l^(3/2)`, `j ≈ x M`. -/
theorem exists_params {k l : ℝ} (hl : l = log k) (hk : 0 < k) (hl8 : 8 < l) (h0 : 5 * (1 + log l) < l) :
    ∃ M j : ℕ, 0 < M ∧ j < M ^ 2 ∧
      √l * (1 - 5 * (1 + log l) / l) * M ≤ j - 4 * ((M ^ 2 : ℕ) : ℝ) ^ 2 / k * exp ((j : ℝ) ^ 2 / ((M ^ 2 : ℕ) - j)) := by
  have hl0 : 0 < l := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = √l := ⟨_, rfl⟩
  have hs2 : s ^ 2 = l := by rw [hs, sq_sqrt hl0.le]
  have hs1 : 2 < s := by rw [hs, lt_sqrt two_pos.le]; linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = √(l - 5 * log l - 4) := ⟨_, rfl⟩
  have hx2 : x ^ 2 = l - 5 * log l - 4 := by rw [hx, sq_sqrt (by linarith)]
  have hx0 : 0 ≤ x := hx ▸ sqrt_nonneg _
  have hlog : 0 ≤ log l := log_nonneg (by linarith)
  have hxs : x ≤ s := by rw [hx, hs]; exact sqrt_le_sqrt (by linarith)
  have hs3 : s ^ 3 = l * s := by rw [← hs2]; ring
  have hs4 : 8 * s ≤ s ^ 3 := by rw [hs3]; exact mul_le_mul_of_nonneg_right hl8.le hs0.le
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈s ^ 3⌉₊ := ⟨_, rfl⟩
  have hM1 : s ^ 3 ≤ M := hM ▸ Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 17 / 16 * s ^ 3 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ s ^ 3)).le
    rw [← hM] at this
    linarith
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨j, hj⟩ : ∃ j, j = ⌊x * M⌋₊ := ⟨_, rfl⟩
  have hj1 : (j : ℝ) ≤ x * M := hj ▸ Nat.floor_le (by positivity)
  have hj2 : x * M ≤ j + 1 := hj ▸ (Nat.lt_floor_add_one _).le
  have hj3 : (j : ℝ) < (M : ℝ) ^ 2 := by nlinarith
  refine ⟨M, j, by exact_mod_cast hM0, by exact_mod_cast hj3, ?_⟩
  push_cast
  -- the exponent
  have h1 : (j : ℝ) ^ 2 / (M ^ 2 - j) ≤ x ^ 2 + 8 / 7 := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : (j : ℝ) ^ 2 ≤ (x * M) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hj1 2
    have h3 : (x ^ 2 + 8 / 7) * j ≤ (x ^ 2 + 8 / 7) * (x * M) := mul_le_mul_of_nonneg_left hj1 (by positivity)
    have h4 : x ^ 3 + 8 / 7 * x ≤ 8 / 7 * M := by linarith [pow_le_pow_left₀ hx0 hxs 3]
    have h5 := mul_le_mul_of_nonneg_right h4 hM0.le
    linarith
  have h2 : exp (x ^ 2 + 8 / 7) * (7 * l ^ 5) ≤ k := by
    have h3 : exp (x ^ 2 + 8 / 7) * (exp (20 / 7) * l ^ 5) = k := by
      have h4 : l ^ 5 = exp (5 * log l) := by
        rw [← exp_log hl0, ← exp_nat_mul, exp_log hl0]
        norm_num
      rw [h4, ← exp_add, ← exp_add, hx2]
      rw [show l - 5 * log l - 4 + 8 / 7 + (20 / 7 + 5 * log l) = l by ring, hl, exp_log hk]
    have h5 : 7 ≤ exp (20 / 7) := by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20 / 7)]
    calc exp (x ^ 2 + 8 / 7) * (7 * l ^ 5) ≤ exp (x ^ 2 + 8 / 7) * (exp (20 / 7) * l ^ 5) := by gcongr
      _ = k := h3
  have h3 : 4 * ((M : ℝ) ^ 2) ^ 2 / k * exp ((j : ℝ) ^ 2 / (M ^ 2 - j)) ≤ M * (4 / 5 / s) := by
    have h4 := (mul_le_mul_of_nonneg_right (exp_le_exp.2 h1) (by positivity : 0 ≤ 7 * l ^ 5)).trans h2
    have h5 : (M : ℝ) ^ 3 ≤ (17 / 16 * s ^ 3) ^ 3 := pow_le_pow_left₀ hM0.le hM2 3
    have h6 : l ^ 5 = s ^ 10 := by rw [← hs2]; ring
    rw [h6] at h4
    set E := exp ((j : ℝ) ^ 2 / (M ^ 2 - j))
    have hE : 0 < E := exp_pos _
    have h7 : 4 * (M : ℝ) ^ 3 * E * s ≤ 4 / 5 * k := by
      have h8 : 4 * (M : ℝ) ^ 3 * E * s ≤ 4 * (17 / 16 * s ^ 3) ^ 3 * E * s := by gcongr
      have h9 : 0 ≤ E * s ^ 10 := by positivity
      nlinarith
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hk hs0]
    have h8 := mul_le_mul_of_nonneg_left h7 hM0.le
    linarith
  -- the sum
  have h4 : s - (5 * log l + 4) / s ≤ x := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs0]
    nlinarith
  have h5 : 1 ≤ M * (1 / 8 / s) := by
    rw [mul_div_assoc', le_div_iff₀ hs0]
    linarith
  have h6 : √l * (1 - 5 * (1 + log l) / l) = s - (5 * log l + 4) / s - 1 / 8 / s - 7 / 8 / s := by
    rw [← hs, ← hs2]
    field_simp
    ring
  have h7 : (4 / 5 : ℝ) / s ≤ 7 / 8 / s := div_le_div_of_nonneg_right (by norm_num) hs0.le
  have h8 := mul_le_mul_of_nonneg_right h4 hM0.le
  have h9 := mul_le_mul_of_nonneg_left h7 hM0.le
  rw [h6]
  linarith

/-- **Many experts, lower bound**, for every `k ≥ 2`. The left side is negative when `log k < 19`. -/
theorem sqrt_log_le_expertPrice {k : ℕ} (hk : 2 ≤ k) :
    ((√(log k / 2) * (1 - 5 * (1 + log (log k)) / log k) : ℝ) : EReal) ≤ expertPrice k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl : 69 / 100 < log k := by linarith [log_le_log two_pos hk2, log_two_gt_d9]
  obtain ⟨l, hl'⟩ : ∃ l, l = log k := ⟨_, rfl⟩
  rw [← hl'] at hl ⊢
  have hl0 : 0 < l := by linarith
  rcases le_or_gt l (5 * (1 + log l)) with h0 | h0
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (expertPrice_bounds hk).1
    refine (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (sub_nonpos.2 ((one_le_div hl0).2 h0))).trans ?_
    exact div_nonneg (mul_nonneg gamma_pos.le (by linarith)) hk0.le
  have hl8 : 8 < l := by
    by_contra h
    have h1 := one_sub_inv_le_log_of_pos hl0
    have h2 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0.ne'
    nlinarith
  obtain ⟨M, j, hM, hj, h⟩ := exists_params hl' hk0 hl8 h0
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (tree_le_expertPrice hk hj)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : √(2 * ((M ^ 2 : ℕ) : ℝ)) = √2 * M := by
    rw [Nat.cast_pow, sqrt_mul two_pos.le, sqrt_sq hM0.le]
  rw [h1, le_div_iff₀ (by positivity), sqrt_div hl0.le]
  refine le_trans (le_of_eq ?_) h
  field_simp

/-! ## The limit -/

theorem tendsto_lower : Tendsto (fun l : ℝ => 1 - 5 * (1 + log l) / l) atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero.add (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)).const_mul 5).const_sub 1
  rw [add_zero, mul_zero, sub_zero] at h
  exact h.congr fun l => by ring

theorem tendsto_upper : Tendsto (fun l : ℝ => √(1 + (log 3 + log (1 + l)) / l)) atTop (𝓝 1) := by
  have h1 := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  have h2 := (((tendsto_inv_atTop_zero.const_mul (log 3)).add h1).const_add 1).sqrt
  rw [mul_zero, add_zero, add_zero, sqrt_one] at h2
  refine h2.congr fun l => congrArg _ ?_
  simp only [Function.comp_apply, id]
  ring

/-- **The price of `k` experts is asymptotic to `√(log k / 2)`.** -/
theorem expertPrice_tendsto :
    Tendsto (fun k : ℕ => expertPrice k / ((√(log k / 2) : ℝ) : EReal)) atTop (𝓝 1) := by
  have hl : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (continuous_coe_real_ereal.tendsto 1).comp (tendsto_lower.comp hl)
  have h2 := (continuous_coe_real_ereal.tendsto 1).comp (tendsto_upper.comp hl)
  rw [EReal.coe_one] at h1 h2
  have h3 : ∀ k : ℕ, 2 ≤ k → 0 < log (k : ℝ) := fun k hk => log_pos (by exact_mod_cast hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;> filter_upwards [eventually_ge_atTop 2] with k hk
  · have h4 := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 (sqrt_nonneg (log k / 2)))
      (sqrt_log_le_expertPrice hk)
    rwa [← EReal.coe_div, mul_div_cancel_left₀ _ (sqrt_pos.2 (half_pos (h3 k hk))).ne'] at h4
  · have h4 := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 (sqrt_nonneg (log k / 2)))
      (expertPrice_le_sqrt_log hk)
    have h5 := h3 k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    refine h4.trans (le_of_eq ?_)
    rw [← EReal.coe_div, ← sqrt_div' _ (half_pos h5).le]
    simp only [Function.comp_apply]
    rw [show 3 * (k : ℝ) * (1 + log k) = k * (3 * (1 + log k)) by ring, log_mul hk0.ne' (by positivity),
      log_mul three_ne_zero (by positivity)]
    congr 2
    field_simp

end HorizonPrices
