/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The mean of order `q` of `|r + a|` and `|r - a|`

This is the norm in `ℓ_q` of `S + a σ S / r`, when `r` is the norm of `S` and `σ` is a sign
independent of `S`. Its square is `r² + (q - 1) a² + o(a²)`.
-/

open Real Set Filter Topology

namespace HorizonPrices

/-- `((|r + a|^q + |r - a|^q) / 2)^(1/q)`. -/
noncomputable def mean2 (q r a : ℝ) : ℝ := ((|r + a| ^ q + |r - a| ^ q) / 2) ^ (1 / q)

variable {q : ℝ}

theorem mean2_nonneg (q r a : ℝ) : 0 ≤ mean2 q r a := by unfold mean2; positivity

theorem mean2_zero (hq : 0 < q) (a : ℝ) : mean2 q 0 a = |a| := by
  rw [mean2, zero_add, zero_sub, abs_neg, add_self_div_two, ← rpow_mul (abs_nonneg a), mul_one_div_cancel hq.ne',
    rpow_one]

theorem mean2_smul (hq : 0 < q) {l : ℝ} (hl : 0 ≤ l) (r a : ℝ) : mean2 q (l * r) (l * a) = l * mean2 q r a := by
  have e1 : |l * r + l * a| = l * |r + a| := by rw [← mul_add, abs_mul, abs_of_nonneg hl]
  have e2 : |l * r - l * a| = l * |r - a| := by rw [← mul_sub, abs_mul, abs_of_nonneg hl]
  rw [mean2, e1, e2, mul_rpow hl (abs_nonneg _), mul_rpow hl (abs_nonneg _), ← mul_add, mul_div_assoc,
    mul_rpow (by positivity) (by positivity), ← rpow_mul hl, mul_one_div_cancel hq.ne', rpow_one, mean2]

/-- The mean moves at most as `r`. -/
theorem mean2_lip (hq : 1 ≤ q) (r r' a : ℝ) : mean2 q r a ≤ mean2 q r' a + |r - r'| := by
  have hq0 : 0 < q := by linarith
  have h := Real.Lp_add_le Finset.univ ![r' + a, r' - a] ![r - r', r - r'] hq
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [show r' + a + (r - r') = r + a by ring, show r' - a + (r - r') = r - a by ring] at h
  have hc : (0 : ℝ) ≤ (1 / 2) ^ (1 / q) := by positivity
  have e : ∀ x : ℝ, 0 ≤ x → (x / 2) ^ (1 / q) = (1 / 2) ^ (1 / q) * x ^ (1 / q) := fun x hx => by
    rw [← mul_rpow (by norm_num) hx]
    congr 1
    ring
  have e1 : (1 / 2 : ℝ) ^ (1 / q) * (|r - r'| ^ q + |r - r'| ^ q) ^ (1 / q) = |r - r'| := by
    rw [← e _ (by positivity), add_self_div_two, ← rpow_mul (abs_nonneg _), mul_one_div_cancel hq0.ne', rpow_one]
  have h1 := mul_le_mul_of_nonneg_left h hc
  rw [mul_add, e1, ← e _ (by positivity), ← e _ (by positivity)] at h1
  exact h1

/-- `B(y, a)² = y² + (q - 1) a² + o(a²)`. -/
theorem tendsto_mean2_sq (hq : 1 < q) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun a => (mean2 q y a ^ 2 - y ^ 2) / a ^ 2) (𝓝[>] 0) (𝓝 (q - 1)) := by
  have hq0 : 0 < q := by linarith
  set g : ℝ → ℝ := fun a => ((y + a) ^ q + (y - a) ^ q) / 2 with hg
  set k : ℝ → ℝ := fun a => (y + a) ^ (q - 1) - (y - a) ^ (q - 1) with hk
  have hnear : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 y := Ioo_mem_nhdsGT hy
  have hg0 : g 0 = y ^ q := by simp [hg]
  have hgpos : ∀ a ∈ Ioo 0 y, 0 < g a := fun a ha => by
    have h1 : 0 < y + a := by linarith [ha.1]
    have h2 : 0 < y - a := by linarith [ha.2]
    simp only [hg]
    positivity
  have hdg : ∀ a, |a| < y → HasDerivAt g (q / 2 * k a) a := fun a ha => by
    have h1 : y + a ≠ 0 := (by linarith [neg_abs_le a] : 0 < y + a).ne'
    have h2 : y - a ≠ 0 := (by linarith [le_abs_self a] : 0 < y - a).ne'
    have d1 : HasDerivAt (fun a => (y + a) ^ q) (1 * q * (y + a) ^ (q - 1)) a :=
      ((hasDerivAt_id a).const_add y).rpow_const (Or.inl h1)
    have d2 : HasDerivAt (fun a => (y - a) ^ q) (-1 * q * (y - a) ^ (q - 1)) a :=
      ((hasDerivAt_id a).const_sub y).rpow_const (Or.inl h2)
    refine ((d1.fun_add d2).div_const 2).congr_deriv ?_
    simp only [hk]
    ring
  have hcg : ContinuousAt g 0 := (hdg 0 (by simpa using hy)).continuousAt
  -- the ratio of the derivatives
  have hk1 : Tendsto (fun a => k a / a) (𝓝[>] 0) (𝓝 (2 * (q - 1) * y ^ (q - 2))) := by
    have d1 : HasDerivAt (fun a => (y + a) ^ (q - 1)) (1 * (q - 1) * (y + 0) ^ (q - 1 - 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add y).rpow_const (Or.inl (by simpa using hy.ne'))
    have d2 : HasDerivAt (fun a => (y - a) ^ (q - 1)) (-1 * (q - 1) * (y - 0) ^ (q - 1 - 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub y).rpow_const (Or.inl (by simpa using hy.ne'))
    have d3 : HasDerivAt k (2 * (q - 1) * y ^ (q - 2)) 0 := by
      refine (d1.fun_sub d2).congr_deriv ?_
      rw [add_zero, sub_zero, show q - 1 - 1 = q - 2 by ring]
      ring
    have h1 := (hasDerivAt_iff_tendsto_slope.1 d3).mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
    refine h1.congr fun a => ?_
    have hk0 : k 0 = 0 := by simp [hk]
    rw [slope_def_field, hk0, sub_zero, sub_zero]
  have hgp : Tendsto (fun a => g a ^ (2 / q - 1)) (𝓝[>] 0) (𝓝 (y ^ (2 - q))) := by
    have h1 : ContinuousAt (fun a => g a ^ (2 / q - 1)) 0 :=
      hcg.rpow_const (Or.inl (by rw [hg0]; positivity))
    have h2 : g 0 ^ (2 / q - 1) = y ^ (2 - q) := by
      rw [hg0, ← rpow_mul hy.le]
      congr 1
      field_simp
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  have hsq : ∀ a ∈ Ioo 0 y, mean2 q y a ^ 2 = g a ^ (2 / q) := fun a ha => by
    have h1 : |y + a| = y + a := abs_of_pos (by linarith [ha.1])
    have h2 : |y - a| = y - a := abs_of_pos (by linarith [ha.2])
    rw [mean2, h1, h2, ← rpow_natCast, ← rpow_mul (hgpos a ha).le]
    congr 1
    push_cast
    ring
  have key : Tendsto (fun a => (g a ^ (2 / q) - y ^ 2) / a ^ 2) (𝓝[>] 0) (𝓝 (q - 1)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun a => q / 2 * k a * (2 / q) * g a ^ (2 / q - 1))
      (g' := fun a => 2 * a) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hnear] with a ha
      have ha' : |a| < y := by rw [abs_of_pos ha.1]; exact ha.2
      exact ((hdg a ha').rpow_const (Or.inl (hgpos a ha).ne')).sub_const _
    · filter_upwards with a
      simpa using hasDerivAt_pow 2 a
    · filter_upwards [hnear] with a ha
      have := ha.1
      positivity
    · have h1 : ContinuousAt (fun a => g a ^ (2 / q) - y ^ 2) 0 :=
        (hcg.rpow_const (Or.inr (by positivity))).sub continuousAt_const
      have h2 : g 0 ^ (2 / q) - y ^ 2 = 0 := by
        rw [hg0, ← rpow_mul hy.le, mul_div_cancel₀ _ hq0.ne', rpow_two, sub_self]
      have h3 : Tendsto (fun a => g a ^ (2 / q) - y ^ 2) (𝓝[>] 0) (𝓝 (g 0 ^ (2 / q) - y ^ 2)) :=
        h1.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h2] at h3
    · have h1 : ContinuousAt (fun a : ℝ => a ^ 2) 0 := (continuous_pow 2).continuousAt
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_pow two_ne_zero] at h2
    · have h1 := (hk1.mul hgp).div_const 2
      have e1 : 2 * (q - 1) * y ^ (q - 2) * y ^ (2 - q) / 2 = q - 1 := by
        rw [mul_assoc, ← rpow_add hy, show q - 2 + (2 - q) = 0 by ring, rpow_zero]
        ring
      rw [e1] at h1
      refine h1.congr' ?_
      filter_upwards [hnear] with a ha
      have := ha.1.ne'
      field_simp
  refine key.congr' ?_
  filter_upwards [hnear] with a ha
  rw [hsq a ha]

end HorizonPrices
