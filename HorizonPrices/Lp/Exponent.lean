/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Ell
public import HorizonPrices.Lp.PowerMean
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The exponent `3/2` of the defect

`ω(D) - γ ≤ (D - 1)^(3/2)` for `1 ≤ D ≤ 2` (`omega_sub_gamma`), the defect of `ℓ_p` is
between `0.69 (2/p - 1)` and `2/p - 1`, so the price of `ℓ_p` is at most `γ + 10 κ^(3/2)`, and `κ → 0` when `p → 2`.
-/

open Real Set Filter Topology UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

/-! ## `ω(D)` near `D = 1` -/

theorem exp_half_sq_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : exp (u ^ 2 / 2) ≤ 1 + u ^ 2 := by
  have hu : u ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  set x := u ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h2 : exp x * (1 - x) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg x) (exp_pos x).le
    rwa [← exp_add, add_neg_cancel, exp_zero] at h3
  have e : 1 + u ^ 2 = 1 + 2 * x := by rw [hx]; ring
  rw [e]
  refine le_of_mul_le_mul_right (h2.trans ?_) (by linarith : 0 < 1 - x)
  have h4 : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
  linarith

/-- `m(ω(D)) / ω(D)` as a function of `y₀ = √(D - 1)`. -/
noncomputable def excess (y : ℝ) : ℝ := expInt y - y * exp (y ^ 2 / 2) / (1 + y ^ 2)

theorem hasDerivAt_excess (y : ℝ) :
    HasDerivAt excess (2 * y ^ 2 * (exp (y ^ 2 / 2) / (1 + y ^ 2) ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by simpa using (hasDerivAt_pow 2 y).const_add 1
  have h2 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_expInt y).fun_sub (((hasDerivAt_id y).fun_mul (hasDerivAt_exp_sq y)).fun_div h1 h2)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem excess_zero : excess 0 = 0 := by simp [excess]

theorem excess_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ excess y := by
  have h : Monotone excess := monotone_of_deriv_nonneg (fun y => (hasDerivAt_excess y).differentiableAt) fun y => by
    rw [(hasDerivAt_excess y).deriv]
    positivity
  rw [← excess_zero]
  exact h hy

theorem excess_le {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : excess y ≤ 2 / 3 * y ^ 3 := by
  have hd : ∀ y, HasDerivAt (fun y => 2 / 3 * y ^ 3 - excess y)
      (2 * y ^ 2 - 2 * y ^ 2 * (exp (y ^ 2 / 2) / (1 + y ^ 2) ^ 2)) y := fun y => by
    refine (((hasDerivAt_pow 3 y).const_mul (2 / 3)).fun_sub (hasDerivAt_excess y)).congr_deriv ?_
    push_cast
    ring
  have h : MonotoneOn (fun y => 2 / 3 * y ^ 3 - excess y) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have h1 : exp (y ^ 2 / 2) / (1 + y ^ 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine (exp_half_sq_le hy.1.le hy.2.le).trans ?_
      have : 1 ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
      exact le_self_pow₀ this two_ne_zero
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * y ^ 2)
    linarith
  have h1 := h ⟨le_rfl, zero_le_one⟩ ⟨hy, hy1⟩ hy
  simp only [excess_zero] at h1
  norm_num at h1
  linarith

theorem m_omega {D : ℝ} (hD : 1 ≤ D) : m (omega D) = excess √(D - 1) * omega D := by
  have hA := psiA_pos hD
  have h1 := (omega_mem hD).2
  have h2 := psiA_mul_exp D
  have h3 : 1 + √(D - 1) ^ 2 = D := by rw [y₀_sq hD]; ring
  have hD0 : D ≠ 0 := by linarith
  have h4 : psiA D * (√(D - 1) * exp (√(D - 1) ^ 2 / 2) / D) = √(D - 1) := by
    field_simp
    linear_combination √(D - 1) * h2
  refine mul_left_cancel₀ hA.ne' ?_
  rw [psi, psiB] at h1
  rw [excess, h3]
  linear_combination h1 + omega D * h4

/-- `I(γ) ≥ (2/3)(1 + γ)`. -/
theorem le_expInt_gamma : 2 / 3 * (1 + gamma) ≤ expInt gamma := by
  have hγ := gamma_pos
  have h1 := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ gamma ^ 2 / 2)
  have h2 := gamma_mul_expInt
  refine le_of_mul_le_mul_left ?_ hγ
  rw [h2]
  refine le_trans ?_ h1
  nlinarith [sq_nonneg (gamma ^ 2 - 169 / 100), sq_nonneg (gamma - 13 / 10)]

theorem omega_sub_gamma {D : ℝ} (h1 : 1 ≤ D) (h2 : D ≤ 2) :
    gamma ≤ omega D ∧ omega D - gamma ≤ (D - 1) ^ (3 / 2 : ℝ) := by
  have hγ := gamma_pos
  have hω := omega_pos h1
  set y := √(D - 1) with hy
  have hy0 : 0 ≤ y := sqrt_nonneg _
  have hy1 : y ≤ 1 := sqrt_le_one.2 (by linarith)
  have e : (D - 1) ^ (3 / 2 : ℝ) = y ^ 3 := by
    rw [hy, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by linarith)]
    norm_num
  have h3 := m_omega h1
  have h4 := excess_nonneg hy0
  have h5 := excess_le hy0 hy1
  rw [← hy] at h3
  have hge : gamma ≤ omega D := by
    by_contra h
    have h6 := (m_neg_iff hω.le).2 (not_le.1 h)
    rw [h3] at h6
    exact absurd h6 (not_lt.2 (mul_nonneg h4 hω.le))
  refine ⟨hge, ?_⟩
  rw [e]
  have h6 := tangent_le hasDerivAt_m strictMono_expInt.monotone gamma (omega D)
  rw [m_gamma, zero_add, h3] at h6
  have hδ : 0 ≤ omega D - gamma := by linarith
  have h7 := mul_le_mul_of_nonneg_right le_expInt_gamma hδ
  have h8 := mul_le_mul_of_nonneg_right h5 hω.le
  have h9 : y ^ 3 * (omega D - gamma) ≤ 1 * (omega D - gamma) :=
    mul_le_mul_of_nonneg_right (pow_le_one₀ hy0 hy1) hδ
  refine le_of_mul_le_mul_left ?_ hγ
  linarith

/-! ## The defect of `ℓ_p` -/

section Defect

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p.toReal) (h2 : p.toReal ≤ 2)
include h1 h2

theorem ell_defect_le : defect (Ell p) ≤ 2 / p.toReal - 1 := by
  have hP : 0 < p.toReal := by linarith
  have key : ∀ u v : Ell p, ‖u + v‖ ^ 2 + (p.toReal - 1) * ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    have h3 := (ell_C h1 h2 (u + v) (u - v)).trans (mean_sq_le hP h2 (norm_nonneg _) (norm_nonneg _))
    have e1 : u + v + (u - v) = (2 : ℝ) • u := by module
    have e2 : u + v - (u - v) = (2 : ℝ) • v := by module
    rw [e1, e2, norm_smul, norm_smul, Real.norm_ofNat, mul_pow, mul_pow] at h3
    linarith
  refine sub_le_sub_right (ciSup_le fun z => ?_) 1
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have h3 := key z.1 z.2
  have h4 := key z.1 (-z.2)
  rw [← sub_eq_add_neg, sub_neg_eq_add, norm_neg] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hP]
  linarith

theorem le_ell_defect : 69 / 100 * (2 / p.toReal - 1) ≤ defect (Ell p) := by
  have hP : 0 < p.toReal := by linarith
  have hp0 : 0 < p := (ENNReal.toReal_pos_iff.1 hP).1
  set x := 2 / p.toReal - 1 with hx
  have hx0 : 0 ≤ x := by
    have : 1 ≤ 2 / p.toReal := (one_le_div hP).2 h2
    linarith
  set u : Ell p := lp.single p 0 (1 : ℝ) with hu
  set v : Ell p := lp.single p 1 (1 : ℝ) with hv
  have nu : ‖u‖ = 1 := by rw [hu, lp.norm_single hp0, norm_one]
  have nv : ‖v‖ = 1 := by rw [hv, lp.norm_single hp0, norm_one]
  -- the norm of a sum of two coordinate vectors with signs
  have hs : ∀ s : ℝ, |s| = 1 → ‖u + s • v‖ ^ 2 = 2 ^ (2 / p.toReal) := fun s hs => by
    have h3 := lp.norm_sum_single hP (fun i : ℕ => if i = 0 then (1 : ℝ) else s) (Finset.range 2)
    have e1 : ∑ i ∈ Finset.range 2, lp.single p i (if i = 0 then (1 : ℝ) else s) = u + s • v := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hu, hv, ← lp.single_smul, smul_eq_mul, mul_one]
      simp
    have e2 : ∑ i ∈ Finset.range 2, ‖(if i = 0 then (1 : ℝ) else s)‖ ^ p.toReal = 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [hs]
      norm_num
    rw [e1, e2] at h3
    have h4 : (‖u + s • v‖ ^ p.toReal) ^ (2 / p.toReal) = ‖u + s • v‖ ^ 2 := by
      rw [← rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hP.ne', rpow_two]
    rw [← h4, h3]
  have n1 : ‖u + v‖ ^ 2 = 2 ^ (2 / p.toReal) := by simpa using hs 1 (by simp)
  have n2 : ‖u - v‖ ^ 2 = 2 ^ (2 / p.toReal) := by simpa [sub_eq_add_neg] using hs (-1) (by simp)
  have h3 := le_ciSup (Gain.defect_bddAbove (gain_norm (Y := Ell p))) ((u, v) : Ell p × Ell p)
  simp only [n1, n2, nu, nv] at h3
  have h4 : (2 : ℝ) ^ (2 / p.toReal) = 2 * 2 ^ x := by
    rw [hx, rpow_sub two_pos, rpow_one]
    ring
  have h5 : 1 + 69 / 100 * x ≤ (2 : ℝ) ^ x := by
    rw [rpow_def_of_pos two_pos]
    have h6 := add_one_le_exp (log 2 * x)
    have h7 := mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9] : 69 / 100 ≤ log 2) hx0
    linarith
  rw [h4] at h3
  have e : defect (Ell p) = (⨆ z : Ell p × Ell p, (‖z.1 + z.2‖ ^ 2 + ‖z.1 - z.2‖ ^ 2)
    / (2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2)) - 1 := rfl
  rw [e]
  norm_num at h3
  linarith

end Defect

/-- `ω(1/(p - 1)) ≤ γ + 10 κ^(3/2)` for `3/2 ≤ p ≤ 2`. -/
theorem omega_le_defect {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 3 / 2 ≤ p.toReal) (h2 : p.toReal ≤ 2) :
    omega (1 / (p.toReal - 1)) ≤ gamma + 10 * defect (Ell p) ^ (3 / 2 : ℝ) := by
  have hP : 0 < p.toReal := by linarith
  have hP1 : 0 < p.toReal - 1 := by linarith
  have hd := le_ell_defect (p := p) (by linarith) h2
  set k := defect (Ell p) with hk
  set P := p.toReal with hPdef
  have hD1 : 1 ≤ 1 / (P - 1) := (one_le_div hP1).2 (by linarith)
  have hD2 : 1 / (P - 1) ≤ 2 := by rw [div_le_iff₀ hP1]; linarith
  have h3 := (omega_sub_gamma hD1 hD2).2
  have hx : 0 ≤ 2 / P - 1 := by
    have : 1 ≤ 2 / P := (one_le_div hP).2 h2
    linarith
  have h4 : 1 / (P - 1) - 1 ≤ 3 * (2 / P - 1) := by
    have e1 : 1 / (P - 1) - 1 = (2 - P) / (P - 1) := by field_simp; ring
    have e2 : 3 * (2 / P - 1) = 3 * (2 - P) / P := by field_simp
    rw [e1, e2, div_le_div_iff₀ hP1 hP]
    have := mul_nonneg (by linarith : 0 ≤ 2 - P) (by linarith : 0 ≤ 2 * P - 3)
    linarith
  have hk0 : 0 ≤ k := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 69 / 100) hx]
  have h5 : 1 / (P - 1) - 1 ≤ 22 / 5 * k := by linarith
  have h6 := rpow_le_rpow (by linarith) h5 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [mul_rpow (by norm_num) hk0] at h6
  have h7 : (22 / 5 : ℝ) ^ (3 / 2 : ℝ) ≤ 10 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [← rpow_natCast, ← rpow_mul (by norm_num), show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      rpow_natCast]
    norm_num
  have h8 := mul_le_mul_of_nonneg_right h7 (rpow_nonneg hk0 (3 / 2))
  linarith

theorem ell_price_le_defect {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 3 / 2 ≤ p) (h2 : p ≤ 2) :
    price (Ell p) ≤ ((gamma + 10 * defect (Ell p) ^ (3 / 2 : ℝ) : ℝ) : EReal) := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) h2
  have h3 : (1 : ℝ≥0∞) < 3 / 2 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h4 : 3 / 2 ≤ p.toReal := by
    have h := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hp h1) hp).2 h1
    simpa using h
  rw [price_ell (h3.trans_le h1) h2]
  exact EReal.coe_le_coe_iff.2 (omega_le_defect h4 (toReal_mem (h3.trans_le h1) h2).2)

theorem defect_exponent_optimal {a θ : ℝ} (ha : 0 < a) (hθ : θ < 3 / 2) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p < 2 ∧
      price (Ell p) < ((gamma + a * defect (Ell p) ^ θ : ℝ) : EReal) := by
  set s := 3 / 2 - θ with hs
  have hs0 : 0 < s := by linarith
  -- `x = 2/p - 1`
  set x := min (1 / 3) ((a / 20) ^ (1 / s)) with hx
  have hx0 : 0 < x := lt_min (by norm_num) (by positivity)
  have hx1 : x ≤ 1 / 3 := min_le_left _ _
  have hxs : x ^ s ≤ a / 20 := by
    have h := rpow_le_rpow hx0.le (min_le_right (1 / 3) ((a / 20) ^ (1 / s))) hs0.le
    rwa [← rpow_mul (by positivity), one_div_mul_cancel hs0.ne', rpow_one] at h
  set P := 2 / (1 + x) with hP
  have hP1 : 3 / 2 ≤ P := by rw [hP, le_div_iff₀ (by linarith)]; linarith
  have hP2 : P < 2 := by rw [hP, div_lt_iff₀ (by linarith)]; linarith
  have hp1 : 1 < ENNReal.ofReal P := by rw [ENNReal.one_lt_ofReal]; linarith
  have hp2 : ENNReal.ofReal P < 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 hP2
  have hF : Fact (1 ≤ ENNReal.ofReal P) := ⟨hp1.le⟩
  have e : (ENNReal.ofReal P).toReal = P := ENNReal.toReal_ofReal (by linarith)
  have ex : 2 / P - 1 = x := by rw [hP]; field_simp; ring
  refine ⟨ENNReal.ofReal P, hF, hp1, hp2, ?_⟩
  have h1 := omega_le_defect (p := ENNReal.ofReal P) (by rw [e]; exact hP1) (by rw [e]; exact hP2.le)
  have h2 := ell_defect_le (p := ENNReal.ofReal P) (by rw [e]; linarith) (by rw [e]; exact hP2.le)
  have h3 := le_ell_defect (p := ENNReal.ofReal P) (by rw [e]; linarith) (by rw [e]; exact hP2.le)
  rw [price_ell hp1 hp2.le]
  refine EReal.coe_lt_coe_iff.2 (h1.trans_lt ?_)
  rw [e, ex] at h2 h3
  set k := defect (Ell (ENNReal.ofReal P)) with hk
  have hk0 : 0 < k := by linarith
  have h4 : k ^ (3 / 2 : ℝ) = k ^ θ * k ^ s := by
    rw [← rpow_add hk0]
    congr 1
    rw [hs]
    ring
  have h5 : 0 < k ^ θ := rpow_pos_of_pos hk0 θ
  have h6 : k ^ s ≤ a / 20 := (rpow_le_rpow hk0.le h2 hs0.le).trans hxs
  have h7 := mul_le_mul_of_nonneg_left h6 h5.le
  have h8 := mul_pos ha h5
  rw [h4]
  linarith

end HorizonPrices
