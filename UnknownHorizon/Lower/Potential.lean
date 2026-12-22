/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Gamma
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The potential of the lower bounds

`G(s, w) = √w m(s/√w)`. One step of the walk loses at most a multiple of `w^(-3/2)` of it,
and the term `- 5/√w` pays for this loss: `G - 5/√w` is below its mean
(`pot_step`).
-/

open Real Set

namespace UnknownHorizon

/-- `G(s, w) = √w m(s/√w)`. -/
noncomputable def pot (s w : ℝ) : ℝ := √w * m (s / √w)

/-- `m(y + h) + m(y - h) - 2 m(y) ≥ h² exp(y²/2)`. -/
theorem m_second_diff (y : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    2 * m y + h ^ 2 * exp (y ^ 2 / 2) ≤ m (y + h) + m (y - h) := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x => y + x) 1 x := fun x => (hasDerivAt_id x).const_add y
  have hn : ∀ x : ℝ, HasDerivAt (fun x => y - x) (-1) x := fun x => (hasDerivAt_id x).const_sub y
  -- the second derivatives
  have h2 : ∀ x : ℝ, 2 * exp (y ^ 2 / 2) ≤ exp ((y + x) ^ 2 / 2) + exp ((y - x) ^ 2 / 2) := by
    intro x
    have e1 : exp ((y + x) ^ 2 / 2) = exp (y ^ 2 / 2) * exp (x ^ 2 / 2 + y * x) := by
      rw [← exp_add]; ring_nf
    have e2 : exp ((y - x) ^ 2 / 2) = exp (y ^ 2 / 2) * exp (x ^ 2 / 2 - y * x) := by
      rw [← exp_add]; ring_nf
    rw [e1, e2, ← mul_add]
    have h3 := add_one_le_exp (x ^ 2 / 2 + y * x)
    have h4 := add_one_le_exp (x ^ 2 / 2 - y * x)
    have h5 : 2 ≤ exp (x ^ 2 / 2 + y * x) + exp (x ^ 2 / 2 - y * x) := by nlinarith [sq_nonneg x]
    nlinarith [exp_pos (y ^ 2 / 2)]
  -- the first derivatives
  have h1 : ∀ x : ℝ, 0 ≤ x → 2 * x * exp (y ^ 2 / 2) ≤ expInt (y + x) - expInt (y - x) := by
    intro x hx
    refine le_of_hasDerivAt_le (f := fun x => 2 * x * exp (y ^ 2 / 2))
      (f' := fun _ => 2 * exp (y ^ 2 / 2)) (g := fun x => expInt (y + x) - expInt (y - x))
      (g' := fun x => exp ((y + x) ^ 2 / 2) + exp ((y - x) ^ 2 / 2)) hx (fun x => ?_) (fun x => ?_)
      (by simp) fun x _ _ => h2 x
    · simpa using ((hasDerivAt_id x).const_mul 2).mul_const (exp (y ^ 2 / 2))
    · have := ((hasDerivAt_expInt (y + x)).comp x (hp x)).sub
        ((hasDerivAt_expInt (y - x)).comp x (hn x))
      exact this.congr_deriv (by ring)
  refine le_of_hasDerivAt_le (f := fun x => 2 * m y + x ^ 2 * exp (y ^ 2 / 2))
    (f' := fun x => 2 * x * exp (y ^ 2 / 2)) (g := fun x => m (y + x) + m (y - x))
    (g' := fun x => expInt (y + x) - expInt (y - x)) hh (fun x => ?_) (fun x => ?_)
    (by simp [two_mul]) fun x hx _ => h1 x hx.le
  · have := ((hasDerivAt_pow 2 x).mul_const (exp (y ^ 2 / 2))).const_add (2 * m y)
    simpa using this
  · have := ((hasDerivAt_m (y + x)).comp x (hp x)).add ((hasDerivAt_m (y - x)).comp x (hn x))
    exact this.congr_deriv (by ring)

theorem hasDerivAt_pot (s : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (pot s) (-(exp ((s / √w) ^ 2 / 2) / (2 * √w))) w := by
  have hr : 0 < √w := sqrt_pos.2 hw
  have h1 := hasDerivAt_sqrt hw.ne'
  have h2 := h1.fun_inv hr.ne'
  have h3 : HasDerivAt (fun w => s / √w) (s * (-(1 / (2 * √w)) / √w ^ 2)) w := h2.const_mul s
  have h4 := h1.mul ((hasDerivAt_m (s / √w)).comp w h3)
  refine h4.congr_deriv ?_
  simp only [Function.comp, m]
  field_simp
  ring

/-- One step of the walk, for `|s| ≤ √2 √w`. -/
theorem pot_step {s w : ℝ} (hw : 0 < w) (hs : s ^ 2 ≤ 2 * w) :
    pot s w - 5 / √w ≤ ((pot (s + 1) (w + 1) - 5 / √(w + 1))
      + (pot (s - 1) (w + 1) - 5 / √(w + 1))) / 2 := by
  have hr : 0 < √w := sqrt_pos.2 hw
  have hr' : 0 < √(w + 1) := sqrt_pos.2 (by linarith)
  have e : √w ^ 2 = w := sq_sqrt hw.le
  have e' : √(w + 1) ^ 2 = w + 1 := sq_sqrt (by linarith)
  have hle : √w ≤ √(w + 1) := sqrt_le_sqrt (by linarith)
  -- the mean of the increments `± 1` at the clock `w + 1`
  have h1 : 2 * pot s (w + 1) + exp ((s / √(w + 1)) ^ 2 / 2) / √(w + 1)
      ≤ pot (s + 1) (w + 1) + pot (s - 1) (w + 1) := by
    have h := mul_le_mul_of_nonneg_left (m_second_diff (s / √(w + 1)) (h := 1 / √(w + 1))
      (by positivity)) hr'.le
    rw [← add_div, ← sub_div, mul_add _ (m _)] at h
    refine le_trans (le_of_eq ?_) h
    rw [pot]
    field_simp
  -- the time derivative
  have h2 : pot s w - exp ((s / √w) ^ 2 / 2) / (2 * √w) ≤ pot s (w + 1) := by
    obtain ⟨ξ, ⟨x1, x2⟩, hx⟩ := exists_hasDerivAt_eq_slope (pot s)
      (fun w => -(exp ((s / √w) ^ 2 / 2) / (2 * √w))) (lt_add_one w)
      (fun x hx => (hasDerivAt_pot s (hw.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_pot s (hw.trans hx.1))
    rw [add_sub_cancel_left, div_one] at hx
    have h3 : √w ≤ √ξ := sqrt_le_sqrt x1.le
    have h4 : exp ((s / √ξ) ^ 2 / 2) / (2 * √ξ) ≤ exp ((s / √w) ^ 2 / 2) / (2 * √w) := by
      rw [div_pow, div_pow]
      gcongr
    linarith
  -- the two exponentials
  have h3 : exp ((s / √w) ^ 2 / 2) * (1 - 1 / (w + 1)) ≤ exp ((s / √(w + 1)) ^ 2 / 2) := by
    have h4 : (s / √w) ^ 2 / 2 - 1 / (w + 1) ≤ (s / √(w + 1)) ^ 2 / 2 := by
      rw [div_pow, div_pow, e, e']
      have : s ^ 2 / w - s ^ 2 / (w + 1) = s ^ 2 / w * (1 / (w + 1)) := by field_simp; ring
      have h5 : s ^ 2 / w ≤ 2 := by rwa [div_le_iff₀ hw]
      have h6 : s ^ 2 / w * (1 / (w + 1)) ≤ 2 * (1 / (w + 1)) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      linarith
    refine le_trans ?_ (exp_le_exp.2 h4)
    have h5 := add_one_le_exp (-(1 / (w + 1)))
    have h6 := mul_le_mul_of_nonneg_left h5 (exp_pos ((s / √w) ^ 2 / 2)).le
    rw [← exp_add, ← sub_eq_add_neg, neg_add_eq_sub] at h6
    exact h6
  have h4 : exp ((s / √w) ^ 2 / 2) ≤ 3 := by
    refine (exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans (exp_one_lt_d9.le.trans (by norm_num))
    rw [div_pow, e, div_div, div_le_one (by positivity)]
    linarith
  -- `1/r'³ ≤ 2 (1/r - 1/r')`
  have h5 : 1 / √(w + 1) * (1 / (w + 1)) ≤ 2 * (1 / √w - 1 / √(w + 1)) := by
    have h6 : 1 / √w - 1 / √(w + 1) = 1 / (√w * √(w + 1) * (√w + √(w + 1))) := by
      have : (√(w + 1) - √w) * (√w + √(w + 1)) = 1 := by nlinarith
      rw [eq_div_iff (by positivity)]
      field_simp
      linarith
    have h8 : 1 / √(w + 1) * (1 / (w + 1)) = 1 / √(w + 1) ^ 3 := by
      rw [one_div_mul_one_div, pow_succ', e']
    have h7 : √w * √(w + 1) * (√w + √(w + 1)) ≤ 2 * √(w + 1) ^ 3 := by
      have : √w * √(w + 1) * (√w + √(w + 1)) ≤ √(w + 1) * √(w + 1) * (√(w + 1) + √(w + 1)) := by
        gcongr
      refine this.trans (le_of_eq (by ring))
    rw [h6, h8, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h7
  have h6 : 0 ≤ 1 / √w - 1 / √(w + 1) := by
    have : 0 < 1 / √(w + 1) * (1 / (w + 1)) := by positivity
    linarith
  have h7 : exp ((s / √w) ^ 2 / 2) / √w - exp ((s / √(w + 1)) ^ 2 / 2) / √(w + 1)
      ≤ 9 * (1 / √w - 1 / √(w + 1)) := by
    have h8 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 / √(w + 1))
    set E := exp ((s / √w) ^ 2 / 2)
    have hE : 0 < E := exp_pos _
    have h9 := mul_le_mul_of_nonneg_left h5 hE.le
    have h10 := mul_le_mul_of_nonneg_right h4 h6
    rw [div_eq_mul_one_div E, div_eq_mul_one_div (exp _) √(w + 1)]
    nlinarith
  have h8 : exp ((s / √w) ^ 2 / 2) / (2 * √w) = exp ((s / √w) ^ 2 / 2) / √w / 2 := by
    rw [div_div, mul_comm 2]
  rw [h8] at h2
  rw [div_eq_mul_one_div 5 √w, div_eq_mul_one_div 5 √(w + 1)]
  linarith

/-! ## Bounds of the potential -/

theorem le_pot (s : ℝ) {w : ℝ} (hw : 0 < w) : -√w + s ^ 2 / (2 * √w) ≤ pot s w := by
  have hr : 0 < √w := sqrt_pos.2 hw
  have h := mul_le_mul_of_nonneg_left (neg_one_add_le_m (s / √w)) hr.le
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- Near `0`: `G(s, w) ≤ -√w + 2` for `0 ≤ s ≤ 1 ≤ w`. -/
theorem pot_le_near {s w : ℝ} (hw : 1 ≤ w) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : pot s w ≤ -√w + 2 := by
  have hr : 1 ≤ √w := one_le_sqrt.2 hw
  have hr0 : 0 < √w := by linarith
  have hy0 : 0 ≤ s / √w := by positivity
  have hy1 : s / √w ≤ 1 := (div_le_one hr0).2 (hs1.trans hr)
  have h1 := tangent_le hasDerivAt_m strictMono_expInt.monotone (s / √w) 0
  have h2 : expInt (s / √w) ≤ 2 := by
    refine (strictMono_expInt.monotone hy1).trans ((expInt_le zero_le_one).trans ?_)
    have h4 : exp ((1 : ℝ) ^ 2 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos ((1 : ℝ) ^ 2 / 2), exp_one_lt_d9]
  rw [m_zero] at h1
  have h3 : m (s / √w) ≤ -1 + s / √w * 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
  have h5 : √w * (-1 + s / √w * 2) = -√w + 2 * s := by field_simp
  rw [pot]
  linarith

/-- After the exit at `b √w`: `G(s, w) ≤ m(b) √w + I(b + 1)` for `0 ≤ s ≤ b √w + 1`, `w ≥ 1`. -/
theorem pot_le_far {s w b : ℝ} (hw : 1 ≤ w) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs : s ≤ b * √w + 1) :
    pot s w ≤ m b * √w + expInt (b + 1) := by
  have hr : 1 ≤ √w := one_le_sqrt.2 hw
  have hr0 : 0 < √w := by linarith
  have h1 : s / √w ≤ b + 1 / √w := by
    rw [div_le_iff₀ hr0, add_mul, one_div_mul_cancel hr0.ne']
    exact hs
  have h2 : m (s / √w) ≤ m (b + 1 / √w) :=
    strictMonoOn_m.monotoneOn (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) h1
  have h3 := tangent_le hasDerivAt_m strictMono_expInt.monotone (b + 1 / √w) b
  have h4 : expInt (b + 1 / √w) ≤ expInt (b + 1) := by
    refine strictMono_expInt.monotone ?_
    have := (div_le_one hr0).2 hr
    linarith
  have h5 : 1 / √w * expInt (b + 1 / √w) ≤ 1 / √w * expInt (b + 1) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : m (s / √w) ≤ m b + 1 / √w * expInt (b + 1) := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 hr0.le
  rw [pot]
  refine h7.trans (le_of_eq ?_)
  field_simp

end UnknownHorizon
