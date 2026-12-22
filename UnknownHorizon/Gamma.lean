/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The functions `expInt` and `m`, the constant `γ`

`m(y) = y I(y) - exp(y²/2)` with `m' = I`, `m'' = exp(y²/2)`; the constant `γ` is its only positive zero.
-/

open Real Set

namespace UnknownHorizon

/-! ## Comparison of functions by their derivatives -/

/-- If `f a ≤ g a` and `f' ≤ g'` on `[a, b]` then `f b ≤ g b`. -/
theorem le_of_hasDerivAt_le {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f a ≤ g a)
    (hle : ∀ x, a < x → x < b → f' x ≤ g' x) : f b ≤ g b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact h0
  have hd : ∀ x, HasDerivAt (fun x => g x - f x) (g' x - f' x) x := fun x => (hg x).sub (hf x)
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_slope (fun x => g x - f x) (fun x => g' x - f' x)
    hlt (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have h4 := hle ξ h1 h2
  rw [eq_div_iff (by linarith)] at h3
  nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hab)]

/-- A function with a monotone derivative is above its tangent lines. -/
theorem tangent_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hmono : Monotone f')
    (x y : ℝ) : f x + f' x * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hlt | rfl | hlt
  · obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    have h4 := hmono h1.le
    rw [eq_div_iff (by linarith)] at h3
    nlinarith
  · simp
  · obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    have h4 := hmono h2.le
    rw [eq_div_iff (by linarith)] at h3
    nlinarith

/-! ## `expInt` and `m` -/

/-- `m(y) = y ∫_0^y exp(u²/2) du - exp(y²/2)`. -/
noncomputable def m (y : ℝ) : ℝ := y * expInt y - exp (y ^ 2 / 2)

theorem continuous_exp_sq : Continuous fun u : ℝ => exp (u ^ 2 / 2) := by fun_prop

theorem hasDerivAt_exp_sq (y : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u ^ 2 / 2)) (y * exp (y ^ 2 / 2)) y := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) y y := by
    have := (hasDerivAt_pow 2 y).div_const 2
    simpa using this
  have := h1.exp
  rwa [mul_comm] at this

theorem hasDerivAt_expInt (y : ℝ) : HasDerivAt expInt (exp (y ^ 2 / 2)) y :=
  (continuous_exp_sq.integral_hasStrictDerivAt 0 y).hasDerivAt

theorem hasDerivAt_m (y : ℝ) : HasDerivAt m (expInt y) y := by
  have := ((hasDerivAt_id y).mul (hasDerivAt_expInt y)).sub (hasDerivAt_exp_sq y)
  exact this.congr_deriv (by simp)

theorem continuous_expInt : Continuous expInt :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_expInt y).continuousAt

theorem continuous_m : Continuous m :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_m y).continuousAt

@[simp] theorem expInt_zero : expInt 0 = 0 := by simp [expInt]

@[simp] theorem m_zero : m 0 = -1 := by simp [m]

theorem expInt_neg (y : ℝ) : expInt (-y) = -expInt y := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := y) (fun u : ℝ => exp (u ^ 2 / 2))
  simp only [neg_sq, neg_zero] at this
  rw [expInt, expInt, this, intervalIntegral.integral_symm]

theorem m_neg (y : ℝ) : m (-y) = m y := by simp [m, expInt_neg]

theorem m_abs (y : ℝ) : m |y| = m y := by
  rcases abs_choice y with h | h <;> rw [h]
  exact m_neg y

theorem strictMono_expInt : StrictMono expInt :=
  strictMono_of_deriv_pos fun y => by rw [(hasDerivAt_expInt y).deriv]; exact exp_pos _

theorem expInt_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ expInt y := by
  simpa using strictMono_expInt.monotone hy

theorem expInt_pos {y : ℝ} (hy : 0 < y) : 0 < expInt y := by
  simpa using strictMono_expInt hy

theorem strictMonoOn_m : StrictMonoOn m (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_m.continuousOn fun y hy => ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_m y).deriv]
  exact expInt_pos hy

/-- `y ≤ I(y)` for `y ≥ 0`. -/
theorem le_expInt {y : ℝ} (hy : 0 ≤ y) : y ≤ expInt y :=
  le_of_hasDerivAt_le (f := fun x => x) (f' := fun _ => 1) hy (fun x => hasDerivAt_id x)
    hasDerivAt_expInt (by simp) fun x _ _ => one_le_exp (by positivity)

/-- `I(y) ≤ y exp(y²/2)` for `y ≥ 0`. -/
theorem expInt_le {y : ℝ} (hy : 0 ≤ y) : expInt y ≤ y * exp (y ^ 2 / 2) := by
  refine le_of_hasDerivAt_le (g := fun x => x * exp (x ^ 2 / 2))
    (g' := fun x => 1 * exp (x ^ 2 / 2) + x * (x * exp (x ^ 2 / 2))) hy hasDerivAt_expInt
    (fun x => (hasDerivAt_id x).mul (hasDerivAt_exp_sq x)) (by simp) fun x _ _ => ?_
  have := exp_pos (x ^ 2 / 2)
  nlinarith [mul_nonneg (sq_nonneg x) this.le]

/-- `m(y) ≥ -1 + y²/2`, for every real `y`. -/
theorem neg_one_add_le_m (y : ℝ) : -1 + y ^ 2 / 2 ≤ m y := by
  wlog hy : 0 ≤ y generalizing y
  · have := this (-y) (by linarith)
    rwa [m_neg, neg_sq] at this
  refine le_of_hasDerivAt_le (f := fun x => -1 + x ^ 2 / 2) (f' := fun x => x) hy (fun x => ?_)
    hasDerivAt_m (by simp) fun x hx _ => le_expInt hx.le
  have := ((hasDerivAt_pow 2 x).div_const 2).const_add (-1)
  simpa using this

/-- `m(y) ≥ -1 + y²/2 + y⁴/24`, for every real `y`. -/
theorem neg_one_add_le_m' (y : ℝ) : -1 + y ^ 2 / 2 + y ^ 4 / 24 ≤ m y := by
  wlog hy : 0 ≤ y generalizing y
  · have := this (-y) (by linarith)
    rw [m_neg] at this
    refine le_trans (le_of_eq ?_) this
    ring
  have hI : ∀ x : ℝ, 0 ≤ x → x + x ^ 3 / 6 ≤ expInt x := fun x hx => by
    refine le_of_hasDerivAt_le (f := fun x => x + x ^ 3 / 6) (f' := fun x => 1 + x ^ 2 / 2) hx
      (fun x => ?_) hasDerivAt_expInt (by simp) fun x _ _ => ?_
    · have := (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)
      refine this.congr_deriv ?_
      norm_num
      ring
    · have := add_one_le_exp (x ^ 2 / 2)
      linarith
  refine le_of_hasDerivAt_le (f := fun x => -1 + x ^ 2 / 2 + x ^ 4 / 24)
    (f' := fun x => x + x ^ 3 / 6) hy (fun x => ?_) hasDerivAt_m (by simp) fun x hx _ => hI x hx.le
  have := (((hasDerivAt_pow 2 x).div_const 2).const_add (-1)).add ((hasDerivAt_pow 4 x).div_const 24)
  refine this.congr_deriv ?_
  norm_num
  ring

/-- `m` is convex. -/
theorem convexOn_m : ConvexOn ℝ univ m := by
  refine Monotone.convexOn_univ_of_deriv (fun y => (hasDerivAt_m y).differentiableAt) ?_
  have : deriv m = expInt := funext fun y => (hasDerivAt_m y).deriv
  rw [this]
  exact strictMono_expInt.monotone

/-! ## The constant `γ` -/

theorem m_one_neg : m 1 < 0 := by
  -- `exp (u²/2) ≤ 1 + (exp (1/2) - 1) u` on `[0, 1]`
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x + (exp (1 / 2) - 1) * (x ^ 2 / 2))
      (1 + (exp (1 / 2) - 1) * x) x := fun x => by
    have := (hasDerivAt_id x).add (((hasDerivAt_pow 2 x).div_const 2).const_mul (exp (1 / 2) - 1))
    refine this.congr_deriv ?_
    norm_num
  have h2 : expInt 1 ≤ 1 + (exp (1 / 2) - 1) * (1 ^ 2 / 2) := by
    refine le_of_hasDerivAt_le zero_le_one hasDerivAt_expInt hd (by simp) fun x hx0 hx1 => ?_
    have hc := (convexOn_exp).2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2)) (sub_nonneg.2 hx1.le) hx0.le
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
    have : exp (x ^ 2 / 2) ≤ exp (x * (1 / 2)) := exp_le_exp.2 (by nlinarith)
    nlinarith
  have h3 : (1 : ℝ) < exp (1 / 2) := one_lt_exp_iff.2 (by norm_num)
  have h4 : m 1 = expInt 1 - exp (1 / 2) := by simp [m]
  rw [h4]
  linarith

theorem exists_root : ∃ y : ℝ, 1 < y ∧ m y = 0 := by
  have h2 : 0 ≤ m 2 := by
    have := neg_one_add_le_m 2
    norm_num at this
    linarith
  obtain ⟨y, ⟨h1, _⟩, h3⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    continuous_m.continuousOn ⟨m_one_neg.le, h2⟩
  refine ⟨y, lt_of_le_of_ne h1 fun h => ?_, h3⟩
  rw [← h] at h3
  exact m_one_neg.ne h3

theorem root_iff (y : ℝ) : y * expInt y = exp (y ^ 2 / 2) ↔ m y = 0 := by
  rw [m, sub_eq_zero]

theorem gamma_mem : 0 < gamma ∧ m gamma = 0 := by
  obtain ⟨y, hy, hm⟩ := exists_root
  have hset : {z : ℝ | 0 < z ∧ z * expInt z = exp (z ^ 2 / 2)} = {y} := by
    ext z
    simp only [mem_ofPred_eq, mem_singleton_iff, root_iff]
    constructor
    · rintro ⟨hz, hz'⟩
      exact strictMonoOn_m.injOn (mem_Ici.2 hz.le) (mem_Ici.2 (by linarith)) (hz'.trans hm.symm)
    · rintro rfl
      exact ⟨by linarith, hm⟩
  have : gamma = y := by rw [gamma, hset, csInf_singleton]
  rw [this]
  exact ⟨by linarith, hm⟩

theorem gamma_pos : 0 < gamma := gamma_mem.1

@[simp] theorem m_gamma : m gamma = 0 := gamma_mem.2

theorem gamma_unique :
    0 < gamma ∧ ∀ y : ℝ, 0 < y → (y * expInt y = exp (y ^ 2 / 2) ↔ y = gamma) := by
  refine ⟨gamma_pos, fun y hy => ?_⟩
  rw [root_iff]
  constructor
  · intro h
    exact strictMonoOn_m.injOn (mem_Ici.2 hy.le) (mem_Ici.2 gamma_pos.le) (h.trans m_gamma.symm)
  · rintro rfl
    exact m_gamma

/-- `m < 0` before `γ`. -/
theorem m_neg_iff {y : ℝ} (hy : 0 ≤ y) : m y < 0 ↔ y < gamma := by
  rw [← m_gamma]
  exact strictMonoOn_m.lt_iff_lt (mem_Ici.2 hy) (mem_Ici.2 gamma_pos.le)

/-- `m > 0` after `γ`. -/
theorem m_pos_iff {y : ℝ} (hy : 0 ≤ y) : 0 < m y ↔ gamma < y := by
  rw [← m_gamma]
  exact strictMonoOn_m.lt_iff_lt (mem_Ici.2 gamma_pos.le) (mem_Ici.2 hy)

theorem one_lt_gamma : 1 < gamma := (m_neg_iff zero_le_one).1 m_one_neg

theorem gamma_sq_lt : gamma ^ 2 < 9 / 5 := by
  have h := neg_one_add_le_m' gamma
  rw [m_gamma] at h
  nlinarith [sq_nonneg (gamma ^ 2)]

theorem gamma_mul_expInt : gamma * expInt gamma = exp (gamma ^ 2 / 2) := (root_iff gamma).2 m_gamma

end UnknownHorizon
