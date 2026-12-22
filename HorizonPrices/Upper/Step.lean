/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# One step of the potential `√w f(z / √w)`

In any normed space. Along `s ↦ (z + s v, w + s²)` the second derivative
of the potential is at most `4 K / w`, if `D²f[v, v] ≤ Df(y)[y] - f(y)` on the path `y = (z + s v) / √(w + s²)`.
-/

open Real Set

namespace HorizonPrices

/-- Taylor's formula of order two on `[0, 1]`, as an inequality. -/
theorem taylor_le {g g₁ g₂ : ℝ → ℝ} {c : ℝ} (h1 : ∀ s, HasDerivAt g (g₁ s) s) (h2 : ∀ s, HasDerivAt g₁ (g₂ s) s)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, g₂ s ≤ c) : g 1 ≤ g 0 + g₁ 0 + c / 2 := by
  have d1 : ∀ s, HasDerivAt (fun s => c * s - g₁ s) (c * 1 - g₂ s) s := fun s =>
    ((hasDerivAt_id s).const_mul c).fun_sub (h2 s)
  have m1 : MonotoneOn (fun s => c * s - g₁ s) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.2 fun s => (d1 s).continuousAt).continuousOn
      (fun s _ => (d1 s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(d1 s).deriv]
    linarith [hc s (interior_subset hs)]
  have d2 : ∀ s, HasDerivAt (fun s => c * s ^ 2 / 2 + g₁ 0 * s - g s) (c * s + g₁ 0 - g₁ s) s := fun s => by
    refine ((((hasDerivAt_pow 2 s).const_mul c).div_const 2).fun_add
      ((hasDerivAt_id s).const_mul (g₁ 0))).fun_sub (h1 s) |>.congr_deriv ?_
    push_cast
    ring
  have m2 : MonotoneOn (fun s => c * s ^ 2 / 2 + g₁ 0 * s - g s) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.2 fun s => (d2 s).continuousAt).continuousOn
      (fun s _ => (d2 s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(d2 s).deriv]
    have hs' := interior_subset hs
    have h3 := m1 ⟨le_rfl, zero_le_one⟩ hs' hs'.1
    simp only [mul_zero] at h3
    linarith
  have h3 := m2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  norm_num at h3
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Df(y)[y] - f(y)`. -/
noncomputable def euler (f : E → ℝ) (y : E) : ℝ := fderiv ℝ f y y - f y

/-- `(z + s v) / √(w + s²)`. -/
noncomputable def path (z v : E) (w s : ℝ) : E := (√(w + s ^ 2))⁻¹ • (z + s • v)

theorem path_zero (z v : E) (w : ℝ) : path z v w 0 = (√w)⁻¹ • z := by simp [path]

theorem path_one (z v : E) (w : ℝ) : path z v w 1 = (√(w + 1))⁻¹ • (z + v) := by simp [path]

/-! ## The potential along a step -/

/-- The second derivative of `s ↦ √(w + s²) f(y_s)`, with `H = √(w + s²)` and `y = y_s`. -/
noncomputable def bend (f : E → ℝ) (v : E) (s H : ℝ) (y : E) : ℝ :=
  H⁻¹ * (fderiv ℝ (fderiv ℝ f) y v v - euler f y)
    - s / H ^ 2 * (fderiv ℝ (fderiv ℝ f) y y v + fderiv ℝ (fderiv ℝ f) y v y)
    + s ^ 2 / H ^ 3 * (euler f y + fderiv ℝ (fderiv ℝ f) y y y)

section Curve

variable (z v : E) {w : ℝ} (hw : 0 < w)
include hw

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem hasDerivAt_clock (s : ℝ) : HasDerivAt (fun s : ℝ => √(w + s ^ 2)) (s / √(w + s ^ 2)) s := by
  refine (((hasDerivAt_pow 2 s).const_add w).sqrt (by positivity)).congr_deriv ?_
  rw [show ((2 : ℕ) : ℝ) * s ^ (2 - 1) = 2 * s by norm_num, mul_div_mul_left _ _ two_ne_zero]

theorem hasDerivAt_path (s : ℝ) : HasDerivAt (path z v w)
    ((√(w + s ^ 2))⁻¹ • v - (s / √(w + s ^ 2) ^ 2) • path z v w s) s := by
  have h0 : √(w + s ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  refine (((hasDerivAt_clock hw s).fun_inv h0).fun_smul (((hasDerivAt_id s).smul_const v).const_add z)).congr_deriv ?_
  simp only [path, id]
  module

variable {f : E → ℝ} (hf : ContDiff ℝ 2 f)
include hf

theorem hasDerivAt_curve (s : ℝ) : HasDerivAt (fun s => √(w + s ^ 2) * f (path z v w s))
    (fderiv ℝ f (path z v w s) v - s / √(w + s ^ 2) * euler f (path z v w s)) s := by
  have h0 : √(w + s ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have dF := ((hf.differentiable (by norm_num)) (path z v w s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_path z v hw s)
  refine ((hasDerivAt_clock hw s).fun_mul dF).congr_deriv ?_
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, euler, Function.comp_apply]
  field_simp
  ring

theorem hasDerivAt_curve' (s : ℝ) :
    HasDerivAt (fun s => fderiv ℝ f (path z v w s) v - s / √(w + s ^ 2) * euler f (path z v w s))
      (bend f v s √(w + s ^ 2) (path z v w s)) s := by
  have h0 : √(w + s ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have dy := hasDerivAt_path z v hw s
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have dD : HasDerivAt (fun s => fderiv ℝ f (path z v w s)) _ s := (hdf (path z v w s)).hasFDerivAt.comp_hasDerivAt s dy
  have dF : HasDerivAt (fun s => f (path z v w s)) _ s :=
    ((hf.differentiable (by norm_num)) (path z v w s)).hasFDerivAt.comp_hasDerivAt s dy
  have dq : HasDerivAt (fun s => euler f (path z v w s)) _ s := (dD.clm_apply dy).fun_sub dF
  refine ((dD.clm_apply (hasDerivAt_const s v)).fun_sub
    (((hasDerivAt_id s).fun_div (hasDerivAt_clock hw s) h0).fun_mul dq)).congr_deriv ?_
  rw [map_zero, add_zero, add_sub_cancel_right, map_sub, map_smul, map_smul, _root_.sub_apply, _root_.sub_apply,
    _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, bend]
  simp only [smul_eq_mul, id]
  field_simp
  ring

end Curve

/-- One step `v` with the clock from `w` to `w + 1`. -/
theorem step_potential {f : E → ℝ} (hf : ContDiff ℝ 2 f) {z v : E} {w K : ℝ} (hw : 1 ≤ w)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ f) (path z v w s) v v ≤ euler f (path z v w s))
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, |euler f (path z v w s)| ≤ K
      ∧ |fderiv ℝ (fderiv ℝ f) (path z v w s) (path z v w s) (path z v w s)| ≤ K
      ∧ |fderiv ℝ (fderiv ℝ f) (path z v w s) (path z v w s) v| ≤ K
      ∧ |fderiv ℝ (fderiv ℝ f) (path z v w s) v (path z v w s)| ≤ K) :
    √(w + 1) * f ((√(w + 1))⁻¹ • (z + v))
      ≤ √w * f ((√w)⁻¹ • z) + fderiv ℝ f ((√w)⁻¹ • z) v + 2 * K / w := by
  have hw0 : 0 < w := by linarith
  have key := taylor_le (c := 4 * K / w) (hasDerivAt_curve z v hw0 hf) (hasDerivAt_curve' z v hw0 hf) fun s hs => ?_
  · have e0 : √(w + 0 ^ 2) = √w := by simp
    have e1 : √(w + 1 ^ 2) = √(w + 1) := by simp
    rw [zero_div, zero_mul, sub_zero, e0, e1, path_zero, path_one] at key
    have e : 4 * K / w / 2 = 2 * K / w := by ring
    rwa [e] at key
  · obtain ⟨b1, b2, b3, b4⟩ := h2 s hs
    have b0 := h1 s hs
    have hK : 0 ≤ K := (abs_nonneg _).trans b1
    have hH1 : 1 ≤ √(w + s ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg s])
    have hH2 : w ≤ √(w + s ^ 2) ^ 2 := by
      rw [sq_sqrt (by positivity)]
      linarith [sq_nonneg s]
    rw [bend]
    generalize path z v w s = y at b0 b1 b2 b3 b4 ⊢
    generalize fderiv ℝ (fderiv ℝ f) y v v = a at b0 ⊢
    generalize euler f y = q at b0 b1 ⊢
    generalize fderiv ℝ (fderiv ℝ f) y y y = d at b2 ⊢
    generalize fderiv ℝ (fderiv ℝ f) y y v = b at b3 ⊢
    generalize fderiv ℝ (fderiv ℝ f) y v y = b' at b4 ⊢
    generalize √(w + s ^ 2) = H at hH1 hH2 ⊢
    have hH : 0 < H := by linarith
    have c1 : H⁻¹ * (a - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have c2 : s / H ^ 2 ≤ 1 / w := div_le_div₀ zero_le_one hs.2 hw0 hH2
    have c3 : s ^ 2 / H ^ 3 ≤ 1 / w := by
      refine div_le_div₀ zero_le_one (pow_le_one₀ hs.1 hs.2) hw0 (hH2.trans ?_)
      exact pow_le_pow_right₀ hH1 (by norm_num)
    have c4 : 0 ≤ s / H ^ 2 := div_nonneg hs.1 (by positivity)
    have c5 : 0 ≤ s ^ 2 / H ^ 3 := by positivity
    have c6 : -(s / H ^ 2 * (b + b')) ≤ 1 / w * (2 * K) := by
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le b, neg_abs_le b']) c4).trans
        (mul_le_mul_of_nonneg_right c2 (by linarith))
    have c7 : s ^ 2 / H ^ 3 * (q + d) ≤ 1 / w * (2 * K) :=
      (mul_le_mul_of_nonneg_left (by linarith [le_abs_self q, le_abs_self d]) c5).trans
        (mul_le_mul_of_nonneg_right c3 (by linarith))
    have e2 : 4 * K / w = 1 / w * (2 * K) + 1 / w * (2 * K) := by ring
    rw [e2]
    linarith

end HorizonPrices
