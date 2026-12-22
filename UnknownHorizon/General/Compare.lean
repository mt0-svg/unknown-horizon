/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Gamma
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Comparison in one variable, on a compact interval

The value of the trees is homogeneous, so along a line it is a function `f` of `s = N(S)/√W` alone, and a step of size `t`
gives `f s ≥ (r f((s + t)/r) + r f((s - t)/r)) / 2` with `r = √(1 + t²)` (`StepAt`). The functions `a m(s) + b s` satisfy
this with equality up to `o(t²)`, and a constant gains a multiple of `t²`. So `f` is above `a m + b s` on an interval as
soon as it is at the two ends (`le_of_step`): there is no walk of unbounded length to control.
-/

open Real Set Filter Topology

namespace UnknownHorizon

/-- A small step from `s` does not increase the mean of `f`, in the homogeneous variable. -/
def StepAt (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (√(1 + t ^ 2) * f ((s + t) / √(1 + t ^ 2)) + √(1 + t ^ 2) * f ((s - t) / √(1 + t ^ 2))) / 2 ≤ f s

theorem hasDerivAt_root (t : ℝ) : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (t / √(1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  field_simp

theorem hasDerivAt_ratio (s σ t : ℝ) : HasDerivAt (fun t : ℝ => (s + σ * t) / √(1 + t ^ 2))
    ((σ * √(1 + t ^ 2) - (s + σ * t) * (t / √(1 + t ^ 2))) / √(1 + t ^ 2) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => s + σ * t) σ t := by
    simpa using ((hasDerivAt_id t).const_mul σ).const_add s
  exact h1.fun_div (hasDerivAt_root t) (by positivity)

/-- The derivative in the size of the step. -/
theorem hasDerivAt_mStep (s σ t : ℝ) :
    HasDerivAt (fun t : ℝ => √(1 + t ^ 2) * m ((s + σ * t) / √(1 + t ^ 2)))
      (σ * expInt ((s + σ * t) / √(1 + t ^ 2))
        - t / √(1 + t ^ 2) * exp (((s + σ * t) / √(1 + t ^ 2)) ^ 2 / 2)) t := by
  have hr : √(1 + t ^ 2) ≠ 0 := by positivity
  have h := (hasDerivAt_root t).fun_mul
    ((hasDerivAt_m ((s + σ * t) / √(1 + t ^ 2))).comp t (hasDerivAt_ratio s σ t))
  refine h.congr_deriv ?_
  simp only [Function.comp, m]
  field_simp
  ring

/-- The second derivative at `0` vanishes: `m'' - s m' + m = 0`. -/
theorem hasDerivAt_mStep_zero (s : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    HasDerivAt (fun t : ℝ => σ * expInt ((s + σ * t) / √(1 + t ^ 2))
      - t / √(1 + t ^ 2) * exp (((s + σ * t) / √(1 + t ^ 2)) ^ 2 / 2)) 0 0 := by
  have h1 := hasDerivAt_ratio s σ 0
  have e0 : (s + σ * 0) / √(1 + (0 : ℝ) ^ 2) = s := by simp
  have h2 := ((hasDerivAt_expInt ((s + σ * 0) / √(1 + (0 : ℝ) ^ 2))).comp (0 : ℝ) h1).const_mul σ
  have h3 := ((hasDerivAt_id (0 : ℝ)).fun_div (hasDerivAt_root 0) (by simp)).fun_mul
    ((hasDerivAt_exp_sq ((s + σ * 0) / √(1 + (0 : ℝ) ^ 2))).comp (0 : ℝ) h1)
  refine (h2.fun_sub h3).congr_deriv ?_
  simp only [Function.comp, id]
  rw [e0]
  simp
  linear_combination exp (s ^ 2 / 2) * hσ

/-- With a positive constant, a small step increases the mean. -/
theorem lt_mean_step (s a b : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    a * m s + b * s + e <
      (√(1 + t ^ 2) * (a * m ((s + t) / √(1 + t ^ 2)) + b * ((s + t) / √(1 + t ^ 2)) + e)
        + √(1 + t ^ 2) * (a * m ((s - t) / √(1 + t ^ 2)) + b * ((s - t) / √(1 + t ^ 2)) + e)) / 2 := by
  set Φ : ℝ → ℝ := fun t => a / 2 * (√(1 + t ^ 2) * m ((s + 1 * t) / √(1 + t ^ 2))
    + √(1 + t ^ 2) * m ((s + -1 * t) / √(1 + t ^ 2))) + e * √(1 + t ^ 2) with hΦ
  set D : ℝ → ℝ → ℝ := fun σ t => σ * expInt ((s + σ * t) / √(1 + t ^ 2))
    - t / √(1 + t ^ 2) * exp (((s + σ * t) / √(1 + t ^ 2)) ^ 2 / 2) with hD
  have h1 : ∀ t, HasDerivAt Φ (a / 2 * (D 1 t + D (-1) t) + e * (t / √(1 + t ^ 2))) t := fun t =>
    (((hasDerivAt_mStep s 1 t).fun_add (hasDerivAt_mStep s (-1) t)).const_mul (a / 2)).fun_add
      ((hasDerivAt_root t).const_mul e)
  have h2 : HasDerivAt (fun t => a / 2 * (D 1 t + D (-1) t) + e * (t / √(1 + t ^ 2))) e 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).fun_div (hasDerivAt_root 0) (by simp)).const_mul e
    refine ((((hasDerivAt_mStep_zero s (σ := 1) (by norm_num)).fun_add
      (hasDerivAt_mStep_zero s (σ := -1) (by norm_num))).const_mul (a / 2)).fun_add h3).congr_deriv ?_
    simp
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a / 2 * (D 1 t + D (-1) t) + e * (t / √(1 + t ^ 2)) := by
    have h5 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
    filter_upwards [h5.eventually (lt_mem_nhds he), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have e1 : a / 2 * (D 1 0 + D (-1) 0) + e * ((0 : ℝ) / √(1 + (0 : ℝ) ^ 2)) = 0 := by simp [hD]
    rw [slope_def_field, e1, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).1 ht
  obtain ⟨ε, hε, h6⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h4
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  obtain ⟨c', hc, h7⟩ := exists_hasDerivAt_eq_slope Φ _ ht.1
    (fun x _ => (h1 x).continuousAt.continuousWithinAt) (fun x _ => h1 x)
  have h8 := h6 ⟨hc.1, hc.2.trans ht.2⟩
  rw [mem_ofPred_eq, h7, sub_zero] at h8
  have h9 := (div_pos_iff_of_pos_right ht.1).1 h8
  have hr : √(1 + t ^ 2) ≠ 0 := by positivity
  have e1 : Φ 0 = a * m s + e := by
    simp only [hΦ]
    simp
    ring
  have e2 : (√(1 + t ^ 2) * (a * m ((s + t) / √(1 + t ^ 2)) + b * ((s + t) / √(1 + t ^ 2)) + e)
      + √(1 + t ^ 2) * (a * m ((s - t) / √(1 + t ^ 2)) + b * ((s - t) / √(1 + t ^ 2)) + e)) / 2
      = Φ t + b * s := by
    simp only [hΦ, one_mul, neg_mul, ← sub_eq_add_neg]
    field_simp
    ring
  rw [e2]
  linarith

/-- The point reached by a small step is as close as wanted. -/
theorem eventually_ratio_mem {s α β : ℝ} (hs : s ∈ Ioo α β) (σ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (s + σ * t) / √(1 + t ^ 2) ∈ Ioo α β := by
  have h := (hasDerivAt_ratio s σ 0).continuousAt
  have e0 : (s + σ * 0) / √(1 + (0 : ℝ) ^ 2) = s := by simp
  refine (h.eventually_mem ?_).filter_mono nhdsWithin_le_nhds
  rw [e0]
  exact isOpen_Ioo.mem_nhds hs

/-- **Comparison.** `a' m + b' s` is a positive solution on the interval. -/
theorem le_of_step {f : ℝ → ℝ} {α β a b a' b' : ℝ} (hf : ContinuousOn f (Icc α β))
    (hstep : ∀ s ∈ Ioo α β, StepAt f s) (hpos : ∀ s ∈ Icc α β, 0 < a' * m s + b' * s)
    (hα : a * m α + b * α ≤ f α) (hβ : a * m β + b * β ≤ f β) :
    ∀ s ∈ Icc α β, a * m s + b * s ≤ f s := by
  intro s₀ hs₀
  by_contra hlt
  push Not at hlt
  have hne : (Icc α β).Nonempty := ⟨s₀, hs₀⟩
  have cχ : Continuous fun s => a' * m s + b' * s :=
    (continuous_const.mul continuous_m).add (continuous_const.mul continuous_id)
  have cg : Continuous fun s => a * m s + b * s :=
    (continuous_const.mul continuous_m).add (continuous_const.mul continuous_id)
  obtain ⟨s₁, hs₁, h1⟩ := isCompact_Icc.exists_isMinOn hne cχ.continuousOn
  set η := (a' * m s₁ + b' * s₁) / 2 with hη
  have hη0 : 0 < η := half_pos (hpos s₁ hs₁)
  have hχ : ∀ s ∈ Icc α β, 0 < a' * m s + b' * s - η := fun s hs => by
    have := h1 hs
    simp only [mem_ofPred_eq] at this
    linarith
  obtain ⟨s₂, hs₂, h2⟩ := isCompact_Icc.exists_isMinOn hne
    ((hf.sub cg.continuousOn).div (cχ.sub continuous_const).continuousOn fun s hs => (hχ s hs).ne')
  set R : ℝ → ℝ := fun s => (f s - (a * m s + b * s)) / (a' * m s + b' * s - η) with hR
  have hmin : ∀ s ∈ Icc α β, R s₂ ≤ R s := fun s hs => h2 hs
  have hneg : R s₂ < 0 := (hmin s₀ hs₀).trans_lt (div_neg_of_neg_of_pos (by linarith) (hχ s₀ hs₀))
  set M := -R s₂ with hM
  have hM0 : 0 < M := by linarith
  have hle : ∀ s ∈ Icc α β, (a - M * a') * m s + (b - M * b') * s + M * η ≤ f s := fun s hs => by
    have h3 := (le_div_iff₀ (hχ s hs)).1 (hmin s hs)
    have h4 : R s₂ = -M := by rw [hM, neg_neg]
    rw [h4] at h3
    linarith
  have heq : (a - M * a') * m s₂ + (b - M * b') * s₂ + M * η = f s₂ := by
    have h3 : R s₂ * (a' * m s₂ + b' * s₂ - η) = f s₂ - (a * m s₂ + b * s₂) :=
      div_mul_cancel₀ _ (hχ s₂ hs₂).ne'
    have h4 : R s₂ = -M := by rw [hM, neg_neg]
    rw [h4] at h3
    linarith
  have hin : s₂ ∈ Ioo α β := by
    have n1 : s₂ ≠ α := by
      rintro rfl
      exact absurd hneg (not_lt.2 (div_nonneg (by linarith) (hχ s₂ hs₂).le))
    have n2 : s₂ ≠ β := by
      rintro rfl
      exact absurd hneg (not_lt.2 (div_nonneg (by linarith) (hχ s₂ hs₂).le))
    exact ⟨lt_of_le_of_ne hs₂.1 (Ne.symm n1), lt_of_le_of_ne hs₂.2 n2⟩
  obtain ⟨t, h3, h4, h5, h6⟩ := ((hstep s₂ hin).and ((lt_mean_step s₂ (a - M * a') (b - M * b')
    (mul_pos hM0 hη0)).and ((eventually_ratio_mem hin 1).and (eventually_ratio_mem hin (-1))))).exists
  rw [one_mul] at h5
  rw [neg_one_mul, ← sub_eq_add_neg] at h6
  have hr : 0 ≤ √(1 + t ^ 2) := sqrt_nonneg _
  have h7 := mul_le_mul_of_nonneg_left (hle _ (Ioo_subset_Icc_self h5)) hr
  have h8 := mul_le_mul_of_nonneg_left (hle _ (Ioo_subset_Icc_self h6)) hr
  linarith

end UnknownHorizon
