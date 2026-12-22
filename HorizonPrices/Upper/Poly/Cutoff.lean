/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Step
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# The two point inequality, and a cutoff that keeps it

`twoPt f t a h` is the mean over the two signs of `r f((t ± h a) / r)`, `r = √(1 + h²)`. A function with
`twoPt f t a h ≤ f t + μ h²` is replaced by one with bounded support, its minimum with a smooth bump: at each point the function
that gives the minimum bounds the two values (`exists_cutoff`).
-/

open Real Set Filter Metric
open scoped Topology

namespace HorizonPrices

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean over the two signs of `r f((t ± h a) / r)`, `r = √(1 + h²)`. -/
noncomputable def twoPt (f : E → ℝ) (t a : E) (h : ℝ) : ℝ :=
  (√(1 + h ^ 2) * f ((√(1 + h ^ 2))⁻¹ • (t + h • a)) + √(1 + h ^ 2) * f ((√(1 + h ^ 2))⁻¹ • (t - h • a))) / 2

theorem twoPt_mono {f f' : E → ℝ} (h : ∀ t, f t ≤ f' t) (t a : E) (s : ℝ) : twoPt f t a s ≤ twoPt f' t a s := by
  rw [twoPt, twoPt]
  have h1 := mul_le_mul_of_nonneg_left (h ((√(1 + s ^ 2))⁻¹ • (t + s • a))) (sqrt_nonneg (1 + s ^ 2))
  have h2 := mul_le_mul_of_nonneg_left (h ((√(1 + s ^ 2))⁻¹ • (t - s • a))) (sqrt_nonneg (1 + s ^ 2))
  linarith

/-- The two values along the curve of `hasDerivAt_curve`, at the clock `1`. -/
theorem twoPt_eq (f : E → ℝ) (t a : E) (h : ℝ) : twoPt f t a h
    = (√(1 + h ^ 2) * f (path t a 1 h) + √(1 + (-h) ^ 2) * f (path t a 1 (-h))) / 2 := by
  rw [twoPt, path, path, neg_sq, neg_smul, ← sub_eq_add_neg]

/-- Taylor's formula at a distance at most `1`, on both sides. -/
theorem taylor_le' {g g₁ g₂ : ℝ → ℝ} {c : ℝ} (h1 : ∀ s, HasDerivAt g (g₁ s) s) (h2 : ∀ s, HasDerivAt g₁ (g₂ s) s)
    (hc : ∀ s, |s| ≤ 1 → g₂ s ≤ c) {h : ℝ} (hh : |h| ≤ 1) : g h ≤ g 0 + h * g₁ 0 + c * h ^ 2 / 2 := by
  have d0 : ∀ s : ℝ, HasDerivAt (fun s => h * s) h s := fun s => by simpa using (hasDerivAt_id s).const_mul h
  have key := taylor_le (g := fun s => g (h * s)) (g₁ := fun s => g₁ (h * s) * h) (g₂ := fun s => g₂ (h * s) * h * h)
    (c := c * h ^ 2) (fun s => (h1 (h * s)).comp s (d0 s)) (fun s => ((h2 (h * s)).comp s (d0 s)).mul_const h) fun s hs => by
      have h3 : |h * s| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one_of_le_of_le hh hs
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hc _ h3) (sq_nonneg h)
  simp only [mul_one, mul_zero] at key
  linarith
where
  mul_le_one_of_le_of_le {h s : ℝ} (hh : |h| ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) : |h| * |s| ≤ 1 := by
    have : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    exact (mul_le_of_le_one_left (abs_nonneg s) hh).trans this

/-- The second derivative of the curve is bounded when the derivatives of `f` are, with the weight `(1 + ‖y‖)²`. -/
theorem bend_le {f : E → ℝ} {B : ℝ} (hB : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ * (1 + ‖y‖) ^ 2 + |euler f y| ≤ B) {a : E}
    (ha : ‖a‖ ≤ 1) {s H : ℝ} (hs : |s| ≤ 1) (hH : 1 ≤ H) (y : E) : bend f a s H y ≤ 6 * B := by
  have h0 := hB y
  set D := fderiv ℝ (fderiv ℝ f) y with hD
  have hn := norm_nonneg D
  have hy := norm_nonneg y
  have op : ∀ u v : E, |D u v| ≤ ‖D‖ * ‖u‖ * ‖v‖ := fun u v => by
    rw [← Real.norm_eq_abs]
    exact D.le_opNorm₂ u v
  have hq := abs_nonneg (euler f y)
  have hD0 : 0 ≤ ‖D‖ * (1 + ‖y‖) ^ 2 := by positivity
  have m1 : ‖D‖ * ‖a‖ * ‖a‖ ≤ ‖D‖ * (1 + ‖y‖) ^ 2 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn
    have h1 : ‖a‖ * ‖a‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg a) ha).trans ha
    linarith [sq_nonneg ‖y‖]
  have m2 : ‖D‖ * ‖y‖ * ‖a‖ ≤ ‖D‖ * (1 + ‖y‖) ^ 2 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn
    have h1 := mul_le_mul_of_nonneg_left ha hy
    linarith [sq_nonneg ‖y‖]
  have m3 : ‖D‖ * ‖a‖ * ‖y‖ ≤ ‖D‖ * (1 + ‖y‖) ^ 2 := by rwa [mul_right_comm]
  have m4 : ‖D‖ * ‖y‖ * ‖y‖ ≤ ‖D‖ * (1 + ‖y‖) ^ 2 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn
    linarith
  have b1 := (le_abs_self _).trans ((op a a).trans m1)
  have b2 := (op y a).trans m2
  have b3 := (op a y).trans m3
  have b4 := (le_abs_self _).trans ((op y y).trans m4)
  have hB0 : 0 ≤ B := by linarith
  have hH0 : 0 < H := by linarith
  have c1 : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH
  have c0 : 0 ≤ H⁻¹ := (inv_pos.2 hH0).le
  have c2 : |s / H ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < H ^ 2), div_le_one (by positivity)]
    exact hs.trans (one_le_pow₀ hH)
  have c3 : s ^ 2 / H ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity), ← sq_abs]
    exact (pow_le_one₀ (abs_nonneg s) hs).trans (one_le_pow₀ hH)
  have c4 : 0 ≤ s ^ 2 / H ^ 3 := by positivity
  rw [bend, ← hD]
  have t1 : H⁻¹ * (D a a - euler f y) ≤ B := by
    have h1 : D a a - euler f y ≤ B := by linarith [neg_abs_le (euler f y)]
    exact (mul_le_mul_of_nonneg_left h1 c0).trans (mul_le_of_le_one_left hB0 c1)
  have t2 : -(s / H ^ 2 * (D y a + D a y)) ≤ 2 * B := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) c2).trans ((abs_add_le _ _).trans ?_)
    linarith
  have t3 : s ^ 2 / H ^ 3 * (euler f y + D y y) ≤ 2 * B := by
    have h1 : euler f y + D y y ≤ 2 * B := by linarith [le_abs_self (euler f y)]
    exact (mul_le_mul_of_nonneg_left h1 c4).trans (mul_le_of_le_one_left (by linarith) c3)
  linarith

/-- A function of class `C²` with bounded support satisfies the two point inequality up to `M h²`. -/
theorem exists_twoPt_le [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t a : E, ‖a‖ ≤ 1 → ∀ h : ℝ, |h| ≤ 1 → twoPt f t a h ≤ f t + M * h ^ 2 := by
  have c1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ f)) := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have s1 : HasCompactSupport (fderiv ℝ f) := hs.fderiv ℝ
  have s2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := s1.fderiv ℝ
  have ce : Continuous (euler f) := (c1.clm_apply continuous_id).sub hf.continuous
  have cw : Continuous fun y : E => (1 + ‖y‖) ^ 2 := (continuous_const.add continuous_norm).pow 2
  have cn : Continuous fun y => ‖fderiv ℝ (fderiv ℝ f) y‖ := by
    have h := Continuous.norm (E := E →L[ℝ] E →L[ℝ] ℝ) c2
    exact h
  have cN : Continuous fun y => ‖fderiv ℝ (fderiv ℝ f) y‖ * (1 + ‖y‖) ^ 2 + |euler f y| :=
    (cn.mul cw).add ce.abs
  have sN : HasCompactSupport fun y => ‖fderiv ℝ (fderiv ℝ f) y‖ * (1 + ‖y‖) ^ 2 + |euler f y| := by
    refine HasCompactSupport.intro ((s2.isCompact.union s1.isCompact).union hs.isCompact) fun y hy => ?_
    rw [mem_union, mem_union, not_or, not_or] at hy
    rw [euler, image_eq_zero_of_notMem_tsupport hy.1.1, image_eq_zero_of_notMem_tsupport hy.1.2,
      image_eq_zero_of_notMem_tsupport hy.2]
    simp only [_root_.zero_apply, sub_zero, abs_zero, add_zero]
    exact mul_eq_zero_of_left (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)) _
  obtain ⟨B, hB⟩ := sN.exists_bound_of_continuous cN
  have hB' : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ * (1 + ‖y‖) ^ 2 + |euler f y| ≤ B := fun y => (le_abs_self _).trans (hB y)
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB' 0)
  refine ⟨3 * B, by linarith, fun t a ha h hh => ?_⟩
  have hT : ∀ h : ℝ, |h| ≤ 1 → √(1 + h ^ 2) * f (path t a 1 h)
      ≤ √(1 + 0 ^ 2) * f (path t a 1 0) + h * (fderiv ℝ f (path t a 1 0) a - 0 / √(1 + 0 ^ 2) * euler f (path t a 1 0))
        + 6 * B * h ^ 2 / 2 := fun h hh =>
    taylor_le' (hasDerivAt_curve t a one_pos hf) (hasDerivAt_curve' t a one_pos hf)
      (fun s hs => bend_le hB' ha hs (one_le_sqrt.2 (by linarith [sq_nonneg s])) _) hh
  have h1 := hT h hh
  have h2 := hT (-h) (by rwa [abs_neg])
  have e : √(1 + (0 : ℝ) ^ 2) * f (path t a 1 0) = f t := by simp [path]
  rw [e] at h1 h2
  rw [twoPt_eq]
  rw [neg_sq] at h2 ⊢
  linarith

end Normed

variable {k : ℕ}

/-- A nonnegative Lipschitz function with the two point inequality agrees on a ball with one of bounded support, which has the
same inequality on half the ball and a weaker one outside. -/
theorem exists_cutoff {g : (Fin k → ℝ) → ℝ} {l μ ρ : ℝ} (hg : ∀ t, 0 ≤ g t) (hl : 0 ≤ l)
    (hlip : ∀ t t', g t ≤ g t' + l * ‖t - t'‖) (hμ : 0 ≤ μ) {D : Set (Fin k → ℝ)} (hD : ∀ a ∈ D, ‖a‖ ≤ 1)
    (htwo : ∀ t, ∀ a ∈ D, ∀ h, twoPt g t a h ≤ g t + μ * h ^ 2) (hρ : 0 < ρ) :
    ∃ (F : C(Fin k → ℝ, ℝ)) (ρ₂ Λ M : ℝ), 0 ≤ Λ ∧ 0 ≤ M ∧ (∀ t, ‖t‖ ≤ 2 * ρ → F t = g t) ∧ (∀ u, ρ₂ < ‖u‖ → F u = 0) ∧
      (∀ t t', F t ≤ F t' + Λ * ‖t - t'‖) ∧
      (∀ t, ‖t‖ ≤ ρ → ∀ a ∈ D, ∀ h, twoPt F t a h ≤ F t + μ * h ^ 2) ∧
      ∀ t, ∀ a ∈ D, ∀ h, |h| ≤ 1 → twoPt F t a h ≤ F t + (μ + M) * h ^ 2 := by
  let χ : ContDiffBump (0 : Fin k → ℝ) := ⟨2 * ρ, 2 * ρ + 1, by linarith, by linarith⟩
  set b := g 0 + l * (2 * ρ) with hb
  have hb0 : 0 ≤ b := add_nonneg (hg 0) (by positivity)
  set ψ : (Fin k → ℝ) → ℝ := fun t => b * χ t with hψ
  have hψc : ContDiff ℝ 2 ψ := contDiff_const.mul χ.contDiff
  have hψs : HasCompactSupport ψ := χ.hasCompactSupport.mul_left
  obtain ⟨M, hM0, hM⟩ := exists_twoPt_le hψc hψs
  obtain ⟨Λ₁, hΛ₁⟩ := hψc.lipschitzWith_of_hasCompactSupport hψs (by norm_num)
  have hψl : ∀ t t', ψ t ≤ ψ t' + Λ₁ * ‖t - t'‖ := fun t t' => by
    have h1 := hΛ₁.dist_le_mul t t'
    rw [Real.dist_eq, dist_eq_norm] at h1
    linarith [le_abs_self (ψ t - ψ t')]
  have hgc : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨l, hl⟩) fun t t' => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h1 := hlip t t'
    have h2 := hlip t' t
    rw [norm_sub_rev] at h2
    change -(l * ‖t - t'‖) ≤ _ ∧ _ ≤ l * ‖t - t'‖
    constructor <;> linarith
  have hin : ∀ t, ‖t‖ ≤ 2 * ρ → g t ≤ ψ t := fun t ht => by
    have h1 : χ t = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ht)
    have h2 := hlip t 0
    rw [sub_zero] at h2
    simp only [hψ, h1, mul_one]
    linarith [mul_le_mul_of_nonneg_left ht hl]
  refine ⟨⟨fun t => min (g t) (ψ t), hgc.min hψc.continuous⟩, 2 * ρ + 1, max l Λ₁, M, hl.trans (le_max_left _ _), hM0,
    fun t ht => min_eq_left (hin t ht), fun u hu => ?_, fun t t' => ?_, fun t ht a ha h => ?_, fun t a ha h hh => ?_⟩
  · have h1 : χ u = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hu.le)
    change min (g u) (b * χ u) = 0
    rw [h1, mul_zero]
    exact min_eq_right (hg u)
  · change min (g t) (ψ t) ≤ min (g t') (ψ t') + max l Λ₁ * ‖t - t'‖
    have n0 := norm_nonneg (t - t')
    have h1 := mul_le_mul_of_nonneg_right (le_max_left l Λ₁) n0
    have h2 := mul_le_mul_of_nonneg_right (le_max_right l (Λ₁ : ℝ)) n0
    rcases min_choice (g t') (ψ t') with h | h <;> rw [h]
    · exact (min_le_left _ _).trans ((hlip t t').trans (by linarith))
    · exact (min_le_right _ _).trans ((hψl t t').trans (by linarith))
  · change twoPt (fun t => min (g t) (ψ t)) t a h ≤ min (g t) (ψ t) + μ * h ^ 2
    rw [min_eq_left (hin t (by linarith))]
    exact (twoPt_mono (fun t => min_le_left _ _) t a h).trans (htwo t a ha h)
  · change twoPt (fun t => min (g t) (ψ t)) t a h ≤ min (g t) (ψ t) + (μ + M) * h ^ 2
    have h1 := mul_nonneg hμ (sq_nonneg h)
    have h2 := mul_nonneg hM0 (sq_nonneg h)
    rcases min_choice (g t) (ψ t) with h3 | h3 <;> rw [h3]
    · exact (twoPt_mono (fun t => min_le_left _ _) t a h).trans ((htwo t a ha h).trans (by linarith))
    · exact (twoPt_mono (fun t => min_le_right _ _) t a h).trans ((hM t a (hD a ha) h hh).trans (by linarith))

end HorizonPrices
