/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Poly.Smooth

@[expose] public section

/-!
# Rational coefficients

On a ball, a polynomial with real coefficients is close to one with rational coefficients, with its first two derivatives
(`exists_rat_small`). So the polynomial of `exists_smooth` can be taken rational (`exists_smooth_rat`).
-/

open Finset Metric

namespace HorizonPrices

variable {k : ℕ}

theorem differentiable_eval (p : MvPolynomial (Fin k) ℝ) : Differentiable ℝ fun t : Fin k → ℝ => MvPolynomial.eval t p :=
  (contDiff_eval p).differentiable (by norm_num)

theorem differentiable_fderiv_eval (p : MvPolynomial (Fin k) ℝ) :
    Differentiable ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t p) :=
  ((contDiff_eval p).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

theorem fderiv_eval_add (p q : MvPolynomial (Fin k) ℝ) : (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t (p + q))
    = fun t => fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t p) t + fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t q) t := by
  have e : (fun t : Fin k → ℝ => MvPolynomial.eval t (p + q)) = fun t => MvPolynomial.eval t p + MvPolynomial.eval t q :=
    funext fun t => map_add _ p q
  rw [e]
  exact funext fun t => fderiv_fun_add (differentiable_eval p t) (differentiable_eval q t)

theorem fderiv_fderiv_eval_add (p q : MvPolynomial (Fin k) ℝ) (t : Fin k → ℝ) :
    fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t (p + q)) t
      = fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t p) t
        + fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t q) t := by
  rw [fderiv_eval_add]
  exact fderiv_fun_add (differentiable_fderiv_eval p t) (differentiable_fderiv_eval q t)

/-- The polynomial `e` and its first two derivatives are at most `δ` on the ball of radius `R`. -/
def Small (R δ : ℝ) (e : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ t : Fin k → ℝ, ‖t‖ ≤ R → |MvPolynomial.eval t e| ≤ δ ∧ ‖fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t e) t‖ ≤ δ ∧
    ∀ a : Fin k → ℝ, ‖a‖ ≤ 1 → |fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t e) t a a| ≤ δ

theorem Small.add {R δ δ' : ℝ} {p q : MvPolynomial (Fin k) ℝ} (hp : Small R δ p) (hq : Small R δ' q) :
    Small R (δ + δ') (p + q) := fun t ht => by
  obtain ⟨p1, p2, p3⟩ := hp t ht
  obtain ⟨q1, q2, q3⟩ := hq t ht
  rw [fderiv_fderiv_eval_add, fderiv_eval_add, map_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add p1 q1), (norm_add_le _ _).trans (add_le_add p2 q2),
    fun a ha => (abs_add_le _ _).trans (add_le_add (p3 a ha) (q3 a ha))⟩

/-- Every polynomial is small up to a constant. -/
theorem exists_small (R : ℝ) (p : MvPolynomial (Fin k) ℝ) : ∃ B, 0 ≤ B ∧ ∀ c, Small R (|c| * B) (MvPolynomial.C c * p) := by
  have c0 := (contDiff_eval p).continuous
  have c1 := (contDiff_eval p).continuous_fderiv (by norm_num)
  have c2 := ((contDiff_eval p).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have c3 := (c0.abs.add c1.norm).add (Continuous.norm (E := (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) c2)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin k → ℝ) R).exists_bound_of_continuousOn c3.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun c t ht => ?_⟩
  have a0 := abs_nonneg (MvPolynomial.eval t p)
  have a1 : 0 ≤ ‖fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t p) t‖ := norm_nonneg _
  have a2 : 0 ≤ ‖fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t p) t‖ := ContinuousLinearMap.opNorm_nonneg _
  have h1 : |MvPolynomial.eval t p| + ‖fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t p) t‖
      + ‖fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t p) t‖ ≤ max B 0 :=
    (le_abs_self _).trans ((hB t (mem_closedBall_zero_iff.2 ht)).trans (le_max_left B 0))
  have e0 : (fun t : Fin k → ℝ => MvPolynomial.eval t (MvPolynomial.C c * p)) = fun t => c • MvPolynomial.eval t p :=
    funext fun t => by rw [map_mul, MvPolynomial.eval_C, smul_eq_mul]
  have e1 : (fderiv ℝ fun t : Fin k → ℝ => c • MvPolynomial.eval t p)
      = fun t => c • fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t p) t :=
    funext fun t => fderiv_fun_const_smul (differentiable_eval p t) c
  have e2 : fderiv ℝ (fun t => c • fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t p) t) t
      = c • fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t p) t :=
    fderiv_fun_const_smul (differentiable_fderiv_eval p t) c
  rw [e0, e1, e2, norm_smul, map_mul, MvPolynomial.eval_C, abs_mul, Real.norm_eq_abs]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c), mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c),
    fun a ha => ?_⟩
  rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  have h2 := (fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t p) t).le_opNorm₂ a a
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left ha a2) ha (norm_nonneg a) (by linarith)
  exact h2.trans (h3.trans (by linarith))

/-- A real polynomial is a rational one plus a small one. -/
theorem exists_rat_small (R : ℝ) (p : MvPolynomial (Fin k) ℝ) :
    ∀ δ, 0 < δ → ∃ (q : MvPolynomial (Fin k) ℚ) (e : MvPolynomial (Fin k) ℝ),
      p = MvPolynomial.map (algebraMap ℚ ℝ) q + e ∧ Small R δ e := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    intro δ hδ
    obtain ⟨B, hB, h⟩ := exists_small R (MvPolynomial.monomial m (1 : ℝ))
    obtain ⟨b, hb⟩ := exists_rat_near a (div_pos hδ (by linarith : 0 < B + 1))
    refine ⟨MvPolynomial.monomial m b, MvPolynomial.C (a - b) * MvPolynomial.monomial m 1, ?_, fun t ht => ?_⟩
    · rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, ← map_add, mul_one, eq_ratCast, add_sub_cancel]
    · have h1 : |a - b| * B ≤ δ := by
        have h2 := mul_le_mul_of_nonneg_right hb.le (by linarith : 0 ≤ B + 1)
        rw [div_mul_cancel₀ _ (by linarith : B + 1 ≠ 0)] at h2
        linarith [abs_nonneg (a - b)]
      obtain ⟨h2, h3, h4⟩ := h (a - b) t ht
      exact ⟨h2.trans h1, h3.trans h1, fun x hx => (h4 x hx).trans h1⟩
  | add p p' hp hp' =>
    intro δ hδ
    obtain ⟨q, e, h1, h2⟩ := hp (δ / 2) (by linarith)
    obtain ⟨q', e', h1', h2'⟩ := hp' (δ / 2) (by linarith)
    refine ⟨q + q', e + e', ?_, ?_⟩
    · rw [h1, h1', map_add]
      abel
    · rw [← add_halves δ]
      exact h2.add h2'

theorem aeval_eq (q : MvPolynomial (Fin k) ℚ) (t : Fin k → ℝ) :
    MvPolynomial.aeval t q = MvPolynomial.eval t (MvPolynomial.map (algebraMap ℚ ℝ) q) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]

theorem contDiff_aeval (q : MvPolynomial (Fin k) ℚ) : ContDiff ℝ 2 fun t : Fin k → ℝ => (MvPolynomial.aeval t q : ℝ) := by
  have e : (fun t : Fin k → ℝ => (MvPolynomial.aeval t q : ℝ))
      = fun t => MvPolynomial.eval t (MvPolynomial.map (algebraMap ℚ ℝ) q) := funext fun t => aeval_eq q t
  rw [e]
  exact contDiff_eval _

/-- `exists_smooth` with rational coefficients. -/
theorem exists_smooth_rat [NeZero k] {f₀ : (Fin k → ℝ) → ℝ} {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hinv : ∀ y c, f₀ (fun i => y i + c) = f₀ y) (hlow : ∀ y i, (∑ j, y j) / k - y i - P₀ ≤ f₀ y)
    (hlip : ∀ y y', f₀ y ≤ f₀ y' + 2 * ‖y - y'‖)
    (htwo : ∀ y a, (∀ i j, a i - a j ≤ 1) → ∀ h, twoPt f₀ y a h ≤ f₀ y)
    (hslope : ∀ y i j R s, 0 < R → R ≤ y i - y j → 0 ≤ s → s ≤ R → f₀ (y - s • Pi.single i 1) ≤ f₀ y + s * (P₀ / R - 1 / k))
    {R η : ℝ} (hR : 3 ≤ R) (hη : 0 < η) :
    ∃ q : MvPolynomial (Fin k) ℚ, ∀ t : Fin k → ℝ, ‖t‖ ≤ R →
      (∀ a : Fin k → ℝ, ‖a‖ ≤ 1 → (∀ i j, a i - a j ≤ 1) →
        fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => (MvPolynomial.aeval t q : ℝ)) t a a
          ≤ euler (fun t : Fin k → ℝ => (MvPolynomial.aeval t q : ℝ)) t + η) ∧
      f₀ t - η ≤ MvPolynomial.aeval t q ∧
      ∀ i j, t i - t j = R →
        1 / k - P₀ / (R - 2) - η ≤ fderiv ℝ (fun t : Fin k → ℝ => (MvPolynomial.aeval t q : ℝ)) t (unitQ i) := by
  obtain ⟨p, hp⟩ := exists_smooth hP₀ hinv hlow hlip htwo hslope hR (half_pos hη)
  have hR2 : 0 < 2 * (R + 2) := by linarith
  set δ := η / (2 * (R + 2)) with hδ
  have hδ0 : 0 < δ := div_pos hη hR2
  have hδη : δ * (2 * (R + 2)) = η := div_mul_cancel₀ _ hR2.ne'
  obtain ⟨q, e, hpq, he⟩ := exists_rat_small R p δ hδ0
  refine ⟨q, fun t ht => ?_⟩
  have e0 : (fun t : Fin k → ℝ => (MvPolynomial.aeval t q : ℝ))
      = fun t => MvPolynomial.eval t (MvPolynomial.map (algebraMap ℚ ℝ) q) := funext fun t => aeval_eq q t
  obtain ⟨e1, e2, e3⟩ := he t ht
  obtain ⟨p1, p2, p3⟩ := hp t ht
  have hδR := mul_nonneg hδ0.le (by linarith : 0 ≤ R)
  rw [euler, e0, aeval_eq]
  rw [hpq, map_add] at p2
  -- a linear form of norm at most `δ`
  have lin : ∀ v : Fin k → ℝ, |fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t e) t v| ≤ δ * ‖v‖ := fun v =>
    ((fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t e) t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right e2 (norm_nonneg v))
  refine ⟨fun a ha1 ha2 => ?_, ?_, fun i j hij => ?_⟩
  · have h1 := p1 a ha1 ha2
    rw [euler, hpq, fderiv_fderiv_eval_add, fderiv_eval_add, map_add, _root_.add_apply, _root_.add_apply, _root_.add_apply] at h1
    have h2 : |fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t e) t a a| ≤ δ := by
      exact e3 a ha1
    have h5 := (lin t).trans (mul_le_mul_of_nonneg_left ht hδ0.le)
    linarith [abs_le.1 h2, abs_le.1 h5, abs_le.1 e1]
  · linarith [abs_le.1 e1]
  · have h1 := p3 i j hij
    rw [hpq, fderiv_eval_add, _root_.add_apply] at h1
    have h2 := (lin (unitQ i)).trans (mul_le_mul_of_nonneg_left (norm_unitQ_le i) hδ0.le)
    linarith [abs_le.1 h2]

end HorizonPrices
