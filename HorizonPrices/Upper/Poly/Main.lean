/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.DefsPoly
public import HorizonPrices.Upper.Poly.Rat
public import HorizonPrices.Upper.Poly.Value
public import HorizonPrices.Upper.Potential

@[expose] public section

/-!
# Polynomial potentials reach the price

A multiple of `∑ (y_i - y_j)²` and a constant make the inequalities of `exists_smooth_rat` strict, without an error
(`exists_polyPotential`). With `expertPrice_le_of_potential` this gives `expertPrice_eq_iInf_polyPotential`.
-/

open Finset UnknownHorizon

namespace HorizonPrices

variable {k : ℕ}

/-- `y_i - y_j`. -/
noncomputable def gap (ab : Fin k × Fin k) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) ab.1 - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) ab.2

theorem gap_apply (ab : Fin k × Fin k) (y : Fin k → ℝ) : gap ab y = y ab.1 - y ab.2 := rfl

/-- `y ↦ y - y_0 (1, ..., 1)`. -/
noncomputable def center (k : ℕ) [NeZero k] : (Fin k → ℝ) →L[ℝ] Fin k → ℝ := ContinuousLinearMap.pi fun i => gap (i, 0)

theorem center_apply [NeZero k] (y : Fin k → ℝ) (i : Fin k) : center k y i = y i - y 0 := rfl

/-- The derivatives of `g(Q y) + θ ∑ (y_i - y_j)² - c`. -/
theorem fderiv_room [NeZero k] {g : (Fin k → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (θ c : ℝ) {f : (Fin k → ℝ) → ℝ}
    (hf : f = fun y => g (center k y) + θ • ∑ ab, gap ab y ^ 2 - c) :
    (∀ y v, fderiv ℝ f y v = fderiv ℝ g (center k y) (center k v) + θ * ∑ ab, 2 * gap ab y * gap ab v) ∧
    ∀ y v, fderiv ℝ (fderiv ℝ f) y v v
      = fderiv ℝ (fderiv ℝ g) (center k y) (center k v) (center k v) + θ * ∑ ab, 2 * gap ab v * gap ab v := by
  have h1 : ∀ y, HasFDerivAt f ((fderiv ℝ g (center k y)).comp (center k) + θ • ∑ ab, (2 * gap ab y) • gap ab) y := fun y => by
    rw [hf]
    have g1 := ((hg.differentiable (by norm_num)) (center k y)).hasFDerivAt.comp y (center k).hasFDerivAt
    have g2 : HasFDerivAt (fun y => ∑ ab : Fin k × Fin k, gap ab y ^ 2) (∑ ab, (2 * gap ab y) • gap ab) y :=
      HasFDerivAt.fun_sum fun ab _ =>
        ((hasDerivAt_pow 2 (gap ab y)).comp_hasFDerivAt y (gap ab).hasFDerivAt).congr_fderiv (by norm_num)
    exact (g1.fun_add (g2.fun_const_smul θ)).sub_const c
  have h2 : ∀ y, HasFDerivAt (fun y => (fderiv ℝ g (center k y)).comp (center k) + θ • ∑ ab, (2 * gap ab y) • gap ab)
      (((ContinuousLinearMap.compL ℝ (Fin k → ℝ) (Fin k → ℝ) ℝ).flip (center k)).comp
        ((fderiv ℝ (fderiv ℝ g) (center k y)).comp (center k)) + θ • ∑ ab, ((2 : ℝ) • gap ab).smulRight (gap ab)) y := fun y => by
    have d2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) (center k y)
    have g1 := (((ContinuousLinearMap.compL ℝ (Fin k → ℝ) (Fin k → ℝ) ℝ).flip (center k)).hasFDerivAt).comp y
      (d2.hasFDerivAt.comp y (center k).hasFDerivAt)
    have g2 : HasFDerivAt (fun y => ∑ ab : Fin k × Fin k, (2 * gap ab y) • gap ab)
        (∑ ab, ((2 : ℝ) • gap ab).smulRight (gap ab)) y :=
      HasFDerivAt.fun_sum fun ab _ => (((2 : ℝ) • gap ab).hasFDerivAt (x := y)).smul_const (gap ab)
    exact g1.fun_add (g2.fun_const_smul θ)
  have e : fderiv ℝ f = fun y => (fderiv ℝ g (center k y)).comp (center k) + θ • ∑ ab, (2 * gap ab y) • gap ab :=
    funext fun y => (h1 y).fderiv
  refine ⟨fun y v => ?_, fun y v => ?_⟩
  · rw [e]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  · rw [e, (h2 y).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.smulRight_apply]

/-- **Completeness.** Above the price there is a polynomial potential. -/
theorem exists_polyPotential (hk : 2 ≤ k) {P : ℚ} (h : expertPrice k < ((P : ℝ) : EReal)) :
    ∃ (p : MvPolynomial (Fin k) ℚ) (R : ℚ), PolyPotential p R P := by
  have : NeZero k := ⟨by omega⟩
  have hkQ : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨P₁, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 h
  have hP : P₁ < P := by exact_mod_cast EReal.coe_lt_coe_iff.1 h2
  obtain ⟨f₀, P₀, hP₀, hP₁, hinv, hlow, hlip, htwo, hslope⟩ := exists_base hk h1
  have hP₁0 : (0 : ℚ) < P₁ := by exact_mod_cast hP₀.trans_lt hP₁
  -- the constants
  obtain ⟨d, hd⟩ : ∃ d, d = P - P₁ := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d / (8 * (k * k)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθk : θ * (2 * (k * k)) = d / 4 := by rw [hθ]; field_simp; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt ((P₁ + d) / (2 * θ))
  obtain ⟨R, hR⟩ : ∃ R : ℚ, R = N + 3 := ⟨_, rfl⟩
  have hR3 : 3 ≤ R := by rw [hR]; linarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
  have hRθ : P₁ + d < θ * (2 * R) := by
    rw [div_lt_iff₀ (by linarith)] at hN
    rw [hR]
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdP : (d : ℝ) = P - P₁ := by exact_mod_cast hd
  have hθR0 : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have hθkR : (θ : ℝ) * (2 * (k * k)) = d / 4 := by exact_mod_cast hθk
  have hR3R : (3 : ℝ) ≤ R := by exact_mod_cast hR3
  have hRθR : (P₁ : ℝ) + d < θ * (2 * R) := by exact_mod_cast hRθ
  obtain ⟨q, hq⟩ := exists_smooth_rat hP₀ hinv hlow hlip htwo hslope hR3R (by linarith : (0 : ℝ) < d / 8)
  -- the polynomial
  set p : MvPolynomial (Fin k) ℚ := MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.X 0) q
    + MvPolynomial.C θ * ∑ ab : Fin k × Fin k, (MvPolynomial.X ab.1 - MvPolynomial.X ab.2) ^ 2 - MvPolynomial.C (d / 2) with hp
  have val : ∀ y : Fin k → ℝ, (MvPolynomial.aeval y p : ℝ)
      = MvPolynomial.aeval (center k y) q + (θ : ℝ) • ∑ ab, gap ab y ^ 2 - (d : ℝ) / 2 := fun y => by
    have e : (fun i => (MvPolynomial.aeval y (MvPolynomial.X i - MvPolynomial.X 0 : MvPolynomial (Fin k) ℚ) : ℝ)) = center k y :=
      funext fun i => by rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, center_apply]
    rw [hp, map_sub, map_add, MvPolynomial.comp_aeval_apply, e, map_mul, map_sum, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      eq_ratCast, eq_ratCast, smul_eq_mul]
    simp only [map_pow, map_sub, MvPolynomial.aeval_X, gap_apply]
    push_cast
    rfl
  obtain ⟨D1, D2⟩ := fderiv_room (contDiff_aeval q) θ ((d : ℝ) / 2) (funext val)
  have hc : ∀ y : Fin k → ℝ, (∀ i j, y i - y j ≤ R) → ‖center k y‖ ≤ R := fun y hy =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => abs_le.2 ⟨by rw [center_apply]; linarith [hy 0 i], hy i 0⟩
  have hS : ∀ y : Fin k → ℝ, 0 ≤ ∑ ab, gap ab y ^ 2 := fun y => sum_nonneg fun ab _ => sq_nonneg _
  have hP₀R : P₀ / (R - 2) ≤ P₀ := div_le_self hP₀ (by linarith)
  refine ⟨p, R, by linarith, fun y c => ?_, fun y hy A => ?_, fun y hy i => ?_, fun y hy i j hij => ?_⟩
  · have e1 : center k (fun i => y i + c) = center k y := funext fun i => by
      rw [center_apply, center_apply, add_sub_add_right_eq_sub]
    have e2 : ∀ ab : Fin k × Fin k, gap ab (fun i => y i + c) = gap ab y := fun ab => by
      rw [gap_apply, gap_apply, add_sub_add_right_eq_sub]
    rw [val, val, e1]
    simp only [e2]
  · set a : Fin k → ℝ := fun i => if i ∈ A then 1 else 0 with ha
    have ha1 : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => by
      simp only [ha]
      split_ifs <;> norm_num
    have ha2 : ∀ i j, a i - a j ≤ 1 := fun i j => by linarith [(ha1 i).2, (ha1 j).1]
    obtain ⟨q1, -, -⟩ := hq _ (hc y hy)
    have h3 := q1 (center k a)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.2 ⟨by rw [center_apply]; linarith [ha2 0 i], ha2 i 0⟩)
      fun i j => by rw [center_apply, center_apply, sub_sub_sub_cancel_right]; exact ha2 i j
    have h4 : ∑ ab, 2 * gap ab a * gap ab a ≤ 2 * ((k : ℝ) * k) := by
      refine (sum_le_card_nsmul univ _ 2 fun ab _ => ?_).trans_eq ?_
      · have h5 : gap ab a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2
          ⟨by rw [gap_apply]; linarith [ha2 ab.2 ab.1], ha2 ab.1 ab.2⟩)
        linarith
      · rw [card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    have h5 := mul_le_mul_of_nonneg_left h4 hθR0.le
    have h6 : ∑ ab, 2 * gap ab y * gap ab y = 2 * ∑ ab, gap ab y ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun ab _ => by ring
    rw [D2, D1, h6, val, smul_eq_mul]
    rw [euler] at h3
    linarith [mul_nonneg hθR0.le (hS y)]
  · obtain ⟨-, q2, -⟩ := hq _ (hc y hy)
    have e : f₀ (center k y) = f₀ y := by
      rw [← hinv y (-y 0)]
      exact congrArg f₀ (funext fun i => by rw [center_apply, sub_eq_add_neg])
    rw [e] at q2
    rw [val, smul_eq_mul]
    linarith [hlow y i, mul_nonneg hθR0.le (hS y)]
  · obtain ⟨-, -, q3⟩ := hq _ (hc y hy)
    have h3 := q3 i j (by rw [center_apply, center_apply, sub_sub_sub_cancel_right, hij])
    have e : center k (Pi.single i 1) = unitQ i := rfl
    have hterm : ∀ ab : Fin k × Fin k, 0 ≤ 2 * gap ab y * gap ab (Pi.single i 1) := fun ab => by
      have hmax : ∀ l, y l ≤ y i := fun l => by linarith [hy l j]
      rw [gap_apply, gap_apply]
      rcases eq_or_ne ab.1 i with h1 | h1 <;> rcases eq_or_ne ab.2 i with h2 | h2
      · rw [h1, h2, sub_self, mul_zero, zero_mul]
      · rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne h2]
        linarith [hmax ab.2]
      · rw [h2, Pi.single_eq_same, Pi.single_eq_of_ne h1]
        linarith [hmax ab.1]
      · rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_self, mul_zero]
    have hji : j ≠ i := by
      rintro rfl
      linarith
    have h4 := single_le_sum (fun ab _ => hterm ab) (mem_univ (i, j))
    rw [gap_apply, gap_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji, hij] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hθR0.le
    rw [D1, e]
    linarith

/-- A polynomial potential proves an upper bound on the price. -/
theorem expertPrice_le_of_polyPotential (hk : 1 ≤ k) {p : MvPolynomial (Fin k) ℚ} {R P : ℚ} (h : PolyPotential p R P) :
    expertPrice k ≤ ((P : ℝ) : EReal) :=
  expertPrice_le_of_potential hk (by exact_mod_cast h.1 : (0 : ℝ) < R) (contDiff_aeval p) h.2.1
    (fun y hy A => (h.2.2.1 y hy A).le) (fun y hy i => (h.2.2.2.1 y hy i).le) h.2.2.2.2

theorem expertPrice_eq_iInf_polyPotential {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k = ⨅ (p : MvPolynomial (Fin k) ℚ) (R : ℚ) (P : ℚ) (_ : PolyPotential p R P), ((P : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun p => le_iInf fun R => le_iInf fun P => le_iInf fun h =>
    expertPrice_le_of_polyPotential (by omega) h) ?_
  by_contra hlt
  obtain ⟨P, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
  obtain ⟨p, R, h⟩ := exists_polyPotential hk h1
  exact absurd h2 (not_lt.2 (iInf_le_of_le p (iInf_le_of_le R (iInf_le_of_le P (iInf_le_of_le h le_rfl)))))

end HorizonPrices
