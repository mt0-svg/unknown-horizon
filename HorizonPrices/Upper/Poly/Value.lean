/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Price
public import HorizonPrices.Upper.Poly.Cutoff

@[expose] public section

/-!
# The value of the trees as a potential

If the price of `k` experts is below `P`, some `C < 2 P` bounds the trees, and `f₀(y) = V(2 y, 1) / 2`, with `V` the value of the
trees for `C`, has the properties of a potential in the form of finite differences (`exists_base`). This is all that the
construction of a polynomial potential uses of the game.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset UnknownHorizon

namespace HorizonPrices

variable {k : ℕ}

section

variable [NeZero k]

theorem expGain_le_norm {S : Fin k → ℝ} {a : ℝ} (h : ∀ i, |S i| ≤ a) : expGain k S ≤ 2 * a := by
  have hk := k_pos (k := k)
  have h1 : (∑ i, S i) / k ≤ a := by
    rw [div_le_iff₀ hk]
    refine (sum_le_sum fun i _ => (le_abs_self _).trans (h i)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h2 : -a ≤ ⨅ i, S i := le_ciInf fun i => (abs_le.1 (h i)).1
  rw [expGain_eq]
  linarith

/-- Half the gap. -/
theorem expRange_le_of_gap {S : Fin k → ℝ} {a : ℝ} (h : ∀ i j, S i - S j ≤ 2 * a) : expRange k S ≤ a := by
  have h1 := gain_experts.pair S
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := S)
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := -S)
  rw [expGain_eq, expGain_eq, ← hi, ← hj] at h1
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div] at h1
  linarith [h j i]

variable {C : ℝ} (hC : 0 ≤ C) (hT : TreeBound (expGain k) (expRange k) C)

/-- `V(2 y, 1) / 2`. -/
noncomputable def base (k : ℕ) (C : ℝ) (y : Fin k → ℝ) : ℝ := homValue (expGain k) (expRange k) C (fun i => 2 * y i) 1 / 2

include hC hT

theorem base_const (y : Fin k → ℝ) (c : ℝ) : base k C (fun i => y i + c) = base k C y := by
  rw [base, base, le_antisymm
    (value_le_of_const hC hT (S := fun i => 2 * (y i + c)) (S' := fun i => 2 * y i) (2 * c) (fun i => by ring) zero_le_one)
    (value_le_of_const hC hT (S := fun i => 2 * y i) (S' := fun i => 2 * (y i + c)) (-(2 * c)) (fun i => by ring) zero_le_one)]

theorem le_base (y : Fin k → ℝ) (i : Fin k) : (∑ j, y j) / k - y i - C / 2 ≤ base k C y := by
  have h1 := le_homValue gain_experts hC hT (fun i => 2 * y i) zero_le_one
  have h2 : ⨅ j, 2 * y j ≤ 2 * y i := ciInf_le (Set.finite_range _).bddBelow i
  rw [expGain_eq, sqrt_one, mul_one, ← mul_sum, mul_div_assoc] at h1
  rw [base]
  linarith

theorem base_lip (y y' : Fin k → ℝ) : base k C y ≤ base k C y' + 2 * ‖y - y'‖ := by
  have h1 := homValue_lip gain_experts hC hT (fun i => 2 * y i) (fun i => 2 * y' i) zero_le_one
  have h2 : expGain k ((fun i => 2 * y i) - fun i => 2 * y' i) ≤ 2 * (2 * ‖y - y'‖) := expGain_le_norm fun i => by
    have h3 := norm_le_pi_norm (y - y') i
    rw [Real.norm_eq_abs, Pi.sub_apply] at h3
    rw [Pi.sub_apply, ← mul_sub, abs_mul, abs_two]
    linarith
  rw [base, base]
  linarith

/-- The two point inequality, in every direction of gap at most `1`. -/
theorem base_twoPt (y a : Fin k → ℝ) (ha : ∀ i j, a i - a j ≤ 1) (h : ℝ) : twoPt (base k C) y a h ≤ base k C y := by
  set S : Fin k → ℝ := fun i => 2 * y i with hS
  set b : Fin k → ℝ := fun i => 2 * a i with hb
  have hb1 : expRange k b ≤ 1 := expRange_le_of_gap fun i j => by
    simp only [hb]
    linarith [ha i j]
  have hN : expRange k (h • b) ^ 2 ≤ h ^ 2 := by
    rw [gain_experts.N_smul, mul_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg h) (pow_le_one₀ (gain_experts.N_nonneg b) hb1)
  have h1 := homValue_mean gain_experts hC hT (.node (h • b) .leaf .leaf) S zero_le_one
  rw [FairTree.mean_node, FairTree.mean_leaf, FairTree.mean_leaf] at h1
  have h0 : 0 ≤ 1 + expRange k (h • b) ^ 2 := by positivity
  have h2 := homValue_anti gain_experts hC hT (S + h • b) h0 (by linarith : 1 + expRange k (h • b) ^ 2 ≤ 1 + h ^ 2)
  have h3 := homValue_anti gain_experts hC hT (S - h • b) h0 (by linarith : 1 + expRange k (h • b) ^ 2 ≤ 1 + h ^ 2)
  set r := √(1 + h ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 * 1 = 1 + h ^ 2 := by rw [mul_one, hr, sq_sqrt (by positivity)]
  have scale : ∀ S' : Fin k → ℝ, homValue (expGain k) (expRange k) C S' (1 + h ^ 2)
      = r * homValue (expGain k) (expRange k) C (r⁻¹ • S') 1 := fun S' => by
    have h4 := homValue_smul gain_experts hC hT hr0 (r⁻¹ • S') zero_le_one
    rwa [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, hr2] at h4
  rw [scale] at h2 h3
  have e1 : (fun i => 2 * (r⁻¹ • (y + h • a)) i) = r⁻¹ • (S + h • b) := funext fun i => by
    simp only [hS, hb, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have e2 : (fun i => 2 * (r⁻¹ • (y - h • a)) i) = r⁻¹ • (S - h • b) := funext fun i => by
    simp only [hS, hb, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [twoPt, base, base, base, ← hr, e1, e2]
  linarith

/-- A coordinate that is `R` above another one goes down with a slope close to `1/k`: convexity on a segment of length `R`. -/
theorem base_slope {y : Fin k → ℝ} {i j : Fin k} {R s : ℝ} (hR : 0 < R) (hy : R ≤ y i - y j) (hs : 0 ≤ s) (hsR : s ≤ R) :
    base k C (y - s • Pi.single i 1) ≤ base k C y + s * (C / 2 / R - 1 / k) := by
  have hk := k_pos (k := k)
  obtain ⟨l, hl⟩ := Finite.exists_min y
  set S : Fin k → ℝ := fun n => 2 * y n with hS
  set S' : Fin k → ℝ := fun n => 2 * (y - R • Pi.single i 1 : Fin k → ℝ) n with hS'
  have hθ0 : 0 ≤ s / R := div_nonneg hs hR.le
  have hθ1 : 0 ≤ 1 - s / R := sub_nonneg.2 ((div_le_one hR).2 hsR)
  have h1 := (homValue_convex gain_experts hC hT zero_le_one).2 (Set.mem_univ S) (Set.mem_univ S') hθ1 hθ0 (sub_add_cancel _ _)
  have e : (1 - s / R) • S + (s / R) • S' = fun n => 2 * (y - s • Pi.single i 1 : Fin k → ℝ) n := funext fun n => by
    simp only [hS, hS', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [e, smul_eq_mul, smul_eq_mul] at h1
  -- the value at the end of the segment
  have h2 : homValue (expGain k) (expRange k) C S' 1 ≤ 2 * ((∑ n, y n) / k) - 2 * (R / k) - 2 * y l := by
    refine (homValue_le gain_experts hC hT S' zero_le_one).trans ?_
    have h3 : 2 * y l ≤ ⨅ n, S' n := le_ciInf fun n => by
      simp only [hS', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne n i with rfl | hn
      · rw [Pi.single_eq_same]
        linarith [hl j]
      · rw [Pi.single_eq_of_ne hn]
        linarith [hl n]
    have h4 : ∑ n, S' n = 2 * ∑ n, y n - 2 * R := by
      simp only [hS', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, ← mul_sum]
      simp
    rw [expGain_eq, h4, sub_div, mul_div_assoc, mul_div_assoc]
    linarith
  have h5 := le_base hC hT y l
  rw [base] at h5
  have h6 : homValue (expGain k) (expRange k) C S' 1 ≤ homValue (expGain k) (expRange k) C S 1 + (C - 2 * (R / k)) := by
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 hθ0
  have e2 : s / R * (C - 2 * (R / k)) = 2 * (s * (C / 2 / R - 1 / k)) := by
    field_simp
  rw [base, base]
  linarith

end

/-- What is used of the game: a function of the class of the potentials, in finite differences. -/
theorem exists_base (hk : 2 ≤ k) {P : ℝ} (h : expertPrice k < (P : EReal)) :
    ∃ (f₀ : (Fin k → ℝ) → ℝ) (P₀ : ℝ), 0 ≤ P₀ ∧ P₀ < P ∧ (∀ y c, f₀ (fun i => y i + c) = f₀ y) ∧
      (∀ y i, (∑ j, y j) / k - y i - P₀ ≤ f₀ y) ∧ (∀ y y', f₀ y ≤ f₀ y' + 2 * ‖y - y'‖) ∧
      (∀ y a, (∀ i j, a i - a j ≤ 1) → ∀ h, twoPt f₀ y a h ≤ f₀ y) ∧
      ∀ y i j R s, 0 < R → R ≤ y i - y j → 0 ≤ s → s ≤ R → f₀ (y - s • Pi.single i 1) ≤ f₀ y + s * (P₀ / R - 1 / k) := by
  have : NeZero k := ⟨by omega⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hP : 0 < P := by
    have h1 := (expertPrice_bounds hk).1.trans_lt h
    have h2 : 0 ≤ gamma * (k - 1) / k := div_nonneg (mul_nonneg gamma_pos.le (by linarith)) (by linarith)
    exact h2.trans_lt (EReal.coe_lt_coe_iff.1 h1)
  obtain ⟨C, hC, hT, hCP⟩ : ∃ C : ℝ, 0 ≤ C ∧ TreeBound (expGain k) (expRange k) C ∧ C < 2 * P := by
    by_contra h1
    push Not at h1
    exact absurd h (not_lt.2 (le_expertPrice_of_trees hk hP h1))
  exact ⟨base k C, C / 2, by linarith, by linarith, base_const hC hT, le_base hC hT, base_lip hC hT, base_twoPt hC hT,
    fun y i j R s hR hy hs hsR => base_slope hC hT hR hy hs hsR⟩

end HorizonPrices
