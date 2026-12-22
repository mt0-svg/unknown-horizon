/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Average
public import HorizonPrices.Upper.Step
public import UnknownHorizon.General.BodyEq
public import UnknownHorizon.General.ExpertsUpper
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

/-!
# A learner from a function of class `C²`

At the past costs `L` and the clock `w` the learner minimizes, over the `y` with gaps at most
`R`, `cost f L w y = max_i (√w y_i - L_i) + √w (f(y) - mean y)`. It does not change when a constant is added to `y`, so the box
`[0, R]^k` is enough. With `z = √w y - max_i (√w y_i - L_i)` this is a minimum over the `z ≤ L`. The play is
`p_i = 1/k - ∂_i f(y)`.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter UnknownHorizon
open scoped Topology

namespace HorizonPrices

variable {k : ℕ} {f : (Fin k → ℝ) → ℝ} {R P : ℝ}

/-- What the learner minimizes. -/
noncomputable def cost (f : (Fin k → ℝ) → ℝ) (L : Fin k → ℝ) (w : ℝ) (y : Fin k → ℝ) : ℝ :=
  top (√w • y - L) + √w * (f y - (∑ j, y j) / k)

/-- `p_i = 1/k - ∂_i f(y)`. -/
noncomputable def play (f : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) (i : Fin k) : ℝ := 1 / k - fderiv ℝ f y (Pi.single i 1)

/-- The vectors with coordinates in `[0, a]`. -/
def box (k : ℕ) (a : ℝ) : Set (Fin k → ℝ) := Set.Icc 0 fun _ => a

theorem box_gap {y : Fin k → ℝ} (hy : y ∈ box k R) (i j : Fin k) : y i - y j ≤ R := by
  have h1 : 0 ≤ y j := hy.1 j
  have h2 : y i ≤ R := hy.2 i
  linarith

theorem sum_play_mul (y v : Fin k → ℝ) : ∑ i, play f y i * v i = (∑ i, v i) / k - fderiv ℝ f y v := by
  have h : fderiv ℝ f y v = ∑ i, fderiv ℝ f y (Pi.single i 1) * v i := by
    conv_lhs => rw [← univ_sum_single v, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (v i) : Fin k → ℝ) = v i • Pi.single i 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, mul_comm]
  rw [h, sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [play]; ring

section

variable [NeZero k] (hf : ContDiff ℝ 2 f) (hc : ∀ (y : Fin k → ℝ) (c : ℝ), f (fun i => y i + c) = f y)

theorem k_pos' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

theorem top_add_const (v : Fin k → ℝ) (c : ℝ) : top (fun i => v i + c) = top v + c := by
  refine le_antisymm (top_le fun i => by linarith [UnknownHorizon.le_top v i]) ?_
  have h : top v ≤ top (fun i => v i + c) - c := top_le fun i => by
    linarith [UnknownHorizon.le_top (fun i => v i + c) i]
  linarith

include hc in
theorem cost_const (L : Fin k → ℝ) (w : ℝ) (y : Fin k → ℝ) (c : ℝ) : cost f L w (fun i => y i + c) = cost f L w y := by
  have hk := k_pos' (k := k)
  have e1 : √w • (fun i => y i + c) - L = fun i => (√w • y - L) i + √w * c := funext fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : (∑ j, (y j + c)) / (k : ℝ) = (∑ j, y j) / k + c := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hk.ne']
  rw [cost, cost, e1, top_add_const, hc, e2]
  ring

include hf in
theorem continuous_cost (L : Fin k → ℝ) (w : ℝ) : Continuous (cost f L w) :=
  (UnknownHorizon.continuous_top.comp ((continuous_id.const_smul √w).sub continuous_const)).add
    (continuous_const.mul (hf.continuous.sub ((continuous_finsetSum _ fun i _ => continuous_apply i).div_const _)))

include hf hc in
theorem exists_minimizer (hR : 0 < R) (L : Fin k → ℝ) (w : ℝ) :
    ∃ y ∈ box k R, ∀ y' : Fin k → ℝ, (∀ i j, y' i - y' j ≤ R) → cost f L w y ≤ cost f L w y' := by
  obtain ⟨y, hy, hmin⟩ := (isCompact_Icc : IsCompact (box k R)).exists_isMinOn
    ⟨0, le_rfl, fun _ => hR.le⟩ (continuous_cost hf L w).continuousOn
  refine ⟨y, hy, fun y' hy' => ?_⟩
  obtain ⟨i, hi⟩ := Finite.exists_min y'
  rw [← cost_const hc L w y' (-y' i)]
  exact hmin ⟨fun j => by have := hi j; simp only [Pi.zero_apply]; linarith,
    fun j => by have := hy' j i; simp only; linarith⟩

include hf hc in
theorem sum_play (y : Fin k → ℝ) : ∑ i, play f y i = 1 := by
  have h1 : fderiv ℝ f y (fun _ => 1) = 0 := by
    have h2 := ((hf.differentiable (by norm_num)) y).hasFDerivAt.hasLineDerivAt fun _ => 1
    have h3 : (fun t : ℝ => f (y + t • fun _ => 1)) = fun _ => f y := funext fun t => by
      rw [← hc y t]
      congr 1
      funext i
      simp
    rw [HasLineDerivAt, h3] at h2
    exact h2.unique (hasDerivAt_const _ _)
  have h2 := sum_play_mul (f := f) y fun _ => 1
  rw [h1, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self (k_pos' (k := k)).ne'] at h2
  simpa using h2

/-! ## The play at a minimizer -/

section Min

variable {L y : Fin k → ℝ} {w : ℝ} (hw : 0 < w) (hy : ∀ i j, y i - y j ≤ R)
  (hmin : ∀ y' : Fin k → ℝ, (∀ i j, y' i - y' j ≤ R) → cost f L w y ≤ cost f L w y')
include hf hw hy hmin

/-- A coordinate that can be lowered has a nonnegative weight. -/
theorem play_nonneg_of_room {i : Fin k} (hi : ∀ j, y j - y i < R) : 0 ≤ play f y i := by
  have hσ : 0 < √w := sqrt_pos.2 hw
  set d : Fin k → ℝ := Pi.single i (-1) with hd
  have hd0 : ∀ j, d j ≤ 0 := fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp [hd]
    · simp [hd, h]
  have hd1 : ∀ j, -1 ≤ d j := fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp [hd]
    · simp [hd, h]
  have hdi : ∀ j, j ≠ i → d j = 0 := fun j h => by simp [hd, h]
  have hsum : ∑ j, d j = -1 := by simp [hd]
  -- the derivative along `d`
  have h1 := ((hf.differentiable (by norm_num)) y).hasFDerivAt.hasLineDerivAt d
  have h2 : fderiv ℝ f y d + 1 / k = play f y i := by
    have h3 := sum_play_mul (f := f) y d
    rw [hsum, sum_eq_single i (fun j _ hj => by rw [hdi j hj, mul_zero]) fun h => absurd (mem_univ i) h,
      show d i = -1 by simp [hd]] at h3
    have h4 : (-1 : ℝ) / k = -(1 / k) := neg_div _ _
    linarith
  obtain ⟨a, ha⟩ := Finite.exists_max y
  have hε : 0 < R - (y a - y i) := by linarith [hi a]
  have h3 : Tendsto (fun t : ℝ => t⁻¹ • (f (y + (0 + t) • d) - f (y + (0 : ℝ) • d))) (𝓝[>] 0) (𝓝 (fderiv ℝ f y d)) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  have h4 : -(1 / (k : ℝ)) ≤ fderiv ℝ f y d := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT hε] with t ht
    have ht0 : 0 < t := ht.1
    have hgap : ∀ b c, (y + t • d) b - (y + t • d) c ≤ R := fun b c => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e1 := mul_nonpos_of_nonneg_of_nonpos ht0.le (hd0 b)
      rcases eq_or_ne c i with rfl | h
      · have e2 := mul_le_mul_of_nonneg_left (hd1 c) ht0.le
        linarith [ha b, ht.2]
      · rw [hdi c h, mul_zero]
        linarith [hy b c]
    have h5 := hmin _ hgap
    have h6 : top (√w • (y + t • d) - L) ≤ top (√w • y - L) := top_le fun j => by
      refine le_trans ?_ (UnknownHorizon.le_top (√w • y - L) j)
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have := mul_nonpos_of_nonneg_of_nonpos hσ.le (mul_nonpos_of_nonneg_of_nonpos ht0.le (hd0 j))
      linarith
    have h7 : (∑ j, (y + t • d) j) / (k : ℝ) = (∑ j, y j) / k - t * (1 / k) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hsum]
      ring
    rw [cost, cost, h7] at h5
    have h8 : f y - (∑ j, y j) / k ≤ f (y + t • d) - ((∑ j, y j) / k - t * (1 / k)) :=
      le_of_mul_le_mul_left (by linarith) hσ
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht0]
    linarith
  linarith

variable (h3 : ∀ y : Fin k → ℝ, (∀ i j, y i - y j ≤ R) → ∀ i j, y i - y j = R → 1 / k < fderiv ℝ f y (Pi.single i 1))
include h3

theorem play_nonneg (hR : 0 < R) (i : Fin k) : 0 ≤ play f y i := by
  refine play_nonneg_of_room hf hw hy hmin fun j => ?_
  by_contra h
  have e : y j - y i = R := le_antisymm (hy j i) (not_lt.1 h)
  have h1 := play_nonneg_of_room hf hw hy hmin (i := j) fun l => by linarith [hy l i]
  have h2 := h3 y hy j i e
  rw [play] at h1
  linarith

end Min

/-! ## Compactness -/

include hf in
omit [NeZero k] in
theorem continuous_play (i : Fin k) : Continuous fun y => play f y i :=
  continuous_const.sub ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)

include hf in
/-- The points where the play is in the simplex stay away from the edge. -/
theorem exists_room
    (h3 : ∀ y : Fin k → ℝ, (∀ i j, y i - y j ≤ R) → ∀ i j, y i - y j = R → 1 / k < fderiv ℝ f y (Pi.single i 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ box k R, (∀ i, 0 ≤ play f y i) → ∀ i j, y i - y j ≤ R - δ := by
  set S : Set (Fin k → ℝ) := box k R ∩ ⋂ i, {y | 0 ≤ play f y i} with hS
  have hcomp : IsCompact S := (isCompact_Icc : IsCompact (box k R)).inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_play hf i))
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun y hy hp => ?_⟩
    have : y ∈ S := ⟨hy, Set.mem_iInter.2 hp⟩
    rw [h] at this
    exact absurd this (Set.notMem_empty y)
  · obtain ⟨y₀, hy₀, hmax⟩ := hcomp.exists_isMaxOn h
      ((UnknownHorizon.continuous_top (k := k)).add (UnknownHorizon.continuous_top.comp continuous_neg)).continuousOn
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := y₀)
    obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := -y₀)
    have h1 : y₀ a - y₀ b < R := by
      refine lt_of_le_of_ne (box_gap hy₀.1 a b) fun e => ?_
      have h2 := h3 y₀ (box_gap hy₀.1) a b e
      have h4 : 0 ≤ play f y₀ a := Set.mem_iInter.1 hy₀.2 a
      rw [play] at h4
      linarith
    refine ⟨R - (y₀ a - y₀ b), by linarith, fun y hy hp i j => ?_⟩
    have h2 : top y + top (-y) ≤ top y₀ + top (-y₀) := hmax (⟨hy, Set.mem_iInter.2 hp⟩ : y ∈ S)
    have h4 : top y₀ = y₀ a := ha.symm
    have h5 : top (-y₀) = -y₀ b := hb.symm
    have h6 := UnknownHorizon.le_top y i
    have h7 := UnknownHorizon.le_top (-y) j
    rw [Pi.neg_apply] at h7
    linarith

include hf in
omit [NeZero k] in
/-- One constant for the derivatives that the step uses. -/
theorem exists_bound (a : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ box k a, |euler f y| ≤ K
    ∧ |fderiv ℝ (fderiv ℝ f) y y y| ≤ K
    ∧ ∀ A, |fderiv ℝ (fderiv ℝ f) y y (one A)| ≤ K ∧ |fderiv ℝ (fderiv ℝ f) y (one A) y| ≤ K := by
  have c1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ f)) := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have c3 : Continuous fun y => |euler f y| + |fderiv ℝ (fderiv ℝ f) y y y|
      + ∑ A : Finset (Fin k), (|fderiv ℝ (fderiv ℝ f) y y (one A)| + |fderiv ℝ (fderiv ℝ f) y (one A) y|) :=
    ((((c1.clm_apply continuous_id).sub hf.continuous).abs).add
      ((c2.clm_apply continuous_id).clm_apply continuous_id).abs).add
      (continuous_finsetSum _ fun A _ => ((c2.clm_apply continuous_id).clm_apply continuous_const).abs.add
        ((c2.clm_apply continuous_const).clm_apply continuous_id).abs)
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (box k a)).exists_bound_of_continuousOn c3.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun y hy => ?_⟩
  have h1 := (le_abs_self _).trans ((hK y hy).trans (le_max_left K 0))
  have h2 : ∀ A : Finset (Fin k), 0 ≤ |fderiv ℝ (fderiv ℝ f) y y (one A)| + |fderiv ℝ (fderiv ℝ f) y (one A) y| :=
    fun A => by positivity
  have h3 := sum_nonneg fun A (_ : A ∈ (univ : Finset (Finset (Fin k)))) => h2 A
  have h4 := abs_nonneg (euler f y)
  have h5 := abs_nonneg (fderiv ℝ (fderiv ℝ f) y y y)
  refine ⟨by linarith, by linarith, fun A => ?_⟩
  have h6 := single_le_sum (fun A _ => h2 A) (mem_univ A)
  exact ⟨by linarith [abs_nonneg (fderiv ℝ (fderiv ℝ f) y (one A) y)],
    by linarith [abs_nonneg (fderiv ℝ (fderiv ℝ f) y y (one A))]⟩

end

/-! ## One round -/

theorem one_mem (A : Finset (Fin k)) (i : Fin k) : 0 ≤ one A i ∧ one A i ≤ 1 := by
  rw [one]
  split_ifs <;> norm_num

/-- The points of the path of a step stay in the larger box, with gaps at most `R`. -/
theorem path_mem {y : Fin k → ℝ} (hy : y ∈ box k R) {δ w : ℝ} (hδ : ∀ i j, y i - y j ≤ R - δ) (hw : 1 ≤ w)
    (hw' : 1 ≤ δ * √w) (hR : 0 < R) (A : Finset (Fin k)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    path (√w • y) (one A) w s ∈ box k (R + 1) ∧
      ∀ i j, path (√w • y) (one A) w s i - path (√w • y) (one A) w s j ≤ R := by
  have hσ : 1 ≤ √w := one_le_sqrt.2 hw
  have hH : √w ≤ √(w + s ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hH0 : 0 < √(w + s ^ 2) := by linarith
  have e : ∀ i, path (√w • y) (one A) w s i = (√w * y i + s * one A i) / √(w + s ^ 2) := fun i => by
    simp only [path, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  have hv : ∀ i, 0 ≤ s * one A i ∧ s * one A i ≤ 1 := fun i =>
    ⟨mul_nonneg hs.1 (one_mem A i).1, (mul_le_of_le_one_right hs.1 (one_mem A i).2).trans hs.2⟩
  have hRH := mul_le_mul_of_nonneg_left hH hR.le
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i j => ?_⟩
  · rw [e, Pi.zero_apply]
    have : 0 ≤ y i := hy.1 i
    exact div_nonneg (add_nonneg (by positivity) (hv i).1) hH0.le
  · rw [e, div_le_iff₀ hH0]
    have := mul_le_mul_of_nonneg_left (hy.2 i : y i ≤ R) (sqrt_nonneg w)
    linarith [(hv i).2]
  · rw [e, e, ← sub_div, div_le_iff₀ hH0]
    have := mul_le_mul_of_nonneg_left (hδ i j) (sqrt_nonneg w)
    linarith [(hv i).2, (hv j).1]

theorem cost_step [NeZero k] (hf : ContDiff ℝ 2 f) (hR : 0 < R)
    (h1 : ∀ y : Fin k → ℝ, (∀ i j, y i - y j ≤ R) → ∀ A : Finset (Fin k),
      fderiv ℝ (fderiv ℝ f) y (fun i => if i ∈ A then 1 else 0) (fun i => if i ∈ A then 1 else 0) ≤ fderiv ℝ f y y - f y)
    {K : ℝ} (hK : ∀ y ∈ box k (R + 1), |euler f y| ≤ K ∧ |fderiv ℝ (fderiv ℝ f) y y y| ≤ K
      ∧ ∀ A, |fderiv ℝ (fderiv ℝ f) y y (one A)| ≤ K ∧ |fderiv ℝ (fderiv ℝ f) y (one A) y| ≤ K)
    {y : Fin k → ℝ} (hy : y ∈ box k R) {δ w : ℝ} (hδ : ∀ i j, y i - y j ≤ R - δ) (hw : 1 ≤ w) (hw' : 1 ≤ δ * √w)
    (L : Fin k → ℝ) (A : Finset (Fin k)) :
    ∃ y' : Fin k → ℝ, (∀ i j, y' i - y' j ≤ R) ∧
      ∑ i, play f y i * one A i + cost f (L + one A) (w + 1) y' ≤ cost f L w y + 2 * K / w := by
  have hσ : √w ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have hσ' : √(w + 1) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have hp := fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) => path_mem hy hδ hw hw' hR A hs
  have h2 := step_potential hf (z := √w • y) (v := one A) hw (fun s hs => h1 _ (hp s hs).2 A) fun s hs => by
    obtain ⟨b1, b2, b3⟩ := hK _ (hp s hs).1
    exact ⟨b1, b2, (b3 A).1, (b3 A).2⟩
  refine ⟨path (√w • y) (one A) w 1, (hp 1 ⟨zero_le_one, le_rfl⟩).2, ?_⟩
  have e0 : (√w)⁻¹ • √w • y = y := by rw [smul_smul, inv_mul_cancel₀ hσ, one_smul]
  have e1 : √(w + 1) • path (√w • y) (one A) w 1 = √w • y + one A := by
    rw [path_one, smul_smul, mul_inv_cancel₀ hσ', one_smul]
  have e2 : √(w + 1) • path (√w • y) (one A) w 1 - (L + one A) = √w • y - L := by rw [e1, add_sub_add_right_eq_sub]
  have e3 : √(w + 1) * ((∑ j, path (√w • y) (one A) w 1 j) / (k : ℝ)) = √w * ((∑ j, y j) / k) + (∑ j, one A j) / k := by
    have h3 : √(w + 1) * ∑ j, path (√w • y) (one A) w 1 j = √w * ∑ j, y j + ∑ j, one A j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => congrFun e1 j
    rw [← mul_div_assoc, h3, add_div, mul_div_assoc]
  rw [e0, ← path_one] at h2
  rw [cost, cost, e2, mul_sub, mul_sub, e3, sum_play_mul]
  linarith

/-! ## The theorems -/

/-- `∑_{t < T} 1 / (w + t) ≤ log (1 + T)` for `w ≥ 2`. -/
theorem sum_inv_le_log {w : ℝ} (hw : 2 ≤ w) (T : ℕ) : ∑ t ∈ range T, 1 / (w + t) ≤ log (1 + T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 := one_sub_inv_le_log_of_pos (by positivity : 0 < (2 + (T : ℝ)) / (1 + T))
    rw [log_div (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 / (w + T) ≤ 1 - (1 + (T : ℝ)) / (2 + T) := by
      rw [one_sub_div (by positivity), show 2 + (T : ℝ) - (1 + T) = 1 by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have e : (1 : ℝ) + ((T + 1 : ℕ) : ℝ) = 2 + T := by push_cast; ring
    rw [sum_range_succ, e]
    linarith

/-- The error of the rounds and the first clock go into the logarithm. -/
theorem regret_terms {w₀ C a P : ℝ} (hw : 2 ≤ w₀) (hC : 0 ≤ C) (ha : 0 ≤ a) (T : ℕ) :
    a + ∑ t ∈ range T, C / (w₀ + t) + P * √(w₀ + T) ≤ P * √T + (C + a + √w₀ * |P|) * (1 + log (1 + T)) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have t2 : ∑ t ∈ range T, C / (w₀ + t) ≤ C * log (1 + T) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_inv_le_log hw T) hC)
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [mul_one_div]
  have t3 : P * √(w₀ + T) ≤ P * √T + √w₀ * |P| := by
    have h4 : √(T : ℝ) ≤ √(w₀ + T) := sqrt_le_sqrt (by linarith)
    have h5 : √(w₀ + T) ≤ √w₀ + √T := by
      rw [sqrt_le_left (by positivity)]
      have h6 := mul_nonneg (sqrt_nonneg w₀) (sqrt_nonneg (T : ℝ))
      have h7 := sq_sqrt (by linarith : 0 ≤ w₀)
      have h8 := sq_sqrt hT
      linarith [add_sq (√w₀) √(T : ℝ)]
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self P) (by linarith : 0 ≤ √(w₀ + T) - √T)
    have h7 := mul_le_mul_of_nonneg_left (by linarith : √(w₀ + T) - √T ≤ √w₀) (abs_nonneg P)
    linarith
  have hlog : 0 ≤ log (1 + (T : ℝ)) := log_nonneg (by linarith)
  have t4 : 0 ≤ (a + √w₀ * |P|) * log (1 + T) := by positivity
  linarith

/-- A regret at most `P √T + O(log T)` bounds the price. -/
theorem expertPrice_le_of_regret {k : ℕ} {K P : ℝ} {p : Learner (Fin k → ℝ) (Fin k → ℝ)}
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k))
    (h : ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
      expertRegret p ℓ T ≤ P * √T + K * (1 + log (1 + T))) : expertPrice k ≤ (P : EReal) := by
  obtain ⟨r, hr, h4⟩ := exists_littleO (C := 0) le_rfl (abs_nonneg K) |K|
  refine iInf₂_le P ⟨p, hp, r, hr, fun ℓ hℓ T => (h ℓ hℓ T).trans ?_⟩
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h5 := h4 T T hT le_rfl
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith [log_nonneg (by linarith : 1 ≤ 1 + (T : ℝ))] :
    0 ≤ 1 + log (1 + (T : ℝ)))
  linarith

theorem experts_upper_of_potential {k : ℕ} (hk : 1 ≤ k) {f : (Fin k → ℝ) → ℝ} {R P : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 2 f) (hc : ∀ (y : Fin k → ℝ) (c : ℝ), f (fun i => y i + c) = f y)
    (h1 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ A : Finset (Fin k),
      fderiv ℝ (fderiv ℝ f) y (fun i => if i ∈ A then 1 else 0) (fun i => if i ∈ A then 1 else 0) ≤ fderiv ℝ f y y - f y)
    (h2 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i, (∑ j, y j) / k - y i - P ≤ f y)
    (h3 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i j, y i - y j = R → 1 / k < fderiv ℝ f y (Pi.single i 1)) :
    ∃ (K : ℝ) (p : Learner (Fin k → ℝ) (Fin k → ℝ)),
      (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤ P * √T + K * (1 + log (1 + T)) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨δ, hδ, hroom⟩ := exists_room hf h3
  obtain ⟨C, hC, hbound⟩ := exists_bound hf (R + 1)
  set w₀ : ℝ := 2 + (1 / δ) ^ 2 with hw₀
  have hw2 : 2 ≤ w₀ := by linarith [sq_nonneg (1 / δ)]
  have hwt : ∀ t : ℕ, 2 ≤ w₀ + t := fun t => by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hδw : ∀ t : ℕ, 1 ≤ δ * √(w₀ + t) := fun t => by
    have h4 : 1 / δ ≤ √(w₀ + t) := le_sqrt_of_sq_le (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    have h5 := mul_le_mul_of_nonneg_left h4 hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at h5
  choose Y hYbox hYmin using fun (t : ℕ) (L : Fin k → ℝ) => exists_minimizer hf hc hR L (w₀ + t)
  have hplay : ∀ t L i, 0 ≤ play f (Y t L) i := fun t L i =>
    play_nonneg hf (by linarith [hwt t]) (box_gap (hYbox t L)) (hYmin t L) h3 hR i
  obtain ⟨p, hp, hreg⟩ := exists_learner (q := fun t L => play f (Y t L))
    (F := fun t L => cost f L (w₀ + t) (Y t L)) (κ := fun t => 2 * C / (w₀ + t)) (b := fun t => P * √(w₀ + t))
    (fun t L => ⟨hplay t L, sum_play hf hc _⟩)
    (fun t L A => by
      obtain ⟨y', hy', h4⟩ := cost_step hf hR h1 hbound (hYbox t L) (hroom _ (hYbox t L) (hplay t L))
        (by linarith [hwt t]) (hδw t) L A
      have h5 := hYmin (t + 1) (L + one A) y' hy'
      have e : w₀ + ((t + 1 : ℕ) : ℝ) = w₀ + t + 1 := by push_cast; ring
      simp only [e] at h5 ⊢
      linarith)
    (fun t L i => by
      have h4 := UnknownHorizon.le_top (√(w₀ + t) • Y t L - L) i
      have h5 := mul_le_mul_of_nonneg_left (h2 _ (box_gap (hYbox t L)) i) (sqrt_nonneg (w₀ + t))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4
      simp only [cost]
      linarith)
  refine ⟨2 * C + √w₀ * (|f 0| + |P|), p, hp, fun ℓ hℓ T => (hreg ℓ hℓ T).trans ?_⟩
  -- the three terms
  have t1 : cost f 0 (w₀ + (0 : ℕ)) (Y 0 0) ≤ √w₀ * |f 0| := by
    refine (hYmin 0 0 0 fun i j => by simpa using hR.le).trans ?_
    have h4 : top (√(w₀ + (0 : ℕ)) • (0 : Fin k → ℝ) - 0) ≤ 0 := top_le fun i => by simp
    rw [cost]
    refine (add_le_of_nonpos_left h4).trans ?_
    simp only [Nat.cast_zero, add_zero, Pi.zero_apply, sum_const_zero, zero_div, sub_zero]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _)
  have h6 := regret_terms (P := P) hw2 (by linarith : 0 ≤ 2 * C) (mul_nonneg (sqrt_nonneg w₀) (abs_nonneg (f 0))) T
  have e : 2 * C + √w₀ * (|f 0| + |P|) = 2 * C + √w₀ * |f 0| + √w₀ * |P| := by ring
  rw [e]
  exact (add_le_add_left (add_le_add_left t1 _) _).trans h6

theorem expertPrice_le_of_potential {k : ℕ} (hk : 1 ≤ k) {f : (Fin k → ℝ) → ℝ} {R P : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 2 f) (hc : ∀ (y : Fin k → ℝ) (c : ℝ), f (fun i => y i + c) = f y)
    (h1 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ A : Finset (Fin k),
      fderiv ℝ (fderiv ℝ f) y (fun i => if i ∈ A then 1 else 0) (fun i => if i ∈ A then 1 else 0) ≤ fderiv ℝ f y y - f y)
    (h2 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i, (∑ j, y j) / k - y i - P ≤ f y)
    (h3 : ∀ y, (∀ i j, y i - y j ≤ R) → ∀ i j, y i - y j = R → 1 / k < fderiv ℝ f y (Pi.single i 1)) :
    expertPrice k ≤ (P : EReal) := by
  obtain ⟨K, p, hp, h⟩ := experts_upper_of_potential hk hR hf hc h1 h2 h3
  exact expertPrice_le_of_regret hp h

end HorizonPrices
