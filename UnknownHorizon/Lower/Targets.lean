/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Duality
public import UnknownHorizon.Lower.Sequence
public import UnknownHorizon.Price
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# The lower bounds

In an inner product space, `L1` is `exists_limsup_ge` for the losses `s • e`, `s` in the normed space `ℝ`. The lower
bound for a normed space and its quantitative form are `exists_limsup_ge` for the losses in the dual of `X`, whose defect
is at least that of `X`. A randomized learner enters through the mean of what it pays.
-/

open Real Finset Filter MeasureTheory
open scoped InnerProductSpace

namespace UnknownHorizon

/-! ## Losses on a line -/

section Line

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem abs_inner_le {x e : H} (hx : ‖x‖ ≤ 1) (he : ‖e‖ = 1) : |⟪x, e⟫_ℝ| ≤ 1 := by
  refine (abs_real_inner_le_norm x e).trans ?_
  rw [he, mul_one]
  exact hx

/-- The lower bound for a scalar learner: `p t s` is the play along `e`, from the signs `s`. -/
theorem exists_signs {p : ℕ → (ℕ → ℝ) → ℝ} (hp : ∀ t s s', (∀ i < t, s i = s' i) → p t s = p t s')
    (hp1 : ∀ t s, |p t s| ≤ 1) :
    ∃ s : ℕ → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      (gamma : EReal) ≤ limsup (fun T : ℕ =>
        (((∑ t ∈ range T, s t * p t s + |∑ t ∈ range T, s t|) / √T : ℝ) : EReal)) atTop := by
  have hF : Causal fun t s y => y * p t s :=
    ⟨fun t s s' h => by rw [hp t s s' h], fun t s y => neg_mul _ _, fun t s y hy => by
      rw [abs_mul, ← norm_eq_abs y, hy, one_mul]
      exact hp1 t s⟩
  obtain ⟨s, hs, h⟩ := exists_limsup_ge hF
  refine ⟨s, fun t => eq_or_eq_neg_of_abs_eq (hs t), le_trans ?_ h⟩
  have := rpow_nonneg (defect_nonneg (Y := ℝ)) (3 / 2 : ℝ)
  exact EReal.coe_le_coe_iff.2 (by linarith)

theorem regretInner_smul (x : Learner H H) {e : H} (he : ‖e‖ = 1) (s : ℕ → ℝ) (T : ℕ) :
    regretInner x (fun t => s t • e) T
      = ∑ t ∈ range T, s t * ⟪x t (fun i => s i • e), e⟫_ℝ + |∑ t ∈ range T, s t| := by
  rw [regretInner, ← sum_smul, norm_smul, he, mul_one, norm_eq_abs]
  simp only [inner_smul_right]

theorem L1_randomized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner H H) (hx : ∀ ω, (x ω).InBall) (e : H) (he : ‖e‖ = 1)
    (hmeas : ∀ (t : ℕ) (past : Fin t → H), AEMeasurable (fun ω => ⟪x ω t past, e⟫_ℝ) μ) :
    ∃ s : ℕ → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      (gamma : EReal) ≤ limsup (fun T : ℕ =>
        (((∫ ω, regretInner (x ω) (fun t => s t • e) T ∂μ) / √T : ℝ) : EReal)) atTop := by
  have hle : ∀ (t : ℕ) (past : Fin t → H) (ω : Ω), ‖⟪x ω t past, e⟫_ℝ‖ ≤ 1 :=
    fun t past ω => abs_inner_le (hx ω t past) he
  have hint : ∀ (t : ℕ) (past : Fin t → H), Integrable (fun ω => ⟪x ω t past, e⟫_ℝ) μ :=
    fun t past => Integrable.of_bound (hmeas t past).aestronglyMeasurable 1
      (Eventually.of_forall (hle t past))
  obtain ⟨s, hs, h⟩ := exists_signs
    (p := fun t s => ∫ ω, ⟪x ω t (fun i => s i • e), e⟫_ℝ ∂μ)
    (fun t s s' h => by
      have : (fun i : Fin t => s i • e) = fun i : Fin t => s' i • e :=
        funext fun i => by rw [h i i.2]
      rw [this])
    (fun t s => by
      have := norm_integral_le_of_norm_le_const (μ := μ)
        (Eventually.of_forall (hle t fun i => s i • e))
      simpa using this)
  refine ⟨s, hs, h.trans_eq ?_⟩
  congr 1
  funext T
  congr 2
  simp only [regretInner_smul _ he]
  rw [integral_add (integrable_finsetSum _ fun t _ => (hint t _).const_mul _) (integrable_const _),
    integral_finsetSum _ fun t _ => (hint t _).const_mul _]
  simp [integral_const_mul]

theorem L1 (x : Learner H H) (hx : x.InBall) (e : H) (he : ‖e‖ = 1) :
    ∃ s : ℕ → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      (gamma : EReal) ≤ limsup (fun T : ℕ =>
        ((regretInner x (fun t => s t • e) T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨s, hs, h⟩ := exists_signs (p := fun t s => ⟪x t (fun i => s i • e), e⟫_ℝ)
    (fun t s s' h => by
      have : (fun i : Fin t => s i • e) = fun i : Fin t => s' i • e :=
        funext fun i => by rw [h i i.2]
      rw [this])
    (fun t s => abs_inner_le (hx t _) he)
  refine ⟨s, hs, ?_⟩
  simp only [regretInner_smul x he]
  exact h

/-- No learner has `R_T ≤ C √T (1 + o(1))` with `C < γ`. -/
theorem no_smaller_constant [Nontrivial H] (x : Learner H H) (hx : x.InBall) {C : ℝ}
    (hC : C < gamma) (r : ℕ → ℝ) (hr : Tendsto r atTop (nhds 0)) :
    ¬ ∀ g : ℕ → H, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ, regretInner x g T ≤ C * √T * (1 + r T) := by
  intro hcon
  obtain ⟨e, he⟩ := exists_norm_eq H (zero_le_one (α := ℝ))
  obtain ⟨s, hs, h⟩ := L1 x hx e he
  have h1 : ∀ T : ℕ, regretInner x (fun t => s t • e) T / √T ≤ C * (1 + r T) ∨ T = 0 := by
    intro T
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · exact Or.inr h0
    · left
      have hT : 0 < √(T : ℝ) := sqrt_pos.2 (by exact_mod_cast h0)
      rw [div_le_iff₀ hT]
      refine (hcon _ (fun t => ?_) T).trans_eq (by ring)
      rcases hs t with h2 | h2 <;> simp [h2, he]
  have h2 : Tendsto (fun T : ℕ => ((C * (1 + r T) : ℝ) : EReal)) atTop (nhds ((C : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto C).comp ?_
    simpa using (hr.const_add 1).const_mul C
  have h3 : (gamma : EReal) ≤ (C : EReal) := by
    refine h.trans ((limsup_le_limsup ?_).trans_eq h2.limsup_eq)
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact EReal.coe_le_coe_iff.2 ((h1 T).resolve_right hT.ne')
  exact absurd (EReal.coe_le_coe_iff.1 h3) (not_le.2 hC)

end Line

/-! ## Losses in the dual -/

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem abs_apply_le {f : StrongDual ℝ X} {z : X} (hz : ‖z‖ ≤ 1) (hf : ‖f‖ = 1) : |f z| ≤ 1 := by
  refine (f.le_opNorm z).trans ?_
  rw [hf, one_mul]
  exact hz

/-- The defect of the dual is at least that of the space. -/
theorem defect_le_dual [Nontrivial X] : defect X ≤ defect (StrongDual ℝ X) := by
  have hpos : 0 < 1 + defect (StrongDual ℝ X) := by linarith [defect_nonneg (Y := StrongDual ℝ X)]
  have h1 := dual_parallelogram_le hpos (parallelogram_le_defect (Y := StrongDual ℝ X))
  rw [defect, sub_le_iff_le_add']
  refine ciSup_le fun ⟨x, y⟩ => div_le_of_le_mul₀ (by positivity) hpos.le ?_
  have h2 := h1 (NormedSpace.inclusionInDoubleDual ℝ X x) (NormedSpace.inclusionInDoubleDual ℝ X y)
  rw [← map_add, ← map_sub] at h2
  have h3 : ∀ z : X, ‖NormedSpace.inclusionInDoubleDual ℝ X z‖ = ‖z‖ :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map
  simp only [h3] at h2
  dsimp only
  linarith

theorem bound_le_dual [Nontrivial X] : ((gamma + defect X ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal)
    ≤ ((gamma + defect (StrongDual ℝ X) ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) := by
  have := rpow_le_rpow defect_nonneg (defect_le_dual (X := X)) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  exact EReal.coe_le_coe_iff.2 (by linarith)

theorem defect_le_limsup_randomized [Nontrivial X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner (StrongDual ℝ X) X) (hx : ∀ ω, (x ω).InBall)
    (hmeas : ∀ (t : ℕ) (past : Fin t → StrongDual ℝ X) (f : StrongDual ℝ X),
      AEMeasurable (fun ω => f (x ω t past)) μ) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      ((gamma + defect X ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => (((∫ ω, regret (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := by
  have hle : ∀ (t : ℕ) (past : Fin t → StrongDual ℝ X) (f : StrongDual ℝ X), ‖f‖ = 1 →
      ∀ ω, ‖f (x ω t past)‖ ≤ 1 := fun t past f hf ω => abs_apply_le (hx ω t past) hf
  have hF : Causal fun t (g : ℕ → StrongDual ℝ X) y => ∫ ω, y (x ω t fun i => g i) ∂μ :=
    ⟨fun t g g' h => by
      have : (fun i : Fin t => g i) = fun i : Fin t => g' i := funext fun i => h i i.2
      rw [this], fun t g y => by simp [integral_neg], fun t g y hy => by
      have := norm_integral_le_of_norm_le_const (μ := μ)
        (Eventually.of_forall (hle t (fun i => g i) y hy))
      simpa using this⟩
  obtain ⟨g, hg, h⟩ := exists_limsup_ge hF
  refine ⟨g, hg, bound_le_dual.trans (h.trans_eq ?_)⟩
  congr 1
  funext T
  congr 2
  have hint : ∀ t, Integrable (fun ω => g t (x ω t fun i => g i)) μ :=
    fun t => Integrable.of_bound (hmeas t _ (g t)).aestronglyMeasurable 1
      (Eventually.of_forall (hle t _ (g t) (hg t)))
  simp only [total, paid, regret]
  rw [integral_add (integrable_finsetSum _ fun t _ => hint t) (integrable_const _),
    integral_finsetSum _ fun t _ => hint t]
  simp

theorem defect_le_limsup [Nontrivial X] (x : Learner (StrongDual ℝ X) X) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      ((gamma + defect X ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := by
  have hF : Causal fun t (g : ℕ → StrongDual ℝ X) y => y (x t fun i => g i) :=
    ⟨fun t g g' h => by
      have : (fun i : Fin t => g i) = fun i : Fin t => g' i := funext fun i => h i i.2
      rw [this], fun t g y => rfl, fun t g y hy => abs_apply_le (hx t _) hy⟩
  obtain ⟨g, hg, h⟩ := exists_limsup_ge hF
  exact ⟨g, hg, bound_le_dual.trans h⟩

variable (X)

/-- Every achieved constant is at least `γ + κ(X)^(3/2)/19`. -/
theorem defect_le_of_achieves [Nontrivial X] {C : ℝ} (hC : Achieves X C) :
    gamma + defect X ^ (3 / 2 : ℝ) / 19 ≤ C := by
  obtain ⟨x, hx, r, hr, hR⟩ := hC
  obtain ⟨g, hg, h⟩ := defect_le_limsup x hx
  have h2 : Tendsto (fun T : ℕ => ((C + r T / √T : ℝ) : EReal)) atTop (nhds ((C : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto C).comp ?_
    simpa using hr.tendsto_div_nhds_zero.const_add C
  refine EReal.coe_le_coe_iff.1 (h.trans ((limsup_le_limsup ?_).trans_eq h2.limsup_eq))
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : 0 < √(T : ℝ) := sqrt_pos.2 (by exact_mod_cast hT)
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hT', add_mul, div_mul_cancel₀ _ hT'.ne']
  exact hR g (fun t => (hg t).le) T

theorem N1_lower [Nontrivial X] {C : ℝ} (hC : Achieves X C) : gamma ≤ C := by
  have h1 := defect_le_of_achieves X hC
  have h2 := rpow_nonneg (defect_nonneg (Y := X)) (3 / 2 : ℝ)
  linarith

/-- A space of defect `0` satisfies the parallelogram identity. -/
theorem parallelogram_of_defect_nonpos (h : defect X ≤ 0) : Parallelogram X := by
  have h1 : ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := fun x y => by
    have h2 := parallelogram_le_defect x y
    have h3 := mul_nonneg (neg_nonneg.2 h) (by positivity : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2)
    linarith
  intro x y
  have h2 := h1 x y
  have h3 := h1 (x + y) (x - y)
  rw [show x + y + (x - y) = (2 : ℝ) • x by module, show x + y - (x - y) = (2 : ℝ) • y by module,
    norm_smul, norm_smul, norm_of_nonneg zero_le_two] at h3
  linarith

theorem N1_not_inner (hX : ¬ Parallelogram X) : ∃ ε : ℝ, 0 < ε ∧ ¬ Achieves X (gamma + ε) := by
  have hd : 0 < defect X := not_le.1 fun h => hX (parallelogram_of_defect_nonpos X h)
  have : Nontrivial X := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hX fun x y => by simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  have h1 := rpow_pos_of_pos hd (3 / 2 : ℝ)
  refine ⟨defect X ^ (3 / 2 : ℝ) / 38, by positivity, fun hC => ?_⟩
  have := defect_le_of_achieves X hC
  linarith

theorem defect_le_price [Nontrivial X] :
    ((gamma + defect X ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) ≤ price X :=
  le_price fun _ hC => defect_le_of_achieves X hC

end Normed

end UnknownHorizon
