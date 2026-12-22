/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Anytime
public import UnknownHorizon.General.BodyEq
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# The price of a convex body is the best constant of the trees

The price as a constant, one learner that reaches it, and the limsup against every learner.
-/

open Real Finset Filter MeasureTheory

namespace UnknownHorizon

/-- `C √(1 + V) + A (1 + V)^(1/4)` is `C √T + o(√T)` for `V ≤ T`. -/
theorem exists_littleO_quarter {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun T : ℕ => √(T : ℝ)) ∧
      ∀ (T : ℕ) (V : ℝ), 0 ≤ V → V ≤ T → C * √(1 + V) + A * (1 + V) ^ (1 / 4 : ℝ) ≤ C * √T + r T := by
  have hT : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨fun T => (C + A) + A * (T : ℝ) ^ (1 / 4 : ℝ), ?_, fun T V hV0 hV => ?_⟩
  · refine Asymptotics.IsLittleO.add ?_ (Asymptotics.IsLittleO.const_mul_left ?_ A)
    · refine Asymptotics.isLittleO_const_left.2 (Or.inr ?_)
      refine (tendsto_sqrt_atTop.comp hT).congr fun T => ?_
      simp [abs_of_nonneg (sqrt_nonneg _)]
    · have h1 : (fun s : ℝ => s ^ (1 / 4 : ℝ)) =o[atTop] fun s : ℝ => √s := by
        refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with s hs h
          exact absurd h (sqrt_pos.2 hs).ne'
        · refine (tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).congr' ?_
          filter_upwards [eventually_gt_atTop 0] with s hs
          rw [sqrt_eq_rpow, ← rpow_sub hs]
          norm_num
      exact h1.comp_tendsto hT
  · have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 : √(1 + V) ≤ 1 + √T := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e : (1 + √(T : ℝ)) ^ 2 = 1 + 2 * √T + T := by rw [add_sq, sq_sqrt hT0]; ring
      rw [e]
      linarith [sqrt_nonneg (T : ℝ)]
    have h2 : (1 + V) ^ (1 / 4 : ℝ) ≤ 1 + (T : ℝ) ^ (1 / 4 : ℝ) := by
      refine (rpow_le_rpow (by linarith) (by linarith : 1 + V ≤ 1 + T) (by norm_num)).trans ?_
      have := rpow_add_le_add_rpow (p := 1 / 4) zero_le_one hT0 (by norm_num) (by norm_num)
      rwa [one_rpow] at this
    have h3 := mul_le_mul_of_nonneg_left h1 hC
    have h4 := mul_le_mul_of_nonneg_left h2 hA
    linarith

section Body

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

/-- An achieved constant is at least `0`: the losses may all be `0`. -/
theorem BodyAchieves.nonneg {C : ℝ} (h : BodyAchieves B K C) : 0 ≤ C := by
  obtain ⟨x, -, r, hr, hR⟩ := h
  by_contra hC
  push Not at hC
  have h0 : infOn B K 0 = 0 := by simp [infOn]
  have hN : halfRange B K 0 = 0 := by simp [halfRange, supOn, h0]
  obtain ⟨T, h1, h2⟩ := ((hr.def (by linarith : 0 < -C / 2)).and (eventually_ge_atTop 1)).exists
  have h3 := hR (fun _ => 0) (fun _ => by rw [hN]; exact zero_le_one) T
  have h4 : 0 < √(T : ℝ) := sqrt_pos.2 (by exact_mod_cast h2)
  simp only [bodyRegret, sum_const_zero, h0, map_zero, LinearMap.zero_apply, sub_zero] at h3
  rw [Real.norm_eq_abs, norm_of_nonneg h4.le] at h1
  have h5 := (le_abs_self _).trans h1
  have h6 : C * √(T : ℝ) < 0 := mul_neg_of_neg_of_pos hC h4
  linarith

theorem bodyPrice_nonneg : 0 ≤ bodyPrice B K := le_iInf₂ fun _ hC => EReal.coe_nonneg.2 hC.nonneg

/-- The two forms of the gain have the same means. -/
theorem treeBound_iff (x₀ : E) {C : ℝ} : TreeBound (bodyGain B K x₀) (halfRange B K) C ↔
    ∀ t : FairTree G, t.mean (halfRange B K) (fun S _ => -infOn B K S) 0 0
      ≤ C * t.mean (halfRange B K) (fun _ V => √V) 0 0 := by
  refine forall_congr' fun t => ?_
  have h1 : t.mean (halfRange B K) (fun S _ => bodyGain B K x₀ S) 0 0
      = t.mean (halfRange B K) (fun S _ => -infOn B K S) 0 0 := by
    have h2 := t.mean_add (N := halfRange B K) (fun S _ => B.flip x₀ S) (fun S _ => -infOn B K S) 0 0
    rw [t.mean_linear, map_zero, zero_add] at h2
    exact h2
  rw [h1]

/-- The trees give the same inequality with `sup_K` as with `- inf_K`: change the sign of every step. -/
theorem infBound_iff_supBound (hne : K.Nonempty) (hb : BoundedOn B K) {C : ℝ} :
    (∀ t : FairTree G, t.mean (halfRange B K) (fun S _ => -infOn B K S) 0 0
      ≤ C * t.mean (halfRange B K) (fun _ V => √V) 0 0) ↔
    ∀ t : FairTree G, t.mean (halfRange B K) (fun S _ => supOn B K S) 0 0
      ≤ C * t.mean (halfRange B K) (fun _ V => √V) 0 0 := by
  have hN : ∀ y : G, halfRange B K ((-1 : ℝ) • y) = |(-1 : ℝ)| * halfRange B K y := fun y => by
    rw [neg_one_smul, halfRange_neg hne hb, abs_neg, abs_one, one_mul]
  have e : ∀ (t : FairTree G) (φ : G → ℝ → ℝ),
      (t.scale (-1)).mean (halfRange B K) φ 0 0 = t.mean (halfRange B K) (fun Z τ => φ (-Z) τ) 0 0 := fun t φ => by
    have h := t.mean_scale hN φ 0 0
    simpa only [smul_zero, mul_zero, neg_one_smul, neg_one_sq, one_mul, neg_zero] using h
  have hs : ∀ S : G, supOn B K (-S) = -infOn B K S := fun S => by
    have h := infOn_neg hne hb (-S)
    rw [neg_neg] at h
    rw [h, neg_neg]
  constructor
  · intro h t
    have h1 := h (t.scale (-1))
    simpa only [e, infOn_neg hne hb, neg_neg] using h1
  · intro h t
    have h1 := h (t.scale (-1))
    simpa only [e, hs] using h1

/-- A constant that bounds the trees is achieved. -/
theorem bodyAchieves_of_treeBound (hc : Convex ℝ K) (hb : BoundedOn B K) {x₀ : E} (hx₀ : x₀ ∈ K) {C : ℝ} (hC : 0 ≤ C)
    (hT : TreeBound (bodyGain B K x₀) (halfRange B K) C) : BodyAchieves B K C := by
  obtain ⟨x, hx, h1⟩ := body_anytime hc hx₀ hb hC hT
  obtain ⟨r, hr, h2⟩ := exists_littleO_quarter hC (by linarith : 0 ≤ 4 * C + 28)
  exact ⟨x, hx, r, hr, fun g hg T => (h1 g hg T).trans
    (h2 T _ (bodyEnergy_nonneg g T) (bodyEnergy_le ⟨x₀, hx₀⟩ hb hg T))⟩

theorem treeBound_of_price_lt (hb : BoundedOn B K) {x₀ : E} (hx₀ : x₀ ∈ K) {C : ℝ} (h : bodyPrice B K < C) :
    0 ≤ C ∧ TreeBound (bodyGain B K x₀) (halfRange B K) C := by
  obtain ⟨C', hC', h1⟩ : ∃ C' : ℝ, BodyAchieves B K C' ∧ C' < C := by
    simpa only [bodyPrice, iInf_lt_iff, EReal.coe_lt_coe_iff, exists_prop] using h
  have hC : 0 ≤ C := hC'.nonneg.trans h1.le
  exact ⟨hC, treeBound_of_achieves hb hx₀ hC' h1 hC⟩

/-- A finite price bounds the trees. -/
theorem treeBound_of_price_eq (hb : BoundedOn B K) {x₀ : E} (hx₀ : x₀ ∈ K) {C : ℝ}
    (hC : bodyPrice B K = (C : EReal)) : 0 ≤ C ∧ TreeBound (bodyGain B K x₀) (halfRange B K) C := by
  have hC0 : 0 ≤ C := by
    have := bodyPrice_nonneg (B := B) (K := K)
    rw [hC] at this
    exact EReal.coe_nonneg.1 this
  refine ⟨hC0, fun t => le_of_forall_pos_le_add fun ε hε => ?_⟩
  set d := t.mean (halfRange B K) (fun _ V => √V) 0 0 with hd
  have hd0 : 0 ≤ d := by
    have := t.mean_mono (N := halfRange B K) (φ := fun _ _ => 0) (ψ := fun _ V => √V) (V := 0)
      (fun _ τ _ => sqrt_nonneg τ) 0
    rwa [t.mean_const] at this
  have h1 := (treeBound_of_price_lt hb hx₀ (C := C + ε / (d + 1))
    (by rw [hC]; exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right C (by positivity)))).2 t
  rw [← hd, add_mul] at h1
  have h2 : ε / (d + 1) * d ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- **The price of a convex body is the best constant of the trees.** -/
theorem bodyPrice_eq_martingaleConst (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) :
    bodyPrice B K = martingaleConst (fun S => -infOn B K S) (halfRange B K) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine le_antisymm (le_iInf₂ fun C hC => ?_) (EReal.le_of_forall_lt_iff_le.1 fun C hC => ?_)
  · exact iInf₂_le C (bodyAchieves_of_treeBound hc hb hx₀ hC.1 ((treeBound_iff x₀).2 hC.2))
  · obtain ⟨h1, h2⟩ := treeBound_of_price_lt hb hx₀ hC
    exact iInf₂_le C ⟨h1, (treeBound_iff x₀).1 h2⟩

/-- **The price of a convex body is the best constant of the trees**, with `sup_K` in place of `- inf_K`. -/
theorem bodyPrice_eq_martingaleConst_sup (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) :
    bodyPrice B K = martingaleConst (supOn B K) (halfRange B K) := by
  rw [bodyPrice_eq_martingaleConst hc hne hb]
  unfold martingaleConst
  exact iInf_congr fun C => iInf_congr_Prop (and_congr_right' (infBound_iff_supBound hne hb)) fun _ => rfl

/-- **A finite price satisfies the martingale inequality**, for `K` convex or not. For `K` convex this says that the infimum
that defines `martingaleConst` is attained. -/
theorem bodyPrice_bounds (hne : K.Nonempty) (hb : BoundedOn B K) {C : ℝ} (hC : bodyPrice B K = (C : EReal)) :
    0 ≤ C ∧ ∀ t : FairTree G, t.mean (halfRange B K) (fun S _ => supOn B K S) 0 0
      ≤ C * t.mean (halfRange B K) (fun _ V => √V) 0 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨h1, h2⟩ := treeBound_of_price_eq hb hx₀ hC
  exact ⟨h1, (infBound_iff_supBound ⟨x₀, hx₀⟩ hb).1 ((treeBound_iff x₀).1 h2)⟩

/-- **A finite price is reached by one learner**, adaptive to `V_T`. -/
theorem bodyPrice_attained (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) {C : ℝ}
    (hC : bodyPrice B K = (C : EReal)) :
    ∃ x : Learner G E, x.InSet K ∧
      ∀ g : ℕ → G, (∀ t, halfRange B K (g t) ≤ 1) → ∀ T : ℕ,
        bodyRegret B K x g T ≤ C * √(1 + bodyEnergy B K g T)
          + (4 * C + 28) * (1 + bodyEnergy B K g T) ^ (1 / 4 : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hC0, hT⟩ := treeBound_of_price_eq hb hx₀ hC
  exact body_anytime hc hx₀ hb hC0 hT

theorem not_treeBound_of_lt (hc : Convex ℝ K) (hb : BoundedOn B K) {x₀ : E} (hx₀ : x₀ ∈ K) (C : ℝ) (hC : 0 ≤ C)
    (h : (C : EReal) < bodyPrice B K) : ¬TreeBound (bodyGain B K x₀) (halfRange B K) C := fun hT =>
  absurd h (not_lt.2 (iInf₂_le C (bodyAchieves_of_treeBound hc hb hx₀ hC hT)))

theorem bodyPrice_pos (hb : BoundedOn B K) (hn : NotConst B K) : 0 < bodyPrice B K :=
  (EReal.coe_pos.2 bodyLower_pos).trans_le (bodyLower_le_price hb hn)

/-- **The price against every learner**, by one infinite sequence of losses. -/
theorem bodyPrice_le_limsup (hc : Convex ℝ K) (hb : BoundedOn B K) (hn : NotConst B K)
    (x : Learner G E) (hx : x.InSet K) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      bodyPrice B K ≤ limsup (fun T : ℕ => ((bodyRegret B K x g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨x₀, hx₀⟩ := hn.nonempty
  exact limsup_ge_of_noBound hb hn hx₀ (genLearner_body hb x₀ hx) (bodyPrice_pos hb hn)
    (not_treeBound_of_lt hc hb hx₀) (totalOf_body x₀ x)

end Body

theorem bodyPrice_le_limsup_randomized {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
    {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E} (hc : Convex ℝ K) (hb : BoundedOn B K) (hn : NotConst B K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner G E) (hx : ∀ ω, (x ω).InSet K)
    (hmeas : ∀ (t : ℕ) (past : Fin t → G) (f : G), AEMeasurable (fun ω => B f (x ω t past)) μ) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      bodyPrice B K ≤
        limsup (fun T : ℕ => (((∫ ω, bodyRegret B K (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := by
  obtain ⟨x₀, hx₀⟩ := hn.nonempty
  exact limsup_ge_of_noBound hb hn hx₀ (genLearner_mean μ hb x₀ hx hmeas) (bodyPrice_pos hb hn)
    (not_treeBound_of_lt hc hb hx₀) (totalOf_mean μ hb x₀ hx hmeas)

/-! ## The unit ball of a normed space -/

theorem price_eq_martingaleConst (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    price X = martingaleConst (fun f : StrongDual ℝ X => ‖f‖) (fun f => ‖f‖) := by
  rw [← bodyPrice_ball X, bodyPrice_eq_martingaleConst (convex_closedBall 0 1) nonempty_ball boundedOn_ball]
  congr 1
  · funext f
    rw [infOn_ball, neg_neg]
  · funext f
    exact (halfRange_ball f).1

theorem notConst_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    NotConst (topDualPairing ℝ X) (Metric.closedBall 0 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨f, -, h1⟩ := exists_dual_vector ℝ x hx0.ne'
  refine ⟨f, ‖x‖⁻¹ • x, ?_, 0, by simp, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  · rw [topDualPairing_apply, topDualPairing_apply, map_smul, map_zero, h1]
    simp [hx]

theorem price_le_limsup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    (x : Learner (StrongDual ℝ X) X) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      price X ≤ limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨g, hg, h1⟩ := bodyPrice_le_limsup (convex_closedBall 0 1) boundedOn_ball notConst_ball x (inSet_ball.2 hx)
  simp only [bodyPrice_ball, bodyRegret_ball] at h1
  exact ⟨g, fun t => by rw [← (halfRange_ball (g t)).1, hg t], h1⟩

theorem price_le_limsup_randomized {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner (StrongDual ℝ X) X) (hx : ∀ ω, (x ω).InBall)
    (hmeas : ∀ (t : ℕ) (past : Fin t → StrongDual ℝ X) (f : StrongDual ℝ X),
      AEMeasurable (fun ω => f (x ω t past)) μ) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧
      price X ≤ limsup (fun T : ℕ => (((∫ ω, regret (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := by
  obtain ⟨g, hg, h1⟩ := bodyPrice_le_limsup_randomized (convex_closedBall 0 1) boundedOn_ball notConst_ball μ x
    (fun ω => inSet_ball.2 (hx ω)) hmeas
  simp only [bodyPrice_ball, bodyRegret_ball] at h1
  exact ⟨g, fun t => by rw [← (halfRange_ball (g t)).1, hg t], h1⟩

end UnknownHorizon
