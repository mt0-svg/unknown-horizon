/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Body
public import UnknownHorizon.General.Limsup
public import UnknownHorizon.General.Linear
public import UnknownHorizon.General.Ray
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# The lower bound for bodies

The price is at least `γ (1 + α)` and `γ + κ^{3/2} / 19`, and every learner meets one infinite sequence of losses that
reaches these bounds. The numbers `α` and `κ` vanish exactly when the middle of the range is linear and when `N²` is a
quadratic form.
-/

open Real Finset Filter MeasureTheory

namespace UnknownHorizon

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

/-! ## The two parameters -/

theorem asymmetry_bddBelow : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g : G,
    |midRange B K g - ℓ g| ≤ β * halfRange B K g} := ⟨0, fun _ h => h.1⟩

theorem asymmetry_nonneg : 0 ≤ asymmetry B K := Real.sInf_nonneg fun _ h => h.1

/-- `α(K) = 0` if and only if the middle of the range is a linear form. -/
theorem asymmetry_eq_zero_iff (hne : K.Nonempty) (hb : BoundedOn B K) :
    asymmetry B K = 0 ↔ ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g, midRange B K g = ℓ g := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hG := gain_body hb hx₀
  constructor
  · intro h
    have hset : (1 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g : G,
        |midRange B K g - ℓ g| ≤ β * halfRange B K g} := by
      refine ⟨zero_le_one, B.flip x₀, fun g => ?_⟩
      have h1 := infOn_le hb hx₀ g
      have h2 := le_supOn hb hx₀ g
      rw [LinearMap.flip_apply, one_mul, abs_le, midRange, halfRange]
      constructor <;> linarith
    have approx : ∀ ε : ℝ, 0 < ε → ∃ β, β < ε ∧ 0 ≤ β ∧ ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g : G,
        |midRange B K g - ℓ g| ≤ β * halfRange B K g := fun ε hε => by
      obtain ⟨β, hβ, hlt⟩ := exists_lt_of_csInf_lt ⟨1, hset⟩ (by rw [← asymmetry, h]; exact hε)
      exact ⟨β, hlt, hβ.1, hβ.2⟩
    have add : ∀ g g', midRange B K (g + g') = midRange B K g + midRange B K g' := fun g g' => by
      by_contra hne
      set δ := |midRange B K (g + g') - (midRange B K g + midRange B K g')| with hδ
      have hδ0 : 0 < δ := abs_pos.2 (sub_ne_zero.2 hne)
      set s := halfRange B K (g + g') + halfRange B K g + halfRange B K g' with hs
      have hs0 : 0 ≤ s := by linarith [hG.N_nonneg (g + g'), hG.N_nonneg g, hG.N_nonneg g']
      obtain ⟨β, h1, h0, ℓ, h2⟩ := approx (δ / (s + 1)) (by positivity)
      have h3 : δ ≤ β * s := by
        have e : midRange B K (g + g') - (midRange B K g + midRange B K g')
            = (midRange B K (g + g') - ℓ (g + g')) - (midRange B K g - ℓ g) - (midRange B K g' - ℓ g') := by
          rw [map_add]; ring
        rw [hδ, e]
        refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
        rw [hs]
        linarith [h2 (g + g'), h2 g, h2 g']
      rw [lt_div_iff₀ (by linarith)] at h1
      nlinarith
    have smul : ∀ (r : ℝ) g, midRange B K (r • g) = r * midRange B K g := fun r g => by
      have key : ∀ (r : ℝ), 0 ≤ r → ∀ g, midRange B K (r • g) = r * midRange B K g := fun r hr g => by
        have h1 := bodyGain_sub (B := B) (K := K) x₀ (r • g)
        have h2 := bodyGain_sub (B := B) (K := K) x₀ g
        rw [hG.smul r g hr, hG.N_smul, abs_of_nonneg hr, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
        have h3 : r * (bodyGain B K x₀ g - halfRange B K g) = r * (B g x₀ - midRange B K g) := by rw [h2]
        linarith
      rcases le_total 0 r with hr | hr
      · exact key r hr g
      · have h1 := key (-r) (by linarith) g
        have h2 := add (r • g) ((-r) • g)
        have h3 := key 0 le_rfl g
        rw [← add_smul, add_neg_cancel, h3, h1] at h2
        linarith
    exact ⟨{ toFun := midRange B K, map_add' := add, map_smul' := fun r g => by rw [smul]; rfl }, fun _ => rfl⟩
  · rintro ⟨ℓ, hℓ⟩
    refine le_antisymm (csInf_le asymmetry_bddBelow ⟨le_rfl, ℓ, fun g => ?_⟩) asymmetry_nonneg
    rw [hℓ, sub_self, abs_zero, zero_mul]

theorem bodyDefect_eq : bodyDefect B K = gDefect (halfRange B K) := rfl

/-- `κ(K) = 0` if and only if `N²` is a quadratic form. -/
theorem bodyDefect_eq_zero_iff (hb : BoundedOn B K) (hn : NotConst B K) :
    bodyDefect B K = 0 ↔
      ∃ Q : LinearMap.BilinForm ℝ G, Q.IsSymm ∧ ∀ g, Q g g = halfRange B K g ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hn.nonempty
  have hG := gain_body hb hx₀
  obtain ⟨e, he⟩ := exists_unit_of_notConst hb hn
  rw [bodyDefect_eq]
  constructor
  · intro h
    have h1 : ∀ x y : G, halfRange B K (x + y) ^ 2 + halfRange B K (x - y) ^ 2
        ≤ 2 * halfRange B K x ^ 2 + 2 * halfRange B K y ^ 2 := fun x y => by
      have h2 := le_ciSup hG.defect_bddAbove ((x, y) : G × G)
      rw [gDefect] at h
      have h3 : (halfRange B K (x + y) ^ 2 + halfRange B K (x - y) ^ 2)
          / (2 * halfRange B K x ^ 2 + 2 * halfRange B K y ^ 2) ≤ 1 := by
        refine h2.trans (by linarith)
      rcases (by positivity : 0 ≤ 2 * halfRange B K x ^ 2 + 2 * halfRange B K y ^ 2).eq_or_lt with h4 | h4
      · have := hG.parallelogram_le_two x y
        rw [← h4] at this ⊢
        linarith
      · rwa [div_le_one h4] at h3
    refine hG.exists_bilin fun x y => le_antisymm (h1 x y) ?_
    have h2 := h1 (x + y) (x - y)
    rw [show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel,
      show x + y - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel, hG.N_smul, hG.N_smul, abs_two] at h2
    linarith
  · rintro ⟨Q, hQ, hQN⟩
    have h1 : ∀ x y : G, halfRange B K (x + y) ^ 2 + halfRange B K (x - y) ^ 2
        = 2 * halfRange B K x ^ 2 + 2 * halfRange B K y ^ 2 := fun x y => by
      simp only [← hQN, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      ring
    refine le_antisymm ?_ (hG.defect_nonneg he)
    have : Nonempty (G × G) := ⟨0⟩
    rw [gDefect, sub_nonpos]
    refine ciSup_le fun p => ?_
    rw [h1]
    exact div_self_le_one _

/-- A constant that bounds the trees is at least the lower bound. -/
theorem bodyLower_le (hb : BoundedOn B K) (hn : NotConst B K) {x₀ : E} (hx₀ : x₀ ∈ K) {C : ℝ} (hC : 0 ≤ C)
    (hT : TreeBound (bodyGain B K x₀) (halfRange B K) C) : bodyLower B K ≤ C := by
  have hG := gain_body hb hx₀
  obtain ⟨e, he⟩ := exists_unit_of_notConst hb hn
  have hγ := gamma_pos
  refine max_le ?_ (TreeBound.defect_le hG hC hT he)
  have h1 := TreeBound.gamma_le hG hC hT he
  obtain ⟨ℓ, hℓ⟩ := hG.exists_linear (β := C / gamma - 1) fun t => by
    rw [add_sub_cancel]
    exact TreeBound.mean_le_div hG hC hT t
  have h2 : asymmetry B K ≤ C / gamma - 1 := by
    refine csInf_le asymmetry_bddBelow ⟨by rw [sub_nonneg, le_div_iff₀ hγ, one_mul]; exact h1,
      B.flip x₀ - ℓ, fun g => ?_⟩
    have h3 := hℓ g
    rw [bodyGain_sub] at h3
    rw [LinearMap.sub_apply, LinearMap.flip_apply, ← abs_neg]
    refine le_trans (le_of_eq ?_) h3
    congr 1
    ring
  have h3 : 1 + asymmetry B K ≤ C / gamma := by linarith
  rwa [le_div_iff₀ hγ, mul_comm] at h3

theorem bodyLower_pos : 0 < bodyLower B K :=
  lt_of_lt_of_le (mul_pos gamma_pos (by linarith [asymmetry_nonneg (B := B) (K := K)])) (le_max_left _ _)

/-! ## Learners in a body -/

/-- What a learner in `K` pays, less the payment of `x₀`. -/
def bodyPay (B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x₀ : E) (x : Learner G E) : ℕ → (ℕ → G) → G → ℝ :=
  fun t g y => B y (x t fun i => g i) - B y x₀

theorem genLearner_body (hb : BoundedOn B K) (x₀ : E) {x : Learner G E} (hx : x.InSet K) :
    GenLearner (bodyGain B K x₀) (bodyPay B x₀ x) where
  past t g g' h := by
    have : (fun i : Fin t => g i) = fun i : Fin t => g' i := funext fun i => h i i.2
    funext y
    simp only [bodyPay, this]
  odd t g y := by simp only [bodyPay, map_neg, LinearMap.neg_apply]; ring
  low t g y := by
    have := infOn_le hb (hx t fun i => g i) y
    simp only [bodyPay, bodyGain]
    linarith

theorem totalOf_body (x₀ : E) (x : Learner G E) (g : ℕ → G) (T : ℕ) :
    totalOf (bodyGain B K x₀) (bodyPay B x₀ x) g T = bodyRegret B K x g T := by
  simp only [totalOf, paid, bodyPay, bodyGain, bodyRegret, sum_sub_distrib, map_sum, LinearMap.sum_apply]
  ring

/-- A constant achieved on the body bounds the trees. -/
theorem treeBound_of_achieves (hb : BoundedOn B K) {x₀ : E} (hx₀ : x₀ ∈ K) {C' C : ℝ} (h : BodyAchieves B K C')
    (hlt : C' < C) (hC : 0 ≤ C) : TreeBound (bodyGain B K x₀) (halfRange B K) C := by
  obtain ⟨x, hx, r, hr, hR⟩ := h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hr.def (sub_pos.2 hlt))
  refine treeBound_of_learner (gain_body hb hx₀) (genLearner_body hb x₀ hx) hC (M := ∑ i ∈ range T₀, |r i|)
    fun g hg T => ?_
  have h1 : paid (bodyPay B x₀ x) g T + bodyGain B K x₀ (∑ t ∈ range T, g t) = bodyRegret B K x g T :=
    totalOf_body x₀ x g T
  rw [h1]
  refine (hR g (fun t => (hg t).le) T).trans ?_
  have h0 : 0 ≤ ∑ i ∈ range T₀, |r i| := sum_nonneg fun i _ => abs_nonneg _
  have hs := sqrt_nonneg (T : ℝ)
  rcases lt_or_ge T T₀ with h2 | h2
  · have h3 := single_le_sum (f := fun i => |r i|) (fun i _ => abs_nonneg _) (mem_range.2 h2)
    have h4 := mul_le_mul_of_nonneg_right hlt.le hs
    linarith [le_abs_self (r T)]
  · have h3 := hT₀ T h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs] at h3
    linarith [le_abs_self (r T)]

/-! ## The lower bound -/

/-- The lower bound, for the price. -/
theorem bodyLower_le_price (hb : BoundedOn B K) (hn : NotConst B K) :
    (bodyLower B K : EReal) ≤ bodyPrice B K := by
  obtain ⟨x₀, hx₀⟩ := hn.nonempty
  refine le_iInf₂ fun C hC => EReal.coe_le_coe_iff.2 ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : bodyLower B K ≤ max (C + ε) 0 := bodyLower_le hb hn hx₀ (le_max_right _ _)
    (treeBound_of_achieves hb hx₀ hC (lt_max_of_lt_left (by linarith)) (le_max_right _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 bodyLower_pos)

/-- The limsup, for any learner seen from the losses. -/
theorem limsup_ge_of_noBound (hb : BoundedOn B K) (hn : NotConst B K) {x₀ : E} (hx₀ : x₀ ∈ K)
    {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner (bodyGain B K x₀) F) {b : EReal} (hb0 : 0 < b)
    (h : ∀ C : ℝ, 0 ≤ C → (C : EReal) < b → ¬ TreeBound (bodyGain B K x₀) (halfRange B K) C)
    {R : (ℕ → G) → ℕ → ℝ} (hR : ∀ g T, totalOf (bodyGain B K x₀) F g T = R g T) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      b ≤ limsup (fun T : ℕ => ((R g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨e, he⟩ := exists_unit_of_notConst hb hn
  obtain ⟨g, hg, h1⟩ := exists_limsup (gain_body hb hx₀) he hF hb0 h
  simp only [hR] at h1
  exact ⟨g, hg, h1⟩

theorem noBound_of_lt_bodyLower (hb : BoundedOn B K) (hn : NotConst B K) {x₀ : E} (hx₀ : x₀ ∈ K) (C : ℝ) (hC : 0 ≤ C)
    (h : (C : EReal) < (bodyLower B K : EReal)) : ¬ TreeBound (bodyGain B K x₀) (halfRange B K) C := fun hT =>
  absurd (bodyLower_le hb hn hx₀ hC hT) (not_le.2 (EReal.coe_lt_coe_iff.1 h))

/-- The lower bound, for one deterministic learner and one infinite sequence of losses. -/
theorem body_limsup (hb : BoundedOn B K) (hn : NotConst B K) (x : Learner G E) (hx : x.InSet K) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      (bodyLower B K : EReal) ≤
        limsup (fun T : ℕ => ((bodyRegret B K x g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨x₀, hx₀⟩ := hn.nonempty
  exact limsup_ge_of_noBound hb hn hx₀ (genLearner_body hb x₀ hx) (EReal.coe_pos.2 bodyLower_pos)
    (noBound_of_lt_bodyLower hb hn hx₀) (totalOf_body x₀ x)

section Randomized

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The mean of what a randomized learner pays, less the payment of `x₀`. -/
noncomputable def meanPay (B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x₀ : E) (x : Ω → Learner G E) : ℕ → (ℕ → G) → G → ℝ :=
  fun t g y => ∫ ω, B y (x ω t fun i => g i) ∂μ - B y x₀

variable {x : Ω → Learner G E}

theorem integrable_pay (hb : BoundedOn B K) (hx : ∀ ω, (x ω).InSet K)
    (hmeas : ∀ (t : ℕ) (past : Fin t → G) (f : G), AEMeasurable (fun ω => B f (x ω t past)) μ)
    (t : ℕ) (past : Fin t → G) (f : G) : Integrable (fun ω => B f (x ω t past)) μ := by
  obtain ⟨M, hM⟩ := hb f
  exact Integrable.of_bound (hmeas t past f).aestronglyMeasurable M
    (Eventually.of_forall fun ω => hM _ (hx ω t past))

theorem genLearner_mean (hb : BoundedOn B K) (x₀ : E) (hx : ∀ ω, (x ω).InSet K)
    (hmeas : ∀ (t : ℕ) (past : Fin t → G) (f : G), AEMeasurable (fun ω => B f (x ω t past)) μ) :
    GenLearner (bodyGain B K x₀) (meanPay μ B x₀ x) where
  past t g g' h := by
    have : (fun i : Fin t => g i) = fun i : Fin t => g' i := funext fun i => h i i.2
    funext y
    simp only [meanPay, this]
  odd t g y := by
    simp only [meanPay, map_neg, LinearMap.neg_apply, integral_neg]
    ring
  low t g y := by
    have h1 : infOn B K y ≤ ∫ ω, B y (x ω t fun i => g i) ∂μ := by
      have h2 := integral_mono (integrable_const (infOn B K y)) (integrable_pay μ hb hx hmeas t (fun i => g i) y)
        fun ω => infOn_le hb (hx ω t fun i => g i) y
      simpa using h2
    simp only [meanPay, bodyGain]
    linarith

theorem totalOf_mean (hb : BoundedOn B K) (x₀ : E) (hx : ∀ ω, (x ω).InSet K)
    (hmeas : ∀ (t : ℕ) (past : Fin t → G) (f : G), AEMeasurable (fun ω => B f (x ω t past)) μ)
    (g : ℕ → G) (T : ℕ) :
    totalOf (bodyGain B K x₀) (meanPay μ B x₀ x) g T = ∫ ω, bodyRegret B K (x ω) g T ∂μ := by
  have hint : ∀ t ∈ range T, Integrable (fun ω => B (g t) (x ω t fun i => g i)) μ :=
    fun t _ => integrable_pay μ hb hx hmeas t _ _
  simp only [totalOf, paid, meanPay, bodyGain, bodyRegret]
  rw [integral_sub (integrable_finsetSum _ hint) (integrable_const _), integral_finsetSum _ hint]
  simp only [sum_sub_distrib, map_sum, LinearMap.sum_apply, integral_const, probReal_univ, one_smul]
  ring

end Randomized

/-- The lower bound, for a randomized learner, with its expected regret. -/
theorem body_limsup_randomized (hb : BoundedOn B K) (hn : NotConst B K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Learner G E) (hx : ∀ ω, (x ω).InSet K)
    (hmeas : ∀ (t : ℕ) (past : Fin t → G) (f : G), AEMeasurable (fun ω => B f (x ω t past)) μ) :
    ∃ g : ℕ → G, (∀ t, halfRange B K (g t) = 1) ∧
      (bodyLower B K : EReal) ≤
        limsup (fun T : ℕ => (((∫ ω, bodyRegret B K (x ω) g T ∂μ) / √T : ℝ) : EReal)) atTop := by
  obtain ⟨x₀, hx₀⟩ := hn.nonempty
  exact limsup_ge_of_noBound hb hn hx₀ (genLearner_mean μ hb x₀ hx hmeas) (EReal.coe_pos.2 bodyLower_pos)
    (noBound_of_lt_bodyLower hb hn hx₀) (totalOf_mean μ hb x₀ hx hmeas)

end UnknownHorizon
