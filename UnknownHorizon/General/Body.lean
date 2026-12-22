/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Tree
public import UnknownHorizon.Price
public import UnknownHorizon.Duality
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# Bodies

The support function of a body as a gain, the unit ball, and the sense of `halfRange` and `bodyRegret`.
-/

open Real Finset Filter

namespace UnknownHorizon

section General

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

/-! ## The infimum and the supremum on `K` -/

theorem infOn_le (hb : BoundedOn B K) {x : E} (hx : x ∈ K) (g : G) : infOn B K g ≤ B g x := by
  obtain ⟨M, hM⟩ := hb g
  refine ciInf_le ⟨-M, ?_⟩ (⟨x, hx⟩ : K)
  rintro _ ⟨y, rfl⟩
  exact (abs_le.1 (hM y y.2)).1

theorem le_infOn (hne : K.Nonempty) {g : G} {a : ℝ} (h : ∀ x ∈ K, a ≤ B g x) : a ≤ infOn B K g :=
  haveI := hne.to_subtype
  le_ciInf fun x : K => h x x.2

theorem le_supOn (hb : BoundedOn B K) {x : E} (hx : x ∈ K) (g : G) : B g x ≤ supOn B K g := by
  obtain ⟨M, hM⟩ := hb g
  refine le_ciSup (f := fun x : K => B g x) ⟨M, ?_⟩ (⟨x, hx⟩ : K)
  rintro _ ⟨y, rfl⟩
  exact (abs_le.1 (hM y y.2)).2

theorem supOn_le (hne : K.Nonempty) {g : G} {a : ℝ} (h : ∀ x ∈ K, B g x ≤ a) : supOn B K g ≤ a :=
  haveI := hne.to_subtype
  ciSup_le fun x : K => h x x.2

theorem infOn_neg (hne : K.Nonempty) (hb : BoundedOn B K) (g : G) : infOn B K (-g) = -supOn B K g := by
  refine le_antisymm ?_ (le_infOn hne fun x hx => ?_)
  · rw [le_neg]
    refine supOn_le hne fun x hx => ?_
    have := infOn_le hb hx (-g)
    rw [map_neg, LinearMap.neg_apply] at this
    linarith
  · rw [map_neg, LinearMap.neg_apply, neg_le_neg_iff]
    exact le_supOn hb hx g

theorem halfRange_neg (hne : K.Nonempty) (hb : BoundedOn B K) (g : G) : halfRange B K (-g) = halfRange B K g := by
  have h1 := infOn_neg hne hb g
  have h2 := infOn_neg hne hb (-g)
  rw [neg_neg] at h2
  rw [halfRange, halfRange, h1, h2]
  ring

/-- `N(g) ≤ a` means that the values of `g` on `K` differ by at most `2a`. -/
theorem halfRange_le_iff (hne : K.Nonempty) (hb : BoundedOn B K) (g : G) (a : ℝ) :
    halfRange B K g ≤ a ↔ ∀ x ∈ K, ∀ y ∈ K, B g x - B g y ≤ 2 * a := by
  constructor
  · intro h x hx y hy
    have h1 := le_supOn hb hx g
    have h2 := infOn_le hb hy g
    rw [halfRange] at h
    linarith
  · intro h
    have h1 : supOn B K g - 2 * a ≤ infOn B K g := le_infOn hne fun y hy => by
      have : supOn B K g ≤ B g y + 2 * a := supOn_le hne fun x hx => by linarith [h x hx y hy]
      linarith
    rw [halfRange]
    linarith

/-- `R_T ≤ a` means that no fixed point of `K` does better than the learner by more than `a`. -/
theorem bodyRegret_le_iff (hne : K.Nonempty) (hb : BoundedOn B K) (x : Learner G E) (g : ℕ → G) (T : ℕ) (a : ℝ) :
    bodyRegret B K x g T ≤ a ↔
      ∀ u ∈ K, ∑ t ∈ range T, (B (g t) (x t (fun i => g i)) - B (g t) u) ≤ a := by
  have e : ∀ u, ∑ t ∈ range T, (B (g t) (x t (fun i => g i)) - B (g t) u)
      = ∑ t ∈ range T, B (g t) (x t (fun i => g i)) - B (∑ t ∈ range T, g t) u := fun u => by
    rw [sum_sub_distrib, map_sum, LinearMap.sum_apply]
  simp only [e]
  constructor
  · intro h u hu
    have := infOn_le hb hu (∑ t ∈ range T, g t)
    rw [bodyRegret] at h
    linarith
  · intro h
    have : ∑ t ∈ range T, B (g t) (x t (fun i => g i)) - a ≤ infOn B K (∑ t ∈ range T, g t) :=
      le_infOn hne fun u hu => by linarith [h u hu]
    rw [bodyRegret]
    linarith

/-! ## The gain of a body -/

/-- `H(S) = S(x₀) - inf_K S`. -/
noncomputable def bodyGain (B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : Set E) (x₀ : E) (S : G) : ℝ := B S x₀ - infOn B K S

theorem gain_body (hb : BoundedOn B K) {x₀ : E} (hx₀ : x₀ ∈ K) : Gain (bodyGain B K x₀) (halfRange B K) := by
  have hne : K.Nonempty := ⟨x₀, hx₀⟩
  refine ⟨fun S S' => ?_, fun r S hr => ?_, fun S => ?_, fun S => ?_⟩
  · have h1 : infOn B K S + infOn B K S' ≤ infOn B K (S + S') := le_infOn hne fun x hx => by
      rw [map_add, LinearMap.add_apply]
      exact add_le_add (infOn_le hb hx S) (infOn_le hb hx S')
    simp only [bodyGain, map_add, LinearMap.add_apply]
    linarith
  · have h1 : infOn B K (r • S) = r * infOn B K S := by
      simp only [infOn, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact (Real.mul_iInf_of_nonneg hr _).symm
    simp only [bodyGain, h1, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · have := infOn_le hb hx₀ S
    simp only [bodyGain]
    linarith
  · simp only [bodyGain, infOn_neg hne hb, map_neg, LinearMap.neg_apply, halfRange]
    ring

/-- The odd part of the gain, with the middle of the range. -/
theorem bodyGain_sub (x₀ : E) (S : G) : bodyGain B K x₀ S - halfRange B K S = B S x₀ - midRange B K S := by
  simp only [bodyGain, halfRange, midRange]
  ring

theorem exists_unit_of_notConst (hb : BoundedOn B K) (hn : NotConst B K) : ∃ e : G, halfRange B K e = 1 := by
  obtain ⟨g, x, hx, y, hy, hxy⟩ := hn
  refine (gain_body hb hx).exists_unit (y := g) fun h => hxy ?_
  have h1 := (halfRange_le_iff ⟨x, hx⟩ hb g 0).1 h.le
  linarith [h1 x hx y hy, h1 y hy x hx]

theorem NotConst.nonempty (hn : NotConst B K) : K.Nonempty := by
  obtain ⟨g, x, hx, _⟩ := hn
  exact ⟨x, hx⟩

end General

/-! ## A normed space -/

section Normed

/-- A bounded set with at least two points in a normed space, with the continuous linear forms as losses. -/
theorem normed_body {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hb : Bornology.IsBounded K)
    (hn : K.Nontrivial) : BoundedOn (topDualPairing ℝ X) K ∧ NotConst (topDualPairing ℝ X) K := by
  refine ⟨fun g => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hb.exists_norm_le
    refine ⟨‖g‖ * M, fun x hx => ?_⟩
    rw [topDualPairing_apply, ← Real.norm_eq_abs]
    exact (g.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
  · obtain ⟨x, hx, y, hy, hxy⟩ := hn
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
    refine ⟨g, x, hx, y, hy, fun h => hxy (sub_eq_zero.1 (norm_eq_zero.1 ?_))⟩
    rw [topDualPairing_apply, topDualPairing_apply] at h
    rw [map_sub, h, sub_self] at hg
    simpa using hg.symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem boundedOn_ball : BoundedOn (topDualPairing ℝ X) (Metric.closedBall 0 1) := fun g =>
  ⟨‖g‖, fun x hx => by
    rw [topDualPairing_apply, ← Real.norm_eq_abs]
    exact (g.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx))⟩

omit [NormedSpace ℝ X] in
theorem nonempty_ball : (Metric.closedBall (0 : X) 1).Nonempty := ⟨0, by simp⟩

theorem infOn_ball (f : StrongDual ℝ X) : infOn (topDualPairing ℝ X) (Metric.closedBall 0 1) f = -‖f‖ := by
  refine le_antisymm ?_ (le_infOn nonempty_ball fun x hx => ?_)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨z, hz, h1⟩ := exists_apply_ge f hε
    have h2 := infOn_le (boundedOn_ball (X := X)) (x := -z) (by simpa using hz) f
    rw [topDualPairing_apply, map_neg] at h2
    linarith
  · have h1 := (abs_le.1 (by
      rw [← Real.norm_eq_abs]
      exact (f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx)) :
        |f x| ≤ ‖f‖)).1
    exact h1

end Normed

/-- On the unit ball of a normed space `N` is the dual norm and the middle of the range is `0`. -/
theorem halfRange_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : StrongDual ℝ X) :
    halfRange (topDualPairing ℝ X) (Metric.closedBall 0 1) f = ‖f‖ ∧
      midRange (topDualPairing ℝ X) (Metric.closedBall 0 1) f = 0 := by
  have h1 := infOn_ball f
  have h2 := infOn_neg nonempty_ball boundedOn_ball f
  rw [infOn_ball, norm_neg, neg_inj] at h2
  rw [halfRange, midRange, h1, ← h2]
  constructor <;> ring

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem bodyRegret_ball (x : Learner (StrongDual ℝ X) X) (g : ℕ → StrongDual ℝ X) (T : ℕ) :
    bodyRegret (topDualPairing ℝ X) (Metric.closedBall 0 1) x g T = regret x g T := by
  rw [bodyRegret, infOn_ball, regret, sub_neg_eq_add]
  rfl

theorem inSet_ball {x : Learner (StrongDual ℝ X) X} : x.InSet (Metric.closedBall 0 1) ↔ x.InBall := by
  simp only [Learner.InSet, Learner.InBall, Metric.mem_closedBall, dist_zero_right]

theorem bodyAchieves_ball (C : ℝ) :
    BodyAchieves (topDualPairing ℝ X) (Metric.closedBall 0 1) C ↔ Achieves X C := by
  simp only [BodyAchieves, Achieves, inSet_ball, bodyRegret_ball, (halfRange_ball _).1]

end Normed

/-- The price of the unit ball as a body is the price of the normed space. -/
theorem bodyPrice_ball (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    bodyPrice (topDualPairing ℝ X) (Metric.closedBall 0 1) = price X := by
  simp only [bodyPrice, price, bodyAchieves_ball]

end UnknownHorizon
