/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Ellipsoid

@[expose] public section

/-!
# Comparison with an ellipsoid

The learner plays the point of `K` that represents the differential of
`Θ(z, W) = b σ h(‖A z‖/σ)`, `σ = √W/a`, at a minimizer of `Θ(z, W) + H(S - z)`.
-/

open Real Finset Filter
open scoped InnerProductSpace

namespace UnknownHorizon

section Scalar

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_step (w d : F) : |‖w + d‖ - ‖w‖| ≤ ‖d‖ ∧ |⟪w, d⟫_ℝ| ≤ ‖w‖ * ‖d‖ ∧
    ‖w + d‖ ^ 2 ≤ ‖w‖ ^ 2 + 2 * ⟪w, d⟫_ℝ + 1 * ‖d‖ ^ 2 + 0 := by
  refine ⟨?_, abs_real_inner_le_norm w d, ?_⟩
  · have := abs_norm_sub_norm_le (w + d) w
    rwa [add_sub_cancel_left] at this
  · rw [norm_add_sq_real]
    linarith

/-- The potential at a fixed clock, in the direction `d`. -/
theorem pot_small_step (w d : F) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    σ * h (‖w + t • d‖ / σ) ≤ σ * h (‖w‖ / σ) + t * (slope (‖w‖ / σ) * (⟪w, d⟫_ℝ / ‖w‖))
      + gamma * (t * ‖d‖) ^ 2 / (2 * σ) + gamma ^ 2 * (t * ‖d‖) ^ 3 / (6 * σ ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := norm_step w (t • d)
  have e1 : ‖t • d‖ = t * ‖d‖ := by rw [norm_smul, norm_of_nonneg ht.le]
  have h4 := scalar_step_space (norm_nonneg _) (norm_nonneg _) h1 le_rfl hσ le_rfl h2 h3
  rw [e1, real_inner_smul_right, one_mul, add_zero] at h4
  have h5 := k_le_gamma (y := ‖w‖ / σ) (by positivity)
  have h6 : k (‖w‖ / σ) * (t * ‖d‖) ^ 2 / (2 * σ) ≤ gamma * (t * ‖d‖) ^ 2 / (2 * σ) := by gcongr
  have h7 : slope (‖w‖ / σ) * (t * ⟪w, d⟫_ℝ / ‖w‖) = t * (slope (‖w‖ / σ) * (⟪w, d⟫_ℝ / ‖w‖)) := by ring
  rw [h7] at h4
  linarith

/-- One step, with a clock that grows at least as much as `‖d‖²`. -/
theorem pot_round (w d : F) {a W n : ℝ} (ha : 0 < a) (hW : 0 < W) (hd : a * ‖d‖ ≤ n) (hn : n ≤ 1) :
    √(W + n ^ 2) / a * h (‖w + d‖ / (√(W + n ^ 2) / a)) ≤
      √W / a * h (‖w‖ / (√W / a)) + slope (‖w‖ / (√W / a)) * (⟪w, d⟫_ℝ / ‖w‖)
        + 2 * gamma ^ 2 / 3 / a * (log (W + n ^ 2) - log W) := by
  obtain ⟨h1, h2, h3⟩ := norm_step w d
  have hd0 := norm_nonneg d
  have hn0 : 0 ≤ n := (by positivity : 0 ≤ a * ‖d‖).trans hd
  have ha2 : √(a ^ 2) = a := sqrt_sq ha.le
  have e1 : √W / a = √(1 * (W / a ^ 2)) := by rw [one_mul, sqrt_div hW.le, ha2]
  have hw : 0 < W / a ^ 2 := by positivity
  have h4 := scalar_step (norm_nonneg w) (norm_nonneg _) h1 le_rfl hw le_rfl h2 h3
  rw [← e1, mul_zero, zero_div, add_zero, one_mul] at h4
  have hq : (a * ‖d‖) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hw' : W / a ^ 2 + ‖d‖ ^ 2 ≤ (W + n ^ 2) / a ^ 2 := by
    rw [div_add' _ _ _ (by positivity)]
    gcongr
    linarith
  have hw0 : 0 < W / a ^ 2 + ‖d‖ ^ 2 := by positivity
  -- the clock
  have h5 : √(W + n ^ 2) / a * h (‖w + d‖ / (√(W + n ^ 2) / a))
      ≤ √(W / a ^ 2 + ‖d‖ ^ 2) * h (‖w + d‖ / √(W / a ^ 2 + ‖d‖ ^ 2)) := by
    have e2 : √(W + n ^ 2) / a = √((W + n ^ 2) / a ^ 2) := by rw [sqrt_div (by positivity), ha2]
    rw [e2]
    have hs := sqrt_le_sqrt hw'
    have h6 := scalar_step_time (r := ‖w + d‖) (sqrt_pos.2 hw0) hs
    have h7 := mul_nonneg (k_pos (‖w + d‖ / √((W + n ^ 2) / a ^ 2))).le (sub_nonneg.2 hs)
    linarith
  -- the logarithm
  have hL : log ((W / a ^ 2 + ‖d‖ ^ 2) / (W / a ^ 2)) ≤ log (W + n ^ 2) - log W := by
    rw [← log_div (by positivity) hW.ne']
    refine log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hw hW]
    have := mul_le_mul_of_nonneg_right hw' hW.le
    refine this.trans (le_of_eq ?_)
    ring
  have hL0 : ‖d‖ ^ 2 / (W / a ^ 2 + ‖d‖ ^ 2) ≤ log ((W / a ^ 2 + ‖d‖ ^ 2) / (W / a ^ 2)) := by
    have := one_sub_inv_le_log_of_pos (div_pos hw0 hw)
    rw [inv_div] at this
    have e : 1 - W / a ^ 2 / (W / a ^ 2 + ‖d‖ ^ 2) = ‖d‖ ^ 2 / (W / a ^ 2 + ‖d‖ ^ 2) := by
      rw [eq_div_iff hw0.ne', sub_mul, div_mul_cancel₀ _ hw0.ne']; ring
    linarith
  have hda : ‖d‖ ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  set l := log ((W / a ^ 2 + ‖d‖ ^ 2) / (W / a ^ 2)) with hl
  have hl0 : 0 ≤ l := le_trans (by positivity) hL0
  have h8 : gamma ^ 2 * ‖d‖ ^ 3 / (6 * (W / a ^ 2 + ‖d‖ ^ 2)) ≤ gamma ^ 2 / 6 * (1 / a * l) := by
    have e : gamma ^ 2 * ‖d‖ ^ 3 / (6 * (W / a ^ 2 + ‖d‖ ^ 2))
        = gamma ^ 2 / 6 * (‖d‖ * (‖d‖ ^ 2 / (W / a ^ 2 + ‖d‖ ^ 2))) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hda hL0 (by positivity) (by positivity)) (by positivity)
  have h9 : gamma ^ 2 / 2 * ‖d‖ * l ≤ gamma ^ 2 / 2 * (1 / a * l) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hda hl0) (by positivity)
  have h10 : 2 * gamma ^ 2 / 3 / a * l ≤ 2 * gamma ^ 2 / 3 / a * (log (W + n ^ 2) - log W) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have h11 : gamma ^ 2 / 6 * (1 / a * l) + gamma ^ 2 / 2 * (1 / a * l) = 2 * gamma ^ 2 / 3 / a * l := by ring
  linarith

end Scalar

section Learner

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : StrongDual ℝ X →ₗ[ℝ] F} {z : X} {b : ℝ}

theorem continuous_h : Continuous h := continuous_iff_continuousAt.2 fun y => (hasDerivAt_h y).continuousAt

omit [FiniteDimensional ℝ X] in
/-- `S(z) - S(y) ≤ b ‖A S‖` on `K`, for the gain. -/
theorem bodyGain_le (hz : z ∈ K) (hball : ∀ S : StrongDual ℝ X, ∀ y ∈ K, S z - S y ≤ b * ‖A S‖) (S : StrongDual ℝ X) :
    bodyGain (topDualPairing ℝ X) K z S ≤ b * ‖A S‖ := by
  have : S z - b * ‖A S‖ ≤ infOn (topDualPairing ℝ X) K S := le_infOn ⟨z, hz⟩ fun y hy => by
    have := hball S y hy
    rw [topDualPairing_apply]
    linarith
  rw [bodyGain, topDualPairing_apply]
  linarith

/-- The minimum exists: the gain depends on the image by `A` only. -/
theorem exists_min_body (hB : BoundedOn (topDualPairing ℝ X) K) (hz : z ∈ K) (hb : 0 < b)
    (hball : ∀ S : StrongDual ℝ X, ∀ y ∈ K, S z - S y ≤ b * ‖A S‖) (S : StrongDual ℝ X) {σ : ℝ} (hσ : 0 < σ) :
    ∃ u : StrongDual ℝ X, ∀ u' : StrongDual ℝ X,
      b * (σ * h (‖A u‖ / σ)) + bodyGain (topDualPairing ℝ X) K z (S - u)
        ≤ b * (σ * h (‖A u'‖ / σ)) + bodyGain (topDualPairing ℝ X) K z (S - u') := by
  have hG := gain_body hB hz
  have hle := bodyGain_le hz hball
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hs' : ∀ w : LinearMap.range A, A (s w) = w := fun w => by
    have := LinearMap.congr_fun hs w
    exact congr_arg Subtype.val this
  set H := bodyGain (topDualPairing ℝ X) K z with hH
  have hlip : LipschitzWith (Real.toNNReal b) fun w : LinearMap.range A => H (S - s w) := by
    refine LipschitzWith.of_le_add_mul _ fun w w' => ?_
    rw [Real.coe_toNNReal _ hb.le, dist_comm, dist_eq_norm]
    have h1 := hG.le_add_sub (S - s w) (S - s w')
    have h2 := hle (S - s w - (S - s w'))
    rw [sub_sub_sub_cancel_left, ← map_sub, hs'] at h2
    rw [sub_sub_sub_cancel_left, ← map_sub] at h1
    exact h1.trans (add_le_add_right h2 _)
  have hcont : Continuous fun w : LinearMap.range A => b * (σ * h (‖w‖ / σ)) + H (S - s w) :=
    (continuous_const.mul (continuous_const.mul (continuous_h.comp (continuous_norm.div_const σ)))).add hlip.continuous
  obtain ⟨w, hw⟩ := hcont.exists_forall_le (by
    refine tendsto_atTop_mono (f := fun w : LinearMap.range A => b * ‖w‖ + -(b * (σ * gamma))) (fun w => ?_)
      (tendsto_atTop_add_const_right _ _
        ((tendsto_norm_cocompact_atTop (E := LinearMap.range A)).const_mul_atTop hb))
    have h1 := mul_le_mul_of_nonneg_left (sub_gamma_le_h (‖w‖ / σ)) hσ.le
    have h2 : σ * (‖w‖ / σ - gamma) = ‖w‖ - σ * gamma := by field_simp
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hb.le
    have h4 := hG.nonneg (S - s w)
    linarith)
  refine ⟨s w, fun u' => ?_⟩
  have h1 := hw (A.rangeRestrict u')
  have h2 := hG.le_add_sub (S - s (A.rangeRestrict u')) (S - u')
  have h3 := hle (S - s (A.rangeRestrict u') - (S - u'))
  rw [sub_sub_sub_cancel_left, map_sub, hs'] at h3
  rw [sub_sub_sub_cancel_left] at h2
  have e1 : ((A.rangeRestrict u' : LinearMap.range A) : F) = A u' := rfl
  rw [e1, sub_self, norm_zero, mul_zero] at h3
  have e2 : ‖A.rangeRestrict u'‖ = ‖A u'‖ := rfl
  have e3 : ‖A (s w)‖ = ‖w‖ := by rw [hs']; rfl
  rw [e2] at h1
  rw [e3]
  linarith

/-- The differential of the potential at a minimizer is a point of `K`. -/
theorem exists_play (hc : Convex ℝ K) (hK : IsCompact K) (hB : BoundedOn (topDualPairing ℝ X) K) (hz : z ∈ K)
    (hb : 0 < b) (S u : StrongDual ℝ X) {σ : ℝ} (hσ : 0 < σ)
    (hu : ∀ u' : StrongDual ℝ X, b * (σ * h (‖A u‖ / σ)) + bodyGain (topDualPairing ℝ X) K z (S - u)
        ≤ b * (σ * h (‖A u'‖ / σ)) + bodyGain (topDualPairing ℝ X) K z (S - u')) :
    ∃ x ∈ K, ∀ g : StrongDual ℝ X, b * (slope (‖A u‖ / σ) * (⟪A u, A g⟫_ℝ / ‖A u‖)) = g z - g x := by
  have hG := gain_body hB hz
  set H := bodyGain (topDualPairing ℝ X) K z with hH
  -- the differential is below the gain
  have hD : ∀ g : StrongDual ℝ X, b * (slope (‖A u‖ / σ) * (⟪A u, A g⟫_ℝ / ‖A u‖)) ≤ H g := by
    intro g
    set d := ‖A g‖ with hd
    set M := b * (gamma * d ^ 2 / (2 * σ) + gamma ^ 2 * d ^ 3 / (6 * σ ^ 2)) with hM
    have hγ := gamma_pos
    have hM0 : 0 ≤ M := by positivity
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
        b * (slope (‖A u‖ / σ) * (⟪A u, A g⟫_ℝ / ‖A u‖)) ≤ H g + M * t := fun t ht ht1 => by
      have h1 := hu (u + t • -g)
      have h2 := pot_small_step (A u) (A (-g)) hσ ht
      rw [← map_smul, ← map_add] at h2
      rw [map_neg A g, norm_neg, inner_neg_right, ← hd] at h2
      have h3 := hG.add_le (S - u) (t • g)
      rw [hG.smul t g ht.le, show S - u + t • g = S - (u + t • -g) by rw [smul_neg]; abel] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 hb.le
      have h5 : b * (gamma * (t * d) ^ 2 / (2 * σ) + gamma ^ 2 * (t * d) ^ 3 / (6 * σ ^ 2)) ≤ t * (M * t) := by
        have h6 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
        have h7 : b * (gamma ^ 2 * d ^ 3 / (6 * σ ^ 2)) * t ^ 3 ≤ b * (gamma ^ 2 * d ^ 3 / (6 * σ ^ 2)) * t ^ 2 :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
        have h8 : b * (gamma * (t * d) ^ 2 / (2 * σ) + gamma ^ 2 * (t * d) ^ 3 / (6 * σ ^ 2))
            = b * (gamma * d ^ 2 / (2 * σ)) * t ^ 2 + b * (gamma ^ 2 * d ^ 3 / (6 * σ ^ 2)) * t ^ 3 := by ring
        have h9 : t * (M * t) = b * (gamma * d ^ 2 / (2 * σ)) * t ^ 2
            + b * (gamma ^ 2 * d ^ 3 / (6 * σ ^ 2)) * t ^ 2 := by rw [hM]; ring
        rw [h8, h9]
        linarith
      have h10 : t * (b * (slope (‖A u‖ / σ) * (⟪A u, A g⟫_ℝ / ‖A u‖))) ≤ t * (H g + M * t) := by
        have e : b * (t * (slope (‖A u‖ / σ) * (-⟪A u, A g⟫_ℝ / ‖A u‖)))
            = -(t * (b * (slope (‖A u‖ / σ) * (⟪A u, A g⟫_ℝ / ‖A u‖)))) := by ring
        rw [mul_add, mul_add, mul_add, e] at h4
        linarith
      exact le_of_mul_le_mul_left h10 ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := key (min 1 (ε / (M + 1))) (by positivity) (min_le_left _ _)
    have h2 : M * min 1 (ε / (M + 1)) ≤ ε := by
      have h3 := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (M + 1))) hM0
      refine h3.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- it is the value at a point
  obtain ⟨x, hx⟩ := exists_eval ((topDualPairing ℝ X).flip z
    - (b * (slope (‖A u‖ / σ) / ‖A u‖)) • (innerₗ F (A u) ∘ₗ A))
  have hx' : ∀ g : StrongDual ℝ X, b * (slope (‖A u‖ / σ) * (⟪A u, A g⟫_ℝ / ‖A u‖)) = g z - g x := fun g => by
    have h1 := hx g
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, topDualPairing_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul, innerₗ_apply_apply] at h1
    rw [← h1]
    ring
  refine ⟨x, ?_, hx'⟩
  by_contra hxK
  obtain ⟨f, v, h1, h2⟩ := geometric_hahn_banach_point_closed hc hK.isClosed hxK
  have h3 : v ≤ infOn (topDualPairing ℝ X) K f := le_infOn ⟨z, hz⟩ fun y hy => (h2 y hy).le
  have h4 := hD f
  rw [hx', hH, bodyGain, topDualPairing_apply] at h4
  linarith

end Learner

/-- **Comparison with an ellipsoid**: the regret of the learner. -/
theorem body_upper {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hc : Convex ℝ K) (hK : IsCompact K) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : StrongDual ℝ X →ₗ[ℝ] F) {z : X} (hz : z ∈ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hball : ∀ S : StrongDual ℝ X, ∀ y ∈ K, S z - S y ≤ b * ‖A S‖)
    (hwidth : ∀ S : StrongDual ℝ X, a * ‖A S‖ ≤ halfRange (topDualPairing ℝ X) K S) :
    ∃ x : Learner (StrongDual ℝ X) X, x.InSet K ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, halfRange (topDualPairing ℝ X) K (g t) ≤ 1) → ∀ T : ℕ,
        bodyRegret (topDualPairing ℝ X) K x g T ≤
          b / a * (gamma * √(1 + bodyEnergy (topDualPairing ℝ X) K g T)
            + 2 * gamma ^ 2 / 3 * log (1 + bodyEnergy (topDualPairing ℝ X) K g T) - c) := by
  have hB : BoundedOn (topDualPairing ℝ X) K := fun g => by
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨‖g‖ * M, fun x hx => ?_⟩
    rw [topDualPairing_apply, ← Real.norm_eq_abs]
    exact (g.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
  have hG := gain_body hB hz
  have hle := bodyGain_le hz hball
  have hγ := gamma_pos
  set H := bodyGain (topDualPairing ℝ X) K z with hH
  set N := halfRange (topDualPairing ℝ X) K with hN
  have hσ : ∀ W : ℝ, 0 < W → 0 < √W / a := fun W hW => div_pos (sqrt_pos.2 hW) ha
  -- the minimizer and the play
  have hmin : ∀ (S : StrongDual ℝ X) (W : ℝ), ∃ (u : StrongDual ℝ X) (x : X), x ∈ K ∧ (0 < W →
      (∀ u' : StrongDual ℝ X, b * (√W / a * h (‖A u‖ / (√W / a))) + H (S - u)
        ≤ b * (√W / a * h (‖A u'‖ / (√W / a))) + H (S - u')) ∧
      ∀ g : StrongDual ℝ X, b * (slope (‖A u‖ / (√W / a)) * (⟪A u, A g⟫_ℝ / ‖A u‖)) = g z - g x) := fun S W => by
    by_cases hW : 0 < W
    · obtain ⟨u, hu⟩ := exists_min_body hB hz hb hball S (hσ W hW)
      obtain ⟨x, hx, h1⟩ := exists_play hc hK hB hz hb S u (hσ W hW) hu
      exact ⟨u, x, hx, fun _ => ⟨hu, h1⟩⟩
    · exact ⟨0, z, hz, fun h => absurd h hW⟩
  choose u x hxK hux using hmin
  set Θ : StrongDual ℝ X → ℝ → ℝ := fun v W => b * (√W / a * h (‖A v‖ / (√W / a))) with hΘ
  set Φ : StrongDual ℝ X → ℝ → ℝ := fun S W => Θ (u S W) W + H (S - u S W) with hΦ
  refine ⟨fun t past => x (∑ i, past i) (1 + ∑ i, N (past i) ^ 2), fun t past => hxK _ _, fun g hg T => ?_⟩
  set S : ℕ → StrongDual ℝ X := fun t => ∑ s ∈ range t, g s with hS
  set W : ℕ → ℝ := fun t => 1 + ∑ s ∈ range t, N (g s) ^ 2 with hW
  have hW0 : ∀ t, 0 < W t := fun t => by
    have : 0 ≤ ∑ s ∈ range t, N (g s) ^ 2 := sum_nonneg fun s _ => sq_nonneg _
    simp only [hW]; linarith
  have hWs : ∀ t, W (t + 1) = W t + N (g t) ^ 2 := fun t => by simp only [hW, sum_range_succ]; ring
  have hSs : ∀ t, S (t + 1) = S t + g t := fun t => sum_range_succ _ _
  set L := b / a * (2 * gamma ^ 2 / 3) with hL
  have hstep : ∀ t, g t (x (S t) (W t)) - g t z + Φ (S (t + 1)) (W (t + 1))
      ≤ Φ (S t) (W t) + L * (log (W (t + 1)) - log (W t)) := fun t => by
    have h1 := (hux (S (t + 1)) (W (t + 1)) (hW0 _)).1 (u (S t) (W t) + g t)
    have h2 := pot_round (A (u (S t) (W t))) (A (g t)) ha (hW0 t) (hwidth (g t)) (hg t)
    have h3 := (hux (S t) (W t) (hW0 t)).2 (g t)
    have h4 := mul_le_mul_of_nonneg_left h2 hb.le
    rw [← map_add, mul_add, mul_add, h3] at h4
    change _ ≤ _ + _ + b * (2 * gamma ^ 2 / 3 / a * (log (W t + N (g t) ^ 2) - log (W t))) at h4
    change b * (√(W t + N (g t) ^ 2) / a * h (‖A (u (S t) (W t) + g t)‖ / (√(W t + N (g t) ^ 2) / a))) ≤ _ at h4
    rw [← hWs t] at h4
    rw [hSs, add_sub_add_right_eq_sub, ← hSs] at h1
    have h5 : b * (2 * gamma ^ 2 / 3 / a * (log (W (t + 1)) - log (W t))) = L * (log (W (t + 1)) - log (W t)) := by
      rw [hL]; ring
    rw [h5] at h4
    simp only [hΦ, hΘ]
    linarith
  have hsum : ∀ T, ∑ t ∈ range T, (g t (x (S t) (W t)) - g t z) + Φ (S T) (W T) ≤ Φ (S 0) (W 0) + L * log (W T) := by
    intro T
    induction T with
    | zero => simp [hW]
    | succ t ih =>
      have := hstep t
      rw [sum_range_succ]
      linarith
  have h0 : Φ (S 0) (W 0) ≤ -(b / a * c) := by
    have h1 := (hux (S 0) (W 0) (hW0 0)).1 0
    have e1 : S 0 = 0 := by simp [hS]
    have e2 : W 0 = 1 := by simp [hW]
    rw [e1, e2] at h1 ⊢
    simp only [hΦ, hΘ]
    refine h1.trans (le_of_eq ?_)
    rw [sub_zero, hG.zero, map_zero, norm_zero, zero_div, h_zero, sqrt_one]
    ring
  have hT : H (S T) - b / a * (gamma * √(W T)) ≤ Φ (S T) (W T) := by
    set v := u (S T) (W T) with hv
    have h1 := mul_le_mul_of_nonneg_left (sub_gamma_le_h (‖A v‖ / (√(W T) / a))) (hσ _ (hW0 T)).le
    have h2 : √(W T) / a * (‖A v‖ / (√(W T) / a) - gamma) = ‖A v‖ - √(W T) / a * gamma := by
      rw [mul_sub, mul_div_cancel₀ _ (hσ _ (hW0 T)).ne']
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hb.le
    have h4 := hle v
    have h5 := hG.add_le (S T - v) v
    rw [sub_add_cancel] at h5
    have h6 : b * (‖A v‖ - √(W T) / a * gamma) = b * ‖A v‖ - b / a * (gamma * √(W T)) := by ring
    rw [h6] at h3
    simp only [hΦ, hΘ]
    linarith
  have h1 := hsum T
  have hreg : bodyRegret (topDualPairing ℝ X) K
      (fun t past => x (∑ i, past i) (1 + ∑ i, N (past i) ^ 2)) g T
      = ∑ t ∈ range T, (g t (x (S t) (W t)) - g t z) + H (S T) := by
    have e : ∀ t : ℕ, x (∑ i : Fin t, g i) (1 + ∑ i : Fin t, N (g i) ^ 2) = x (S t) (W t) := fun t => by
      rw [Fin.sum_univ_eq_sum_range (fun s => g s) t, Fin.sum_univ_eq_sum_range (fun s => N (g s) ^ 2) t]
    simp only [bodyRegret, e, topDualPairing_apply]
    rw [sum_sub_distrib, hH, bodyGain, topDualPairing_apply]
    have : (S T) z = ∑ t ∈ range T, g t z := by simp only [hS]; rw [_root_.sum_apply]
    rw [this]
    ring
  rw [hreg]
  have e3 : 1 + bodyEnergy (topDualPairing ℝ X) K g T = W T := rfl
  rw [e3]
  have e4 : b / a * (gamma * √(W T) + 2 * gamma ^ 2 / 3 * log (W T) - c)
      = b / a * (gamma * √(W T)) + L * log (W T) - b / a * c := by rw [hL]; ring
  rw [e4]
  have fin : ∀ {P H' FT F0 A' L' D : ℝ}, P + FT ≤ F0 + L' → F0 ≤ -D → H' - A' ≤ FT → P + H' ≤ A' + L' - D := by
    intros
    linarith
  exact fin h1 h0 hT

end UnknownHorizon
