/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Step

@[expose] public section

/-!
# The upper bound `ω(q - 1)`

The learner for a dual norm that satisfies the hypothesis of `smooth_q_upper`, and the passage to it from the hypothesis
of `price_le_omega`, on the norm itself.
-/

open Real Set Filter Topology UnknownHorizon

namespace HorizonPrices

section Ball

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On the unit ball with `x₀ = 0` the gain is the dual norm. -/
theorem bodyGain_ball : bodyGain (topDualPairing ℝ X) (Metric.closedBall 0 1) 0 = fun S => ‖S‖ := by
  funext S
  rw [bodyGain, infOn_ball, topDualPairing_apply, map_zero, zero_sub, neg_neg]

theorem halfRange_ball' : halfRange (topDualPairing ℝ X) (Metric.closedBall 0 1) = fun S => ‖S‖ :=
  funext fun S => (halfRange_ball S).1

/-- One learner in the unit ball for a constant that bounds the trees. -/
theorem ball_anytime {C : ℝ} (hC : 0 ≤ C) (hT : TreeBound (fun S : StrongDual ℝ X => ‖S‖) (fun S => ‖S‖) C) :
    ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regret x g T ≤ C * √(1 + energy g T) + (4 * C + 28) * (1 + energy g T) ^ (1 / 4 : ℝ) := by
  obtain ⟨x, hx, h⟩ := body_anytime (B := topDualPairing ℝ X) (K := Metric.closedBall 0 1) (x₀ := 0)
    (convex_closedBall 0 1) (by simp) boundedOn_ball hC (by rw [bodyGain_ball, halfRange_ball']; exact hT)
  refine ⟨x, inSet_ball.1 hx, fun g hg T => ?_⟩
  have h1 := h g (fun t => by rw [halfRange_ball']; exact hg t) T
  have e : bodyEnergy (topDualPairing ℝ X) (Metric.closedBall 0 1) g T = energy g T := by
    rw [bodyEnergy, halfRange_ball', energy]
  rwa [bodyRegret_ball, e] at h1

end Ball

theorem smooth_q_upper {q : ℝ} (hq : 2 ≤ q) :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X],
      (∀ S g : StrongDual ℝ X,
        ((‖S + g‖ ^ q + ‖S - g‖ ^ q) / 2) ^ (2 / q) ≤ ‖S‖ ^ 2 + (q - 1) * ‖g‖ ^ 2) →
      ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
        ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
          regret x g T ≤ omega (q - 1) * √(1 + energy g T)
            + (4 * omega (q - 1) + 28) * (1 + energy g T) ^ (1 / 4 : ℝ) := by
  intro X _ _ hS
  exact ball_anytime (omega_pos (by linarith)).le (treeBound_omega hq hS)

/-! ## From the norm to its dual -/

section Dual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `s x + s' y ≤ √(s² + D s'²) √(x² + d y²)` when `D d = 1`. -/
theorem cauchy_two {D d : ℝ} (s s' x y : ℝ) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (h : D * d = 1) : s * x + s' * y ≤ √((s ^ 2 + D * s' ^ 2) * (x ^ 2 + d * y ^ 2)) := by
  refine le_sqrt_of_sq_le ?_
  have h1 : (s ^ 2 + D * s' ^ 2) * (x ^ 2 + d * y ^ 2)
      = (s * x + s' * y) ^ 2 + (d * (s * y) ^ 2 + D * (s' * x) ^ 2 - 2 * (s * y) * (s' * x)) := by
    linear_combination (s' ^ 2 * y ^ 2) * h
  have h2 : 0 ≤ d * (s * y) ^ 2 + D * (s' * x) ^ 2 - 2 * (s * y) * (s' * x) := by
    have e1 : √d ^ 2 = d := sq_sqrt hd
    have e2 : √D ^ 2 = D := sq_sqrt hD
    have e3 : √D * √d = 1 := by rw [← sqrt_mul hD, h, sqrt_one]
    have h3 := sq_nonneg (√d * (s * y) - √D * (s' * x))
    have h4 : (√d * (s * y) - √D * (s' * x)) ^ 2
        = √d ^ 2 * (s * y) ^ 2 + √D ^ 2 * (s' * x) ^ 2 - 2 * (√D * √d) * (s * y) * (s' * x) := by ring
    rw [h4, e1, e2, e3, mul_one] at h3
    exact h3
  rw [h1]
  linarith

/-- The hypothesis of `price_le_omega` for the norm gives that of `smooth_q_upper` for the dual norm, with `q = p / (p - 1)`. -/
theorem dual_q {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : (p - 1) * (q - 1) = 1)
    (hC : ∀ x y : X, ‖x‖ ^ 2 + (p - 1) * ‖y‖ ^ 2 ≤ ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ (2 / p))
    (S g : StrongDual ℝ X) :
    ((‖S + g‖ ^ q + ‖S - g‖ ^ q) / 2) ^ (2 / q) ≤ ‖S‖ ^ 2 + (q - 1) * ‖g‖ ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hD : 0 < q - 1 := by linarith
  have hpq' : (q - 1) * p = q := by linarith [(by ring : (p - 1) * (q - 1) = (q - 1) * p - (q - 1))]
  set P := ‖S + g‖ with hP
  set Q := ‖S - g‖ with hQ
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  set A := ‖S‖ ^ 2 + (q - 1) * ‖g‖ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set M := (P ^ q + Q ^ q) / 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have pw : ∀ {t : ℝ}, 0 ≤ t → t ^ (q - 1) * t = t ^ q := fun {t} ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [mul_zero, zero_rpow hq0.ne']
    · rw [← rpow_add_one h.ne', sub_add_cancel]
  -- up to `ζ`
  have h1 : M ≤ √(A * M ^ (2 / p)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set k := P ^ (q - 1) + Q ^ (q - 1) with hk
    have hk0 : 0 ≤ k := by positivity
    have hζ : 0 < ε / (k + 1) := by positivity
    obtain ⟨u, hu, hu1⟩ := exists_apply_ge (S + g) hζ
    obtain ⟨v, hv, hv1⟩ := exists_apply_ge (S - g) hζ
    set x := (1 / 2 : ℝ) • (P ^ (q - 1) • u + Q ^ (q - 1) • v) with hx
    set y := (1 / 2 : ℝ) • (P ^ (q - 1) • u - Q ^ (q - 1) • v) with hy
    have e1 : x + y = P ^ (q - 1) • u := by rw [hx, hy]; module
    have e2 : x - y = Q ^ (q - 1) • v := by rw [hx, hy]; module
    have b1 : ‖x + y‖ ^ p ≤ P ^ q := by
      rw [e1, norm_smul, norm_of_nonneg (by positivity)]
      have h3 : (P ^ (q - 1) * ‖u‖) ^ p ≤ (P ^ (q - 1)) ^ p :=
        rpow_le_rpow (by positivity) (mul_le_of_le_one_right (by positivity) hu) hp0.le
      rwa [← rpow_mul hP0, hpq'] at h3
    have b2 : ‖x - y‖ ^ p ≤ Q ^ q := by
      rw [e2, norm_smul, norm_of_nonneg (by positivity)]
      have h3 : (Q ^ (q - 1) * ‖v‖) ^ p ≤ (Q ^ (q - 1)) ^ p :=
        rpow_le_rpow (by positivity) (mul_le_of_le_one_right (by positivity) hv) hp0.le
      rwa [← rpow_mul hQ0, hpq'] at h3
    have h2 : ‖x‖ ^ 2 + (p - 1) * ‖y‖ ^ 2 ≤ M ^ (2 / p) :=
      (hC x y).trans (rpow_le_rpow (by positivity) (by rw [hM]; linarith) (by positivity))
    have h3 : P ^ (q - 1) * (S + g) u + Q ^ (q - 1) * (S - g) v = 2 * (S x + g y) := by
      simp only [hx, hy, map_smul, map_add, map_sub, smul_eq_mul, _root_.add_apply, _root_.sub_apply]
      ring
    have h4 : S x + g y ≤ √(A * M ^ (2 / p)) := by
      have h5 := cauchy_two ‖S‖ ‖g‖ ‖x‖ ‖y‖ hD.le
        (by linarith : 0 ≤ p - 1) (by linarith : (q - 1) * (p - 1) = 1)
      refine (add_le_add (apply_le S x) (apply_le g y)).trans (h5.trans (sqrt_le_sqrt ?_))
      exact mul_le_mul_of_nonneg_left h2 hA0
    have h5 := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ P ^ (q - 1))
    have h6 := mul_le_mul_of_nonneg_left hv1 (by positivity : 0 ≤ Q ^ (q - 1))
    rw [mul_sub, ← hP, pw hP0] at h5
    rw [mul_sub, ← hQ, pw hQ0] at h6
    have h7 : k * (ε / (k + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have h8 : k * (ε / (k + 1)) = P ^ (q - 1) * (ε / (k + 1)) + Q ^ (q - 1) * (ε / (k + 1)) := by rw [hk]; ring
    rw [hM]
    linarith
  rcases hM0.eq_or_lt with h0 | h0
  · rw [← h0, zero_rpow (by positivity)]
    exact hA0
  · have h2 : M ^ 2 ≤ A * M ^ (2 / p) := by
      have h3 := pow_le_pow_left₀ hM0 h1 2
      rwa [sq_sqrt (by positivity)] at h3
    have h3 : M ^ (2 / q) * M ^ (2 / p) = M ^ 2 := by
      rw [← rpow_add h0, ← rpow_natCast]
      congr 1
      field_simp
      push_cast
      linarith
    rw [← h3] at h2
    exact le_of_mul_le_mul_right h2 (rpow_pos_of_pos h0 _)

end Dual

theorem price_le_omega {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ} (h1 : 1 < p) (h2 : p ≤ 2)
    (hC : ∀ x y : X, ‖x‖ ^ 2 + (p - 1) * ‖y‖ ^ 2 ≤ ((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ (2 / p)) :
    price X ≤ (omega (1 / (p - 1)) : EReal) := by
  have hp : 0 < p - 1 := by linarith
  set q := 1 / (p - 1) + 1 with hq
  have hq1 : q - 1 = 1 / (p - 1) := by rw [hq]; ring
  have hq2 : 1 ≤ 1 / (p - 1) := by rw [le_div_iff₀ hp]; linarith
  have h3 : (p - 1) * (q - 1) = 1 := by rw [hq1, mul_one_div_cancel hp.ne']
  have hT := treeBound_omega (Y := StrongDual ℝ X) (q := q) (by linarith) (dual_q h1 (by linarith) h3 hC)
  rw [hq1] at hT
  rw [price_eq_martingaleConst]
  exact iInf₂_le (omega (1 / (p - 1))) ⟨(omega_pos hq2).le, hT⟩

end HorizonPrices
