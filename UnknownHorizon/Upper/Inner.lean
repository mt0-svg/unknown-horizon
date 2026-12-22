/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Upper.Scalar

@[expose] public section

/-!
# The explicit learner in an inner product space

The bound on its regret, from the scalar inequality with `D = 1`, `E = 0` and
`J = ⟪S, g⟫`.
-/

open Real Finset
open scoped InnerProductSpace

namespace UnknownHorizon

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem ballLearner_inBall : (ballLearner H).InBall := by
  intro t past
  have h0 : 0 ≤ ‖∑ i, past i‖ / √(1 + ∑ i, ‖past i‖ ^ 2) := by positivity
  rw [ballLearner, norm_neg, norm_smul, norm_div, norm_norm, norm_of_nonneg (slope_nonneg h0)]
  rcases (norm_nonneg (∑ i, past i)).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [div_mul_cancel₀ _ h.ne']; exact slope_le_one _

theorem ballLearner_apply (g : ℕ → H) (t : ℕ) :
    ballLearner H t (fun i => g i) =
      -((slope (‖∑ s ∈ range t, g s‖ / √(1 + energy g t)) / ‖∑ s ∈ range t, g s‖) •
        ∑ s ∈ range t, g s) := by
  rw [ballLearner, Fin.sum_univ_eq_sum_range (fun s => g s) t,
    Fin.sum_univ_eq_sum_range (fun s => ‖g s‖ ^ 2) t, energy]

theorem regretInner_ballLearner_le (g : ℕ → H) (hg : ∀ t, ‖g t‖ ≤ 1) (T : ℕ) :
    regretInner (ballLearner H) g T
      ≤ gamma * √(1 + energy g T) + 2 * gamma ^ 2 / 3 * log (1 + energy g T) - c := by
  have hs : ∀ t, ∑ s ∈ range (t + 1), g s = ∑ s ∈ range t, g s + g t := fun t =>
    sum_range_succ _ _
  have h := scalar_regret (D := 1) le_rfl (r := fun t => ‖∑ s ∈ range t, g s‖)
    (a := fun t => ‖g t‖) (J := fun t => ⟪∑ s ∈ range t, g s, g t⟫_ℝ) (E := fun _ => 0)
    (by simp) (fun t => norm_nonneg _)
    (fun t => by
      have := abs_norm_sub_norm_le (∑ s ∈ range (t + 1), g s) (∑ s ∈ range t, g s)
      rwa [hs, add_sub_cancel_left, ← hs] at this)
    hg (fun _ => le_rfl) (fun t => abs_real_inner_le_norm _ _)
    (fun t => by
      simp only [hs]
      rw [norm_add_sq_real]
      linarith) T
  simp only [one_mul, mul_zero, zero_div, sum_const_zero, add_zero, sqrt_one, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [regretInner]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [ballLearner_apply, inner_neg_left, real_inner_smul_left, energy]
  ring

end UnknownHorizon

namespace UnknownHorizon

/-- **The regret of the explicit learner**: it plays in the unit ball and has `R_T ≤ γ √(1 + V_T) + (2 γ² / 3) log (1 + V_T) - c`. -/
theorem U1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (ballLearner H).InBall ∧
      ∀ g : ℕ → H, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regretInner (ballLearner H) g T
          ≤ gamma * √(1 + energy g T) + 2 * gamma ^ 2 / 3 * log (1 + energy g T) - c :=
  ⟨ballLearner_inBall, regretInner_ballLearner_le⟩

/-- The same bound with `γ √(V_T)`. -/
theorem U1_energy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℕ → H) (hg : ∀ t, ‖g t‖ ≤ 1) (T : ℕ) :
    regretInner (ballLearner H) g T
      ≤ gamma * √(energy g T) + 2 * gamma ^ 2 / 3 * log (1 + energy g T) + gamma - c := by
  have h := regretInner_ballLearner_le g hg T
  have hV : 0 ≤ energy g T := sum_nonneg fun t _ => sq_nonneg _
  have h1 : √(1 + energy g T) ≤ √(energy g T) + 1 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_sqrt hV, sqrt_nonneg (energy g T)]
  nlinarith [mul_le_mul_of_nonneg_left h1 gamma_pos.le]

end UnknownHorizon
