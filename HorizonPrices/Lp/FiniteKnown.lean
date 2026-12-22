/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Top

@[expose] public section

/-!
# A known horizon does not help in `ℓ_1`, nor in `ℓ_p` for `p > 2`

The steps of `HorizonPrices.Lp.Top` have all their signed sums large. If the sign of each one is chosen after the
learner plays, so that the learner pays at least `0`, the regret after `T` rounds is at least the norm of the sum
(`exists_losses_of_signs`), also for a learner that knows `T`.
-/

open Real Filter Topology UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

section Reply

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The signs against the learner `x`: the sign of round `t` is chosen after its play, so that it pays at least `0` for
the loss `± y t`. -/
noncomputable def replySign (y : ℕ → StrongDual ℝ X) (x : Learner (StrongDual ℝ X) X) (t : ℕ) : ℝ :=
  open Classical in if 0 ≤ y t (x t fun i : Fin t => replySign y x i • y i) then 1 else -1
termination_by t
decreasing_by exact i.2

theorem signs_replySign (y : ℕ → StrongDual ℝ X) (x : Learner (StrongDual ℝ X) X) : Signs (replySign y x) := fun t => by
  rw [replySign]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem replySign_pays (y : ℕ → StrongDual ℝ X) (x : Learner (StrongDual ℝ X) X) (t : ℕ) :
    0 ≤ (replySign y x t • y t) (x t fun i : Fin t => replySign y x i • y i) := by
  change 0 ≤ replySign y x t * y t (x t fun i : Fin t => replySign y x i • y i)
  have h : replySign y x t = if 0 ≤ y t (x t fun i : Fin t => replySign y x i • y i) then 1 else -1 := by
    rw [replySign]
  rw [h]
  split_ifs with h1
  · rwa [one_mul]
  · linarith

/-- Steps of norm at most `1` with large signed sums, against any learner. -/
theorem exists_losses_of_signs {r : ℝ} (y : ℕ → StrongDual ℝ X) (hy : ∀ t, ‖y t‖ ≤ 1) (T : ℕ)
    (h : ∀ ε, Signs ε → r ≤ ‖∑ t ∈ Finset.range T, ε t • y t‖) (x : Learner (StrongDual ℝ X) X) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) ∧ r ≤ regret x g T := by
  have hs := signs_replySign y x
  refine ⟨fun t => replySign y x t • y t, fun t => ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, hs.abs, one_mul]
    exact hy t
  · have h1 := Finset.sum_nonneg fun t (_ : t ∈ Finset.range T) => replySign_pays y x t
    have h2 := h _ hs
    rw [regret]
    linarith

/-- The counterpart of `price_eq_top` for a known horizon. -/
theorem knownPrice_eq_top {a : ℝ} (ha : a < 1 / 2)
    (h : ∀ T : ℕ, 1 ≤ T → ∃ y : ℕ → StrongDual ℝ X, (∀ t, ‖y t‖ ≤ 1) ∧
      ∀ ε, Signs ε → (T : ℝ) ^ (1 - a) ≤ ‖∑ t ∈ Finset.range T, ε t • y t‖) : knownPrice X = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf₂ fun C hC => ?_
  exfalso
  obtain ⟨r, hr, hC⟩ := hC
  have hb : 0 < 1 / 2 - a := by linarith
  obtain ⟨T, h1, h2, h3⟩ := ((((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (C + 1)).and ((eventually_ge_atTop 1).and (hr.def one_pos))).exists
  have hT0 : (0 : ℝ) < T := by exact_mod_cast h2
  obtain ⟨y, hy, h4⟩ := h T h2
  obtain ⟨x, -, h5⟩ := hC T
  obtain ⟨g, hg, h6⟩ := exists_losses_of_signs y hy T h4 x
  have h7 := h6.trans (h5 g hg)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] at h3
  have e : (T : ℝ) ^ (1 - a) = (T : ℝ) ^ (1 / 2 - a) * √T := by
    rw [sqrt_eq_rpow, ← rpow_add hT0]
    congr 1
    ring
  have h8 : (T : ℝ) ^ (1 / 2 - a) * √T ≤ (C + 1) * √T := by
    rw [← e]
    linarith [le_abs_self (r T)]
  exact absurd h1 (not_lt.2 (le_of_mul_le_mul_right h8 (sqrt_pos.2 hT0)))

end Reply

theorem knownPrice_ell_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ 2 < p) : knownPrice (Ell p) = ⊤ := by
  rcases hp with rfl | hp
  · refine knownPrice_eq_top (a := 0) (by norm_num) fun T _ => ?_
    obtain ⟨y, hy, h⟩ := exists_cube_signs T
    exact ⟨y, hy, fun ε hε => by rw [sub_zero, rpow_one]; exact h ε hε⟩
  · refine knownPrice_eq_top (a := 1 / p.toReal) ?_ fun T hT =>
      ⟨fun t => lp.evalCLM ℝ (fun _ : ℕ => ℝ) p t, norm_evalCLM_le, fun ε hε => coord_signs T hT hε⟩
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · have h : 2 < p.toReal := by
        have h := (ENNReal.toReal_lt_toReal (by norm_num) hpt).2 hp
        simpa using h
      exact one_div_lt_one_div_of_lt two_pos h

end HorizonPrices
