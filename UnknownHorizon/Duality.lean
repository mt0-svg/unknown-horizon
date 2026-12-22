/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Defs
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.NNNorm

@[expose] public section

/-!
# The parallelogram inequality passes to the dual

If `‖x + y‖² + ‖x - y‖² ≤ 2 C (‖x‖² + ‖y‖²)` on `X`, the
dual norm satisfies the same inequality with the same `C`.
-/

open Real

namespace UnknownHorizon

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A functional is nearly attained on the unit ball. -/
theorem exists_apply_ge (S : StrongDual ℝ X) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ z : X, ‖z‖ ≤ 1 ∧ ‖S‖ - ζ ≤ S z := by
  obtain ⟨x, hx, hxS⟩ := S.exists_lt_apply_of_lt_opNorm (sub_lt_self ‖S‖ hζ)
  rcases abs_choice (S x) with h | h
  · exact ⟨x, hx.le, by rw [Real.norm_eq_abs, h] at hxS; exact hxS.le⟩
  · refine ⟨-x, by rw [norm_neg]; exact hx.le, ?_⟩
    rw [Real.norm_eq_abs, h] at hxS
    rw [map_neg]
    exact hxS.le

theorem apply_le (S : StrongDual ℝ X) (z : X) : S z ≤ ‖S‖ * ‖z‖ :=
  (le_abs_self _).trans (S.le_opNorm z)

/-- The parallelogram inequality with a constant `C` passes to the dual norm. -/
theorem dual_parallelogram_le {C : ℝ} (hC : 0 < C)
    (hX : ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * C * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (f g : StrongDual ℝ X) :
    ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 ≤ 2 * C * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  set P := ‖f + g‖ with hP
  set Q := ‖f - g‖ with hQ
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  have key : ∀ ζ : ℝ, 0 < ζ →
      P ^ 2 + Q ^ 2 ≤ 2 * C * (‖f‖ ^ 2 + ‖g‖ ^ 2) + 2 * ζ * (P + Q) := by
    intro ζ hζ
    obtain ⟨u, hu, hu'⟩ := exists_apply_ge (f + g) hζ
    obtain ⟨v, hv, hv'⟩ := exists_apply_ge (f - g) hζ
    have h1 : P * (P - ζ) + Q * (Q - ζ) ≤ P * (f + g) u + Q * (f - g) v :=
      add_le_add (mul_le_mul_of_nonneg_left hu' hP0) (mul_le_mul_of_nonneg_left hv' hQ0)
    have h2 : P * (f + g) u + Q * (f - g) v = f (P • u + Q • v) + g (P • u - Q • v) := by
      simp only [add_apply, sub_apply, map_add, map_sub,
        map_smul, smul_eq_mul]
      ring
    have h3 := apply_le f (P • u + Q • v)
    have h4 := apply_le g (P • u - Q • v)
    have h5 := hX (P • u) (Q • v)
    have h6 : ‖P • u‖ ^ 2 ≤ P ^ 2 := by
      rw [norm_smul, norm_of_nonneg hP0]
      have : P * ‖u‖ ≤ P := mul_le_of_le_one_right hP0 hu
      gcongr
    have h7 : ‖Q • v‖ ^ 2 ≤ Q ^ 2 := by
      rw [norm_smul, norm_of_nonneg hQ0]
      have : Q * ‖v‖ ≤ Q := mul_le_of_le_one_right hQ0 hv
      gcongr
    set p := ‖P • u + Q • v‖
    set q := ‖P • u - Q • v‖
    have h8 : p ^ 2 + q ^ 2 ≤ 2 * C * (P ^ 2 + Q ^ 2) :=
      h5.trans (mul_le_mul_of_nonneg_left (add_le_add h6 h7) (by positivity))
    -- `2 C (‖f‖ p + ‖g‖ q) ≤ 2 C² (‖f‖² + ‖g‖²) + (p² + q²) / 2`
    have h9 : 2 * C * (‖f‖ * p + ‖g‖ * q)
        ≤ 2 * C * (C * (‖f‖ ^ 2 + ‖g‖ ^ 2) + (P ^ 2 + Q ^ 2) / 2) := by
      nlinarith [sq_nonneg (2 * C * ‖f‖ - p), sq_nonneg (2 * C * ‖g‖ - q)]
    have h10 := le_of_mul_le_mul_left h9 (by positivity)
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (ε / (2 * (P + Q + 1))) (by positivity)
  have h' : 2 * (ε / (2 * (P + Q + 1))) * (P + Q) ≤ ε := by
    have e : 2 * (ε / (2 * (P + Q + 1))) * (P + Q) = ε * ((P + Q) / (P + Q + 1)) := by field_simp
    rw [e]
    refine mul_le_of_le_one_right hε.le ?_
    rw [div_le_one (by positivity)]
    linarith
  linarith

end UnknownHorizon
