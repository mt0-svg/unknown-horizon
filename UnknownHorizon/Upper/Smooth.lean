/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Duality
public import UnknownHorizon.Price
public import UnknownHorizon.Upper.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Smooth dual norms

The learner plays `-slope(·) z` with `z` in the unit ball of `X` on which the sum of the losses is
nearly attained. The linear term of the scalar inequality is `J = ‖S‖ g(z)`: a finite difference
argument replaces the derivative of the norm.
-/

open Real Finset Filter

namespace UnknownHorizon

/-- A sequence with second differences at most `2 δ`. -/
theorem second_diff {v : ℕ → ℝ} {δ : ℝ} (hv : ∀ j, v (j + 2) + v j ≤ 2 * v (j + 1) + 2 * δ)
    (n : ℕ) : v (n + 1) ≤ v 1 + n * (v 1 - v 0) + δ * (n ^ 2 + n) := by
  have hd : ∀ j : ℕ, v (j + 1) - v j ≤ v 1 - v 0 + 2 * j * δ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hv j
      push_cast
      rw [show j + 1 + 1 = j + 2 from rfl]
      linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have := hd (n + 1)
    push_cast at this ⊢
    nlinarith

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : ℝ}

/-- The increment of `‖·‖²` along `g`, against `2 ‖S‖ g(z)` for a point `z` of the unit ball where
`S` is nearly attained. -/
theorem norm_add_sq_le (hD : ∀ S g : StrongDual ℝ X,
      ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2)
    (S g : StrongDual ℝ X) {z : X} (hz : ‖z‖ ≤ 1) {ζ : ℝ} (hS : ‖S‖ - ζ ≤ S z)
    {n : ℕ} (hn : 0 < n) :
    ‖S + g‖ ^ 2 ≤ ‖S‖ ^ 2 + 2 * (‖S‖ * g z) + D * ‖g‖ ^ 2
      + (2 * n * ‖S‖ * ζ + D * ‖g‖ ^ 2 / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set v : ℕ → ℝ := fun j => ‖S + (((j : ℝ) - 1) / n) • g‖ ^ 2 with hv
  have h1 : ∀ j, v (j + 2) + v j ≤ 2 * v (j + 1) + 2 * (D * ‖g‖ ^ 2 / n ^ 2) := by
    intro j
    have h := hD (S + (((j : ℝ) + 1 - 1) / n) • g) ((1 / (n : ℝ)) • g)
    have e1 : S + (((j : ℝ) + 1 - 1) / n) • g + (1 / (n : ℝ)) • g
        = S + ((((j + 2 : ℕ) : ℝ) - 1) / n) • g := by
      push_cast; module
    have e2 : S + (((j : ℝ) + 1 - 1) / n) • g - (1 / (n : ℝ)) • g
        = S + (((j : ℝ) - 1) / n) • g := by
      module
    rw [e1, e2, norm_smul, norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)] at h
    have e3 : 2 * D * (1 / (n : ℝ) * ‖g‖) ^ 2 = 2 * (D * ‖g‖ ^ 2 / n ^ 2) := by field_simp
    rw [e3] at h
    simpa [hv] using h
  have h2 := second_diff h1 n
  have e0 : v 0 = ‖S - (1 / (n : ℝ)) • g‖ ^ 2 := by
    simp only [hv]
    congr 2
    push_cast
    module
  have e1 : v 1 = ‖S‖ ^ 2 := by simp [hv]
  have en : v (n + 1) = ‖S + g‖ ^ 2 := by
    simp only [hv]
    have : (((n + 1 : ℕ) : ℝ) - 1) / n = 1 := by push_cast; field_simp; ring
    rw [this, one_smul]
  rw [e1, en] at h2
  -- a lower bound for the norm at `S - g / n`
  have h3 : ‖S‖ - ζ - g z / n ≤ ‖S - (1 / (n : ℝ)) • g‖ := by
    have h := apply_le (S - (1 / (n : ℝ)) • g) z
    have h' : ‖S - (1 / (n : ℝ)) • g‖ * ‖z‖ ≤ ‖S - (1 / (n : ℝ)) • g‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hz
    have e : (S - (1 / (n : ℝ)) • g) z = S z - g z / n := by
      simp only [sub_apply, smul_apply, smul_eq_mul]
      ring
    linarith
  have h4 : ‖S‖ ^ 2 - v 0 ≤ 2 * ‖S‖ * ζ + 2 * ‖S‖ * g z / n := by
    rw [e0]
    have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg S)
    have e : 2 * ‖S‖ * g z / n = 2 * (‖S‖ * (g z / n)) := by ring
    rw [e]
    nlinarith [sq_nonneg (‖S‖ - ‖S - (1 / (n : ℝ)) • g‖)]
  have h6 := mul_le_mul_of_nonneg_left h4 hn'.le
  have e3 : (n : ℝ) * (2 * ‖S‖ * ζ + 2 * ‖S‖ * g z / n) = 2 * n * ‖S‖ * ζ + 2 * (‖S‖ * g z) := by
    field_simp
  have e4 : D * ‖g‖ ^ 2 / (n : ℝ) ^ 2 * (n ^ 2 + n) = D * ‖g‖ ^ 2 + D * ‖g‖ ^ 2 / n := by
    field_simp
  linarith

/-- For every `S` some point `z` of the unit ball of `X` serves for all the losses `g` at once. -/
theorem exists_point (hD1 : 1 ≤ D) (hD : ∀ S g : StrongDual ℝ X,
      ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2)
    (S : StrongDual ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : X, ‖z‖ ≤ 1 ∧ ∀ g : StrongDual ℝ X, ‖g‖ ≤ 1 →
      ‖S + g‖ ^ 2 ≤ ‖S‖ ^ 2 + 2 * (‖S‖ * g z) + D * ‖g‖ ^ 2 + ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * D / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0' : 0 < n := Nat.cast_pos.1 hn0
  have hS0 := norm_nonneg S
  obtain ⟨z, hz, hzS⟩ := exists_apply_ge S (ζ := ε / (4 * n * (‖S‖ + 1))) (by positivity)
  refine ⟨z, hz, fun g hg => (norm_add_sq_le hD S g hz hzS hn0').trans ?_⟩
  have h1 : 2 * n * ‖S‖ * (ε / (4 * n * (‖S‖ + 1))) ≤ ε / 2 := by
    have e : 2 * n * ‖S‖ * (ε / (4 * n * (‖S‖ + 1))) = ε / 2 * (‖S‖ / (‖S‖ + 1)) := by
      field_simp
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h2 : D * ‖g‖ ^ 2 / n ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hn
    rw [div_le_iff₀ hn0]
    have : D * ‖g‖ ^ 2 ≤ D := mul_le_of_le_one_right (by linarith)
      (pow_le_one₀ (norm_nonneg _) hg)
    linarith
  linarith

theorem c_le_gamma : c ≤ gamma :=
  mul_le_of_le_one_right gamma_pos.le (exp_le_one_iff.2 (by
    have := sq_nonneg gamma
    linarith))

/-- **Smooth dual norms**: a learner with `R_T ≤ γ √(D (1 + V_T))` and explicit lower-order terms. -/
theorem smooth_upper (D : ℝ)
    (hD : ∀ S g : StrongDual ℝ X, ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2) :
    ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regret x g T ≤ gamma * √(D * (1 + energy g T))
          + 2 * gamma ^ 2 / 3 * log (1 + energy g T) + 1 - c * √D := by
  by_cases hY : ∃ g : StrongDual ℝ X, g ≠ 0
  swap
  · -- no loss but `0`
    push Not at hY
    refine ⟨fun _ _ => 0, fun _ _ => by simp, fun g _ T => ?_⟩
    have h0 : ∀ t, g t = 0 := fun t => hY _
    have h1 : energy g T = 0 := by simp [energy, h0]
    have h2 : regret (fun _ _ => 0) g T = 0 := by simp [regret, h0]
    rw [h1, h2]
    simp only [add_zero, mul_one, log_one, mul_zero]
    nlinarith [mul_le_mul_of_nonneg_right c_le_gamma (sqrt_nonneg D)]
  have hD1 : 1 ≤ D := by
    obtain ⟨g, hg⟩ := hY
    have h := hD 0 g
    have h0 : 0 < ‖g‖ ^ 2 := by
      have := norm_pos_iff.2 hg
      positivity
    simp only [zero_add, zero_sub, norm_neg, norm_zero] at h
    nlinarith
  have hε : ∀ t : ℕ, 0 < (1 / 2 : ℝ) ^ t / gamma := fun t => div_pos (by positivity) gamma_pos
  choose z hz1 hz2 using fun (t : ℕ) (S : StrongDual ℝ X) => exists_point hD1 hD S (hε t)
  refine ⟨fun t past => -(slope (‖∑ i, past i‖ / √(D * (1 + ∑ i, ‖past i‖ ^ 2))) •
    z t (∑ i, past i)), fun t past => ?_, fun g hg T => ?_⟩
  · have h0 : 0 ≤ ‖∑ i, past i‖ / √(D * (1 + ∑ i, ‖past i‖ ^ 2)) := by positivity
    rw [norm_neg, norm_smul, norm_of_nonneg (slope_nonneg h0)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (slope_le_one _)).trans (hz1 _ _)
  have hs : ∀ t, ∑ s ∈ range (t + 1), g s = ∑ s ∈ range t, g s + g t := fun t =>
    sum_range_succ _ _
  have h := scalar_regret hD1 (r := fun t => ‖∑ s ∈ range t, g s‖)
    (a := fun t => ‖g t‖)
    (J := fun t => ‖∑ s ∈ range t, g s‖ * g t (z t (∑ s ∈ range t, g s)))
    (E := fun t => (1 / 2 : ℝ) ^ t / gamma)
    (by simp) (fun t => norm_nonneg _)
    (fun t => by
      have := abs_norm_sub_norm_le (∑ s ∈ range (t + 1), g s) (∑ s ∈ range t, g s)
      rwa [hs, add_sub_cancel_left, ← hs] at this)
    hg (fun t => (hε t).le)
    (fun t => by
      rw [abs_mul, abs_norm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact ((g t).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hz1 _ _)))
    (fun t => by
      simp only [hs]
      exact hz2 t _ (g t) (hg t)) T
  have hE : ∑ t ∈ range T, gamma * ((1 / 2 : ℝ) ^ t / gamma) / 2 ≤ 1 := by
    have e : ∀ t : ℕ, gamma * ((1 / 2 : ℝ) ^ t / gamma) / 2 = (1 / 2 : ℝ) ^ t * (1 / 2) :=
      fun t => by
        have := gamma_pos.ne'
        field_simp
    rw [sum_congr rfl fun t _ => e t, ← sum_mul]
    have := sum_geometric_two_le T
    linarith
  have hreg : regret (fun t past => -(slope (‖∑ i, past i‖ / √(D * (1 + ∑ i, ‖past i‖ ^ 2))) •
      z t (∑ i, past i))) g T
      = ∑ t ∈ range T, -(slope (‖∑ s ∈ range t, g s‖ / √(D * (1 + ∑ s ∈ range t, ‖g s‖ ^ 2))) *
        (‖∑ s ∈ range t, g s‖ * g t (z t (∑ s ∈ range t, g s)) / ‖∑ s ∈ range t, g s‖))
        + ‖∑ t ∈ range T, g t‖ := by
    rw [regret]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun s => g s) t,
      Fin.sum_univ_eq_sum_range (fun s => ‖g s‖ ^ 2) t, map_neg, map_smul, smul_eq_mul]
    rcases (norm_nonneg (∑ s ∈ range t, g s)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [mul_div_cancel_left₀ _ h0.ne']
  rw [hreg]
  rw [energy]
  linarith

/-- Smooth dual norms, for the price. -/
theorem smooth_achieves (D : ℝ)
    (hD : ∀ S g : StrongDual ℝ X, ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2) :
    Achieves X (gamma * √D) := by
  obtain ⟨x, hx, hR⟩ := smooth_upper D hD
  set A := 2 * gamma ^ 2 / 3 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨x, hx, fun T => (gamma * √D + 1 - c * √D + A * log 2) + A * log T, ?_, fun g hg T => ?_⟩
  · have hT : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog : (fun T : ℕ => log T) =o[atTop] fun T : ℕ => √(T : ℝ) := by
      have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto hT
      simpa only [Function.comp_def, ← sqrt_eq_rpow] using this
    refine Asymptotics.IsLittleO.add ?_ (hlog.const_mul_left A)
    refine Asymptotics.isLittleO_const_left.2 (Or.inr ?_)
    refine (tendsto_sqrt_atTop.comp hT).congr fun T => ?_
    simp [abs_of_nonneg (sqrt_nonneg _)]
  · have h := hR g hg T
    have hV0 : 0 ≤ energy g T := sum_nonneg fun t _ => sq_nonneg _
    have hV : energy g T ≤ T := by
      have : energy g T ≤ ∑ t ∈ range T, (1 : ℝ) :=
        sum_le_sum fun t _ => pow_le_one₀ (norm_nonneg _) (hg t)
      simpa using this
    have h1 : √(D * (1 + energy g T)) ≤ √D * (√T + 1) := by
      rw [sqrt_mul' _ (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
      rw [sqrt_le_left (by positivity)]
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      nlinarith [sq_sqrt hT0, sqrt_nonneg (T : ℝ)]
    have h2 : log (1 + energy g T) ≤ log 2 + log T := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · simp [energy, log_nonneg]
      · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
        rw [← log_mul (by norm_num) (by positivity)]
        exact log_le_log (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 gamma_pos.le
    have h4 := mul_le_mul_of_nonneg_left h2 hA0
    nlinarith

/-- **Smooth dual norms, the price**: `C(X) ≤ γ √D`. No sign of `D` is needed: if some loss is not `0`, the hypothesis
gives `D ≥ 1`, and otherwise the price is at most `0`. -/
theorem price_le_smooth (D : ℝ)
    (hD : ∀ S g : StrongDual ℝ X, ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2) :
    price X ≤ ((gamma * √D : ℝ) : EReal) := price_le (smooth_achieves D hD)

end Smooth

end UnknownHorizon
