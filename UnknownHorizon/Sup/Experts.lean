/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Sup.Lattice
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-!
# Four experts or more, unknown horizon

For a move `y = (P, Q)` of the lattice, the experts `0, 1, 2, 3` have
the costs `(1 + d_i) / 2` with `d = (P + Q, -(P + Q), P - Q, -(P - Q))`, and the experts beyond the
fourth the cost of expert `0`. What the learner pays is `1/2` plus half of a causal linear form of
norm at most `1`, and the best expert has paid `(T - ‖S_T‖) / 2`.
-/

open Real Finset Filter

namespace UnknownHorizon

variable {k : ℕ}

/-- The signed cost of an expert, linear in the move. -/
def signedCost (y : Lattice) (i : Fin k) : ℝ :=
  if (i : ℕ) = 1 then -((y 0 : ℝ) + y 1)
  else if (i : ℕ) = 2 then (y 0 : ℝ) - y 1
  else if (i : ℕ) = 3 then -((y 0 : ℝ) - y 1)
  else (y 0 : ℝ) + y 1

/-- The cost of an expert. -/
noncomputable def cost (y : Lattice) (i : Fin k) : ℝ := (1 + signedCost y i) / 2

theorem signedCost_neg (y : Lattice) (i : Fin k) : signedCost (-y) i = -signedCost y i := by
  simp only [signedCost, PiLp.neg_apply, Int.cast_neg]
  split_ifs <;> ring

theorem signedCost_add (y y' : Lattice) (i : Fin k) :
    signedCost (y + y') i = signedCost y i + signedCost y' i := by
  simp only [signedCost, PiLp.add_apply, Int.cast_add]
  split_ifs <;> ring

theorem signedCost_sum (g : ℕ → Lattice) (T : ℕ) (i : Fin k) :
    signedCost (∑ t ∈ range T, g t) i = ∑ t ∈ range T, signedCost (g t) i := by
  induction T with
  | zero => simp [signedCost]
  | succ T ih => rw [sum_range_succ, sum_range_succ, signedCost_add, ih]

theorem abs_signedCost_le (y : Lattice) (i : Fin k) : |signedCost y i| ≤ ‖y‖ := by
  rw [lattice_norm]
  simp only [signedCost]
  split_ifs
  · rw [abs_neg]; exact abs_add_le _ _
  · exact abs_sub _ _
  · rw [abs_neg]; exact abs_sub _ _
  · exact abs_add_le _ _

theorem cost_zero_or_one {y : Lattice} (hy : ‖y‖ = 1) (i : Fin k) : cost y i = 0 ∨ cost y i = 1 := by
  rcases lattice_unit hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp only [cost, signedCost, h0, h1] <;> split_ifs <;> norm_num

/-- One of the first four experts has signed cost `-‖y‖`. -/
theorem exists_signedCost (hk : 4 ≤ k) (y : Lattice) : ∃ i : Fin k, signedCost y i = -‖y‖ := by
  rw [lattice_norm]
  rcases abs_cases (y 0 : ℝ) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (y 1 : ℝ) with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rw [a, b]
  · exact ⟨⟨1, by omega⟩, by simp [signedCost]⟩
  · exact ⟨⟨3, by omega⟩, by simp [signedCost]; ring⟩
  · exact ⟨⟨2, by omega⟩, by simp [signedCost]; ring⟩
  · exact ⟨⟨0, by omega⟩, by simp [signedCost]; ring⟩

/-- For `k ≥ 4` experts and an unknown horizon, every learner in the simplex has a
sequence of costs in `{0, 1}` with `limsup Reg_T / √T ≥ λ(1) / 2`. -/
theorem experts_lower {k : ℕ} (hk : 4 ≤ k) (p : Learner (Fin k → ℝ) (Fin k → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) :
    ∃ ℓ : ℕ → Fin k → ℝ, (∀ t i, ℓ t i = 0 ∨ ℓ t i = 1) ∧
      ((lam 1 / 2 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := by
  set F : ℕ → (ℕ → Lattice) → Lattice → ℝ :=
    fun t g y => ∑ i, p t (fun j => cost (g j)) i * signedCost y i with hFd
  have hF : Causal F := by
    refine ⟨fun t g g' h => ?_, fun t g y => ?_, fun t g y hy => ?_⟩
    · have : (fun j : Fin t => (cost (g j) : Fin k → ℝ)) = fun j : Fin t => cost (g' j) :=
        funext fun j => by rw [h j j.2]
      simp only [hFd, this]
    · simp only [hFd, signedCost_neg, mul_neg, sum_neg_distrib]
    · obtain ⟨h0, h1⟩ := hp t fun j => cost (g j)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← h1]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (h0 i)]
      exact mul_le_of_le_one_right (h0 i) ((abs_signedCost_le y i).trans hy.le)
  obtain ⟨g, hg, h⟩ := lattice_sequence hF
  refine ⟨fun t => cost (g t), fun t i => cost_zero_or_one (hg t) i,
    le_limsup_div_sqrt fun C hC => ?_⟩
  refine (h (2 * C) (by linarith)).mono fun T hT => ?_
  -- what the learner pays
  have h1 : ∑ t ∈ range T, ∑ i, p t (fun j => cost (g j)) i * cost (g t) i
      = (T + paid F g T) / 2 := by
    have h2 : ∀ t ∈ range T, ∑ i, p t (fun j => cost (g j)) i * cost (g t) i
        = (1 + F t g (g t)) / 2 := by
      intro t _
      obtain ⟨-, h1⟩ := hp t fun j => cost (g j)
      simp only [hFd]
      rw [← h1, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i _ => by simp only [cost]; ring
    rw [sum_congr rfl h2, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      paid]
  -- what the best expert pays
  have h3 : ⨅ i : Fin k, ∑ t ∈ range T, cost (g t) i ≤ (T - ‖∑ t ∈ range T, g t‖) / 2 := by
    obtain ⟨i, hi⟩ := exists_signedCost hk (∑ t ∈ range T, g t)
    refine (ciInf_le (Set.finite_range _).bddBelow i).trans (le_of_eq ?_)
    have h4 : ∑ t ∈ range T, cost (g t) i = (T + ∑ t ∈ range T, signedCost (g t) i) / 2 := by
      simp only [cost]
      rw [← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [h4, ← signedCost_sum, hi]
    ring
  rw [gain] at hT
  rw [expertRegret, h1]
  linarith

end UnknownHorizon
